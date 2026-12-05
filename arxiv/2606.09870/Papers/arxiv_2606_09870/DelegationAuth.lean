module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Magarshak, "Safecloud: A
   Distributed, Encrypted Storage Cloud for Streaming", arXiv:2606.09870,
   https://arxiv.org/abs/2606.09870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.Signature
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Safecloud Manifest Binding Proofs and Range Capability Delegation

This module formalizes the Manifest Binding Proof Remark (`main.tex:437-442`) and Section 5
(Range Capability Delegation, `main.tex:445-458`) of Gregory Magarshak, *Safecloud: A Distributed,
Encrypted Storage Cloud for Streaming* (`arXiv:2606.09870`):

- **Hash-then-sign EUF-CMA unforgeability (`hashThenSign_eufcma`)**: combining an EUF-CMA digital
  signature scheme (`Cslib.Crypto.SignatureScheme.EUFCMA`) on `n`-bit digests with a
  collision-resistant `Cslib.Crypto.HashFamily H` yields adaptive EUF-CMA unforgeability on
  arbitrary-length bit strings.
- **Manifest binding proof (`main.tex:437-442`)**: `ManifestStatement` binding
  `(encPubKey, accessPubKey, ρ)` with injective encoding (`ManifestStatement.encode_injective`),
  public keyless verifier `verifyManifestBinding`, completeness (`verifyManifestBinding_complete`),
  and adaptive unforgeability (`manifest_binding_unforgeable`).
- **Range capability delegation (`§5`, `main.tex:445-458`)**: `DelegationContext = (ρ, S, E, exp)`,
  `DelegationStatement`, `SignedDelegation`, injective encodings, offline verifier
  `verifyRangeDelegation` (completeness `verifyRangeDelegation_complete`), nested sub-range
  delegation chain verifier `verifyDelegationChain` with range/expiry monotonicity
  (`verifyDelegationChain_range_contained`), and adaptive unforgeability
  (`range_delegation_unforgeable`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2606_09870

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Hash-Then-Sign EUF-CMA Unforgeability -/

private def htsSign (S : SignatureScheme) (H : List Bool → List Bool → List Bool)
    (skhk msg : List Bool) : ProbComp (List Bool) :=
  S.sign (unframe skhk) (H (dropFrame skhk) msg)

private theorem isPPTOn_htsSign (S : SignatureScheme) {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits) :
    IsPPTOn (encPair encBits encBits) encBits (fun p => htsSign S H p.1 p.2) := by
  unfold htsSign
  exact S.sign_ppt.preprocess
    ((ComputableInPolyTime.unframe.comp (.fst _ _)).prod
      (hH.comp ((ComputableInPolyTime.dropFrame.comp (.fst _ _)).prod (.snd _ _))))

/-- Adaptive EUF-CMA experiment for hash-then-sign (`S` signing `H hk msg` for arbitrary-length
bit strings `msg`, where the adversary receives `(n, (pk, hk))`). -/
noncomputable def hashThenSignGame (S : SignatureScheme) (H : List Bool → List Bool → List Bool)
    (adversary : Forger) (n : ℕ) : ProbComp Bool := do
  let hk ← BitString.sampleList n
  let keys ← S.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (SignatureScheme.signingOracleOf (htsSign S H) (encPair encBits encBits (keys.2, hk))))
    (adversary n (encPair encBits encBits (keys.1, hk)))).run []
  let ⟨⟨msg, sig⟩, queried⟩ := out
  return !queried.contains msg && S.verify keys.1 (H hk msg) sig

private def htsCollisionFinder (S : SignatureScheme) (H : List Bool → List Bool → List Bool)
    (adversary : Forger) : CollisionFinder := fun n hk => do
  let keys ← S.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (SignatureScheme.signingOracleOf (htsSign S H) (encPair encBits encBits (keys.2, hk))))
    (adversary n (encPair encBits encBits (keys.1, hk)))).run []
  let ⟨⟨msg, _⟩, queried⟩ := out
  return match queried.find? (fun q => (q != msg) && (H hk q == H hk msg)) with
    | some q => (msg, q)
    | none => ([], [])

private def htsSigningHandler (H : List Bool → List Bool → List Bool) (bound : ℕ → ℕ)
    (n : ℕ) (hk : List Bool) (req : Unit × List Bool) : WordOracleComp Unit (List Bool) :=
  List.take (bound n) <$> ProbOracleComp.query ((), H hk req.2)

private noncomputable def htsEUFCMAForger (H : List Bool → List Bool → List Bool) (bound : ℕ → ℕ)
    (adversary : Forger) : Forger := fun n pk => do
  let hk ← ProbOracleComp.sample (BitString.sampleList n)
  (fun res => (H hk res.1, res.2)) <$>
    ProbOracleComp.simulate (htsSigningHandler H bound n hk)
      (adversary n (encPair encBits encBits (pk, hk)))

private theorem isPPT_htsCollisionFinder (S : SignatureScheme)
    {H : List Bool → List Bool → List Bool} (hH : HashFamily H)
    {adversary : Forger} (hadversary : IsOraclePPT (encPair encBits encBits) adversary) :
    IsPPT (encPair encBits encBits) (htsCollisionFinder S H adversary) := by
  have hrun := (SignatureScheme.isPPTOn_run_signingOracleOf (isPPTOn_htsSign S hH.polyTime)
    hadversary).preprocess
    (show ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (List Bool × List Bool) =>
        (p.1.1, encPair encBits encBits (p.2.1, p.1.2), encPair encBits encBits (p.2.2, p.1.2)))
      (encPair (encPair encUnary encBits) (encPair encBits encBits)) encKeyPairInput by
        refine (ComputableInPolyTime.fst _ _).fst'.prod ?_
        refine (ComputableInPolyTime.of_enc_eq
            ((ComputableInPolyTime.snd _ _).fst'.prod (ComputableInPolyTime.fst _ _).snd')
            fun _ => rfl).prod ?_
        exact ComputableInPolyTime.of_enc_eq
          ((ComputableInPolyTime.snd _ _).snd'.prod (ComputableInPolyTime.fst _ _).snd')
          fun _ => rfl)
  let E := encPair (encPair (encPair encUnary encBits) (encPair encBits encBits)) encForgeryLog
  have hfind : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) ×
          ((List Bool × List Bool) × List (List Bool)) =>
        p.2.2.find? (fun q => (q != p.2.1.1) && (H p.1.1.2 q == H p.1.1.2 p.2.1.1)))
      E (encOption encBits) := by
    have htest : ComputableInPolyTime
        (fun a : (((ℕ × List Bool) × (List Bool × List Bool)) ×
            ((List Bool × List Bool) × List (List Bool))) × List Bool =>
          (a.2 != a.1.2.1.1) && (H a.1.1.1.2 a.2 == H a.1.1.1.2 a.1.2.1.1))
        (encPair E encBits) encBool := by
      have hH' := hH.polyTime
      have hne : ComputableInPolyTime
          (fun a : (((ℕ × List Bool) × (List Bool × List Bool)) ×
              ((List Bool × List Bool) × List (List Bool))) × List Bool =>
            a.2 != a.1.2.1.1) (encPair E encBits) encBool := by
        dsimp only [E]
        polytime
      have heq : ComputableInPolyTime
          (fun a : (((ℕ × List Bool) × (List Bool × List Bool)) ×
              ((List Bool × List Bool) × List (List Bool))) × List Bool =>
            H a.1.1.1.2 a.2 == H a.1.1.1.2 a.1.2.1.1) (encPair E encBits) encBool := by
        dsimp only [E]
        polytime
      exact hne.bool_and' heq
    exact ComputableInPolyTime.findWithInput (by dsimp only [E]; fun_prop) htest
  have hpost : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) ×
          ((List Bool × List Bool) × List (List Bool)) =>
        match p.2.2.find? (fun q => (q != p.2.1.1) && (H p.1.1.2 q == H p.1.1.2 p.2.1.1)) with
        | some q => (p.2.1.1, q)
        | none => ([], []))
      E (encPair encBits encBits) := by
    have hcases :
        (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) ×
            ((List Bool × List Bool) × List (List Bool)) =>
          match p.2.2.find? (fun q => (q != p.2.1.1) && (H p.1.1.2 q == H p.1.1.2 p.2.1.1)) with
          | some q => (p.2.1.1, q)
          | none => ([], [])) =
        fun p =>
          Option.elim (p.2.2.find? (fun q => (q != p.2.1.1) && (H p.1.1.2 q == H p.1.1.2 p.2.1.1)))
            ([], []) (fun q => (p.2.1.1, q)) := by
      funext p
      cases p.2.2.find? _ <;> rfl
    rw [hcases]
    exact ComputableInPolyTime.optionElimWithInput hfind (.const ([], []))
      (((ComputableInPolyTime.snd _ _).fst'.fst'.comp (.fst _ _)).prod (.snd _ _))
  exact (S.keyGen_ppt.preprocess (ComputableInPolyTime.fst encUnary encBits)).bind_with
    (hrun.bind_with hpost.isPPTOn)

private theorem isOraclePPT_htsEUFCMAForger {H : List Bool → List Bool → List Bool}
    (hH : HashFamily H) {bound : ℕ → ℕ} (hbound : ComputableInPolyTime bound encUnary encUnary)
    {adversary : Forger} (hadversary : IsOraclePPT (encPair encBits encBits) adversary) :
    IsOraclePPT (encPair encBits encBits) (htsEUFCMAForger H bound adversary) := by
  have hHpoly := hH.polyTime
  have hhandler : IsOraclePPTOn
      (encPair (encPair (encPair encUnary encBits) encBits) (encPair (encFinEnum Unit) encBits))
      encBits
      (fun pair : ((ℕ × List Bool) × List Bool) × (Unit × List Bool) =>
        htsSigningHandler H bound pair.1.1.1 pair.1.2 pair.2) := by
    unfold htsSigningHandler
    ppt
  have hsim : IsOraclePPTOn (encPair (encPair encUnary encBits) encBits) (encPair encBits encBits)
      (fun caller : (ℕ × List Bool) × List Bool =>
        ProbOracleComp.simulate (htsSigningHandler H bound caller.1.1 caller.2)
          (adversary caller.1.1 (encPair encBits encBits (caller.1.2, caller.2)))) := by
    simp only [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
    refine IsOraclePPTOn.interpret_preprocess_open'
      (operationEncoding := encFinEnum Unit)
      (handler := fun caller : (ℕ × List Bool) × List Bool =>
        htsSigningHandler H bound caller.1.1 caller.2)
      (prepare := fun caller : (ℕ × List Bool) × List Bool =>
        (caller.1.1, encPair encBits encBits (caller.1.2, caller.2)))
      (resources := fun caller _ => bound caller.1.1)
      hadversary
      ((ComputableInPolyTime.fst _ _).fst'.prod
        (ComputableInPolyTime.of_enc_eq
          ((ComputableInPolyTime.fst _ _).snd'.prod (ComputableInPolyTime.snd _ _))
          fun _ => rfl))
      hhandler
      (hbound.comp ((ComputableInPolyTime.fst _ _).fst'.comp (.fst _ _)))
      ?_
    intro caller req reply hreply
    unfold htsSigningHandler at hreply
    obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hreply
    exact List.length_take_le _ _
  have hsample : IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits) encBits
      (fun caller : ℕ × List Bool => ProbOracleComp.sample (BitString.sampleList caller.1)) :=
    (ComputableInPolyTime.sampleList (ComputableInPolyTime.fst encUnary encBits)).isOraclePPTOn
  have hpost : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × (List Bool × List Bool) =>
        (H p.1.2 p.2.1, p.2.2))
      (encPair (encPair (encPair encUnary encBits) encBits) (encPair encBits encBits))
      (encPair encBits encBits) := by
    polytime
  exact hsample.bind_with (hsim.map_with hpost)

private theorem runWith_hts_step (S : SignatureScheme)
    {H : List Bool → List Bool → List Bool} (hH : HashFamily H)
    {bound : ℕ → ℕ}
    (hbound : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg, msg.length = n →
      ∀ sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support, sig.length ≤ bound n)
    {n : ℕ} {hk : List Bool} (hhk : hk.length = n)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (S.keyGen n)).support)
    (req : Unit × List Bool) (s : List (List Bool)) :
    ProbOracleComp.runWith
      (fun q st => ProbComp.eval (S.signingOracle n keys.2 q st))
      (htsSigningHandler H bound n hk req) (s.map (H hk)) =
    (ProbComp.eval (SignatureScheme.signingOracleOf (htsSign S H)
      (encPair encBits encBits (keys.2, hk)) req s)).map (Prod.map id (List.map (H hk))) := by
  rcases req with ⟨⟨⟩, msg⟩
  have hlenMsg : (H hk msg).length = n := (hH.length_eq hk msg).trans hhk
  simp only [htsSigningHandler, runWith_norm, pmf_norm, SignatureScheme.signingOracle,
    SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn, htsSign, encPair_apply,
    encBits_apply, unframe_frame_append, dropFrame_frame_append, hlenMsg, beq_self_eq_true,
    ↓reduceIte]
  refine PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_
  have hsigLen := hbound n keys hkeys (H hk msg) hlenMsg sig hsig
  simp only [List.take_of_length_le hsigLen, List.map_cons]

private theorem eval_run_hts_simulate (S : SignatureScheme)
    {H : List Bool → List Bool → List Bool} (hH : HashFamily H)
    {bound : ℕ → ℕ}
    (hbound : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg, msg.length = n →
      ∀ sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support, sig.length ≤ bound n)
    {n : ℕ} {hk : List Bool} (hhk : hk.length = n)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (S.keyGen n)).support)
    {α : Type} (prog : WordOracleComp Unit α) (s : List (List Bool)) :
    ProbOracleComp.runWith
      (fun q st => ProbComp.eval (S.signingOracle n keys.2 q st))
      (ProbOracleComp.simulate (htsSigningHandler H bound n hk) prog) (s.map (H hk)) =
    (ProbOracleComp.runWith
      (fun q st => ProbComp.eval (SignatureScheme.signingOracleOf (htsSign S H)
        (encPair encBits encBits (keys.2, hk)) q st))
      prog s).map (Prod.map id (List.map (H hk))) := by
  rw [ProbOracleComp.runWith_simulate_eta]
  induction prog using PFunctor.FreeM.induction generalizing s with
  | pure x =>
    simp only [runWith_norm, pmf_norm, Prod.map_apply, id_eq]
  | lift_bind q cont ih =>
    cases q with
    | inl k =>
      change ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)
          (s.map (H hk)) =
        (ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) s).map
          (Prod.map id (List.map (H hk)))
      simp only [runWith_norm, pmf_norm]
      exact PMF.bind_congr_on_support _ _ _ fun r _ => ih r s
    | inr req =>
      change ProbOracleComp.runWith _
          (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) req >>= cont)
          (s.map (H hk)) =
        (ProbOracleComp.runWith _
          (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) req >>= cont)
          s).map (Prod.map id (List.map (H hk)))
      simp only [runWith_norm, pmf_norm]
      rw [runWith_hts_step S hH hbound hhk hkeys req s, PMF.bind_map]
      refine PMF.bind_congr_on_support _ _ _ fun p _ => ?_
      exact ih p.1 p.2

/-- **General Hash-Then-Sign EUF-CMA unforgeability**: combining an EUF-CMA signature scheme `S`
(on `n`-bit messages) with a collision-resistant `HashFamily H` yields adaptive EUF-CMA security on
arbitrary-length bit strings (used below for both Manifest Binding Proofs and Range Capability
Delegations). -/
theorem hashThenSign_eufcma {S : SignatureScheme} (hS : S.EUFCMA)
    {H : List Bool → List Bool → List Bool} (hH : HashFamily H)
    (adversary : Forger) (hadversary : IsOraclePPT (encPair encBits encBits) adversary) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval (hashThenSignGame S H adversary n)) := by
  obtain ⟨bound, hboundPoly, hbound⟩ := S.exists_sign_length_bound_of_length_eq
  have hNegS := hS.negligible (htsEUFCMAForger H bound adversary)
    (isOraclePPT_htsEUFCMAForger hH hboundPoly hadversary)
  have hNegH := hH.collisionResistant.negligible (htsCollisionFinder S H adversary)
    (isPPT_htsCollisionFinder S hH hadversary)
  refine negligible_of_le (hNegS.add hNegH) fun n => ?_
  let joint : PMF (List Bool × (List Bool × List Bool) ×
      ((List Bool × List Bool) × List (List Bool))) :=
    (BitString.uniformList n).bind fun hk =>
      (ProbComp.eval (S.keyGen n)).bind fun keys =>
        (ProbOracleComp.runWith
          (fun q st => ProbComp.eval (SignatureScheme.signingOracleOf (htsSign S H)
            (encPair encBits encBits (keys.2, hk)) q st))
          (adversary n (encPair encBits encBits (keys.1, hk))) []).bind fun out =>
          PMF.pure (hk, keys, out)
  let winHTS : List Bool × (List Bool × List Bool) ×
      ((List Bool × List Bool) × List (List Bool)) → Bool := fun t =>
    !t.2.2.2.contains t.2.2.1.1 && S.verify t.2.1.1 (H t.1 t.2.2.1.1) t.2.2.1.2
  let winS : List Bool × (List Bool × List Bool) ×
      ((List Bool × List Bool) × List (List Bool)) → Bool := fun t =>
    ((H t.1 t.2.2.1.1).length == n) &&
      !(t.2.2.2.map (H t.1)).contains (H t.1 t.2.2.1.1) &&
      S.verify t.2.1.1 (H t.1 t.2.2.1.1) t.2.2.1.2
  let winColl : List Bool × (List Bool × List Bool) ×
      ((List Bool × List Bool) × List (List Bool)) → Bool := fun t =>
    let pair := match t.2.2.2.find? (fun q => (q != t.2.2.1.1) && (H t.1 q == H t.1 t.2.2.1.1)) with
      | some q => (t.2.2.1.1, q)
      | none => ([], [])
    isCollision H (fun _ _ => true) n t.1 pair.1 pair.2
  have hEqHTS : ProbComp.eval (hashThenSignGame S H adversary n) =
      joint.bind fun t => PMF.pure (winHTS t) := by
    simp only [hashThenSignGame, joint, winHTS, runWith_norm, pmf_norm, BitString.eval_sampleList]
  have hEqColl : ProbComp.eval
      (collisionGame H (fun _ _ => true) (htsCollisionFinder S H adversary) n) =
      joint.bind fun t => PMF.pure (winColl t) := by
    simp only [collisionGame, htsCollisionFinder, joint, winColl, runWith_norm, pmf_norm,
      BitString.eval_sampleList]
  have hEqS : ProbComp.eval (S.eufCmaGame (htsEUFCMAForger H bound adversary) n) =
      joint.bind fun t => PMF.pure (winS t) := by
    simp only [SignatureScheme.eufCmaGame, htsEUFCMAForger, joint, winS, runWith_norm, pmf_norm,
      BitString.eval_sampleList]
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun hk hhk => ?_
    refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
    have hhkLen := BitString.length_of_mem_support_uniformList hhk
    have hsim := eval_run_hts_simulate S hH hbound hhkLen hkeys
      (adversary n (encPair encBits encBits (keys.1, hk))) []
    simp only [List.map_nil, ProbOracleComp.runWith_simulate_eta] at hsim
    rw [hsim]
    simp only [pmf_norm]
    rfl
  rw [Pi.add_apply, hEqHTS, hEqS, hEqColl]
  refine Game.succProbability_bind_pure_le_add joint fun t ht hwin => ?_
  rcases t with ⟨hk, keys, ⟨msg, sig⟩, queried⟩
  have hhk : hk ∈ (BitString.uniformList n).support := by
    simp only [joint, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ht
    rcases ht with ⟨hk', hhk', _, _, _, _, heq⟩
    have hEq : hk = hk' := (Prod.mk.inj heq).1
    exact hEq ▸ hhk'
  have hhkLen := BitString.length_of_mem_support_uniformList hhk
  simp only [winHTS, winS, winColl, Bool.and_eq_true] at hwin ⊢
  obtain ⟨hnotMem, hver⟩ := hwin
  have hnotMem' : msg ∉ queried := by simpa using hnotMem
  by_cases hhashMem : (queried.map (H hk)).contains (H hk msg)
  · right
    have hex : ∃ q ∈ queried, q ≠ msg ∧ H hk q = H hk msg := by
      obtain ⟨q, hqMem, hqEq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hhashMem)
      exact ⟨q, hqMem, fun h => hnotMem' (h ▸ hqMem), hqEq⟩
    cases hfind : queried.find? (fun q => (q != msg) && (H hk q == H hk msg)) with
    | none =>
      exfalso
      obtain ⟨q, hqMem, hqNe, hqEq⟩ := hex
      have hfalse := List.find?_eq_none.mp hfind q hqMem
      simp [hqNe, hqEq] at hfalse
    | some q =>
      have hqProp := List.find?_some hfind
      obtain ⟨hqNe, hqEq⟩ := Bool.and_eq_true _ _ |>.mp hqProp
      rw [isCollision_eq_true_iff]
      exact ⟨rfl, rfl, (bne_iff_ne.mp hqNe).symm, (beq_iff_eq.mp hqEq).symm⟩
  · left
    have hlenMsg : (H hk msg).length = n := (hH.length_eq hk msg).trans hhkLen
    have hnotH : !(queried.map (H hk)).contains (H hk msg) = true := by
      simpa using hhashMem
    exact ⟨⟨beq_iff_eq.mpr hlenMsg, hnotH⟩, hver⟩

/-! ### Manifest Binding Proof Remark (`main.tex:437-442`) -/

/-- Manifest binding statement `(encPubKey, accessPubKey, ρ)` (`main.tex:438-441`). -/
@[ext]
structure ManifestStatement where
  /-- Public key of the encryption root. -/
  encPubKey : List Bool
  /-- Public key of the access root. -/
  accessPubKey : List Bool
  /-- Public Merkle root `ρ` over the file's chunk CIDs. -/
  merkleRoot : List Bool
  deriving DecidableEq, Repr, Inhabited

/-- Canonical injective bit-string encoding of a `ManifestStatement`. -/
def ManifestStatement.encode (stmt : ManifestStatement) : List Bool :=
  encPair encBits (encPair encBits encBits) (stmt.encPubKey, stmt.accessPubKey, stmt.merkleRoot)

/-- Distinct manifest statements encode to distinct bit strings. -/
theorem ManifestStatement.encode_injective : Function.Injective ManifestStatement.encode := by
  intro s₁ s₂ h
  have hp := (encPair encBits (encPair encBits encBits)).injective h
  exact ManifestStatement.ext (congrArg Prod.fst hp)
    (congrArg (fun p => p.2.1) hp) (congrArg (fun p => p.2.2) hp)

/-- Public (secret-free) verifier for the manifest binding proof (`main.tex:437-442`): verifies
that `sig` is a valid signature under `stmt.encPubKey` on `H hk stmt.encode`. -/
def verifyManifestBinding (S : SignatureScheme) (H : List Bool → List Bool → List Bool)
    (hk : List Bool) (stmt : ManifestStatement) (sig : List Bool) : Bool :=
  S.verify stmt.encPubKey (H hk stmt.encode) sig

/-- **Completeness of manifest binding verification**: any honest signature by the encryption root
over `H hk stmt.encode` is publicly verifiable without any secret key. -/
theorem verifyManifestBinding_complete {S : SignatureScheme}
    {H : List Bool → List Bool → List Bool} (hH : HashFamily H) {n : ℕ}
    {hk : List Bool} (hhk : hk.length = n) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (S.keyGen n)).support)
    {stmt : ManifestStatement} (hpk : stmt.encPubKey = keys.1)
    {sig : List Bool} (hsig : sig ∈ (ProbComp.eval (S.sign keys.2 (H hk stmt.encode))).support) :
    verifyManifestBinding S H hk stmt sig = true := by
  unfold verifyManifestBinding
  rw [hpk]
  exact S.verify_sign n keys hkeys (H hk stmt.encode) ((hH.length_eq hk _).trans hhk) sig hsig

/-- Canonical polynomial-time encoding of a `ManifestStatement` and its binding signature. -/
def encManifestBindingForgery : (ManifestStatement × List Bool) ↪ List Bool :=
  encOfEquiv
    { toFun p := ((p.1.encPubKey, p.1.accessPubKey, p.1.merkleRoot), p.2)
      invFun | ((epk, apk, root), sig) => (⟨epk, apk, root⟩, sig)
      left_inv _ := rfl
      right_inv | ((_, _, _), _) => rfl }
    (encPair (encPair encBits (encPair encBits encBits)) encBits)

/-- Adaptive forger outputting a candidate `(ManifestStatement, signature)` pair. -/
abbrev ManifestBindingForger :=
  ℕ → List Bool → WordOracleComp Unit (ManifestStatement × List Bool)

/-- Adaptive EUF-CMA game for the Manifest Binding Proof (`main.tex:437-442`): sample hash key
`hk` and encryption-root key pair `(pk, sk)`, give the forger `(n, (pk, hk))` and adaptive signing
access on encoded manifest statements, and accept if it outputs a fresh `stmt` bound to `pk` whose
signature passes `verifyManifestBinding`. -/
noncomputable def manifestBindingGame (S : SignatureScheme) (H : List Bool → List Bool → List Bool)
    (adversary : ManifestBindingForger) (n : ℕ) : ProbComp Bool := do
  let hk ← BitString.sampleList n
  let keys ← S.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (SignatureScheme.signingOracleOf (htsSign S H) (encPair encBits encBits (keys.2, hk))))
    (adversary n (encPair encBits encBits (keys.1, hk)))).run []
  let ⟨⟨stmt, sig⟩, queried⟩ := out
  return (stmt.encPubKey == keys.1) && !queried.contains stmt.encode &&
    verifyManifestBinding S H hk stmt sig

private def manifestForgerToRaw (adversary : ManifestBindingForger) : Forger :=
  fun n input => (fun p => (p.1.encode, p.2)) <$> adversary n input

/-- **Unforgeability of the Manifest Binding Proof (`main.tex:437-442`)**: under `S.EUFCMA` and
`HashFamily H`, no uniform strict oracle-PPT forger can forge a binding signature on any fresh
`ManifestStatement = (encPubKey, accessPubKey, ρ)` accepted by `verifyManifestBinding` except with
negligible probability. -/
theorem manifest_binding_unforgeable {S : SignatureScheme} (hS : S.EUFCMA)
    {H : List Bool → List Bool → List Bool} (hH : HashFamily H)
    (adversary : ManifestBindingForger)
    (hadversary : IsOraclePPT encManifestBindingForgery adversary) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval (manifestBindingGame S H adversary n)) := by
  have hmap : ComputableInPolyTime
      (fun p : ManifestStatement × List Bool => (p.1.encode, p.2))
      encManifestBindingForgery (encPair encBits encBits) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hrawPPT : IsOraclePPT (encPair encBits encBits) (manifestForgerToRaw adversary) :=
    hadversary.map_with (hmap.comp (.snd _ _))
  refine negligible_of_le (hashThenSign_eufcma hS hH (manifestForgerToRaw adversary) hrawPPT)
    fun n => ?_
  apply Game.succProbability_mono
  simp only [manifestBindingGame, hashThenSignGame, manifestForgerToRaw, runWith_norm, pmf_norm,
    BitString.eval_sampleList]
  refine PMF.bind_apply_mono_on_support _ _ fun hk _ =>
    PMF.bind_apply_mono_on_support _ _ fun keys _ =>
      PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
  rcases out with ⟨⟨stmt, sig⟩, queried⟩
  cases hwin : ((stmt.encPubKey == keys.1) && !queried.contains stmt.encode &&
      verifyManifestBinding S H hk stmt sig)
  · simp
  · obtain ⟨⟨hpk, hfresh⟩, hver⟩ := by simpa only [Bool.and_eq_true] using hwin
    have hpkEq : stmt.encPubKey = keys.1 := beq_iff_eq.mp hpk
    have hnotMem : stmt.encode ∉ queried := by simpa using hfresh
    simp only [verifyManifestBinding, hpkEq] at hver
    simp [hnotMem, hver]

/-! ### Section 5: Range Capability Delegation (`main.tex:445-458`) -/

/-- Scoped delegation context `(ρ, S, E, exp)` (`main.tex:449-450`). -/
@[ext]
structure DelegationContext where
  /-- Committed Merkle root `ρ` of the file. -/
  merkleRoot : List Bool
  /-- Inclusive start chunk index `S`. -/
  startIdx : ℕ
  /-- Exclusive end chunk index `E`. -/
  endIdx : ℕ
  /-- Expiry timestamp `exp`. -/
  expiry : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Statement signed by a parent delegating a range capability (`main.tex:448-457`). -/
@[ext]
structure DelegationStatement where
  /-- Public key of the delegating parent. -/
  parentPubKey : List Bool
  /-- Public key of the delegate (used if the delegate further nests sub-range grants). -/
  delegatePubKey : List Bool
  /-- Hash commitment `H(hk, k^{sub}_{[S,E)})` to the delegated secret. -/
  delegateKeyHash : List Bool
  /-- Scoped range and expiry context `(ρ, S, E, exp)`. -/
  context : DelegationContext
  deriving DecidableEq, Repr, Inhabited

/-- Canonical injective encoding of a `DelegationContext`. -/
def DelegationContext.encode (ctx : DelegationContext) : List Bool :=
  encPair encBits (encPair encUnary (encPair encUnary encUnary))
    (ctx.merkleRoot, ctx.startIdx, ctx.endIdx, ctx.expiry)

/-- Canonical injective encoding of a `DelegationStatement`. -/
def DelegationStatement.encode (stmt : DelegationStatement) : List Bool :=
  encPair encBits (encPair encBits (encPair encBits encBits))
    (stmt.parentPubKey, stmt.delegatePubKey, stmt.delegateKeyHash, stmt.context.encode)

/-- `DelegationContext.encode` is injective. -/
theorem DelegationContext.encode_injective : Function.Injective DelegationContext.encode := by
  intro c₁ c₂ h
  have hp := (encPair encBits (encPair encUnary (encPair encUnary encUnary))).injective h
  exact DelegationContext.ext (congrArg Prod.fst hp)
    (congrArg (fun p => p.2.1) hp)
    (congrArg (fun p => p.2.2.1) hp)
    (congrArg (fun p => p.2.2.2) hp)

/-- `DelegationStatement.encode` is injective: distinct delegation scopes or keys yield distinct
signed payloads. -/
theorem DelegationStatement.encode_injective : Function.Injective DelegationStatement.encode := by
  intro s₁ s₂ h
  have hp := (encPair encBits (encPair encBits (encPair encBits encBits))).injective h
  exact DelegationStatement.ext (congrArg Prod.fst hp)
    (congrArg (fun p => p.2.1) hp)
    (congrArg (fun p => p.2.2.1) hp)
    (DelegationContext.encode_injective (congrArg (fun p => p.2.2.2) hp))

/-- Signed range capability delegation presented to Jets or Drops (`main.tex:448-455`). -/
@[ext]
structure SignedDelegation where
  /-- Scoped delegation statement. -/
  statement : DelegationStatement
  /-- Parent signature over `H(hk, statement.encode)`. -/
  signature : List Bool
  deriving DecidableEq, Repr, Inhabited

/-- **Offline range capability verification (`§5`, `main.tex:452-455`)**: with zero contact with the
owner and no owner secret key, a Jet or Drop checks:
1. the statement's declared parent matches `expectedParentPubKey`,
2. `derivedSecret` hashes to `delegateKeyHash`,
3. the context's Merkle root matches `expectedRoot`,
4. the context's range `[S, E)` covers the requested chunk range `[reqStart, reqEnd)`,
5. `nowTime ≤ expiry`, and
6. the signature verifies under `expectedParentPubKey`. -/
def verifyRangeDelegation (S : SignatureScheme) (H : List Bool → List Bool → List Bool)
    (hk expectedParentPubKey derivedSecret expectedRoot : List Bool)
    (reqStart reqEnd nowTime : ℕ) (del : SignedDelegation) : Bool :=
  (del.statement.parentPubKey == expectedParentPubKey) &&
    (H hk derivedSecret == del.statement.delegateKeyHash) &&
    (del.statement.context.merkleRoot == expectedRoot) &&
    decide (del.statement.context.startIdx ≤ reqStart ∧ reqEnd ≤ del.statement.context.endIdx) &&
    decide (nowTime ≤ del.statement.context.expiry) &&
    S.verify expectedParentPubKey (H hk del.statement.encode) del.signature

/-- Semantic characterization of every offline verification check in `verifyRangeDelegation`. -/
theorem verifyRangeDelegation_eq_true_iff {S : SignatureScheme}
    {H : List Bool → List Bool → List Bool}
    {hk expectedParentPubKey derivedSecret expectedRoot : List Bool}
    {reqStart reqEnd nowTime : ℕ} {del : SignedDelegation} :
    verifyRangeDelegation S H hk expectedParentPubKey derivedSecret expectedRoot
        reqStart reqEnd nowTime del = true ↔
      del.statement.parentPubKey = expectedParentPubKey ∧
        H hk derivedSecret = del.statement.delegateKeyHash ∧
        del.statement.context.merkleRoot = expectedRoot ∧
        del.statement.context.startIdx ≤ reqStart ∧
        reqEnd ≤ del.statement.context.endIdx ∧
        nowTime ≤ del.statement.context.expiry ∧
        S.verify expectedParentPubKey (H hk del.statement.encode) del.signature = true := by
  simp only [verifyRangeDelegation, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

/-- **Completeness of offline range capability verification (`§5`, `main.tex:448-455`)**: an
honestly signed delegation for `[S, E)` with expiry `exp` passes offline verification for every
sub-range `[reqStart, reqEnd) ⊆ [S, E)` at every time `nowTime ≤ exp`. -/
theorem verifyRangeDelegation_complete {S : SignatureScheme}
    {H : List Bool → List Bool → List Bool} (hH : HashFamily H) {n : ℕ}
    {hk : List Bool} (hhk : hk.length = n) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (S.keyGen n)).support)
    {derivedSecret delegatePubKey root : List Bool}
    {startIdx endIdx expiry reqStart reqEnd nowTime : ℕ}
    (hStart : startIdx ≤ reqStart) (hEnd : reqEnd ≤ endIdx) (hExp : nowTime ≤ expiry)
    {sig : List Bool}
    (hsig : sig ∈ (ProbComp.eval (S.sign keys.2 (H hk
      (DelegationStatement.mk keys.1 delegatePubKey (H hk derivedSecret)
        ⟨root, startIdx, endIdx, expiry⟩).encode))).support) :
    verifyRangeDelegation S H hk keys.1 derivedSecret root reqStart reqEnd nowTime
      ⟨⟨keys.1, delegatePubKey, H hk derivedSecret, ⟨root, startIdx, endIdx, expiry⟩⟩, sig⟩ =
      true := by
  unfold verifyRangeDelegation
  have hver := S.verify_sign n keys hkeys _ ((hH.length_eq hk _).trans hhk) sig hsig
  simp [hStart, hEnd, hExp, hver]

/-- **Nested delegation chain verifier (`§5`, `main.tex:455-457`)**: recursively checks a chain of
signed delegations where each link is independently verified against its declared parent's public
key, stays within the parent's chunk range `[S, E)` and expiry, and commits to the same Merkle
root `ρ`. -/
def verifyDelegationChain (S : SignatureScheme) (H : List Bool → List Bool → List Bool)
    (hk expectedParentPubKey expectedRoot : List Bool)
    (minStart maxEnd maxExpiry : ℕ) : List SignedDelegation → Bool
  | [] => true
  | del :: rest =>
    (del.statement.parentPubKey == expectedParentPubKey) &&
      (del.statement.context.merkleRoot == expectedRoot) &&
      decide (minStart ≤ del.statement.context.startIdx ∧
        del.statement.context.endIdx ≤ maxEnd ∧
        del.statement.context.expiry ≤ maxExpiry) &&
      S.verify expectedParentPubKey (H hk del.statement.encode) del.signature &&
      verifyDelegationChain S H hk del.statement.delegatePubKey expectedRoot
        del.statement.context.startIdx del.statement.context.endIdx
        del.statement.context.expiry rest

/-- **Monotonicity of nested range delegations (`§5`, `main.tex:455-457`)**: in any accepted
delegation chain starting from an administrative grant `(minStart, maxEnd, maxExpiry)`, every link
in the chain has its Merkle root equal to `expectedRoot`, its chunk range contained in
`[minStart, maxEnd)`, and its expiry bounded by `maxExpiry`. -/
theorem verifyDelegationChain_range_contained {S : SignatureScheme}
    {H : List Bool → List Bool → List Bool} {hk parentPubKey root : List Bool}
    {minStart maxEnd maxExpiry : ℕ} {chain : List SignedDelegation}
    (hvalid : verifyDelegationChain S H hk parentPubKey root minStart maxEnd maxExpiry chain =
      true) :
    ∀ del ∈ chain,
      del.statement.context.merkleRoot = root ∧
        minStart ≤ del.statement.context.startIdx ∧
        del.statement.context.endIdx ≤ maxEnd ∧
        del.statement.context.expiry ≤ maxExpiry := by
  induction chain generalizing parentPubKey minStart maxEnd maxExpiry with
  | nil => intro _ h; cases h
  | cons head tail ih =>
    simp only [verifyDelegationChain, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvalid
    obtain ⟨⟨⟨⟨-, hroot⟩, hS, hE, hExp⟩, -⟩, hrest⟩ := hvalid
    intro del hmem
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact ⟨hroot, hS, hE, hExp⟩
    · obtain ⟨hr, hS', hE', hExp'⟩ := ih hrest del htail
      exact ⟨hr, hS.trans hS', hE'.trans hE, hExp'.trans hExp⟩

/-- Output of a range-capability delegation forger: a candidate signed delegation paired with the
derived secret, requested chunk range, and verification time. -/
@[ext]
structure RangeDelegationForgery where
  /-- Forged signed delegation. -/
  delegation : SignedDelegation
  /-- Claimed derived secret matching `delegateKeyHash`. -/
  derivedSecret : List Bool
  /-- Requested inclusive start index. -/
  reqStart : ℕ
  /-- Requested exclusive end index. -/
  reqEnd : ℕ
  /-- Verification timestamp. -/
  nowTime : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Canonical polynomial-time encoding of `RangeDelegationForgery`. -/
def encRangeDelegationForgery : RangeDelegationForgery ↪ List Bool :=
  encOfEquiv
    { toFun f :=
        (((f.delegation.statement.parentPubKey, f.delegation.statement.delegatePubKey,
            f.delegation.statement.delegateKeyHash,
            (f.delegation.statement.context.merkleRoot,
             f.delegation.statement.context.startIdx,
             f.delegation.statement.context.endIdx,
             f.delegation.statement.context.expiry)),
          f.delegation.signature),
         (f.derivedSecret, f.reqStart, f.reqEnd, f.nowTime))
      invFun
        | (((ppk, dpk, dkh, (root, sIdx, eIdx, exp)), sig), (sec, rS, rE, nowT)) =>
            ⟨⟨⟨ppk, dpk, dkh, ⟨root, sIdx, eIdx, exp⟩⟩, sig⟩, sec, rS, rE, nowT⟩
      left_inv _ := rfl
      right_inv | (((_, _, _, (_, _, _, _)), _), (_, _, _, _)) => rfl }
    (encPair
      (encPair
        (encPair encBits (encPair encBits (encPair encBits
          (encPair encBits (encPair encUnary (encPair encUnary encUnary))))))
        encBits)
      (encPair encBits (encPair encUnary (encPair encUnary encUnary))))

/-- Adaptive forger outputting a candidate `RangeDelegationForgery`. -/
abbrev RangeDelegationForger :=
  ℕ → List Bool → WordOracleComp Unit RangeDelegationForgery

/-- Adaptive EUF-CMA game for Range Capability Delegation (`§5`, `main.tex:445-458`): sample hash
key `hk` and parent key pair `(pk, sk)`, give the forger `(n, (pk, hk))` and adaptive signing
access on encoded delegation statements, and accept if it outputs a fresh `RangeDelegationForgery`
accepted by `verifyRangeDelegation`. -/
noncomputable def rangeDelegationGame (S : SignatureScheme) (H : List Bool → List Bool → List Bool)
    (adversary : RangeDelegationForger) (n : ℕ) : ProbComp Bool := do
  let hk ← BitString.sampleList n
  let keys ← S.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (SignatureScheme.signingOracleOf (htsSign S H) (encPair encBits encBits (keys.2, hk))))
    (adversary n (encPair encBits encBits (keys.1, hk)))).run []
  let ⟨f, queried⟩ := out
  return !queried.contains f.delegation.statement.encode &&
    verifyRangeDelegation S H hk keys.1 f.derivedSecret
      f.delegation.statement.context.merkleRoot f.reqStart f.reqEnd f.nowTime f.delegation

private def delegationForgerToRaw (adversary : RangeDelegationForger) : Forger :=
  fun n input => (fun f => (f.delegation.statement.encode, f.delegation.signature)) <$>
    adversary n input

/-- **Unforgeability of Range Capability Delegations (`§5`, `main.tex:445-458`)**: under `S.EUFCMA`
and `HashFamily H`, no uniform strict oracle-PPT adversary can forge a fresh `SignedDelegation`
accepted by offline `verifyRangeDelegation` over an ungranted context `(ρ, S, E, exp)` except with
negligible probability. -/
theorem range_delegation_unforgeable {S : SignatureScheme} (hS : S.EUFCMA)
    {H : List Bool → List Bool → List Bool} (hH : HashFamily H)
    (adversary : RangeDelegationForger)
    (hadversary : IsOraclePPT encRangeDelegationForgery adversary) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval (rangeDelegationGame S H adversary n)) := by
  have hmap : ComputableInPolyTime
      (fun f : RangeDelegationForgery => (f.delegation.statement.encode, f.delegation.signature))
      encRangeDelegationForgery (encPair encBits encBits) := by
    have hunpack : ComputableInPolyTime
        (fun f : RangeDelegationForgery =>
          (((f.delegation.statement.parentPubKey, f.delegation.statement.delegatePubKey,
             f.delegation.statement.delegateKeyHash,
             (f.delegation.statement.context.merkleRoot,
              f.delegation.statement.context.startIdx,
              f.delegation.statement.context.endIdx,
              f.delegation.statement.context.expiry)),
            f.delegation.signature),
           (f.derivedSecret, f.reqStart, f.reqEnd, f.nowTime)))
        encRangeDelegationForgery
        (encPair
          (encPair
            (encPair encBits (encPair encBits (encPair encBits
              (encPair encBits (encPair encUnary (encPair encUnary encUnary))))))
            encBits)
          (encPair encBits (encPair encUnary (encPair encUnary encUnary)))) :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have hproj := (ComputableInPolyTime.fst _ _).comp hunpack
    exact ComputableInPolyTime.of_enc_eq hproj fun f => by
      simp [DelegationStatement.encode, DelegationContext.encode, encPair_apply]
  have hrawPPT : IsOraclePPT (encPair encBits encBits) (delegationForgerToRaw adversary) :=
    hadversary.map_with (hmap.comp (.snd _ _))
  refine negligible_of_le (hashThenSign_eufcma hS hH (delegationForgerToRaw adversary) hrawPPT)
    fun n => ?_
  apply Game.succProbability_mono
  simp only [rangeDelegationGame, hashThenSignGame, delegationForgerToRaw, runWith_norm, pmf_norm,
    BitString.eval_sampleList]
  refine PMF.bind_apply_mono_on_support _ _ fun hk _ =>
    PMF.bind_apply_mono_on_support _ _ fun keys _ =>
      PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
  rcases out with ⟨f, queried⟩
  cases hwin : (!queried.contains f.delegation.statement.encode &&
      verifyRangeDelegation S H hk keys.1 f.derivedSecret
        f.delegation.statement.context.merkleRoot f.reqStart f.reqEnd f.nowTime f.delegation)
  · simp
  · obtain ⟨hfresh, hver⟩ := Bool.and_eq_true _ _ |>.mp hwin
    have hnotMem : f.delegation.statement.encode ∉ queried := by simpa using hfresh
    obtain ⟨-, -, -, -, -, -, hsig⟩ := verifyRangeDelegation_eq_true_iff.mp hver
    simp [hnotMem, hsig]

/-- **Non-vacuity witness for nested range capability delegation (`§5`)**: for any
`SignatureScheme` `S`, `HashFamily H`, security parameter `n`, `n`-bit key `hk`, two supported
key pairs `(pk₁, sk₁)` and `(pk₂, sk₂)`, and honest signatures `sig₁` (granting `[10, 50)`,
expiry `500`) and `sig₂` (sub-delegating `[20, 30)`, expiry `200`) under root grant `[0, 100)`,
expiry `1000`, the two-link chain passes `verifyDelegationChain`, the leaf grant passes offline
`verifyRangeDelegation` for request `[22, 28)` at time `150`, and distinct contexts encode
distinctly. -/
theorem delegation_auth_nested_witness {S : SignatureScheme}
    {H : List Bool → List Bool → List Bool} (hH : HashFamily H) {n : ℕ}
    {hk root secret₁ secret₂ leafPk : List Bool} (hhk : hk.length = n)
    {keys₁ keys₂ : List Bool × List Bool}
    (hkeys₁ : keys₁ ∈ (ProbComp.eval (S.keyGen n)).support)
    (hkeys₂ : keys₂ ∈ (ProbComp.eval (S.keyGen n)).support)
    {sig₁ sig₂ : List Bool}
    (hsig₁ : sig₁ ∈ (ProbComp.eval (S.sign keys₁.2 (H hk
      (DelegationStatement.mk keys₁.1 keys₂.1 (H hk secret₁)
        ⟨root, 10, 50, 500⟩).encode))).support)
    (hsig₂ : sig₂ ∈ (ProbComp.eval (S.sign keys₂.2 (H hk
      (DelegationStatement.mk keys₂.1 leafPk (H hk secret₂)
        ⟨root, 20, 30, 200⟩).encode))).support) :
    let d₁ : SignedDelegation :=
      ⟨⟨keys₁.1, keys₂.1, H hk secret₁, ⟨root, 10, 50, 500⟩⟩, sig₁⟩
    let d₂ : SignedDelegation :=
      ⟨⟨keys₂.1, leafPk, H hk secret₂, ⟨root, 20, 30, 200⟩⟩, sig₂⟩
    verifyDelegationChain S H hk keys₁.1 root 0 100 1000 [d₁, d₂] = true ∧
      verifyRangeDelegation S H hk keys₂.1 secret₂ root 22 28 150 d₂ = true ∧
      d₁.statement.encode ≠ d₂.statement.encode := by
  intro d₁ d₂
  have hver₁ := S.verify_sign n keys₁ hkeys₁ _ ((hH.length_eq hk _).trans hhk) sig₁ hsig₁
  have hver₂ := S.verify_sign n keys₂ hkeys₂ _ ((hH.length_eq hk _).trans hhk) sig₂ hsig₂
  refine ⟨?_, ?_, fun h => ?_⟩
  · simp [verifyDelegationChain, d₁, d₂, hver₁, hver₂]
  · exact verifyRangeDelegation_complete hH hhk hkeys₂ (by decide) (by decide) (by decide) hsig₂
  · have heq := DelegationStatement.encode_injective h
    have hstart : (10 : ℕ) = 20 := congrArg (fun s => s.context.startIdx) heq
    exact absurd hstart (by decide)

end Papers.arxiv_2606_09870
