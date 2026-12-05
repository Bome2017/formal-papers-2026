module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pachara Sawettamalya, Huacheng Yu,
   "Gap-Majority Lemmas in Communication Complexity", arXiv:2607.07396,
   https://arxiv.org/abs/2607.07396. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07396.Protocol
public import CslibFrontier.Computability.Communication.Randomized
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Communication Protocol Combinators and Embeddings

Protocol combinators (output replacement, dummy-round padding, uniform public-coin mixing with
linearity of information cost and observer/Bob variances) and embedding of
`Cslib.Communication.PublicCoin` protocols into `CommProtocol`.

Supports Sections 3, 4, 5, and 6 of *Gap-Majority Lemmas in Communication Complexity*
(`arXiv:2607.07396`).

## Main definitions

* `Papers.arxiv_2607_07396.CommProtocol.withOut`: replace the output function of a protocol.
* `Papers.arxiv_2607_07396.CommProtocol.padRounds`: pad a protocol with dummy rounds.
* `Papers.arxiv_2607_07396.CommProtocol.mixSameRounds`, `mix`: uniform public-coin mixture of
  `n > 0` protocols.
* `Papers.arxiv_2607_07396.CommProtocol.ofPublicCoin`: embed a bounded-depth
  `Cslib.Communication.PublicCoin` protocol into `CommProtocol`.

## Main results

* `Papers.arxiv_2607_07396.CommProtocol.infoCost_mixSameRounds`, `obsVar_mixSameRounds`,
  `bobVarRound_mixSameRounds`, `aliceSpeaksLast_mixSameRounds`, `infoCost_mix`, `obsVar_mix`:
  linearity of information cost and variances under uniform mixing.
* `Papers.arxiv_2607_07396.CommProtocol.commCost_ofPublicCoin`, `errorProb_ofPublicCoin_le`:
  communication cost and error preservation under `ofPublicCoin`.
-/

public section

namespace Papers.arxiv_2607_07396

open Finset Cslib.Probability Cslib.Probability.PMF Cslib.Communication
open scoped BigOperators ENNReal

namespace CommProtocol

variable {X Y A : Type}

/-- Replace the output function of `π` without changing its rounds, transcript, or information
cost. -/
@[expose] def withOut {B : Type} (π : CommProtocol X Y A)
    (out' : π.Transcript → Y → π.Pub → π.PrivB → B) : CommProtocol X Y B where
  rounds := π.rounds
  Msg := π.Msg
  Pub := π.Pub
  PrivA := π.PrivA
  PrivB := π.PrivB
  pubDist := π.pubDist
  privADist := π.privADist
  privBDist := π.privBDist
  speaker := π.speaker
  sendA := π.sendA
  sendB := π.sendB
  out := out'

/-- `withOut` preserves the transcript identically. -/
theorem transcript_withOut {B : Type} (π : CommProtocol X Y A)
    (out' : π.Transcript → Y → π.Pub → π.PrivB → B)
    (x : X) (y : Y) (pub : π.Pub) (ra : π.PrivA) (rb : π.PrivB) :
    (π.withOut out').transcript x y pub ra rb = π.transcript x y pub ra rb := by
  have h := (π.transcript_eq_iff x y pub ra rb (π.transcript x y pub ra rb)).mp rfl
  exact ((π.withOut out').transcript_eq_iff x y pub ra rb (π.transcript x y pub ra rb)).mpr
    ⟨fun t hsp ↦ h.1 t hsp, fun t hsp ↦ h.2 t hsp⟩

/-- `withOut` preserves `infoCost`. -/
theorem infoCost_withOut {B : Type} [Finite X] [Finite Y] (π : CommProtocol X Y A)
    (out' : π.Transcript → Y → π.Pub → π.PrivB → B) (μ : PMF (X × Y)) :
    (π.withOut out').infoCost μ = π.infoCost μ := by
  have ht : ∀ ω : π.Outcome, (π.withOut out').transcriptOf ω = π.transcriptOf ω :=
    fun ω ↦ π.transcript_withOut out' ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2
  rw [infoCost_eq_add, infoCost_eq_add]
  congr 1
  · exact condMutualInfo_map_congr (π.fullLaw μ) (fun ω ↦ (ω.2.1, ω.2.2.1)) (fun ω ↦ ω.1)
      Function.injective_id (T := π.transcriptOf) (T' := (π.withOut out').transcriptOf)
      (fun ω _ ↦ ht ω)
  · exact condMutualInfo_map_congr (π.fullLaw μ) (fun ω ↦ (ω.1, ω.2.2.1)) (fun ω ↦ ω.2.1)
      Function.injective_id (T := π.transcriptOf) (T' := (π.withOut out').transcriptOf)
      (fun ω _ ↦ ht ω)

/-- `withOut` preserves `obsVar`. -/
theorem obsVar_withOut {B : Type} [Fintype X] [Fintype Y] (π : CommProtocol X Y A)
    (out' : π.Transcript → Y → π.Pub → π.PrivB → B) (μ : PMF (X × Y)) (g : X → Y → ℝ) :
    (π.withOut out').obsVar μ g = π.obsVar μ g := by
  have ht : ∀ ω : π.Outcome, (π.withOut out').transcriptOf ω = π.transcriptOf ω :=
    fun ω ↦ π.transcript_withOut out' ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2
  rw [obsVar_eq_condVarMap, obsVar_eq_condVarMap]
  exact (condVarMap_congr_obs (π.fullLaw μ) (fun ω ↦ (π.transcriptOf ω, ω.2.2.1))
    (fun ω ↦ ((π.withOut out').transcriptOf ω, ω.2.2.1)) id Function.injective_id
    (fun ω _ ↦ Prod.ext (ht ω) rfl) (fun ω ↦ g ω.1 ω.2.1)).symm

/-- `withOut` preserves `AliceSpeaksLast`. -/
theorem aliceSpeaksLast_withOut {B : Type} (π : CommProtocol X Y A)
    (out' : π.Transcript → Y → π.Pub → π.PrivB → B) :
    (π.withOut out').AliceSpeaksLast ↔ π.AliceSpeaksLast :=
  Iff.rfl

/-- Pad a protocol with `PUnit` dummy rounds to reach `k ≥ π.rounds` rounds without changing
its output, information cost, or variances. -/
@[expose] def padRounds (π : CommProtocol X Y A) (k : ℕ) (hk : π.rounds ≤ k) :
    CommProtocol X Y A where
  rounds := k
  Msg t := if h : t.val < π.rounds then π.Msg ⟨t.val, h⟩ else PUnit
  instFintypeMsg t := by
    split_ifs <;> infer_instance
  Pub := π.Pub
  PrivA := π.PrivA
  PrivB := π.PrivB
  pubDist := π.pubDist
  privADist := π.privADist
  privBDist := π.privBDist
  speaker t pub prev :=
    if h : t.val < π.rounds then
      π.speaker ⟨t.val, h⟩ pub (fun s hs ↦ by
        have h1 : s.val < k := lt_of_lt_of_le s.isLt hk
        have h2 : (⟨s.val, h1⟩ : Fin k) < t := hs
        have h3 : (⟨s.val, h1⟩ : Fin k).val < π.rounds := s.isLt
        simpa [h3] using prev ⟨s.val, h1⟩ h2)
    else true
  sendA t prev x pub ra := by
    split_ifs with h
    · exact π.sendA ⟨t.val, h⟩ (fun s hs ↦ by
        have h1 : s.val < k := lt_of_lt_of_le s.isLt hk
        have h2 : (⟨s.val, h1⟩ : Fin k) < t := hs
        have h3 : (⟨s.val, h1⟩ : Fin k).val < π.rounds := s.isLt
        simpa [h3] using prev ⟨s.val, h1⟩ h2) x pub ra
    · exact PUnit.unit
  sendB t prev y pub rb := by
    split_ifs with h
    · exact π.sendB ⟨t.val, h⟩ (fun s hs ↦ by
        have h1 : s.val < k := lt_of_lt_of_le s.isLt hk
        have h2 : (⟨s.val, h1⟩ : Fin k) < t := hs
        have h3 : (⟨s.val, h1⟩ : Fin k).val < π.rounds := s.isLt
        simpa [h3] using prev ⟨s.val, h1⟩ h2) y pub rb
    · exact PUnit.unit
  out m y pub rb :=
    π.out (fun s ↦ by
      have h1 : s.val < k := lt_of_lt_of_le s.isLt hk
      have h3 : (⟨s.val, h1⟩ : Fin k).val < π.rounds := s.isLt
      simpa [h3] using m ⟨s.val, h1⟩) y pub rb

/-- Canonical equivalence from `π.Transcript` to `(π.padRounds k hk).Transcript`. -/
private def padTranscriptEquiv (π : CommProtocol X Y A) (k : ℕ) (hk : π.rounds ≤ k) :
    π.Transcript ≃ (π.padRounds k hk).Transcript where
  toFun m t :=
    if h : t.val < π.rounds then
      cast (by simp [padRounds, h] : π.Msg ⟨t.val, h⟩ = (π.padRounds k hk).Msg t) (m ⟨t.val, h⟩)
    else
      cast (by simp [padRounds, h] : PUnit = (π.padRounds k hk).Msg t) PUnit.unit
  invFun m s :=
    cast (by simp [padRounds, s.isLt] :
      (π.padRounds k hk).Msg ⟨s.val, lt_of_lt_of_le s.isLt hk⟩ = π.Msg s)
      (m ⟨s.val, lt_of_lt_of_le s.isLt hk⟩)
  left_inv m := by
    funext s
    simp only [s.isLt, ↓reduceDIte]
    exact (cast_cast _ _ _).trans (cast_eq _ _)
  right_inv m := by
    funext t
    by_cases h : t.val < π.rounds
    · simp only [h, ↓reduceDIte]
      cases t
      exact (cast_cast _ _ _).trans (cast_eq _ _)
    · simp only [h, ↓reduceDIte]
      have : Subsingleton ((π.padRounds k hk).Msg t) := by
        change Subsingleton (if h' : t.val < π.rounds then π.Msg ⟨t.val, h'⟩ else PUnit)
        rw [dite_eq_right h]; infer_instance
      exact Subsingleton.elim _ _

/-- Transcript characterization for `padRounds`. -/
private theorem transcript_padRounds (π : CommProtocol X Y A) (k : ℕ) (hk : π.rounds ≤ k)
    (x : X) (y : Y) (pub : π.Pub) (ra : π.PrivA) (rb : π.PrivB) :
    (π.padRounds k hk).transcript x y pub ra rb =
      padTranscriptEquiv π k hk (π.transcript x y pub ra rb) := by
  have h := (π.transcript_eq_iff x y pub ra rb (π.transcript x y pub ra rb)).mp rfl
  have hcast : ∀ (s : Fin π.rounds)
      (heq : (π.padRounds k hk).Msg ⟨s.val, lt_of_lt_of_le s.isLt hk⟩ = π.Msg s),
      cast heq (padTranscriptEquiv π k hk (π.transcript x y pub ra rb)
        ⟨s.val, lt_of_lt_of_le s.isLt hk⟩) = π.transcript x y pub ra rb s := fun s heq ↦ by
    change cast heq (if h : s.val < π.rounds then
      cast _ (π.transcript x y pub ra rb ⟨s.val, h⟩) else _) = _
    simp only [s.isLt, ↓reduceDIte]
    exact (cast_cast _ _ _).trans (cast_eq _ _)
  refine ((π.padRounds k hk).transcript_eq_iff x y pub ra rb _).mpr
    ⟨fun t hsp ↦ ?_, fun t hsp ↦ ?_⟩
  · dsimp only [padRounds] at hsp ⊢
    split_ifs with hlt
    · have hsp' : π.speaker ⟨t.val, hlt⟩ pub (fun s _ ↦ π.transcript x y pub ra rb s) = true := by
        rw [dite_eq_left hlt] at hsp
        convert hsp using 2
        funext s _
        exact (hcast s _).symm
      have hrhs : padTranscriptEquiv π k hk (π.transcript x y pub ra rb) t =
          cast (by simp [padRounds, hlt]) (π.transcript x y pub ra rb ⟨t.val, hlt⟩) := by
        change (if h : t.val < π.rounds then
          cast _ (π.transcript x y pub ra rb ⟨t.val, h⟩) else _) = _
        simp only [hlt, ↓reduceDIte]
      refine Eq.trans ?_ hrhs.symm
      simp only [eq_mpr_eq_cast]
      congr 1
      rw [← h.1 ⟨t.val, hlt⟩ hsp']
      congr 1
      funext s _
      exact hcast s _
    · have : Subsingleton (if h : t.val < π.rounds then π.Msg ⟨t.val, h⟩ else PUnit) := by
        rw [dite_eq_right hlt]; infer_instance
      exact Subsingleton.elim _ _
  · dsimp only [padRounds] at hsp ⊢
    split_ifs with hlt
    · have hsp' : π.speaker ⟨t.val, hlt⟩ pub (fun s _ ↦ π.transcript x y pub ra rb s) = false := by
        rw [dite_eq_left hlt] at hsp
        convert hsp using 2
        funext s _
        exact (hcast s _).symm
      have hrhs : padTranscriptEquiv π k hk (π.transcript x y pub ra rb) t =
          cast (by simp [padRounds, hlt]) (π.transcript x y pub ra rb ⟨t.val, hlt⟩) := by
        change (if h : t.val < π.rounds then
          cast _ (π.transcript x y pub ra rb ⟨t.val, h⟩) else _) = _
        simp only [hlt, ↓reduceDIte]
      refine Eq.trans ?_ hrhs.symm
      simp only [eq_mpr_eq_cast]
      congr 1
      rw [← h.2 ⟨t.val, hlt⟩ hsp']
      congr 1
      funext s _
      exact hcast s _
    · have : Subsingleton (if h : t.val < π.rounds then π.Msg ⟨t.val, h⟩ else PUnit) := by
        rw [dite_eq_right hlt]; infer_instance
      exact Subsingleton.elim _ _

/-- `padRounds` preserves `infoCost`. -/
theorem infoCost_padRounds [Finite X] [Finite Y] (π : CommProtocol X Y A)
    (k : ℕ) (hk : π.rounds ≤ k) (μ : PMF (X × Y)) :
    (π.padRounds k hk).infoCost μ = π.infoCost μ := by
  have ht : ∀ ω : π.Outcome,
      (π.padRounds k hk).transcriptOf ω = padTranscriptEquiv π k hk (π.transcriptOf ω) :=
    fun ω ↦ π.transcript_padRounds k hk ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2
  rw [infoCost_eq_add, infoCost_eq_add]
  congr 1
  · exact condMutualInfo_map_congr (π.fullLaw μ) (fun ω ↦ (ω.2.1, ω.2.2.1)) (fun ω ↦ ω.1)
      (padTranscriptEquiv π k hk).injective (T := π.transcriptOf)
      (T' := (π.padRounds k hk).transcriptOf) (fun ω _ ↦ ht ω)
  · exact condMutualInfo_map_congr (π.fullLaw μ) (fun ω ↦ (ω.1, ω.2.2.1)) (fun ω ↦ ω.2.1)
      (padTranscriptEquiv π k hk).injective (T := π.transcriptOf)
      (T' := (π.padRounds k hk).transcriptOf) (fun ω _ ↦ ht ω)

/-- `padRounds` preserves `obsVar`. -/
theorem obsVar_padRounds [Fintype X] [Fintype Y] (π : CommProtocol X Y A)
    (k : ℕ) (hk : π.rounds ≤ k) (μ : PMF (X × Y)) (g : X → Y → ℝ) :
    (π.padRounds k hk).obsVar μ g = π.obsVar μ g := by
  have ht : ∀ ω : π.Outcome,
      (π.padRounds k hk).transcriptOf ω = padTranscriptEquiv π k hk (π.transcriptOf ω) :=
    fun ω ↦ π.transcript_padRounds k hk ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2
  rw [obsVar_eq_condVarMap, obsVar_eq_condVarMap]
  exact (condVarMap_congr_obs (π.fullLaw μ) (fun ω ↦ (π.transcriptOf ω, ω.2.2.1))
    (fun ω ↦ ((π.padRounds k hk).transcriptOf ω, ω.2.2.1))
    (Prod.map (padTranscriptEquiv π k hk) id)
    ((padTranscriptEquiv π k hk).injective.prodMap Function.injective_id)
    (fun ω _ ↦ Prod.ext (ht ω) rfl) _).symm

/-- Uniform public-coin mixture of `n > 0` protocols sharing the same round count `r`.
Public randomness draws `i ~ Uniform(Fin n)` and `pub ~ (π i).pubDist`, then simulates `π i`. -/
@[expose] noncomputable def mixSameRounds [Nonempty X] [Nonempty Y] {n r : ℕ} (hn : 0 < n)
    (π : Fin n → CommProtocol X Y A) (hr : ∀ i, (π i).rounds = r) : CommProtocol X Y A :=
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let x₀ : X := Classical.arbitrary X
  let y₀ : Y := Classical.arbitrary Y
  let defPub (i : Fin n) : (π i).Pub := (π i).pubDist.support_nonempty.choose
  let defRA (i : Fin n) : (π i).PrivA := ((π i).privADist (defPub i)).support_nonempty.choose
  let defRB (i : Fin n) : (π i).PrivB := ((π i).privBDist (defPub i)).support_nonempty.choose
  let defMsg (i : Fin n) (s : Fin (π i).rounds) : (π i).Msg s :=
    (π i).transcript x₀ y₀ (defPub i) (defRA i) (defRB i) s
  let extr (i : Fin n) (t : Fin r)
      (prev : ∀ s : Fin r, s < t →
        Option (Σ j : Fin n, (π j).Msg ⟨s.val, (hr j).symm ▸ s.isLt⟩))
      (s : Fin (π i).rounds) (hs : s < ⟨t.val, (hr i).symm ▸ t.isLt⟩) : (π i).Msg s :=
    match prev ⟨s.val, (hr i) ▸ s.isLt⟩ hs with
    | some ⟨j, m⟩ =>
      if hij : j = i then by
        subst hij
        exact m
      else defMsg i s
    | none => defMsg i s
  { rounds := r
    Msg := fun t ↦ Option (Σ i : Fin n, (π i).Msg ⟨t.val, (hr i).symm ▸ t.isLt⟩)
    Pub := Σ i : Fin n, (π i).Pub
    PrivA := Σ i : Fin n, (π i).PrivA
    PrivB := Σ i : Fin n, (π i).PrivB
    pubDist := (PMF.uniformOfFintype (Fin n)).bind fun i ↦ (π i).pubDist.map fun pub ↦ ⟨i, pub⟩
    privADist := fun p ↦ ((π p.1).privADist p.2).map fun ra ↦ ⟨p.1, ra⟩
    privBDist := fun p ↦ ((π p.1).privBDist p.2).map fun rb ↦ ⟨p.1, rb⟩
    speaker := fun t p prev ↦
      (π p.1).speaker ⟨t.val, (hr p.1).symm ▸ t.isLt⟩ p.2 (extr p.1 t prev)
    sendA := fun t prev x p ra ↦
      if h : ra.1 = p.1 then
        some ⟨p.1, (π p.1).sendA ⟨t.val, (hr p.1).symm ▸ t.isLt⟩
          (extr p.1 t prev) x p.2 (h ▸ ra.2)⟩
      else none
    sendB := fun t prev y p rb ↦
      if h : rb.1 = p.1 then
        some ⟨p.1, (π p.1).sendB ⟨t.val, (hr p.1).symm ▸ t.isLt⟩
          (extr p.1 t prev) y p.2 (h ▸ rb.2)⟩
      else none
    out := fun m y p rb ↦
      let m' : (π p.1).Transcript := fun s ↦
        match m ⟨s.val, (hr p.1) ▸ s.isLt⟩ with
        | some ⟨j, v⟩ => if hij : j = p.1 then by subst hij; exact v else defMsg p.1 s
        | none => defMsg p.1 s
      if h : rb.1 = p.1 then (π p.1).out m' y p.2 (h ▸ rb.2)
      else (π p.1).out m' y p.2 (defRB p.1) }

/-- Transcript of `mixSameRounds` on matching branch `i`. -/
theorem transcript_mixSameRounds [Nonempty X] [Nonempty Y] {n r : ℕ} (hn : 0 < n)
    (π : Fin n → CommProtocol X Y A) (hr : ∀ i, (π i).rounds = r)
    (i : Fin n) (x : X) (y : Y) (pub : (π i).Pub) (ra : (π i).PrivA) (rb : (π i).PrivB)
    (t : Fin r) :
    (mixSameRounds hn π hr).transcript x y ⟨i, pub⟩ ⟨i, ra⟩ ⟨i, rb⟩ t =
      some ⟨i, (π i).transcript x y pub ra rb ⟨t.val, (hr i).symm ▸ t.isLt⟩⟩ := by
  have hm : (mixSameRounds hn π hr).transcript x y ⟨i, pub⟩ ⟨i, ra⟩ ⟨i, rb⟩ =
      fun t : Fin (mixSameRounds hn π hr).rounds ↦
        some ⟨i, (π i).transcript x y pub ra rb ⟨t.val, (hr i).symm ▸ t.isLt⟩⟩ := by
    have h := ((π i).transcript_eq_iff x y pub ra rb ((π i).transcript x y pub ra rb)).mp rfl
    refine ((mixSameRounds hn π hr).transcript_eq_iff x y ⟨i, pub⟩ ⟨i, ra⟩ ⟨i, rb⟩ _).mpr
      ⟨fun t hsp ↦ ?_, fun t hsp ↦ ?_⟩
    · dsimp only [mixSameRounds] at hsp ⊢
      simp only [↓reduceDIte] at hsp ⊢
      exact congrArg (fun v ↦ (some ⟨i, v⟩ : (mixSameRounds hn π hr).Msg t))
        (h.1 ⟨t.val, (hr i).symm ▸ t.isLt⟩ hsp)
    · dsimp only [mixSameRounds] at hsp ⊢
      simp only [↓reduceDIte] at hsp ⊢
      exact congrArg (fun v ↦ (some ⟨i, v⟩ : (mixSameRounds hn π hr).Msg t))
        (h.2 ⟨t.val, (hr i).symm ▸ t.isLt⟩ hsp)
  exact congrFun hm t

/-- Output of `mixSameRounds` on matching branch `i`. -/
theorem out_mixSameRounds [Nonempty X] [Nonempty Y] {n r : ℕ} (hn : 0 < n)
    (π : Fin n → CommProtocol X Y A) (hr : ∀ i, (π i).rounds = r)
    (i : Fin n) (x : X) (y : Y) (pub : (π i).Pub) (ra : (π i).PrivA) (rb : (π i).PrivB) :
    (mixSameRounds hn π hr).outOf (x, y, ⟨i, pub⟩, ⟨i, ra⟩, ⟨i, rb⟩) =
      (π i).outOf (x, y, pub, ra, rb) := by
  have hm : (mixSameRounds hn π hr).transcriptOf (x, y, ⟨i, pub⟩, ⟨i, ra⟩, ⟨i, rb⟩) =
      fun t : Fin (mixSameRounds hn π hr).rounds ↦
        some ⟨i, (π i).transcript x y pub ra rb ⟨t.val, (hr i).symm ▸ t.isLt⟩⟩ :=
    funext fun t ↦ transcript_mixSameRounds hn π hr i x y pub ra rb t
  rw [outOf_eq, outOf_eq, hm]
  simp [mixSameRounds, transcriptOf_eq]

/-- Helper: conditioning `mixSameRounds`'s `fullLaw` on branch `i` recovers `(π i).fullLaw μ`
pushed forward along the branch injection. -/
private theorem fullLaw_mixSameRounds_eq_bind [Nonempty X] [Nonempty Y] {n r : ℕ} (hn : 0 < n)
    (π : Fin n → CommProtocol X Y A) (hr : ∀ i, (π i).rounds = r) (μ : PMF (X × Y)) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    (mixSameRounds hn π hr).fullLaw μ =
      (PMF.uniformOfFintype (Fin n)).bind fun i ↦
        ((π i).fullLaw μ).map fun ω ↦
          ((ω.1, ω.2.1, ⟨i, ω.2.2.1⟩, ⟨i, ω.2.2.2.1⟩, ⟨i, ω.2.2.2.2⟩) :
            (mixSameRounds hn π hr).Outcome) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  ext ω
  rcases ω with ⟨x, y, ⟨i, pub⟩, ⟨ia, ra⟩, ⟨ib, rb⟩⟩
  rw [(mixSameRounds hn π hr).fullLaw_apply μ x y ⟨i, pub⟩ ⟨ia, ra⟩ ⟨ib, rb⟩, PMF.bind_apply]
  have hpub : (mixSameRounds hn π hr).pubDist ⟨i, pub⟩ =
      (Fintype.card (Fin n) : ℝ≥0∞)⁻¹ * (π i).pubDist pub := by
    change ((PMF.uniformOfFintype (Fin n)).bind fun j ↦
        (π j).pubDist.map fun p ↦ (⟨j, p⟩ : Σ j, (π j).Pub)) ⟨i, pub⟩ = _
    rw [bind_sigma_apply, PMF.uniformOfFintype_apply]
  have hpA : (mixSameRounds hn π hr).privADist ⟨i, pub⟩ ⟨ia, ra⟩ =
      if h : ia = i then (π i).privADist pub (h ▸ ra) else 0 := by
    change (((π i).privADist pub).map fun ra' ↦ (⟨i, ra'⟩ : Σ j, (π j).PrivA)) ⟨ia, ra⟩ = _
    by_cases h : ia = i
    · subst h
      rw [dite_eq_left rfl, show (⟨ia, ra⟩ : Σ j, (π j).PrivA) = Sigma.mk ia ra from rfl,
        map_apply_of_injective _ (fun _ _ heq ↦ by simpa using heq)]
    · rw [dite_eq_right h, PMF.map_apply]
      exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [h]
  have hpB : (mixSameRounds hn π hr).privBDist ⟨i, pub⟩ ⟨ib, rb⟩ =
      if h : ib = i then (π i).privBDist pub (h ▸ rb) else 0 := by
    change (((π i).privBDist pub).map fun rb' ↦ (⟨i, rb'⟩ : Σ j, (π j).PrivB)) ⟨ib, rb⟩ = _
    by_cases h : ib = i
    · subst h
      rw [dite_eq_left rfl, show (⟨ib, rb⟩ : Σ j, (π j).PrivB) = Sigma.mk ib rb from rfl,
        map_apply_of_injective _ (fun _ _ heq ↦ by simpa using heq)]
    · rw [dite_eq_right h, PMF.map_apply]
      exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [h]
  rw [hpub, hpA, hpB]
  rw [tsum_eq_single i]
  · rw [PMF.uniformOfFintype_apply]
    by_cases ha : ia = i
    · subst ha
      by_cases hb : ib = ia
      · subst hb
        simp only [↓reduceDIte]
        let emb : (π ib).Outcome → (mixSameRounds hn π hr).Outcome := fun ω ↦
          (ω.1, ω.2.1, ⟨ib, ω.2.2.1⟩, ⟨ib, ω.2.2.2.1⟩, ⟨ib, ω.2.2.2.2⟩)
        have hinj : Function.Injective emb := by
          rintro ⟨x1, y1, p1, a1, b1⟩ ⟨x2, y2, p2, a2, b2⟩ h
          have h1 : x1 = x2 := congrArg Prod.fst h
          have h2 : y1 = y2 := congrArg (fun t ↦ t.2.1) h
          have hp : (⟨ib, p1⟩ : Σ j, (π j).Pub) = ⟨ib, p2⟩ := congrArg (fun t ↦ t.2.2.1) h
          have ha' : (⟨ib, a1⟩ : Σ j, (π j).PrivA) = ⟨ib, a2⟩ := congrArg (fun t ↦ t.2.2.2.1) h
          have hb' : (⟨ib, b1⟩ : Σ j, (π j).PrivB) = ⟨ib, b2⟩ := congrArg (fun t ↦ t.2.2.2.2) h
          simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hp ha' hb'
          subst h1 h2 hp ha' hb'; rfl
        change _ = (Fintype.card (Fin n) : ℝ≥0∞)⁻¹ *
          (((π ib).fullLaw μ).map emb) (emb (x, y, pub, ra, rb))
        rw [map_apply_of_injective _ hinj, fullLaw_apply]
        ring
      · rw [dite_eq_right hb, mul_zero]
        symm
        rw [mul_eq_zero]; right
        rw [PMF.map_apply]
        exact tsum_eq_zero_iff.mpr fun ω ↦ by
          rw [ite_eq_right]
          intro h
          exact hb
            (congrArg Sigma.fst (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2).2)
    · rw [dite_eq_right ha, mul_zero, zero_mul]
      symm
      rw [mul_eq_zero]; right
      rw [PMF.map_apply]
      exact tsum_eq_zero_iff.mpr fun ω ↦ by
        rw [ite_eq_right]
        intro h
        exact ha
          (congrArg Sigma.fst (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2).1)
  · intro j hj
    rw [mul_eq_zero]; right
    rw [PMF.map_apply]
    exact tsum_eq_zero_iff.mpr fun ω ↦ by
      rw [ite_eq_right]
      intro h
      exact hj (congrArg Sigma.fst (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1).symm

/-- Information cost averages linearly under `mixSameRounds`. -/
theorem infoCost_mixSameRounds [Nonempty X] [Nonempty Y] [Finite X] [Finite Y]
    {n r : ℕ} (hn : 0 < n) (π : Fin n → CommProtocol X Y A) (hr : ∀ i, (π i).rounds = r)
    (μ : PMF (X × Y)) :
    (mixSameRounds hn π hr).infoCost μ = (∑ i : Fin n, (π i).infoCost μ) / n := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hlaw := fullLaw_mixSameRounds_eq_bind hn π hr μ
  let emb (i : Fin n) (ω : (π i).Outcome) : (mixSameRounds hn π hr).Outcome :=
    (ω.1, ω.2.1, ⟨i, ω.2.2.1⟩, ⟨i, ω.2.2.2.1⟩, ⟨i, ω.2.2.2.2⟩)
  have hbranch (i : Fin n) :
      conditionalSnd (((mixSameRounds hn π hr).fullLaw μ).map fun ω ↦ (ω.2.2.1.1, ω)) i =
        ((π i).fullLaw μ).map (emb i) := by
    have hmap : ((mixSameRounds hn π hr).fullLaw μ).map (fun ω ↦ (ω.2.2.1.1, ω)) =
        (PMF.uniformOfFintype (Fin n)).bind fun j ↦
          (((π j).fullLaw μ).map (emb j)).map (j, ·) := by
      rw [hlaw, PMF.map_bind]
      congr 1; funext j
      rw [PMF.map_comp, PMF.map_comp]; rfl
    rw [hmap]
    exact conditionalSnd_bind_pair _ _ i (by simp [PMF.mem_support_iff])
  have hmarg (i : Fin n) :
      (((mixSameRounds hn π hr).fullLaw μ).map fun ω ↦ ω.2.2.1.1) i = (n : ℝ≥0∞)⁻¹ := by
    let getBr : (mixSameRounds hn π hr).Outcome → Fin n := fun ω ↦ ω.2.2.1.1
    have h1 : (((mixSameRounds hn π hr).fullLaw μ).map getBr) =
        PMF.uniformOfFintype (Fin n) := by
      have hlaw' : (mixSameRounds hn π hr).fullLaw μ =
          (PMF.uniformOfFintype (Fin n)).bind fun j ↦ ((π j).fullLaw μ).map (emb j) := hlaw
      rw [hlaw', PMF.map_bind]
      have h2 : ∀ j : Fin n,
          (((π j).fullLaw μ).map (emb j)).map getBr = PMF.pure j := fun j ↦ by
        rw [PMF.map_comp]; exact PMF.map_const _ _
      trans (PMF.uniformOfFintype (Fin n)).bind PMF.pure
      · congr 1; funext j; exact h2 j
      · exact PMF.bind_pure _
    change (((mixSameRounds hn π hr).fullLaw μ).map getBr) i = _
    rw [h1, PMF.uniformOfFintype_apply, Fintype.card_fin]
  have htermA :
      condMutualInfo (((mixSameRounds hn π hr).fullLaw μ).map fun ω ↦
        ((ω.2.1, ω.2.2.1), ω.1, (mixSameRounds hn π hr).transcriptOf ω)) =
      (∑ i : Fin n, condMutualInfo (((π i).fullLaw μ).map fun ω ↦
        ((ω.2.1, ω.2.2.1), ω.1, (π i).transcriptOf ω))) / n := by
    have hre := condMutualInfo_map_congr_cond ((mixSameRounds hn π hr).fullLaw μ)
      (fun ω ↦ ω.1) (mixSameRounds hn π hr).transcriptOf
      (C := fun ω ↦ (ω.2.1, ω.2.2.1))
      (C' := fun ω ↦ (ω.2.2.1.1, (ω.2.1, ω.2.2.1)))
      (e := fun yp ↦ (yp.2.1, yp)) (fun _ _ h ↦ congrArg Prod.snd h) (fun _ _ ↦ rfl)
    rw [← hre, condMutualInfo_map_eq_sum_cond]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hmarg i, hbranch i, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]
    congr 1
    rw [PMF.map_comp]
    let eC : Y × (π i).Pub → Y × (mixSameRounds hn π hr).Pub := fun yp ↦ (yp.1, ⟨i, yp.2⟩)
    let eT : (π i).Transcript → (mixSameRounds hn π hr).Transcript := fun m t ↦
      some ⟨i, m ⟨t.val, (hr i).symm ▸ t.isLt⟩⟩
    have heC : Function.Injective eC := fun p₁ p₂ h ↦ by
      rcases p₁ with ⟨y1, pub1⟩; rcases p₂ with ⟨y2, pub2⟩
      dsimp only [eC] at h
      have h1 : y1 = y2 := congrArg Prod.fst h
      have h2 : (⟨i, pub1⟩ : Σ j, (π j).Pub) = ⟨i, pub2⟩ := congrArg Prod.snd h
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h2
      exact Prod.ext h1 h2
    have heT : Function.Injective eT := fun m₁ m₂ h ↦ by
      funext s
      have hs := congrFun h ⟨s.val, (hr i) ▸ s.isLt⟩
      dsimp only [eT] at hs
      have hs' : (⟨i, m₁ s⟩ : Σ j, (π j).Msg ⟨s.val, (hr j).symm ▸ (hr i) ▸ s.isLt⟩) =
          ⟨i, m₂ s⟩ := Option.some.inj hs
      simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using hs'
    have h1 := condMutualInfo_map_congr_cond ((π i).fullLaw μ) (fun ω ↦ ω.1)
      (fun ω ↦ (mixSameRounds hn π hr).transcriptOf (emb i ω)) heC
      (C := fun ω ↦ (ω.2.1, ω.2.2.1)) (C' := fun ω ↦ (ω.2.1, ⟨i, ω.2.2.1⟩)) (fun _ _ ↦ rfl)
    have h2 := condMutualInfo_map_congr ((π i).fullLaw μ) (fun ω ↦ (ω.2.1, ω.2.2.1))
      (fun ω ↦ ω.1) heT (T := (π i).transcriptOf)
      (T' := fun ω ↦ (mixSameRounds hn π hr).transcriptOf (emb i ω))
      (fun ω _ ↦ funext fun t ↦ transcript_mixSameRounds hn π hr i ω.1 ω.2.1 ω.2.2.1
        ω.2.2.2.1 ω.2.2.2.2 t)
    exact h1.trans h2
  have htermB :
      condMutualInfo (((mixSameRounds hn π hr).fullLaw μ).map fun ω ↦
        ((ω.1, ω.2.2.1), ω.2.1, (mixSameRounds hn π hr).transcriptOf ω)) =
      (∑ i : Fin n, condMutualInfo (((π i).fullLaw μ).map fun ω ↦
        ((ω.1, ω.2.2.1), ω.2.1, (π i).transcriptOf ω))) / n := by
    have hre := condMutualInfo_map_congr_cond ((mixSameRounds hn π hr).fullLaw μ)
      (fun ω ↦ ω.2.1) (mixSameRounds hn π hr).transcriptOf
      (C := fun ω ↦ (ω.1, ω.2.2.1))
      (C' := fun ω ↦ (ω.2.2.1.1, (ω.1, ω.2.2.1)))
      (e := fun xp ↦ (xp.2.1, xp)) (fun _ _ h ↦ congrArg Prod.snd h) (fun _ _ ↦ rfl)
    rw [← hre, condMutualInfo_map_eq_sum_cond]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hmarg i, hbranch i, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]
    congr 1
    rw [PMF.map_comp]
    let eC : X × (π i).Pub → X × (mixSameRounds hn π hr).Pub := fun xp ↦ (xp.1, ⟨i, xp.2⟩)
    let eT : (π i).Transcript → (mixSameRounds hn π hr).Transcript := fun m t ↦
      some ⟨i, m ⟨t.val, (hr i).symm ▸ t.isLt⟩⟩
    have heC : Function.Injective eC := fun p₁ p₂ h ↦ by
      rcases p₁ with ⟨x1, pub1⟩; rcases p₂ with ⟨x2, pub2⟩
      dsimp only [eC] at h
      have h1 : x1 = x2 := congrArg Prod.fst h
      have h2 : (⟨i, pub1⟩ : Σ j, (π j).Pub) = ⟨i, pub2⟩ := congrArg Prod.snd h
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h2
      exact Prod.ext h1 h2
    have heT : Function.Injective eT := fun m₁ m₂ h ↦ by
      funext s
      have hs := congrFun h ⟨s.val, (hr i) ▸ s.isLt⟩
      dsimp only [eT] at hs
      have hs' : (⟨i, m₁ s⟩ : Σ j, (π j).Msg ⟨s.val, (hr j).symm ▸ (hr i) ▸ s.isLt⟩) =
          ⟨i, m₂ s⟩ := Option.some.inj hs
      simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using hs'
    have h1 := condMutualInfo_map_congr_cond ((π i).fullLaw μ) (fun ω ↦ ω.2.1)
      (fun ω ↦ (mixSameRounds hn π hr).transcriptOf (emb i ω)) heC
      (C := fun ω ↦ (ω.1, ω.2.2.1)) (C' := fun ω ↦ (ω.1, ⟨i, ω.2.2.1⟩)) (fun _ _ ↦ rfl)
    have h2 := condMutualInfo_map_congr ((π i).fullLaw μ) (fun ω ↦ (ω.1, ω.2.2.1))
      (fun ω ↦ ω.2.1) heT (T := (π i).transcriptOf)
      (T' := fun ω ↦ (mixSameRounds hn π hr).transcriptOf (emb i ω))
      (fun ω _ ↦ funext fun t ↦ transcript_mixSameRounds hn π hr i ω.1 ω.2.1 ω.2.2.1
        ω.2.2.2.1 ω.2.2.2.2 t)
    exact h1.trans h2
  rw [infoCost_eq_add, htermA, htermB, ← add_div, ← Finset.sum_add_distrib]
  rfl

/-- Helper: `condVarMap` of a uniform mixture over branches `i : Fin n` averages linearly when
the observation determines the branch index `i`. -/
private theorem condVarMap_mixSameRounds_aux [Nonempty X] [Nonempty Y] [Fintype X] [Fintype Y]
    {n r : ℕ} {β : Type} [Fintype β] (hn : 0 < n)
    (π : Fin n → CommProtocol X Y A) (hr : ∀ i, (π i).rounds = r) (μ : PMF (X × Y))
    (obs : (mixSameRounds hn π hr).Outcome → β)
    (branchOf : β → Fin n)
    (hbr : ∀ i (ω : (π i).Outcome),
      branchOf (obs (ω.1, ω.2.1, ⟨i, ω.2.2.1⟩, ⟨i, ω.2.2.2.1⟩, ⟨i, ω.2.2.2.2⟩)) = i)
    (g : X → Y → ℝ) :
    condVarMap ((mixSameRounds hn π hr).fullLaw μ) obs (fun ω ↦ g ω.1 ω.2.1) =
      (∑ i : Fin n,
        condVarMap ((π i).fullLaw μ)
          (fun ω ↦ obs (ω.1, ω.2.1, ⟨i, ω.2.2.1⟩, ⟨i, ω.2.2.2.1⟩, ⟨i, ω.2.2.2.2⟩))
          (fun ω ↦ g ω.1 ω.2.1)) / n := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let emb (i : Fin n) (ω : (π i).Outcome) : (mixSameRounds hn π hr).Outcome :=
    (ω.1, ω.2.1, ⟨i, ω.2.2.1⟩, ⟨i, ω.2.2.2.1⟩, ⟨i, ω.2.2.2.2⟩)
  have hlaw := fullLaw_mixSameRounds_eq_bind hn π hr μ
  have h1 : pmfExpect ((mixSameRounds hn π hr).fullLaw μ) (fun ω ↦ (g ω.1 ω.2.1) ^ 2) =
      (∑ i : Fin n, pmfExpect ((π i).fullLaw μ) (fun ω ↦ (g ω.1 ω.2.1) ^ 2)) / n := by
    rw [hlaw, pmfExpect_bind, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      inv_mul_eq_div, pmfExpect_map]
  have h2 :
      ∑ b : β, ((((mixSameRounds hn π hr).fullLaw μ).map obs) b).toReal *
          (pmfExpect (conditionalSnd (((mixSameRounds hn π hr).fullLaw μ).map fun ω ↦
            (obs ω, ω)) b) (fun ω ↦ g ω.1 ω.2.1)) ^ 2 =
      (∑ i : Fin n, ∑ b : β, ((((π i).fullLaw μ).map (obs ∘ emb i)) b).toReal *
          (pmfExpect (conditionalSnd (((π i).fullLaw μ).map fun ω ↦ (obs (emb i ω), ω)) b)
            (fun ω ↦ g ω.1 ω.2.1)) ^ 2) / n := by
    have hmap_apply (b : β) :
        (((mixSameRounds hn π hr).fullLaw μ).map obs) b =
          (n : ℝ≥0∞)⁻¹ * (((π (branchOf b)).fullLaw μ).map (obs ∘ emb (branchOf b))) b := by
      rw [hlaw, PMF.map_bind, PMF.bind_apply, tsum_eq_single (branchOf b)]
      · rw [PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.map_comp]
      · intro j hj
        rw [mul_eq_zero]; right
        rw [PMF.map_comp, PMF.map_apply]
        exact tsum_eq_zero_iff.mpr fun ω ↦ by
          rw [ite_eq_right]
          intro h
          exact hj ((hbr j ω).symm.trans (congrArg branchOf h.symm))
    have hcond_eq (b : β) (hb : (((mixSameRounds hn π hr).fullLaw μ).map obs) b ≠ 0) :
        conditionalSnd (((mixSameRounds hn π hr).fullLaw μ).map fun ω ↦ (obs ω, ω)) b =
          (conditionalSnd (((π (branchOf b)).fullLaw μ).map fun ω ↦
            (obs (emb (branchOf b) ω), ω)) b).map (emb (branchOf b)) := by
      have hb' : (((π (branchOf b)).fullLaw μ).map (obs ∘ emb (branchOf b))) b ≠ 0 := by
        intro h0
        apply hb
        rw [hmap_apply, h0, mul_zero]
      ext ω
      rw [conditionalSnd_map_prodMk_apply ((mixSameRounds hn π hr).fullLaw μ) obs hb ω]
      conv_rhs => rw [PMF.map_apply]
      by_cases hobs : obs ω = b
      · rw [ite_eq_left hobs, hmap_apply b, hlaw, PMF.bind_apply]
        have hn0 : (n : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n)
        have hntop : (n : ℝ≥0∞)⁻¹ ≠ ⊤ :=
          ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hn.ne')
        have hsum_single :
            (∑' j : Fin n, (PMF.uniformOfFintype (Fin n)) j *
              (((π j).fullLaw μ).map (emb j)) ω) =
            (n : ℝ≥0∞)⁻¹ * (((π (branchOf b)).fullLaw μ).map (emb (branchOf b))) ω := by
          rw [tsum_eq_single (branchOf b)]
          · rw [PMF.uniformOfFintype_apply, Fintype.card_fin]
          · intro j hj
            rw [mul_eq_zero]; right
            rw [PMF.map_apply]
            exact tsum_eq_zero_iff.mpr fun ω' ↦ by
              rw [ite_eq_right]
              intro heq
              subst heq
              exact hj ((hbr j ω').symm.trans (congrArg branchOf hobs))
        rw [hsum_single, ENNReal.mul_div_mul_left _ _ hn0 hntop, PMF.map_apply]
        simp_rw [div_eq_mul_inv]
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun ω' ↦ ?_
        by_cases heq : ω = emb (branchOf b) ω'
        · subst heq
          rw [ite_eq_left rfl, ite_eq_left rfl,
            conditionalSnd_map_prodMk_apply _ (fun ω ↦ obs (emb (branchOf b) ω)) hb' ω',
            div_eq_mul_inv]
          rw [ite_eq_left hobs]
          rfl
        · simp [heq]
      · rw [ite_eq_right hobs, ENNReal.zero_div]
        symm
        refine tsum_eq_zero_iff.mpr fun ω' ↦ ?_
        by_cases heq : ω = emb (branchOf b) ω'
        · subst heq
          rw [ite_eq_left rfl,
            conditionalSnd_map_prodMk_apply _ (fun ω ↦ obs (emb (branchOf b) ω)) hb' ω']
          simp [hobs]
        · exact ite_eq_right heq
    have hsplit :
        ∑ b : β, ((((mixSameRounds hn π hr).fullLaw μ).map obs) b).toReal *
            (pmfExpect (conditionalSnd (((mixSameRounds hn π hr).fullLaw μ).map fun ω ↦
              (obs ω, ω)) b) (fun ω ↦ g ω.1 ω.2.1)) ^ 2 =
        ∑ i : Fin n, ∑ b with branchOf b = i,
          ((((mixSameRounds hn π hr).fullLaw μ).map obs) b).toReal *
            (pmfExpect (conditionalSnd (((mixSameRounds hn π hr).fullLaw μ).map fun ω ↦
              (obs ω, ω)) b) (fun ω ↦ g ω.1 ω.2.1)) ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := branchOf) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
    rw [hsplit, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]
    have hzero_other : ∀ b : β, branchOf b ≠ i →
        ((((π i).fullLaw μ).map (obs ∘ emb i)) b).toReal *
          (pmfExpect (conditionalSnd (((π i).fullLaw μ).map fun ω ↦ (obs (emb i ω), ω)) b)
            (fun ω ↦ g ω.1 ω.2.1)) ^ 2 / n = 0 := by
      intro b hbne
      have h0 : (((π i).fullLaw μ).map (obs ∘ emb i)) b = 0 := by
        rw [PMF.map_apply]
        exact tsum_eq_zero_iff.mpr fun ω ↦ by
          rw [ite_eq_right]
          intro h
          exact hbne (by rw [h]; exact hbr i ω)
      simp [h0]
    conv_rhs =>
      rw [← Finset.sum_filter_of_ne (p := fun b ↦ branchOf b = i) (fun b _ hne ↦ by
        by_contra h
        exact hne (hzero_other b h))]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hbi : branchOf b = i := (Finset.mem_filter.mp hb).2
    by_cases hbm : (((mixSameRounds hn π hr).fullLaw μ).map obs) b = 0
    · have hbm' : (((π i).fullLaw μ).map (obs ∘ emb i)) b = 0 := by
        have hma := hmap_apply b
        rw [hbm, hbi] at hma
        rcases mul_eq_zero.mp hma.symm with hinv | hzero
        · exact absurd hinv (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n))
        · exact hzero
      simp [hbm, hbm']
    · rw [hcond_eq b hbm, hmap_apply b, hbi, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, pmfExpect_map]
      have hdiv : ((n : ℝ)⁻¹ * ((((π i).fullLaw μ).map (obs ∘ emb i)) b).toReal) *
          (pmfExpect (conditionalSnd (((π i).fullLaw μ).map fun ω ↦ (obs (emb i ω), ω)) b)
            (fun ω ↦ g (emb i ω).1 (emb i ω).2.1)) ^ 2 =
          ((((π i).fullLaw μ).map (obs ∘ emb i)) b).toReal *
            (pmfExpect (conditionalSnd (((π i).fullLaw μ).map fun ω ↦ (obs (emb i ω), ω)) b)
              (fun ω ↦ g ω.1 ω.2.1)) ^ 2 / n := by
        simp only [emb]; ring
      exact hdiv
  rw [condVarMap_eq_sub, h1, h2, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [condVarMap_eq_sub]
  rfl

/-- Observer's variance averages linearly under `mixSameRounds`. -/
theorem obsVar_mixSameRounds [Nonempty X] [Nonempty Y] [Fintype X] [Fintype Y]
    {n r : ℕ} (hn : 0 < n) (π : Fin n → CommProtocol X Y A) (hr : ∀ i, (π i).rounds = r)
    (μ : PMF (X × Y)) (g : X → Y → ℝ) :
    (mixSameRounds hn π hr).obsVar μ g = (∑ i : Fin n, (π i).obsVar μ g) / n := by
  rw [obsVar_eq_condVarMap, condVarMap_mixSameRounds_aux hn π hr μ
    (fun ω ↦ ((mixSameRounds hn π hr).transcriptOf ω, ω.2.2.1)) (fun mp ↦ mp.2.1)
    (fun _ _ ↦ rfl) g]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let e : (π i).Transcript × (π i).Pub →
      (mixSameRounds hn π hr).Transcript × (mixSameRounds hn π hr).Pub :=
    fun mp ↦ (fun t ↦ some ⟨i, mp.1 ⟨t.val, (hr i).symm ▸ t.isLt⟩⟩, ⟨i, mp.2⟩)
  have he : Function.Injective e := fun p₁ p₂ h ↦ by
    apply Prod.ext
    · funext s
      have hs := congrFun (congrArg Prod.fst h) ⟨s.val, (hr i) ▸ s.isLt⟩
      dsimp only [e] at hs
      have hs' : (⟨i, p₁.1 s⟩ : Σ j, (π j).Msg ⟨s.val, (hr j).symm ▸ (hr i) ▸ s.isLt⟩) =
          ⟨i, p₂.1 s⟩ := Option.some.inj hs
      simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using hs'
    · have hp : (⟨i, p₁.2⟩ : Σ j, (π j).Pub) = ⟨i, p₂.2⟩ := congrArg Prod.snd h
      simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using hp
  rw [obsVar_eq_condVarMap]
  exact (condVarMap_congr_obs ((π i).fullLaw μ) (fun ω ↦ ((π i).transcriptOf ω, ω.2.2.1)) _
    e he (fun ω _ ↦ by
      apply Prod.ext
      · funext t
        exact transcript_mixSameRounds hn π hr i ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2 t
      · rfl) _).symm

/-- Bob's variance averages linearly under `mixSameRounds`. -/
theorem bobVarRound_mixSameRounds [Nonempty X] [Nonempty Y] [Fintype X] [Fintype Y] [Fintype A]
    {n r : ℕ} (hn : 0 < n) (π : Fin n → CommProtocol X Y A) (hr : ∀ i, (π i).rounds = r)
    (μ : PMF (X × Y)) (g : X → Y → ℝ) :
    (mixSameRounds hn π hr).bobVarRound μ g = (∑ i : Fin n, (π i).bobVarRound μ g) / n := by
  rw [bobVarRound_eq_condVarMap, condVarMap_mixSameRounds_aux hn π hr μ
    (fun ω ↦ ((mixSameRounds hn π hr).transcriptOf ω, ω.2.2.1,
      (mixSameRounds hn π hr).outOf ω, ω.2.1))
    (fun t ↦ t.2.1.1) (fun _ _ ↦ rfl) g]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let e : (π i).Transcript × (π i).Pub × A × Y →
      (mixSameRounds hn π hr).Transcript × (mixSameRounds hn π hr).Pub × A × Y :=
    fun t ↦ (fun s ↦ some ⟨i, t.1 ⟨s.val, (hr i).symm ▸ s.isLt⟩⟩, ⟨i, t.2.1⟩, t.2.2.1, t.2.2.2)
  have he : Function.Injective e := fun p₁ p₂ h ↦ by
    rcases p₁ with ⟨m1, pub1, a1, y1⟩
    rcases p₂ with ⟨m2, pub2, a2, y2⟩
    refine Prod.ext (funext fun s ↦ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · have hs := congrFun (congrArg Prod.fst h) ⟨s.val, (hr i) ▸ s.isLt⟩
      dsimp only [e] at hs
      have hs' : (⟨i, m1 s⟩ : Σ j, (π j).Msg ⟨s.val, (hr j).symm ▸ (hr i) ▸ s.isLt⟩) =
          ⟨i, m2 s⟩ := Option.some.inj hs
      simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using hs'
    · have hp : (⟨i, pub1⟩ : Σ j, (π j).Pub) = ⟨i, pub2⟩ := congrArg (fun t ↦ t.2.1) h
      simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using hp
    · exact congrArg (fun t ↦ t.2.2.1) h
    · exact congrArg (fun t ↦ t.2.2.2) h
  rw [bobVarRound_eq_condVarMap]
  exact (condVarMap_congr_obs ((π i).fullLaw μ)
    (fun ω ↦ ((π i).transcriptOf ω, ω.2.2.1, (π i).outOf ω, ω.2.1)) _
    e he (fun ω _ ↦ by
      refine Prod.ext (funext fun t ↦ ?_) (Prod.ext rfl (Prod.ext ?_ rfl))
      · exact transcript_mixSameRounds hn π hr i ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2 t
      · exact out_mixSameRounds hn π hr i ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2) _).symm

/-- `mixSameRounds` preserves `AliceSpeaksLast`. -/
theorem aliceSpeaksLast_mixSameRounds [Nonempty X] [Nonempty Y] {n r : ℕ} (hn : 0 < n)
    (π : Fin n → CommProtocol X Y A) (hr : ∀ i, (π i).rounds = r)
    (hlast : ∀ i, (π i).AliceSpeaksLast) :
    (mixSameRounds hn π hr).AliceSpeaksLast := by
  have hrpos : 0 < r := by
    have ⟨h0, _⟩ := hlast ⟨0, hn⟩
    rwa [← hr ⟨0, hn⟩]
  refine ⟨hrpos, fun p prev ↦ ?_⟩
  rcases p with ⟨i, pub⟩
  obtain ⟨hi, hsp⟩ := hlast i
  have hsp' : ∀ (t : Fin (π i).rounds) (prev' : ∀ s : Fin (π i).rounds, s < t → (π i).Msg s),
      t.val = (π i).rounds - 1 → (π i).speaker t pub prev' = true := by
    intro t prev' ht
    obtain rfl : t = ⟨(π i).rounds - 1, Nat.sub_lt hi Nat.zero_lt_one⟩ := Fin.ext ht
    exact hsp pub prev'
  exact hsp' _ _ (by simp [mixSameRounds, hr i])

/-- Uniform public-coin mixture of `n > 0` protocols with arbitrary round counts (padded to the
maximum round count). -/
noncomputable def mix [Nonempty X] [Nonempty Y] {n : ℕ} (hn : 0 < n)
    (π : Fin n → CommProtocol X Y A) : CommProtocol X Y A :=
  let R := Finset.univ.sup fun i : Fin n ↦ (π i).rounds
  mixSameRounds (r := R) hn
    (fun i ↦ (π i).padRounds R (Finset.le_sup (f := fun j ↦ (π j).rounds) (Finset.mem_univ i)))
    (fun _ ↦ rfl)

/-- Information cost averages linearly under `mix`. -/
theorem infoCost_mix [Nonempty X] [Nonempty Y] [Finite X] [Finite Y] {n : ℕ} (hn : 0 < n)
    (π : Fin n → CommProtocol X Y A) (μ : PMF (X × Y)) :
    (mix hn π).infoCost μ = (∑ i : Fin n, (π i).infoCost μ) / n := by
  let R := Finset.univ.sup fun i : Fin n ↦ (π i).rounds
  have h := infoCost_mixSameRounds (r := R) hn
    (fun i ↦ (π i).padRounds R (Finset.le_sup (f := fun j ↦ (π j).rounds) (Finset.mem_univ i)))
    (fun _ ↦ rfl) μ
  rw [mix, h]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ infoCost_padRounds (π i) _ _ μ

/-- Observer's variance averages linearly under `mix`. -/
theorem obsVar_mix [Nonempty X] [Nonempty Y] [Fintype X] [Fintype Y] {n : ℕ} (hn : 0 < n)
    (π : Fin n → CommProtocol X Y A) (μ : PMF (X × Y)) (g : X → Y → ℝ) :
    (mix hn π).obsVar μ g = (∑ i : Fin n, (π i).obsVar μ g) / n := by
  let R := Finset.univ.sup fun i : Fin n ↦ (π i).rounds
  have h := obsVar_mixSameRounds (r := R) hn
    (fun i ↦ (π i).padRounds R (Finset.le_sup (f := fun j ↦ (π j).rounds) (Finset.mem_univ i)))
    (fun _ ↦ rfl) μ g
  rw [mix, h]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ obsVar_padRounds (π i) _ _ μ g

/-! ### Embedding `Cslib.Communication.Protocol` and `PublicCoin` into `CommProtocol` -/

/-- Follow a deterministic `Cslib.Communication.Protocol` tree along a `k`-bit prefix. -/
@[expose] def followProtocol :
    Cslib.Communication.Protocol X Y A → (k : ℕ) → (Fin k → Bool) →
      Cslib.Communication.Protocol X Y A
  | p, 0, _ => p
  | .output z, _ + 1, _ => .output z
  | .alice _ p₀ p₁, k + 1, bits =>
      followProtocol (if bits 0 then p₁ else p₀) k (fun i ↦ bits i.succ)
  | .bob _ p₀ p₁, k + 1, bits =>
      followProtocol (if bits 0 then p₁ else p₀) k (fun i ↦ bits i.succ)

/-- Finite bounded-depth protocol trees, proving `{p : Protocol X Y A // p.depth ≤ d}` is finite
for finite `X`, `Y`, `A`. -/
private inductive BoundedBitProtocol (X Y A : Type) : ℕ → Type
  | output {d : ℕ} (z : A) : BoundedBitProtocol X Y A d
  | alice {d : ℕ} (s : X → Bool) (p₀ p₁ : BoundedBitProtocol X Y A d) :
      BoundedBitProtocol X Y A (d + 1)
  | bob {d : ℕ} (s : Y → Bool) (p₀ p₁ : BoundedBitProtocol X Y A d) :
      BoundedBitProtocol X Y A (d + 1)

private def BoundedBitProtocol.ofProtocol :
    (p : Cslib.Communication.Protocol X Y A) → (d : ℕ) → p.depth ≤ d → BoundedBitProtocol X Y A d
  | .output z, _, _ => .output z
  | .alice _ _ _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | .alice s p₀ p₁, d + 1, h =>
      .alice s (ofProtocol p₀ d (le_of_max_le_left (Nat.le_of_succ_le_succ h)))
        (ofProtocol p₁ d (le_of_max_le_right (Nat.le_of_succ_le_succ h)))
  | .bob _ _ _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | .bob s p₀ p₁, d + 1, h =>
      .bob s (ofProtocol p₀ d (le_of_max_le_left (Nat.le_of_succ_le_succ h)))
        (ofProtocol p₁ d (le_of_max_le_right (Nat.le_of_succ_le_succ h)))

private def BoundedBitProtocol.toProtocol :
    {d : ℕ} → BoundedBitProtocol X Y A d → Cslib.Communication.Protocol X Y A
  | _, .output z => .output z
  | _, .alice s p₀ p₁ => .alice s p₀.toProtocol p₁.toProtocol
  | _, .bob s p₀ p₁ => .bob s p₀.toProtocol p₁.toProtocol

private theorem BoundedBitProtocol.toProtocol_ofProtocol :
    ∀ (p : Cslib.Communication.Protocol X Y A) (d : ℕ) (h : p.depth ≤ d),
      (BoundedBitProtocol.ofProtocol p d h).toProtocol = p
  | .output _, _, _ => rfl
  | .alice _ _ _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | .alice s p₀ p₁, d + 1, h => by
      simp only [ofProtocol, toProtocol, toProtocol_ofProtocol]
  | .bob _ _ _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | .bob s p₀ p₁, d + 1, h => by
      simp only [ofProtocol, toProtocol, toProtocol_ofProtocol]

private theorem finite_boundedBitProtocol [Finite X] [Finite Y] [Finite A] :
    ∀ d : ℕ, Finite (BoundedBitProtocol X Y A d)
  | 0 => by
      refine Finite.of_surjective (fun z : A ↦ BoundedBitProtocol.output (X := X) (Y := Y) z) ?_
      intro p
      cases p with
      | output z => exact ⟨z, rfl⟩
  | d + 1 => by
      have ih := finite_boundedBitProtocol d
      let f : A ⊕ ((X → Bool) × BoundedBitProtocol X Y A d × BoundedBitProtocol X Y A d) ⊕
          ((Y → Bool) × BoundedBitProtocol X Y A d × BoundedBitProtocol X Y A d) →
          BoundedBitProtocol X Y A (d + 1) :=
        fun
        | .inl z => .output z
        | .inr (.inl ⟨s, p₀, p₁⟩) => .alice s p₀ p₁
        | .inr (.inr ⟨s, p₀, p₁⟩) => .bob s p₀ p₁
      refine Finite.of_surjective f ?_
      intro p
      cases p with
      | output z => exact ⟨.inl z, rfl⟩
      | alice s p₀ p₁ => exact ⟨.inr (.inl ⟨s, p₀, p₁⟩), rfl⟩
      | bob s p₀ p₁ => exact ⟨.inr (.inr ⟨s, p₀, p₁⟩), rfl⟩

/-- The subtype of deterministic bit protocols of depth `≤ d` is finite for finite `X, Y, A`. -/
theorem finite_protocol_depth_le [Finite X] [Finite Y] [Finite A] (d : ℕ) :
    Finite {p : Cslib.Communication.Protocol X Y A // p.depth ≤ d} := by
  let _ := finite_boundedBitProtocol (X := X) (Y := Y) (A := A) d
  refine Finite.of_injective
    (fun q : {p : Cslib.Communication.Protocol X Y A // p.depth ≤ d} ↦
      BoundedBitProtocol.ofProtocol q.1 d q.2) ?_
  intro q₁ q₂ h
  apply Subtype.ext
  dsimp only at h
  have h1 := BoundedBitProtocol.toProtocol_ofProtocol q₁.1 d q₁.2
  have h2 := BoundedBitProtocol.toProtocol_ofProtocol q₂.1 d q₂.2
  rw [← h1, ← h2, h]

private theorem followProtocol_run :
    ∀ (p : Cslib.Communication.Protocol X Y A) (d : ℕ) (_ : p.depth ≤ d)
      (bits : Fin d → Bool) (x : X) (y : Y)
      (_ : ∀ t : Fin d,
        match followProtocol p t.val (fun s ↦ bits ⟨s.val, lt_trans s.isLt t.isLt⟩) with
        | .output _ => bits t = false
        | .alice s _ _ => bits t = s x
        | .bob s _ _ => bits t = s y),
      followProtocol p d bits = .output (p.run x y)
  | .output z, 0, _, _, _, _, _ => rfl
  | .output z, _ + 1, _, _, _, _, _ => rfl
  | .alice _ _ _, 0, hd, _, _, _, _ => absurd hd (Nat.not_succ_le_zero _)
  | .alice s p₀ p₁, d + 1, hd, bits, x, y, hcons => by
      have h0 : bits 0 = s x := by
        simpa [followProtocol] using hcons 0
      simp only [followProtocol, Protocol.run, h0]
      cases hs : s x
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
        refine followProtocol_run p₀ d (le_of_max_le_left (Nat.le_of_succ_le_succ hd))
          (fun i ↦ bits i.succ) x y fun t ↦ ?_
        have ht := hcons t.succ
        have hstep : followProtocol (.alice s p₀ p₁) (t.val + 1)
            (fun u ↦ bits ⟨u.val, lt_trans u.isLt t.succ.isLt⟩) =
            followProtocol p₀ t.val
              (fun u ↦ bits ⟨u.val + 1, Nat.succ_lt_succ (lt_trans u.isLt t.isLt)⟩) := by
          simp [followProtocol, h0, hs]
        simpa [hstep] using ht
      · simp only [↓reduceIte, Bool.cond_true]
        refine followProtocol_run p₁ d (le_of_max_le_right (Nat.le_of_succ_le_succ hd))
          (fun i ↦ bits i.succ) x y fun t ↦ ?_
        have ht := hcons t.succ
        have hstep : followProtocol (.alice s p₀ p₁) (t.val + 1)
            (fun u ↦ bits ⟨u.val, lt_trans u.isLt t.succ.isLt⟩) =
            followProtocol p₁ t.val
              (fun u ↦ bits ⟨u.val + 1, Nat.succ_lt_succ (lt_trans u.isLt t.isLt)⟩) := by
          simp [followProtocol, h0, hs]
        simpa [hstep] using ht
  | .bob _ _ _, 0, hd, _, _, _, _ => absurd hd (Nat.not_succ_le_zero _)
  | .bob s p₀ p₁, d + 1, hd, bits, x, y, hcons => by
      have h0 : bits 0 = s y := by
        simpa [followProtocol] using hcons 0
      simp only [followProtocol, Protocol.run, h0]
      cases hs : s y
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
        refine followProtocol_run p₀ d (le_of_max_le_left (Nat.le_of_succ_le_succ hd))
          (fun i ↦ bits i.succ) x y fun t ↦ ?_
        have ht := hcons t.succ
        have hstep : followProtocol (.bob s p₀ p₁) (t.val + 1)
            (fun u ↦ bits ⟨u.val, lt_trans u.isLt t.succ.isLt⟩) =
            followProtocol p₀ t.val
              (fun u ↦ bits ⟨u.val + 1, Nat.succ_lt_succ (lt_trans u.isLt t.isLt)⟩) := by
          simp [followProtocol, h0, hs]
        simpa [hstep] using ht
      · simp only [↓reduceIte, Bool.cond_true]
        refine followProtocol_run p₁ d (le_of_max_le_right (Nat.le_of_succ_le_succ hd))
          (fun i ↦ bits i.succ) x y fun t ↦ ?_
        have ht := hcons t.succ
        have hstep : followProtocol (.bob s p₀ p₁) (t.val + 1)
            (fun u ↦ bits ⟨u.val, lt_trans u.isLt t.succ.isLt⟩) =
            followProtocol p₁ t.val
              (fun u ↦ bits ⟨u.val + 1, Nat.succ_lt_succ (lt_trans u.isLt t.isLt)⟩) := by
          simp [followProtocol, h0, hs]
        simpa [hstep] using ht

/-- Embed a `Cslib.Communication.PublicCoin` protocol of depth at most `d` into `CommProtocol`
with `rounds = d`, binary messages (`commCost = d`), observer-visible output, and identical
output distribution. -/
@[expose] noncomputable def ofPublicCoin [Finite X] [Finite Y] [Finite A] [Nonempty A]
    (π : Cslib.Communication.PublicCoin X Y A) {d : ℕ} (hd : π.depth ≤ d) :
    CommProtocol X Y A :=
  let _ : Fintype {p : Cslib.Communication.Protocol X Y A // p.depth ≤ d} :=
    let _ := finite_protocol_depth_le (X := X) (Y := Y) (A := A) d
    Fintype.ofFinite _
  let a₀ : A := Classical.arbitrary A
  let subDist : PMF {p : Cslib.Communication.Protocol X Y A // p.depth ≤ d} :=
    PMF.ofFintype (fun q ↦ π q.1) (by
      classical
      have hsupp : ∀ p : Cslib.Communication.Protocol X Y A, ¬(p.depth ≤ d) → π p = 0 := by
        intro p hp
        by_contra hne
        have hmem : p ∈ π.support := (PMF.mem_support_iff π p).mpr hne
        exact hp (Nat.cast_le (α := ℕ∞).mp ((PublicCoin.depth_le_depth hmem).trans hd))
      have hfin : ({p : Cslib.Communication.Protocol X Y A | p.depth ≤ d}).Finite :=
        Set.finite_coe_iff.mp (finite_protocol_depth_le d)
      calc ∑ q : {p : Cslib.Communication.Protocol X Y A // p.depth ≤ d}, π q.1
          = ∑ p ∈ hfin.toFinset, π p :=
              Finset.sum_bij (fun q _ ↦ q.1) (fun q _ ↦ hfin.mem_toFinset.mpr q.2)
                (fun _ _ _ _ h ↦ Subtype.ext h)
                (fun p hp ↦ ⟨⟨p, hfin.mem_toFinset.mp hp⟩, Finset.mem_univ _, rfl⟩)
                (fun _ _ ↦ rfl)
        _ = ∑' p : Cslib.Communication.Protocol X Y A, π p :=
              (tsum_eq_sum fun p hp ↦ hsupp p (mt hfin.mem_toFinset.mpr hp)).symm
        _ = 1 := π.tsum_coe)
  { rounds := d
    Msg := fun _ ↦ Bool
    Pub := {p : Cslib.Communication.Protocol X Y A // p.depth ≤ d}
    PrivA := PUnit
    PrivB := PUnit
    pubDist := subDist
    privADist := fun _ ↦ PMF.pure PUnit.unit
    privBDist := fun _ ↦ PMF.pure PUnit.unit
    speaker := fun t q prev ↦
      match followProtocol q.1 t.val (fun s ↦ prev ⟨s.val, lt_trans s.isLt t.isLt⟩ s.isLt) with
      | .bob _ _ _ => false
      | _ => true
    sendA := fun t prev x q _ ↦
      match followProtocol q.1 t.val (fun s ↦ prev ⟨s.val, lt_trans s.isLt t.isLt⟩ s.isLt) with
      | .alice s _ _ => s x
      | _ => false
    sendB := fun t prev y q _ ↦
      match followProtocol q.1 t.val (fun s ↦ prev ⟨s.val, lt_trans s.isLt t.isLt⟩ s.isLt) with
      | .bob s _ _ => s y
      | _ => false
    out := fun m _ q _ ↦
      match followProtocol q.1 d m with
      | .output z => z
      | _ => a₀ }

/-- Communication cost of `ofPublicCoin π hd` is `d`. -/
theorem commCost_ofPublicCoin [Finite X] [Finite Y] [Finite A] [Nonempty A]
    (π : Cslib.Communication.PublicCoin X Y A) {d : ℕ} (hd : π.depth ≤ d) :
    (ofPublicCoin π hd).commCost = d := by
  rw [commCost_eq_sum]
  trans ∑ _t : Fin d, (1 : ℝ)
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [show Fintype.card ((ofPublicCoin π hd).Msg t) = 2 from Fintype.card_bool]
    norm_num [Real.logb_self_eq_one one_lt_two]
  · simp

/-- `ofPublicCoin π hd` has observer-visible output. -/
theorem isObsOutput_ofPublicCoin [Finite X] [Finite Y] [Finite A] [Nonempty A]
    (π : Cslib.Communication.PublicCoin X Y A) {d : ℕ} (hd : π.depth ≤ d) :
    (ofPublicCoin π hd).IsObsOutput :=
  fun _ _ _ _ _ _ ↦ rfl

/-- Pointwise output of `ofPublicCoin π hd` equals `p.run x y`. -/
theorem outOf_ofPublicCoin [Finite X] [Finite Y] [Finite A] [Nonempty A]
    (π : Cslib.Communication.PublicCoin X Y A) {d : ℕ} (hd : π.depth ≤ d)
    (ω : (ofPublicCoin π hd).Outcome) :
    (ofPublicCoin π hd).outOf ω = ω.2.2.1.1.run ω.1 ω.2.1 := by
  have hcons : ∀ t : Fin d,
      match followProtocol ω.2.2.1.1 t.val
          (fun s ↦ (ofPublicCoin π hd).transcriptOf ω ⟨s.val, lt_trans s.isLt t.isLt⟩) with
      | .output _ => (ofPublicCoin π hd).transcriptOf ω t = false
      | .alice s _ _ => (ofPublicCoin π hd).transcriptOf ω t = s ω.1
      | .bob s _ _ => (ofPublicCoin π hd).transcriptOf ω t = s ω.2.1 := by
    intro t
    have htr := (ofPublicCoin π hd).transcript_apply ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2 t
    change (ofPublicCoin π hd).transcriptOf ω t =
      (if (match followProtocol ω.2.2.1.1 t.val
            (fun s ↦ (ofPublicCoin π hd).transcriptOf ω ⟨s.val, lt_trans s.isLt t.isLt⟩) with
          | .bob _ _ _ => false | _ => true) = true then
        match followProtocol ω.2.2.1.1 t.val
            (fun s ↦ (ofPublicCoin π hd).transcriptOf ω ⟨s.val, lt_trans s.isLt t.isLt⟩) with
        | .alice s _ _ => s ω.1 | _ => false
      else
        match followProtocol ω.2.2.1.1 t.val
            (fun s ↦ (ofPublicCoin π hd).transcriptOf ω ⟨s.val, lt_trans s.isLt t.isLt⟩) with
        | .bob s _ _ => s ω.2.1 | _ => false) at htr
    cases hnode : followProtocol ω.2.2.1.1 t.val
        (fun s ↦ (ofPublicCoin π hd).transcriptOf ω ⟨s.val, lt_trans s.isLt t.isLt⟩) <;>
      simpa [hnode] using htr
  have hrun := followProtocol_run ω.2.2.1.1 d ω.2.2.1.2 ((ofPublicCoin π hd).transcriptOf ω)
    ω.1 ω.2.1 hcons
  change (match followProtocol ω.2.2.1.1 d ((ofPublicCoin π hd).transcriptOf ω) with
    | .output z => z
    | _ => Classical.arbitrary A) = _
  rw [hrun]

/-- If a `Cslib.Communication.PublicCoin` protocol solves `R` on `Set.univ × Set.univ` with
worst-case error `≤ ε` and depth `≤ d`, then its embedded `CommProtocol` solves `R` with
distributional error `≤ ε` over any input distribution `μ`. -/
theorem errorProb_ofPublicCoin_le [Finite X] [Finite Y] [Finite A] [Nonempty A]
    (π : Cslib.Communication.PublicCoin X Y A) {d : ℕ} (hd : π.depth ≤ d)
    {ε : ℝ} {R : X → Y → A → Prop} (hsol : π.Solves ε R Set.univ Set.univ)
    (μ : PMF (X × Y)) :
    (ofPublicCoin π hd).errorProb μ R ≤ ε := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let _ := finite_protocol_depth_le (X := X) (Y := Y) (A := A) d
  let _ := Fintype.ofFinite {p : Cslib.Communication.Protocol X Y A // p.depth ≤ d}
  rw [errorProb_eq_toOuterMeasure, toOuterMeasure_apply_toReal]
  trans ∑ xy : X × Y, (μ xy).toReal * π.errorProb R xy.1 xy.2
  · apply le_of_eq
    trans ∑ ω : (ofPublicCoin π hd).Outcome,
        if ¬R ω.1 ω.2.1 ((ofPublicCoin π hd).outOf ω) then
          ((ofPublicCoin π hd).fullLaw μ ω).toReal else 0
    · refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases h : ¬R ω.1 ω.2.1 ((ofPublicCoin π hd).outOf ω) <;> simp [h]
    · simp_rw [outOf_ofPublicCoin]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      let getP : (ofPublicCoin π hd).Pub → Cslib.Communication.Protocol X Y A := Subtype.val
      have hpunit : ∀ q : (ofPublicCoin π hd).Pub,
          (∑ ra : (ofPublicCoin π hd).PrivA, ∑ rb : (ofPublicCoin π hd).PrivB,
            if ¬R x y ((getP q).run x y) then
              ((ofPublicCoin π hd).fullLaw μ (x, y, q, ra, rb)).toReal else 0) =
          if ¬R x y ((getP q).run x y) then (μ (x, y)).toReal * (π (getP q)).toReal else 0 := by
        intro q
        let uA : (ofPublicCoin π hd).PrivA := PUnit.unit
        let uB : (ofPublicCoin π hd).PrivB := PUnit.unit
        have hsumA (f : (ofPublicCoin π hd).PrivA → ℝ) :
            ∑ ra : (ofPublicCoin π hd).PrivA, f ra = f uA :=
          Finset.sum_eq_single uA
            (fun a _ ha ↦ absurd (Subsingleton.elim (α := PUnit) a uA) ha)
            (fun h ↦ absurd (Finset.mem_univ _) h)
        have hsumB (f : (ofPublicCoin π hd).PrivB → ℝ) :
            ∑ rb : (ofPublicCoin π hd).PrivB, f rb = f uB :=
          Finset.sum_eq_single uB
            (fun b _ hb ↦ absurd (Subsingleton.elim (α := PUnit) b uB) hb)
            (fun h ↦ absurd (Finset.mem_univ _) h)
        rw [hsumA, hsumB]
        by_cases h : ¬R x y ((getP q).run x y)
        · rw [ite_eq_left h, ite_eq_left h, (ofPublicCoin π hd).fullLaw_apply]
          have hp : (ofPublicCoin π hd).pubDist q = π (getP q) := rfl
          have ha : (ofPublicCoin π hd).privADist q uA = 1 := PMF.pure_apply_self PUnit.unit
          have hb : (ofPublicCoin π hd).privBDist q uB = 1 := PMF.pure_apply_self PUnit.unit
          rw [hp, ha, hb, mul_one, mul_one, ENNReal.toReal_mul]
        · rw [ite_eq_right h, ite_eq_right h]
      have hsum_q :
          (∑ q : (ofPublicCoin π hd).Pub,
            ∑ ra : (ofPublicCoin π hd).PrivA, ∑ rb : (ofPublicCoin π hd).PrivB,
              if ¬R x y ((getP q).run x y) then
                ((ofPublicCoin π hd).fullLaw μ (x, y, q, ra, rb)).toReal else 0) =
          ∑ q : (ofPublicCoin π hd).Pub,
            if ¬R x y ((getP q).run x y) then (μ (x, y)).toReal * (π (getP q)).toReal else 0 :=
        Finset.sum_congr rfl fun q _ ↦ hpunit q
      change (∑ q : (ofPublicCoin π hd).Pub,
            ∑ ra : (ofPublicCoin π hd).PrivA, ∑ rb : (ofPublicCoin π hd).PrivB,
              if ¬R x y ((getP q).run x y) then
                ((ofPublicCoin π hd).fullLaw μ (x, y, q, ra, rb)).toReal else 0) = _
      rw [hsum_q]
      have herr : π.errorProb R x y =
          ∑ q : (ofPublicCoin π hd).Pub,
            if ¬R x y ((getP q).run x y) then (π (getP q)).toReal else 0 := by
        rw [PublicCoin.errorProb, PMF.errorProb, toOuterMeasure_eq_tsum_mul_indicator]
        let E : Set (Cslib.Communication.Protocol X Y A) := {p' | ¬R x y (p'.run x y)}
        have hsupp : ∀ p : Cslib.Communication.Protocol X Y A, ¬(p.depth ≤ d) →
            π p * E.indicator 1 p = 0 := by
          intro p hp
          have hp0 : π p = 0 := by
            by_contra hne
            exact hp (Nat.cast_le (α := ℕ∞).mp
              ((PublicCoin.depth_le_depth ((PMF.mem_support_iff π p).mpr hne)).trans hd))
          simp [hp0]
        have hfin : ({p : Cslib.Communication.Protocol X Y A | p.depth ≤ d}).Finite :=
          Set.finite_coe_iff.mp (finite_protocol_depth_le d)
        have htsum : (∑' p : Cslib.Communication.Protocol X Y A, π p * E.indicator 1 p) =
            ∑ q : (ofPublicCoin π hd).Pub, π (getP q) * E.indicator 1 (getP q) := by
          rw [tsum_eq_sum (s := hfin.toFinset) (fun p hp ↦ hsupp p (mt hfin.mem_toFinset.mpr hp))]
          symm
          exact Finset.sum_bij (fun q _ ↦ getP q) (fun q _ ↦ hfin.mem_toFinset.mpr q.2)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun p hp ↦ ⟨⟨p, hfin.mem_toFinset.mp hp⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [show (∑' p : Cslib.Communication.Protocol X Y A,
            π p * ({p' : Cslib.Communication.Protocol X Y A |
              ¬R x y (p'.run x y)}.indicator 1 p)) =
            ∑ q : (ofPublicCoin π hd).Pub, π (getP q) * E.indicator 1 (getP q) from htsum,
          ENNReal.toReal_sum (fun q _ ↦ by
            by_cases h : getP q ∈ E
            · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one]; exact PMF.apply_ne_top _ _
            · rw [Set.indicator_of_notMem h, mul_zero]; exact ENNReal.zero_ne_top)]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        by_cases h : getP q ∈ E
        · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one,
            ite_eq_left (show ¬R x y ((getP q).run x y) from h)]
        · rw [Set.indicator_of_notMem h, mul_zero, ENNReal.toReal_zero,
            ite_eq_right (show ¬¬R x y ((getP q).run x y) from h)]
      rw [herr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases h : ¬R x y ((getP q).run x y) <;> simp [h]
  · exact sum_mul_le μ (fun xy ↦ π.errorProb R xy.1 xy.2) ε
      (fun xy ↦ hsol xy.1 trivial xy.2 trivial)

end CommProtocol

end Papers.arxiv_2607_07396
