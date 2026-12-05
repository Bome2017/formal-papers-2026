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

public import Papers.arxiv_2607_07396.DirectSum

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Round-Preserving Direct-Sum and Gap-Majority Lemma

This module formalizes Section 5 and Section 3.2 of Sawettamalya–Yu,
*Gap-Majority Lemmas in Communication Complexity* (`arXiv:2607.07396`):

- `CommProtocol.decompInit` and `CommProtocol.decompLast`: the round-preserving decomposition
  subprotocols `π^{<n}` (appending Alice's auxiliary message `Z_n` to her final message `M_r`
  without adding a round) and `π^n` (with no auxiliary message).
- **Claim 5.1 (`clm:decomp_IC_1way`)**: `infoCost_decompInit_add_decompLast_le`.
- **Claim 5.2 (`clm:decomp_var_oneway`)**: `obsVarRound_decompInit_add_bobVarRound_decompLast_le`.
- **Lemma 5.3 (`lem:one_step_one_way`)**: `one_step_decomp_round_bounded`, `one_step_decomp_round`.
- **Lemma 3.6 (`lem:main_lemma_oneway`)**: `direct_sum_round_bounded`, `direct_sum_round`.
- **Theorem 1.2 (`thm:round_gap_majority`)**: `round_gap_majority_lemma`.
- **Corollary 1.4 (`cor:good_approx_1way`)**: `good_approx_lemma_round`.
-/

open scoped ENNReal BigOperators
open Cslib.Probability.PMF

namespace Papers.arxiv_2607_07396

public section

/-! ### Attaching an Auxiliary Message to the Last Round -/

namespace CommProtocol

variable {X Y A : Type}

/-- Message alphabet obtained by attaching an auxiliary message of type `β` to the final round
`t.val = π.rounds - 1` without changing the number of rounds. -/
@[expose] def lastMsg (π : CommProtocol X Y A) (β : Type) (t : Fin π.rounds) : Type :=
  if t.val = π.rounds - 1 then π.Msg t × β else π.Msg t

/-- Extract the prefix of `π`'s messages strictly before round `t` from a `lastMsg` prefix.
Since every `s < t` satisfies `s.val < π.rounds - 1`, no auxiliary payload appears before `t`. -/
@[expose] def extrLastPrev (π : CommProtocol X Y A) (β : Type) (t : Fin π.rounds)
    (prev : ∀ s : Fin π.rounds, s < t → π.lastMsg β s) :
    ∀ s : Fin π.rounds, s < t → π.Msg s :=
  fun s hs ↦
    have hne : s.val ≠ π.rounds - 1 := by omega
    cast (by simp [lastMsg, hne]) (prev s hs)

/-- Reconstruct a full `π.Transcript` at the final round `t.val = π.rounds - 1` from the strict
prefix `prev` and Alice's final message `mlast : π.Msg t`. -/
@[expose] def snocLastTranscript (π : CommProtocol X Y A) (β : Type) (t : Fin π.rounds)
    (ht : t.val = π.rounds - 1) (prev : ∀ s : Fin π.rounds, s < t → π.lastMsg β s)
    (mlast : π.Msg t) : π.Transcript :=
  fun s ↦
    if hlt : s < t then π.extrLastPrev β t prev s hlt
    else cast (congrArg π.Msg (Fin.ext (by omega : t.val = s.val))) mlast

/-- Pack a transcript `m : π.Transcript` and final-round auxiliary payload `z : β` into a
`lastMsg`-transcript. -/
@[expose] def packLastTranscript (π : CommProtocol X Y A) (β : Type) (m : π.Transcript) (z : β) :
    ∀ t : Fin π.rounds, π.lastMsg β t :=
  fun t ↦
    if h : t.val = π.rounds - 1 then cast (by simp [lastMsg, h]) (m t, z)
    else cast (by simp [lastMsg, h]) (m t)

/-- Strip the auxiliary payload from a `lastMsg`-transcript to recover a `π.Transcript`. -/
@[expose] def stripLastTranscript (π : CommProtocol X Y A) (β : Type)
    (m : ∀ t : Fin π.rounds, π.lastMsg β t) : π.Transcript :=
  fun t ↦
    if h : t.val = π.rounds - 1 then (cast (by simp [lastMsg, h]) (m t) : π.Msg t × β).1
    else cast (by simp [lastMsg, h]) (m t)

/-- Read the auxiliary payload from the last round of a `lastMsg`-transcript (when `0 < rounds`). -/
@[expose] def getLastExtra (π : CommProtocol X Y A) (β : Type) (hr : 0 < π.rounds)
    (m : ∀ t : Fin π.rounds, π.lastMsg β t) : β :=
  (cast (by simp [lastMsg]) (m ⟨π.rounds - 1, Nat.sub_lt hr Nat.zero_lt_one⟩) :
    π.Msg ⟨π.rounds - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ × β).2

/-- Stripping a packed `lastMsg`-transcript recovers the original transcript. -/
theorem stripLastTranscript_packLastTranscript (π : CommProtocol X Y A) (β : Type)
    (m : π.Transcript) (z : β) :
    π.stripLastTranscript β (π.packLastTranscript β m z) = m := by
  funext t
  dsimp only [stripLastTranscript, packLastTranscript]
  by_cases h : t.val = π.rounds - 1
  · simp only [h, ↓reduceDIte]
    rw [cast_cast, cast_eq]
  · simp only [h, ↓reduceDIte]
    rw [cast_cast, cast_eq]

/-- Extracting the auxiliary payload from a packed `lastMsg`-transcript recovers `z`. -/
theorem getLastExtra_packLastTranscript (π : CommProtocol X Y A) (β : Type) (hr : 0 < π.rounds)
    (m : π.Transcript) (z : β) :
    π.getLastExtra β hr (π.packLastTranscript β m z) = z := by
  dsimp only [getLastExtra, packLastTranscript]
  simp only [↓reduceDIte]
  rw [cast_cast, cast_eq]

/-- `packLastTranscript` is injective in `(m, z)` whenever `0 < π.rounds`. -/
theorem packLastTranscript_injective (π : CommProtocol X Y A) (β : Type) (hr : 0 < π.rounds) :
    Function.Injective (fun p : π.Transcript × β ↦ π.packLastTranscript β p.1 p.2) := by
  rintro ⟨m₁, z₁⟩ ⟨m₂, z₂⟩ h
  dsimp only at h
  exact Prod.ext
    (by rw [← π.stripLastTranscript_packLastTranscript β m₁ z₁, h,
      π.stripLastTranscript_packLastTranscript])
    (by rw [← π.getLastExtra_packLastTranscript β hr m₁ z₁, h,
      π.getLastExtra_packLastTranscript])

/-- Extracting a strict prefix of a packed `lastMsg`-transcript recovers `m`. -/
theorem extrLastPrev_packLastTranscript (π : CommProtocol X Y A) (β : Type)
    (m : π.Transcript) (z : β) (t : Fin π.rounds) (s : Fin π.rounds) (hs : s < t) :
    π.extrLastPrev β t (fun s' _ ↦ π.packLastTranscript β m z s') s hs = m s := by
  have hne : s.val ≠ π.rounds - 1 := by omega
  dsimp only [extrLastPrev, packLastTranscript]
  simp only [hne, ↓reduceDIte]
  rw [cast_cast, cast_eq]

/-- `snocLastTranscript` applied to a packed prefix and `m t` recovers the full transcript `m`. -/
theorem snocLastTranscript_packLastTranscript (π : CommProtocol X Y A) (β : Type)
    (m : π.Transcript) (z : β) (t : Fin π.rounds) (ht : t.val = π.rounds - 1) :
    π.snocLastTranscript β t ht (fun s _ ↦ π.packLastTranscript β m z s) (m t) = m := by
  funext s
  dsimp only [snocLastTranscript]
  by_cases hlt : s < t
  · rw [dite_eq_left hlt]
    exact π.extrLastPrev_packLastTranscript β m z t s hlt
  · rw [dite_eq_right hlt]
    obtain rfl : t = s := Fin.ext (by omega)
    rfl

/-! ### Round-Preserving Subprotocols `decompInit` (`π^{<n}`) and `decompLast` (`π^n`) -/

/-- The prefix subprotocol `π^{<n}` (`5-variance-1way.tex`, Fig. 3): Alice and Bob hold `(X₀, Y₀)`,
publicly sample `Y₁`, Alice privately samples `X₁ | Y₁`, they simulate `π` in the exact same
`π.rounds` rounds, and Alice appends `{msg(M, R, X₀, Y₁, a)}_{a ∈ A}` to her final message. -/
@[expose] noncomputable def decompInit [Fintype X] [Fintype Y] [Fintype A] {n n₀ n₁ : ℕ} {γ : Type}
    [Fintype γ] [Nonempty γ] (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y))
    (msg : π.Transcript → π.Pub → (Fin n₀ → X) → (Fin n₁ → Y) → A → γ) :
    CommProtocol (Fin n₀ → X) (Fin n₀ → Y) A where
  rounds := π.rounds
  Msg := π.lastMsg (A → γ)
  instFintypeMsg t := by
    classical
    dsimp only [lastMsg]
    split_ifs <;> infer_instance
  Pub := π.Pub × (Fin n₁ → Y)
  PrivA := π.PrivA × (Fin n₁ → X)
  PrivB := π.PrivB
  pubDist := π.pubDist.bind fun pub ↦ ((prodPMF μ n₁).map Prod.snd).map fun y₁ ↦ (pub, y₁)
  privADist := fun ⟨pub, y₁⟩ ↦
    (π.privADist pub).bind fun ra ↦
      (conditionalSnd ((prodPMF μ n₁).map Prod.swap) y₁).map fun x₁ ↦ (ra, x₁)
  privBDist := fun ⟨pub, _⟩ ↦ π.privBDist pub
  speaker t pub prev := π.speaker t pub.1 (π.extrLastPrev (A → γ) t prev)
  sendA t prev x₀ pub ra :=
    let mlast := π.sendA t (π.extrLastPrev (A → γ) t prev)
      (splitCombine e x₀ ra.2) pub.1 ra.1
    if h : t.val = π.rounds - 1 then
      let mfull := π.snocLastTranscript (A → γ) t h prev mlast
      cast (by simp [lastMsg, h]) (mlast, fun a ↦ msg mfull pub.1 x₀ pub.2 a)
    else
      cast (by simp [lastMsg, h]) mlast
  sendB t prev y₀ pub rb :=
    let mb := π.sendB t (π.extrLastPrev (A → γ) t prev)
      (splitCombine e y₀ pub.2) pub.1 rb
    if h : t.val = π.rounds - 1 then
      cast (by simp [lastMsg, h]) (mb, fun (_ : A) ↦ Nonempty.some ‹Nonempty γ›)
    else
      cast (by simp [lastMsg, h]) mb
  out m y₀ pub rb :=
    π.out (π.stripLastTranscript (A → γ) m) (splitCombine e y₀ pub.2) pub.1 rb

/-- The single-coordinate / suffix subprotocol `π^n` (`5-variance-1way.tex`, Fig. 4): Alice and
Bob hold `(X₁, Y₁)`, publicly sample `X₀`, Bob privately samples `Y₀ | X₀`, and they simulate `π`
with the exact same round count and no auxiliary message. -/
@[expose] noncomputable def decompLast [Fintype X] [Fintype Y] {n n₀ n₁ : ℕ}
    (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y)) :
    CommProtocol (Fin n₁ → X) (Fin n₁ → Y) A where
  rounds := π.rounds
  Msg := π.Msg
  Pub := π.Pub × (Fin n₀ → X)
  PrivA := π.PrivA
  PrivB := π.PrivB × (Fin n₀ → Y)
  pubDist := π.pubDist.bind fun pub ↦ ((prodPMF μ n₀).map Prod.fst).map fun x₀ ↦ (pub, x₀)
  privADist := fun ⟨pub, _⟩ ↦ π.privADist pub
  privBDist := fun ⟨pub, x₀⟩ ↦
    (π.privBDist pub).bind fun rb ↦
      (conditionalSnd (prodPMF μ n₀) x₀).map fun y₀ ↦ (rb, y₀)
  speaker t pub prev := π.speaker t pub.1 prev
  sendA t prev x₁ pub ra := π.sendA t prev (splitCombine e pub.2 x₁) pub.1 ra
  sendB t prev y₁ pub rb := π.sendB t prev (splitCombine e rb.2 y₁) pub.1 rb.1
  out m y₁ pub rb := π.out m (splitCombine e rb.2 y₁) pub.1 rb.1

/-- `decompInit` preserves `AliceSpeaksLast`. -/
theorem aliceSpeaksLast_decompInit [Fintype X] [Fintype Y] [Fintype A] {n n₀ n₁ : ℕ} {γ : Type}
    [Fintype γ] [Nonempty γ] (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y))
    (msg : π.Transcript → π.Pub → (Fin n₀ → X) → (Fin n₁ → Y) → A → γ)
    (hlast : π.AliceSpeaksLast) :
    (π.decompInit e μ msg).AliceSpeaksLast :=
  ⟨hlast.1, fun pub prev ↦ hlast.2 pub.1 (π.extrLastPrev (A → γ) _ prev)⟩

/-- `decompLast` preserves `AliceSpeaksLast`. -/
theorem aliceSpeaksLast_decompLast [Fintype X] [Fintype Y] {n n₀ n₁ : ℕ}
    (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y))
    (hlast : π.AliceSpeaksLast) :
    (π.decompLast e μ).AliceSpeaksLast :=
  ⟨hlast.1, fun pub prev ↦ hlast.2 pub.1 prev⟩

/-- Outcome-space equivalence between `π` and `decompInit`. -/
private def equivOutcomeInit [Fintype X] [Fintype Y] [Fintype A] {n n₀ n₁ : ℕ} {γ : Type}
    [Fintype γ] [Nonempty γ] (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y))
    (msg : π.Transcript → π.Pub → (Fin n₀ → X) → (Fin n₁ → Y) → A → γ) :
    π.Outcome ≃ (π.decompInit e μ msg).Outcome where
  toFun ω := (projLeft e ω.1, projLeft e ω.2.1, (ω.2.2.1, projRight e ω.2.1),
    (ω.2.2.2.1, projRight e ω.1), ω.2.2.2.2)
  invFun ω' := (splitCombine e ω'.1 ω'.2.2.2.1.2, splitCombine e ω'.2.1 ω'.2.2.1.2,
    ω'.2.2.1.1, ω'.2.2.2.1.1, ω'.2.2.2.2)
  left_inv ω := by
    refine Prod.ext ((splitEquiv e).left_inv ω.1)
      (Prod.ext ((splitEquiv e).left_inv ω.2.1) rfl)
  right_inv ω' := by
    rcases ω' with ⟨x₀, y₀, ⟨pub, y₁⟩, ⟨ra, x₁⟩, rb⟩
    refine Prod.ext (projLeft_splitCombine e x₀ x₁)
      (Prod.ext (projLeft_splitCombine e y₀ y₁)
        (Prod.ext (Prod.ext rfl (projRight_splitCombine e y₀ y₁))
          (Prod.ext (Prod.ext rfl (projRight_splitCombine e x₀ x₁)) rfl)))

/-- Outcome-space equivalence between `π` and `decompLast`. -/
private def equivOutcomeLast [Fintype X] [Fintype Y] {n n₀ n₁ : ℕ}
    (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y)) :
    π.Outcome ≃ (π.decompLast e μ).Outcome where
  toFun ω := (projRight e ω.1, projRight e ω.2.1, (ω.2.2.1, projLeft e ω.1),
    ω.2.2.2.1, (ω.2.2.2.2, projLeft e ω.2.1))
  invFun ω' := (splitCombine e ω'.2.2.1.2 ω'.1, splitCombine e ω'.2.2.2.2.2 ω'.2.1,
    ω'.2.2.1.1, ω'.2.2.2.1, ω'.2.2.2.2.1)
  left_inv ω := by
    refine Prod.ext ((splitEquiv e).left_inv ω.1)
      (Prod.ext ((splitEquiv e).left_inv ω.2.1) rfl)
  right_inv ω' := by
    rcases ω' with ⟨x₁, y₁, ⟨pub, x₀⟩, ra, ⟨rb, y₀⟩⟩
    refine Prod.ext (projRight_splitCombine e x₀ x₁)
      (Prod.ext (projRight_splitCombine e y₀ y₁)
        (Prod.ext (Prod.ext rfl (projLeft_splitCombine e x₀ x₁))
          (Prod.ext rfl (Prod.ext rfl (projLeft_splitCombine e y₀ y₁)))))

/-- `fullLaw` of `decompInit` equals the pushforward of `π.fullLaw` along `equivOutcomeInit`. -/
private theorem fullLaw_decompInit [Fintype X] [Fintype Y] [Fintype A] {n n₀ n₁ : ℕ} {γ : Type}
    [Fintype γ] [Nonempty γ] (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y))
    (msg : π.Transcript → π.Pub → (Fin n₀ → X) → (Fin n₁ → Y) → A → γ) :
    (π.decompInit e μ msg).fullLaw (prodPMF μ n₀) =
      (π.fullLaw (prodPMF μ n)).map (equivOutcomeInit e π μ msg) := by
  ext ω'
  rw [map_equiv_apply, (π.decompInit e μ msg).fullLaw_apply]
  rcases ω' with ⟨x₀, y₀, ⟨pub, y₁⟩, ⟨ra, x₁⟩, rb⟩
  let rb' : π.PrivB := rb
  change prodPMF μ n₀ (x₀, y₀) *
      (π.pubDist.bind fun p ↦ ((prodPMF μ n₁).map Prod.snd).map fun y₁' ↦ (p, y₁')) (pub, y₁) *
      ((π.privADist pub).bind fun r ↦
        (conditionalSnd ((prodPMF μ n₁).map Prod.swap) y₁).map fun x₁' ↦ (r, x₁')) (ra, x₁) *
      π.privBDist pub rb' =
    π.fullLaw (prodPMF μ n) (splitCombine e x₀ x₁, splitCombine e y₀ y₁, pub, ra, rb')
  rw [π.fullLaw_apply, prodPMF_split e μ x₀ x₁ y₀ y₁]
  have hpub :
      (π.pubDist.bind fun p ↦ ((prodPMF μ n₁).map Prod.snd).map fun y₁' ↦ (p, y₁')) (pub, y₁) =
      π.pubDist pub * ((prodPMF μ n₁).map Prod.snd) y₁ := by
    rw [PMF.bind_apply, tsum_eq_single pub]
    · rw [map_apply_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h)]
    · intro p hp
      rw [mul_eq_zero]; right
      rw [PMF.map_apply]
      exact tsum_eq_zero_iff.mpr fun _ ↦ by
        rw [ite_eq_right]; intro h; exact hp (congrArg Prod.fst h).symm
  have hprivA :
      ((π.privADist pub).bind fun r ↦
        (conditionalSnd ((prodPMF μ n₁).map Prod.swap) y₁).map fun x₁' ↦ (r, x₁')) (ra, x₁) =
      π.privADist pub ra * conditionalSnd ((prodPMF μ n₁).map Prod.swap) y₁ x₁ := by
    rw [PMF.bind_apply, tsum_eq_single ra]
    · rw [map_apply_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h)]
    · intro r hr
      rw [mul_eq_zero]; right
      rw [PMF.map_apply]
      exact tsum_eq_zero_iff.mpr fun _ ↦ by
        rw [ite_eq_right]; intro h; exact hr (congrArg Prod.fst h).symm
  have hcond : ((prodPMF μ n₁).map Prod.snd) y₁ *
      conditionalSnd ((prodPMF μ n₁).map Prod.swap) y₁ x₁ = prodPMF μ n₁ (x₁, y₁) := by
    have hm := marginal_mul_conditionalSnd ((prodPMF μ n₁).map Prod.swap) y₁ x₁
    have hf : (((prodPMF μ n₁).map Prod.swap).map Prod.fst) = (prodPMF μ n₁).map Prod.snd := by
      rw [PMF.map_comp]; rfl
    rw [hf] at hm
    rw [hm]
    exact map_apply_of_injective (prodPMF μ n₁) Prod.swap_injective (x₁, y₁)
  rw [hpub, hprivA]
  calc prodPMF μ n₀ (x₀, y₀) * (π.pubDist pub * ((prodPMF μ n₁).map Prod.snd) y₁) *
        (π.privADist pub ra * conditionalSnd ((prodPMF μ n₁).map Prod.swap) y₁ x₁) *
        π.privBDist pub rb'
      = prodPMF μ n₀ (x₀, y₀) * (((prodPMF μ n₁).map Prod.snd) y₁ *
          conditionalSnd ((prodPMF μ n₁).map Prod.swap) y₁ x₁) *
        π.pubDist pub * π.privADist pub ra * π.privBDist pub rb' := by ring
    _ = prodPMF μ n₀ (x₀, y₀) * prodPMF μ n₁ (x₁, y₁) *
        π.pubDist pub * π.privADist pub ra * π.privBDist pub rb' := by rw [hcond]

/-- `fullLaw` of `decompLast` equals the pushforward of `π.fullLaw` along `equivOutcomeLast`. -/
private theorem fullLaw_decompLast [Fintype X] [Fintype Y] {n n₀ n₁ : ℕ}
    (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y)) :
    (π.decompLast e μ).fullLaw (prodPMF μ n₁) =
      (π.fullLaw (prodPMF μ n)).map (equivOutcomeLast e π μ) := by
  ext ω'
  rw [map_equiv_apply, (π.decompLast e μ).fullLaw_apply]
  rcases ω' with ⟨x₁, y₁, ⟨pub, x₀⟩, ra, ⟨rb, y₀⟩⟩
  let ra' : π.PrivA := ra
  change prodPMF μ n₁ (x₁, y₁) *
      (π.pubDist.bind fun p ↦ ((prodPMF μ n₀).map Prod.fst).map fun x₀' ↦ (p, x₀')) (pub, x₀) *
      π.privADist pub ra' *
      ((π.privBDist pub).bind fun r ↦
        (conditionalSnd (prodPMF μ n₀) x₀).map fun y₀' ↦ (r, y₀')) (rb, y₀) =
    π.fullLaw (prodPMF μ n) (splitCombine e x₀ x₁, splitCombine e y₀ y₁, pub, ra', rb)
  rw [π.fullLaw_apply, prodPMF_split e μ x₀ x₁ y₀ y₁]
  have hpub :
      (π.pubDist.bind fun p ↦ ((prodPMF μ n₀).map Prod.fst).map fun x₀' ↦ (p, x₀')) (pub, x₀) =
      π.pubDist pub * ((prodPMF μ n₀).map Prod.fst) x₀ := by
    rw [PMF.bind_apply, tsum_eq_single pub]
    · rw [map_apply_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h)]
    · intro p hp
      rw [mul_eq_zero]; right
      rw [PMF.map_apply]
      exact tsum_eq_zero_iff.mpr fun _ ↦ by
        rw [ite_eq_right]; intro h; exact hp (congrArg Prod.fst h).symm
  have hprivB :
      ((π.privBDist pub).bind fun r ↦
        (conditionalSnd (prodPMF μ n₀) x₀).map fun y₀' ↦ (r, y₀')) (rb, y₀) =
      π.privBDist pub rb * conditionalSnd (prodPMF μ n₀) x₀ y₀ := by
    rw [PMF.bind_apply, tsum_eq_single rb]
    · rw [map_apply_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h)]
    · intro r hr
      rw [mul_eq_zero]; right
      rw [PMF.map_apply]
      exact tsum_eq_zero_iff.mpr fun _ ↦ by
        rw [ite_eq_right]; intro h; exact hr (congrArg Prod.fst h).symm
  have hcond : ((prodPMF μ n₀).map Prod.fst) x₀ * conditionalSnd (prodPMF μ n₀) x₀ y₀ =
      prodPMF μ n₀ (x₀, y₀) := marginal_mul_conditionalSnd (prodPMF μ n₀) x₀ y₀
  rw [hpub, hprivB]
  calc prodPMF μ n₁ (x₁, y₁) * (π.pubDist pub * ((prodPMF μ n₀).map Prod.fst) x₀) *
        π.privADist pub ra' * (π.privBDist pub rb * conditionalSnd (prodPMF μ n₀) x₀ y₀)
      = (((prodPMF μ n₀).map Prod.fst) x₀ * conditionalSnd (prodPMF μ n₀) x₀ y₀) *
        prodPMF μ n₁ (x₁, y₁) * π.pubDist pub * π.privADist pub ra' * π.privBDist pub rb := by ring
    _ = prodPMF μ n₀ (x₀, y₀) * prodPMF μ n₁ (x₁, y₁) *
        π.pubDist pub * π.privADist pub ra' * π.privBDist pub rb := by rw [hcond]

/-- Transcript of `decompInit` on `equivOutcomeInit ω` when Alice speaks in the final round. -/
private theorem transcriptOf_decompInit [Fintype X] [Fintype Y] [Fintype A] {n n₀ n₁ : ℕ}
    {γ : Type} [Fintype γ] [Nonempty γ] (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y))
    (msg : π.Transcript → π.Pub → (Fin n₀ → X) → (Fin n₁ → Y) → A → γ)
    (hlast : π.AliceSpeaksLast) (ω : π.Outcome) :
    (π.decompInit e μ msg).transcriptOf (equivOutcomeInit e π μ msg ω) =
      π.packLastTranscript (A → γ) (π.transcriptOf ω)
        (fun a ↦ msg (π.transcriptOf ω) ω.2.2.1 (projLeft e ω.1) (projRight e ω.2.1) a) := by
  let z : A → γ := fun a ↦ msg (π.transcriptOf ω) ω.2.2.1 (projLeft e ω.1) (projRight e ω.2.1) a
  have hx : splitCombine e (projLeft e ω.1) (projRight e ω.1) = ω.1 := (splitEquiv e).left_inv ω.1
  have hy : splitCombine e (projLeft e ω.2.1) (projRight e ω.2.1) = ω.2.1 :=
    (splitEquiv e).left_inv ω.2.1
  have h := (π.transcript_eq_iff ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2
    (π.transcriptOf ω)).mp rfl
  refine ((π.decompInit e μ msg).transcript_eq_iff _ _ _ _ _ _).mpr
    ⟨fun t hsp ↦ ?_, fun t hsp ↦ ?_⟩
  · dsimp only [decompInit, equivOutcomeInit, Equiv.coe_fn_mk] at hsp ⊢
    have hsp' : π.speaker t ω.2.2.1 (fun s _ ↦ π.transcriptOf ω s) = true := by
      convert hsp using 2
      funext s hs
      exact (π.extrLastPrev_packLastTranscript (A → γ) (π.transcriptOf ω) z t s hs).symm
    have hmlast : π.sendA t
        (π.extrLastPrev (A → γ) t fun s _ ↦ π.packLastTranscript (A → γ) (π.transcriptOf ω) z s)
        (splitCombine e (projLeft e ω.1) (projRight e ω.1)) ω.2.2.1 ω.2.2.2.1 =
        π.transcriptOf ω t := by
      convert h.1 t hsp'
      exact π.extrLastPrev_packLastTranscript (A → γ) (π.transcriptOf ω) z t _ _
    by_cases ht : t.val = π.rounds - 1
    · have hsnoc : π.snocLastTranscript (A → γ) t ht
          (fun s _ ↦ π.packLastTranscript (A → γ) (π.transcriptOf ω) z s)
          (π.sendA t (π.extrLastPrev (A → γ) t
              fun s _ ↦ π.packLastTranscript (A → γ) (π.transcriptOf ω) z s)
            (splitCombine e (projLeft e ω.1) (projRight e ω.1)) ω.2.2.1 ω.2.2.2.1) =
          π.transcriptOf ω := by
        rw [hmlast]
        exact π.snocLastTranscript_packLastTranscript (A → γ) (π.transcriptOf ω) z t ht
      change (if h : t.val = π.rounds - 1 then
          cast (by simp [lastMsg, h])
            (π.sendA t (π.extrLastPrev (A → γ) t
                fun s _ ↦ π.packLastTranscript (A → γ) (π.transcriptOf ω) z s)
              (splitCombine e (projLeft e ω.1) (projRight e ω.1)) ω.2.2.1 ω.2.2.2.1,
             fun a ↦ msg (π.snocLastTranscript (A → γ) t h
                (fun s _ ↦ π.packLastTranscript (A → γ) (π.transcriptOf ω) z s)
                (π.sendA t (π.extrLastPrev (A → γ) t
                    fun s _ ↦ π.packLastTranscript (A → γ) (π.transcriptOf ω) z s)
                  (splitCombine e (projLeft e ω.1) (projRight e ω.1)) ω.2.2.1 ω.2.2.2.1))
                ω.2.2.1 (projLeft e ω.1) (projRight e ω.2.1) a)
        else _) = π.packLastTranscript (A → γ) (π.transcriptOf ω) z t
      rw [dite_eq_left ht]
      simp only [packLastTranscript, ht, ↓reduceDIte]
      congr 1
      exact Prod.ext hmlast (funext fun a ↦ congrArg (fun m ↦ msg m _ _ _ a) hsnoc)
    · simp only [packLastTranscript, ht, ↓reduceDIte]
      congr 1
  · dsimp only [decompInit, equivOutcomeInit, Equiv.coe_fn_mk] at hsp ⊢
    have hsp' : π.speaker t ω.2.2.1 (fun s _ ↦ π.transcriptOf ω s) = false := by
      convert hsp using 2
      funext s hs
      exact (π.extrLastPrev_packLastTranscript (A → γ) (π.transcriptOf ω) z t s hs).symm
    by_cases ht : t.val = π.rounds - 1
    · obtain rfl : t = ⟨π.rounds - 1, Nat.sub_lt hlast.1 Nat.zero_lt_one⟩ := Fin.ext ht
      exact Bool.noConfusion ((hlast.2 ω.2.2.1 (fun s _ ↦ π.transcriptOf ω s)).symm.trans hsp')
    · simp only [packLastTranscript, ht, ↓reduceDIte]
      congr 1
      convert h.2 t hsp'
      exact π.extrLastPrev_packLastTranscript (A → γ) (π.transcriptOf ω) z t _ _

/-- Output of `decompInit` on `equivOutcomeInit ω` equals `π.outOf ω`. -/
private theorem outOf_decompInit [Fintype X] [Fintype Y] [Fintype A] {n n₀ n₁ : ℕ} {γ : Type}
    [Fintype γ] [Nonempty γ] (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y))
    (msg : π.Transcript → π.Pub → (Fin n₀ → X) → (Fin n₁ → Y) → A → γ)
    (hlast : π.AliceSpeaksLast) (ω : π.Outcome) :
    (π.decompInit e μ msg).outOf (equivOutcomeInit e π μ msg ω) = π.outOf ω := by
  rw [outOf_eq, outOf_eq, transcriptOf_decompInit e π μ msg hlast ω]
  change π.out (π.stripLastTranscript (A → γ) (π.packLastTranscript (A → γ) (π.transcriptOf ω) _))
    (splitCombine e (projLeft e ω.2.1) (projRight e ω.2.1)) ω.2.2.1 ω.2.2.2.2 = _
  rw [π.stripLastTranscript_packLastTranscript]
  exact congrArg (fun y ↦ π.out (π.transcriptOf ω) y ω.2.2.1 ω.2.2.2.2)
    ((splitEquiv e).left_inv ω.2.1)

/-- Transcript of `decompLast` on `equivOutcomeLast ω` equals `π.transcriptOf ω`. -/
private theorem transcriptOf_decompLast [Fintype X] [Fintype Y] {n n₀ n₁ : ℕ}
    (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y)) (ω : π.Outcome) :
    (π.decompLast e μ).transcriptOf (equivOutcomeLast e π μ ω) = π.transcriptOf ω := by
  have hx : splitCombine e (projLeft e ω.1) (projRight e ω.1) = ω.1 := (splitEquiv e).left_inv ω.1
  have hy : splitCombine e (projLeft e ω.2.1) (projRight e ω.2.1) = ω.2.1 :=
    (splitEquiv e).left_inv ω.2.1
  have h := (π.transcript_eq_iff ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2
    (π.transcriptOf ω)).mp rfl
  refine ((π.decompLast e μ).transcript_eq_iff _ _ _ _ _ _).mpr
    ⟨fun t hsp ↦ ?_, fun t hsp ↦ ?_⟩
  · change π.sendA t (fun s _ ↦ π.transcriptOf ω s)
      (splitCombine e (projLeft e ω.1) (projRight e ω.1)) ω.2.2.1 ω.2.2.2.1 = π.transcriptOf ω t
    rw [hx]; exact h.1 t hsp
  · change π.sendB t (fun s _ ↦ π.transcriptOf ω s)
      (splitCombine e (projLeft e ω.2.1) (projRight e ω.2.1)) ω.2.2.1 ω.2.2.2.2 = π.transcriptOf ω t
    rw [hy]; exact h.2 t hsp

/-- Output of `decompLast` on `equivOutcomeLast ω` equals `π.outOf ω`. -/
private theorem outOf_decompLast [Fintype X] [Fintype Y] {n n₀ n₁ : ℕ}
    (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y)) (ω : π.Outcome) :
    (π.decompLast e μ).outOf (equivOutcomeLast e π μ ω) = π.outOf ω := by
  rw [outOf_eq, outOf_eq, transcriptOf_decompLast e π μ ω]
  change π.out (π.transcriptOf ω) (splitCombine e (projLeft e ω.2.1) (projRight e ω.2.1))
    ω.2.2.1 ω.2.2.2.2 = _
  exact congrArg (fun y ↦ π.out (π.transcriptOf ω) y ω.2.2.1 ω.2.2.2.2)
    ((splitEquiv e).left_inv ω.2.1)

/-- `obsVarRound` of `decompInit` pushed back to `π.fullLaw (prodPMF μ n)`. -/
private theorem obsVarRound_decompInit_le [Fintype X] [Fintype Y] [Fintype A] {n n₀ n₁ : ℕ}
    {γ : Type} [Fintype γ] [Nonempty γ] (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y))
    (msg : π.Transcript → π.Pub → (Fin n₀ → X) → (Fin n₁ → Y) → A → γ)
    (hlast : π.AliceSpeaksLast) (g : (Fin n₀ → X) → (Fin n₀ → Y) → ℝ) :
    (π.decompInit e μ msg).obsVarRound (prodPMF μ n₀) g ≤
      condVarMap (π.fullLaw (prodPMF μ n))
        (fun ω ↦ ((π.transcriptOf ω, ω.2.2.1, π.outOf ω, projRight e ω.2.1),
          msg (π.transcriptOf ω) ω.2.2.1 (projLeft e ω.1) (projRight e ω.2.1) (π.outOf ω)))
        (fun ω ↦ g (projLeft e ω.1) (projLeft e ω.2.1)) := by
  classical
  rw [obsVarRound_eq_condVarMap, fullLaw_decompInit, condVarMap_map]
  set ν := π.fullLaw (prodPMF μ n)
  let Z : π.Outcome → (A → γ) :=
    fun ω a ↦ msg (π.transcriptOf ω) ω.2.2.1 (projLeft e ω.1) (projRight e ω.2.1) a
  let emb : ((π.Transcript × π.Pub × A × (Fin n₁ → Y)) × (A → γ)) →
      (π.decompInit e μ msg).Transcript × (π.Pub × (Fin n₁ → Y)) × A :=
    fun t ↦ (π.packLastTranscript (A → γ) t.1.1 t.2, (t.1.2.1, t.1.2.2.2), t.1.2.2.1)
  have hemb : Function.Injective emb := fun p₁ p₂ h ↦ by
    have hm : π.packLastTranscript (A → γ) p₁.1.1 p₁.2 =
        π.packLastTranscript (A → γ) p₂.1.1 p₂.2 := congrArg Prod.fst h
    have hp := Prod.mk.inj (π.packLastTranscript_injective (A → γ) hlast.1
      (a₁ := (p₁.1.1, p₁.2)) (a₂ := (p₂.1.1, p₂.2)) hm)
    exact Prod.ext
      (Prod.ext hp.1
        (Prod.ext (congrArg (fun t ↦ t.2.1.1) h)
          (Prod.ext (congrArg (fun t ↦ t.2.2) h) (congrArg (fun t ↦ t.2.1.2) h))))
      hp.2
  have h1 : condVarMap ν
      (fun ω ↦ ((π.decompInit e μ msg).transcriptOf (equivOutcomeInit e π μ msg ω),
        (equivOutcomeInit e π μ msg ω).2.2.1,
        (π.decompInit e μ msg).outOf (equivOutcomeInit e π μ msg ω)))
      (fun ω ↦ g (projLeft e ω.1) (projLeft e ω.2.1)) =
      condVarMap ν
        (fun ω ↦ ((π.transcriptOf ω, ω.2.2.1, π.outOf ω, projRight e ω.2.1), Z ω))
        (fun ω ↦ g (projLeft e ω.1) (projLeft e ω.2.1)) := by
    refine (condVarMap_congr_obs ν _ _ emb hemb (fun ω _ ↦ ?_) _).symm
    exact Prod.ext (transcriptOf_decompInit e π μ msg hlast ω)
      (Prod.ext rfl (outOf_decompInit e π μ msg hlast ω))
  change condVarMap ν
      (fun ω ↦ ((π.decompInit e μ msg).transcriptOf (equivOutcomeInit e π μ msg ω),
        (equivOutcomeInit e π μ msg ω).2.2.1,
        (π.decompInit e μ msg).outOf (equivOutcomeInit e π μ msg ω)))
      (fun ω ↦ g (projLeft e ω.1) (projLeft e ω.2.1)) ≤ _
  rw [h1]
  exact condVarMap_le_of_comp ν _ _
    (fun t : (π.Transcript × π.Pub × A × (Fin n₁ → Y)) × (A → γ) ↦ (t.1, t.2 t.1.2.2.1))
    (fun _ _ ↦ rfl) _

/-- `bobVarRound` of `decompLast` pushed back to `π.fullLaw (prodPMF μ n)`. -/
private theorem bobVarRound_decompLast_eq [Fintype X] [Fintype Y] [Fintype A] {n n₀ n₁ : ℕ}
    (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y))
    (g : (Fin n₁ → X) → (Fin n₁ → Y) → ℝ) :
    (π.decompLast e μ).bobVarRound (prodPMF μ n₁) g =
      condVarMap (π.fullLaw (prodPMF μ n))
        (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, π.outOf ω, projLeft e ω.1, projRight e ω.2.1))
        (fun ω ↦ g (projRight e ω.1) (projRight e ω.2.1)) := by
  rw [bobVarRound_eq_condVarMap, fullLaw_decompLast, condVarMap_map]
  let emb : (π.Transcript × π.Pub × A × (Fin n₀ → X) × (Fin n₁ → Y)) →
      (π.decompLast e μ).Transcript × (π.Pub × (Fin n₀ → X)) × A × (Fin n₁ → Y) :=
    fun t ↦ (t.1, (t.2.1, t.2.2.2.1), t.2.2.1, t.2.2.2.2)
  have hemb : Function.Injective emb := by
    rintro ⟨m₁, pub₁, a₁, x₁, y₁⟩ ⟨m₂, pub₂, a₂, x₂, y₂⟩ h
    simp only [emb] at h
    rcases h with ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩; rfl
  change condVarMap (π.fullLaw (prodPMF μ n)) _
    (fun ω ↦ g (projRight e ω.1) (projRight e ω.2.1)) = _
  refine (condVarMap_congr_obs (π.fullLaw (prodPMF μ n)) _ _ emb hemb (fun ω _ ↦ ?_) _).symm
  exact Prod.ext (transcriptOf_decompLast e π μ ω)
    (Prod.ext rfl (Prod.ext (outOf_decompLast e π μ ω) rfl))

end CommProtocol

/-! ### Claims 5.1–5.2, Lemma 5.3, Lemma 3.6, Theorem 1.2, and Corollary 1.4 -/

section DirectSumRoundProof

open CommProtocol

variable {X Y A : Type}

/-- **Claim 5.1 (`clm:decomp_IC_1way`, `5-variance-1way.tex:91-93`)**: round-preserving information
cost decomposition with additive loss `2 |A| log₂ |γ|` (only `decompInit` sends an extra message
of type `A → γ`, and `decompLast` sends none). -/
theorem infoCost_decompInit_add_decompLast_le [Fintype X] [Fintype Y] [Fintype A]
    {n n₀ n₁ : ℕ} {γ : Type} [Fintype γ] [Nonempty γ] (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y))
    (msg : π.Transcript → π.Pub → (Fin n₀ → X) → (Fin n₁ → Y) → A → γ)
    (hlast : π.AliceSpeaksLast) :
    (π.decompInit e μ msg).infoCost (prodPMF μ n₀) +
        (π.decompLast e μ).infoCost (prodPMF μ n₁) ≤
      π.infoCost (prodPMF μ n) + 2 * (Fintype.card A : ℝ) * Real.logb 2 (Fintype.card γ) := by
  classical
  set ν := π.fullLaw (prodPMF μ n)
  let X₀ : π.Outcome → (Fin n₀ → X) := fun ω ↦ projLeft e ω.1
  let X₁ : π.Outcome → (Fin n₁ → X) := fun ω ↦ projRight e ω.1
  let Y₀ : π.Outcome → (Fin n₀ → Y) := fun ω ↦ projLeft e ω.2.1
  let Y₁ : π.Outcome → (Fin n₁ → Y) := fun ω ↦ projRight e ω.2.1
  let R : π.Outcome → π.Pub := fun ω ↦ ω.2.2.1
  let M : π.Outcome → π.Transcript := π.transcriptOf
  let Z : π.Outcome → (A → γ) := fun ω a ↦ msg (M ω) (R ω) (X₀ ω) (Y₁ ω) a
  have hrect_raw := rectangle_condMutualInfo_obs (e.trans (Equiv.sumComm _ _)) π μ
  have hrect : condMutualInfo (ν.map fun ω ↦ (((X₀ ω, R ω, Y₁ ω), M ω), X₁ ω, Y₀ ω)) = 0 := by
    have hre := condMutualInfo_map_congr_cond ν X₁ Y₀
      (C := fun ω ↦ (M ω, R ω, X₀ ω, Y₁ ω)) (C' := fun ω ↦ ((X₀ ω, R ω, Y₁ ω), M ω))
      (e := fun t ↦ ((t.2.2.1, t.2.1, t.2.2.2), t.1)) (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
    exact hre.trans hrect_raw
  have hprior : condMutualInfo (ν.map fun ω ↦ ((X₀ ω, R ω, Y₁ ω), X₁ ω, Y₀ ω)) = 0 :=
    condMutualInfo_rightX_leftY_eq_zero e π μ
  have hcard : Real.logb 2 (Fintype.card (A → γ) : ℝ) =
      (Fintype.card A : ℝ) * Real.logb 2 (Fintype.card γ) := by
    rw [Fintype.card_fun, Nat.cast_pow, Real.logb_pow]
  have hIC0 : (π.decompInit e μ msg).infoCost (prodPMF μ n₀) ≤
      condMutualInfo (ν.map fun ω ↦ ((Y₀ ω, R ω, Y₁ ω), X₀ ω, M ω)) +
        condMutualInfo (ν.map fun ω ↦ ((X₀ ω, R ω, Y₁ ω), Y₀ ω, M ω)) +
        2 * (Fintype.card A : ℝ) * Real.logb 2 (Fintype.card γ) := by
    rw [infoCost, fullLaw_decompInit, PMF.map_comp, PMF.map_comp]
    let tr₀ : π.Outcome → (π.decompInit e μ msg).Transcript :=
      fun ω ↦ (π.decompInit e μ msg).transcriptOf (equivOutcomeInit e π μ msg ω)
    have hA : condMutualInfo (ν.map fun ω ↦ ((Y₀ ω, R ω, Y₁ ω), X₀ ω, tr₀ ω)) ≤
        condMutualInfo (ν.map fun ω ↦ ((Y₀ ω, R ω, Y₁ ω), X₀ ω, M ω)) +
          Real.logb 2 (Fintype.card (A → γ)) := by
      rw [condMutualInfo_map_congr ν (fun ω ↦ (Y₀ ω, R ω, Y₁ ω)) X₀
        (π.packLastTranscript_injective (A → γ) hlast.1) (T := fun ω ↦ (M ω, Z ω)) (T' := tr₀)
        (fun ω _ ↦ transcriptOf_decompInit e π μ msg hlast ω), condMutualInfo_map_pair_right]
      linarith [condMutualInfo_map_le_logb_card ν (fun ω ↦ ((Y₀ ω, R ω, Y₁ ω), M ω)) X₀ Z]
    have hB : condMutualInfo (ν.map fun ω ↦ ((X₀ ω, R ω, Y₁ ω), Y₀ ω, tr₀ ω)) ≤
        condMutualInfo (ν.map fun ω ↦ ((X₀ ω, R ω, Y₁ ω), Y₀ ω, M ω)) +
          Real.logb 2 (Fintype.card (A → γ)) := by
      rw [condMutualInfo_map_congr ν (fun ω ↦ (X₀ ω, R ω, Y₁ ω)) Y₀
        (π.packLastTranscript_injective (A → γ) hlast.1) (T := fun ω ↦ (M ω, Z ω)) (T' := tr₀)
        (fun ω _ ↦ transcriptOf_decompInit e π μ msg hlast ω), condMutualInfo_map_pair_right]
      linarith [condMutualInfo_map_le_logb_card ν (fun ω ↦ ((X₀ ω, R ω, Y₁ ω), M ω)) Y₀ Z]
    change condMutualInfo (ν.map fun ω ↦ ((Y₀ ω, R ω, Y₁ ω), X₀ ω, tr₀ ω)) +
        condMutualInfo (ν.map fun ω ↦ ((X₀ ω, R ω, Y₁ ω), Y₀ ω, tr₀ ω)) ≤ _
    linarith
  have hIC1 : (π.decompLast e μ).infoCost (prodPMF μ n₁) =
      condMutualInfo (ν.map fun ω ↦ ((Y₁ ω, R ω, X₀ ω), X₁ ω, M ω)) +
        condMutualInfo (ν.map fun ω ↦ ((X₁ ω, R ω, X₀ ω), Y₁ ω, M ω)) := by
    rw [infoCost, fullLaw_decompLast, PMF.map_comp, PMF.map_comp]
    let tr₁ : π.Outcome → (π.decompLast e μ).Transcript :=
      fun ω ↦ (π.decompLast e μ).transcriptOf (equivOutcomeLast e π μ ω)
    change condMutualInfo (ν.map fun ω ↦ ((Y₁ ω, R ω, X₀ ω), X₁ ω, tr₁ ω)) +
        condMutualInfo (ν.map fun ω ↦ ((X₁ ω, R ω, X₀ ω), Y₁ ω, tr₁ ω)) = _
    congr 1
    · exact condMutualInfo_map_congr ν (fun ω ↦ (Y₁ ω, R ω, X₀ ω)) X₁ Function.injective_id
        (T := M) (T' := tr₁) (fun ω _ ↦ transcriptOf_decompLast e π μ ω)
    · exact condMutualInfo_map_congr ν (fun ω ↦ (X₁ ω, R ω, X₀ ω)) Y₁ Function.injective_id
        (T := M) (T' := tr₁) (fun ω _ ↦ transcriptOf_decompLast e π μ ω)
  have hA_eq : condMutualInfo (ν.map fun ω ↦ ((X₀ ω, R ω, Y₁ ω), Y₀ ω, M ω)) =
      condMutualInfo (ν.map fun ω ↦ (((ω.1, R ω), Y₁ ω), Y₀ ω, M ω)) := by
    rw [condMutualInfo_map_symm ν _ Y₀ M,
      condMutualInfo_eq_of_zero_zero ν (fun ω ↦ (X₀ ω, R ω, Y₁ ω)) X₁ M Y₀ hprior hrect,
      condMutualInfo_map_symm ν _ M Y₀]
    refine condMutualInfo_map_congr_cond ν Y₀ M
      (C := fun ω ↦ ((ω.1, R ω), Y₁ ω)) (C' := fun ω ↦ ((X₀ ω, R ω, Y₁ ω), X₁ ω))
      (e := fun t : ((Fin n → X) × π.Pub) × (Fin n₁ → Y) ↦
        ((projLeft e t.1.1, t.1.2, t.2), projRight e t.1.1)) ?_ (fun _ _ ↦ rfl)
    rintro ⟨⟨x₁, r₁⟩, y₁⟩ ⟨⟨x₂, r₂⟩, y₂⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨⟨hx₀, rfl, rfl⟩, hx₁⟩
    exact Prod.ext (Prod.ext ((splitEquiv e).injective (Prod.ext hx₀ hx₁)) rfl) rfl
  have hB_eq : condMutualInfo (ν.map fun ω ↦ ((Y₁ ω, R ω, X₀ ω), X₁ ω, M ω)) =
      condMutualInfo (ν.map fun ω ↦ (((ω.2.1, R ω), X₀ ω), X₁ ω, M ω)) := by
    have hre0 : condMutualInfo (ν.map fun ω ↦ ((Y₁ ω, R ω, X₀ ω), X₁ ω, M ω)) =
        condMutualInfo (ν.map fun ω ↦ ((X₀ ω, R ω, Y₁ ω), X₁ ω, M ω)) :=
      condMutualInfo_map_congr_cond ν X₁ M
        (C := fun ω ↦ (X₀ ω, R ω, Y₁ ω)) (C' := fun ω ↦ (Y₁ ω, R ω, X₀ ω))
        (e := fun t : (Fin n₀ → X) × π.Pub × (Fin n₁ → Y) ↦ (t.2.2, t.2.1, t.1))
        (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
    have hprior' : condMutualInfo (ν.map fun ω ↦ ((X₀ ω, R ω, Y₁ ω), Y₀ ω, X₁ ω)) = 0 :=
      (condMutualInfo_map_symm _ _ _ _).trans hprior
    have hrect' : condMutualInfo (ν.map fun ω ↦ (((X₀ ω, R ω, Y₁ ω), M ω), Y₀ ω, X₁ ω)) = 0 :=
      (condMutualInfo_map_symm _ _ _ _).trans hrect
    rw [hre0, condMutualInfo_map_symm ν _ X₁ M,
      condMutualInfo_eq_of_zero_zero ν (fun ω ↦ (X₀ ω, R ω, Y₁ ω)) Y₀ M X₁ hprior' hrect',
      condMutualInfo_map_symm ν _ M X₁]
    refine condMutualInfo_map_congr_cond ν X₁ M
      (C := fun ω ↦ ((ω.2.1, R ω), X₀ ω)) (C' := fun ω ↦ ((X₀ ω, R ω, Y₁ ω), Y₀ ω))
      (e := fun t : ((Fin n → Y) × π.Pub) × (Fin n₀ → X) ↦
        ((t.2, t.1.2, projRight e t.1.1), projLeft e t.1.1)) ?_ (fun _ _ ↦ rfl)
    rintro ⟨⟨y₁, r₁⟩, x₁⟩ ⟨⟨y₂, r₂⟩, x₂⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl, hy₁⟩, hy₀⟩
    exact Prod.ext (Prod.ext ((splitEquiv e).injective (Prod.ext hy₀ hy₁)) rfl) rfl
  have hXsum : condMutualInfo (ν.map fun ω ↦ ((Y₀ ω, R ω, Y₁ ω), X₀ ω, M ω)) +
        condMutualInfo (ν.map fun ω ↦ (((ω.2.1, R ω), X₀ ω), X₁ ω, M ω)) =
      condMutualInfo (ν.map fun ω ↦ ((ω.2.1, R ω), ω.1, M ω)) := by
    have hreY : condMutualInfo (ν.map fun ω ↦ ((Y₀ ω, R ω, Y₁ ω), X₀ ω, M ω)) =
        condMutualInfo (ν.map fun ω ↦ ((ω.2.1, R ω), X₀ ω, M ω)) := by
      refine condMutualInfo_map_congr_cond ν X₀ M
        (C := fun ω ↦ (ω.2.1, R ω)) (C' := fun ω ↦ (Y₀ ω, R ω, Y₁ ω))
        (e := fun t : (Fin n → Y) × π.Pub ↦ (projLeft e t.1, t.2, projRight e t.1)) ?_
        (fun _ _ ↦ rfl)
      rintro ⟨y₁, r₁⟩ ⟨y₂, r₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext ((splitEquiv e).injective (Prod.ext h.1 h.2.2)) h.2.1
    rw [hreY, condMutualInfo_map_symm ν _ X₀ M, condMutualInfo_map_symm ν _ X₁ M,
      ← condMutualInfo_map_pair_right ν (fun ω ↦ (ω.2.1, R ω)) M X₀ X₁,
      condMutualInfo_map_congr ν (fun ω ↦ (ω.2.1, R ω)) M (splitEquiv e).injective
        (T := fun ω ↦ ω.1) (T' := fun ω ↦ (X₀ ω, X₁ ω)) (fun _ _ ↦ rfl),
      condMutualInfo_map_symm]
  have hYsum : condMutualInfo (ν.map fun ω ↦ ((X₁ ω, R ω, X₀ ω), Y₁ ω, M ω)) +
        condMutualInfo (ν.map fun ω ↦ (((ω.1, R ω), Y₁ ω), Y₀ ω, M ω)) =
      condMutualInfo (ν.map fun ω ↦ ((ω.1, R ω), ω.2.1, M ω)) := by
    have hreX : condMutualInfo (ν.map fun ω ↦ ((X₁ ω, R ω, X₀ ω), Y₁ ω, M ω)) =
        condMutualInfo (ν.map fun ω ↦ ((ω.1, R ω), Y₁ ω, M ω)) := by
      refine condMutualInfo_map_congr_cond ν Y₁ M
        (C := fun ω ↦ (ω.1, R ω)) (C' := fun ω ↦ (X₁ ω, R ω, X₀ ω))
        (e := fun t : (Fin n → X) × π.Pub ↦ (projRight e t.1, t.2, projLeft e t.1)) ?_
        (fun _ _ ↦ rfl)
      rintro ⟨x₁, r₁⟩ ⟨x₂, r₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext ((splitEquiv e).injective (Prod.ext h.2.2 h.1)) h.2.1
    have hsw : Function.Injective (fun y : Fin n → Y ↦ (projRight e y, projLeft e y)) :=
      Prod.swap_injective.comp (splitEquiv e).injective
    rw [hreX, condMutualInfo_map_symm ν _ Y₁ M, condMutualInfo_map_symm ν _ Y₀ M,
      ← condMutualInfo_map_pair_right ν (fun ω ↦ (ω.1, R ω)) M Y₁ Y₀,
      condMutualInfo_map_congr ν (fun ω ↦ (ω.1, R ω)) M hsw
        (T := fun ω ↦ ω.2.1) (T' := fun ω ↦ (Y₁ ω, Y₀ ω)) (fun _ _ ↦ rfl),
      condMutualInfo_map_symm]
  have hpi : π.infoCost (prodPMF μ n) =
      condMutualInfo (ν.map fun ω ↦ ((ω.2.1, R ω), ω.1, M ω)) +
        condMutualInfo (ν.map fun ω ↦ ((ω.1, R ω), ω.2.1, M ω)) := rfl
  linarith

/-- Core variance superadditivity for bounded-round protocols under the rectangle property:
`E[Var[g₀(X₀, Y₀) | M R A X₀ Y₁]] + E[Var[g₁(X₁, Y₁) | M R A X₀ Y₁]] ≤ Φ_obs^Rd(π @ (g₀ + g₁))`. -/
theorem condVarMap_split_add_le_obsVarRound [Fintype X] [Fintype Y] [Fintype A] {n n₀ n₁ : ℕ}
    (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y)) (g : X → Y → ℝ) :
    condVarMap (π.fullLaw (prodPMF μ n))
        (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, π.outOf ω, projLeft e ω.1, projRight e ω.2.1))
        (fun ω ↦ sumFoldReal g (projLeft e ω.1) (projLeft e ω.2.1)) +
      condVarMap (π.fullLaw (prodPMF μ n))
        (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, π.outOf ω, projLeft e ω.1, projRight e ω.2.1))
        (fun ω ↦ sumFoldReal g (projRight e ω.1) (projRight e ω.2.1)) ≤
      π.obsVarRound (prodPMF μ n) (sumFoldReal g) := by
  set ν := π.fullLaw (prodPMF μ n)
  obtain ⟨F, G, hFG⟩ := rectangle_factorization_round (e.trans (Equiv.sumComm _ _)) π μ
  have hadd := condVarMap_add_of_condIndep ν
    (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, π.outOf ω, projLeft e ω.1, projRight e ω.2.1))
    (fun ω ↦ projRight e ω.1) (fun ω ↦ projLeft e ω.2.1) F G hFG
    (fun c x₁ ↦ sumFoldReal g x₁ c.2.2.2.2) (fun c y₀ ↦ sumFoldReal g c.2.2.2.1 y₀)
  have hsum : condVarMap ν
      (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, π.outOf ω, projLeft e ω.1, projRight e ω.2.1))
      (fun ω ↦ sumFoldReal g (projLeft e ω.1) (projLeft e ω.2.1)) +
      condVarMap ν
      (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, π.outOf ω, projLeft e ω.1, projRight e ω.2.1))
      (fun ω ↦ sumFoldReal g (projRight e ω.1) (projRight e ω.2.1)) =
      condVarMap ν
      (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, π.outOf ω, projLeft e ω.1, projRight e ω.2.1))
      (fun ω ↦ sumFoldReal g ω.1 ω.2.1) := by
    dsimp only at hadd
    rw [add_comm, ← hadd]
    exact condVarMap_congr_fun ν _ (fun ω _ ↦ by rw [sumFoldReal_split e g ω.1 ω.2.1]; ring)
  rw [hsum, obsVarRound]
  exact condVarMap_le_of_comp ν _ (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, π.outOf ω))
    (fun t ↦ (t.1, t.2.1, t.2.2.1)) (fun _ _ ↦ rfl) _

/-- **Claim 5.2 (`clm:decomp_var_oneway`, `5-variance-1way.tex:99-101`)**: round-preserving variance
decomposition when Alice sends exact conditional expectations `Z_n^a` for all `a ∈ A`. -/
theorem obsVarRound_decompInit_add_bobVarRound_decompLast_le [Fintype X] [Fintype Y] [Fintype A]
    {n n₀ n₁ : ℕ} {γ : Type} [Fintype γ] [Nonempty γ] (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y)) (g : X → Y → ℝ)
    (msg : π.Transcript → π.Pub → (Fin n₀ → X) → (Fin n₁ → Y) → A → γ)
    (hlast : π.AliceSpeaksLast)
    (decode : (π.Transcript × π.Pub × A × (Fin n₁ → Y)) → γ → ℝ)
    (hdec : ∀ (c : π.Transcript × π.Pub × A × (Fin n₁ → Y)) (x₀ : Fin n₀ → X),
      (c, x₀) ∈ ((π.fullLaw (prodPMF μ n)).map fun ω ↦
        ((π.transcriptOf ω, ω.2.2.1, π.outOf ω, projRight e ω.2.1), projLeft e ω.1)).support →
      pmfExpect (conditionalSnd ((π.fullLaw (prodPMF μ n)).map fun ω ↦
        (((π.transcriptOf ω, ω.2.2.1, π.outOf ω, projRight e ω.2.1), projLeft e ω.1), ω))
          (c, x₀))
        (fun ω ↦ sumFoldReal g (projLeft e ω.1) (projLeft e ω.2.1)) =
      decode c (msg c.1 c.2.1 x₀ c.2.2.2 c.2.2.1)) :
    (π.decompLast e μ).bobVarRound (prodPMF μ n₁) (sumFoldReal g) +
        (π.decompInit e μ msg).obsVarRound (prodPMF μ n₀) (sumFoldReal g) ≤
      π.obsVarRound (prodPMF μ n) (sumFoldReal g) := by
  set ν := π.fullLaw (prodPMF μ n)
  have hv₀ : (π.decompInit e μ msg).obsVarRound (prodPMF μ n₀) (sumFoldReal g) ≤
      condVarMap ν
        (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, π.outOf ω, projLeft e ω.1, projRight e ω.2.1))
        (fun ω ↦ sumFoldReal g (projLeft e ω.1) (projLeft e ω.2.1)) := by
    refine (obsVarRound_decompInit_le e π μ msg hlast (sumFoldReal g)).trans (le_of_eq ?_)
    rw [condVarMap_eq_of_expect_factored ν
      (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, π.outOf ω, projRight e ω.2.1))
      (fun ω ↦ projLeft e ω.1) (fun c x₀ ↦ msg c.1 c.2.1 x₀ c.2.2.2 c.2.2.1) decode _ hdec]
    exact condVarMap_congr_obs ν _ _
      (fun t : (π.Transcript × π.Pub × A × (Fin n₁ → Y)) × (Fin n₀ → X) ↦
        (t.1.1, t.1.2.1, t.1.2.2.1, t.2, t.1.2.2.2)) (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl) _
  have hv₁ : (π.decompLast e μ).bobVarRound (prodPMF μ n₁) (sumFoldReal g) =
      condVarMap ν
        (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, π.outOf ω, projLeft e ω.1, projRight e ω.2.1))
        (fun ω ↦ sumFoldReal g (projRight e ω.1) (projRight e ω.2.1)) :=
    bobVarRound_decompLast_eq e π μ (sumFoldReal g)
  have hsplit := condVarMap_split_add_le_obsVarRound e π μ g
  linarith

/-- **Lemma 5.3 (`lem:one_step_one_way`, `5-variance-1way.tex:162-164`)** in full `[-d, d]`-bounded
generality for an arbitrary split `e : Fin n ≃ Fin n₀ ⊕ Fin n₁`, preserving both round count and
`AliceSpeaksLast`. -/
theorem one_step_decomp_round_bounded [Fintype X] [Fintype Y] [Fintype A] {n n₀ n₁ : ℕ}
    (hn : 1 ≤ n) (e : Fin n ≃ Fin n₀ ⊕ Fin n₁)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (hlast : π.AliceSpeaksLast)
    (μ : PMF (X × Y)) {d Δ : ℝ} (hd : 0 < d) (hΔ0 : 0 < Δ) (hΔ1 : Δ < d ^ 2)
    (g : X → Y → ℝ) (hg : ∀ x y, |g x y| ≤ d) :
    ∃ (πInit : CommProtocol (Fin n₀ → X) (Fin n₀ → Y) A)
      (πLast : CommProtocol (Fin n₁ → X) (Fin n₁ → Y) A),
      πInit.rounds = π.rounds ∧ πLast.rounds = π.rounds ∧
      πInit.AliceSpeaksLast ∧ πLast.AliceSpeaksLast ∧
      πLast.infoCost (prodPMF μ n₁) + πInit.infoCost (prodPMF μ n₀) ≤
        π.infoCost (prodPMF μ n) +
          2 * (Fintype.card A : ℝ) * (7 + 2 * Real.logb 2 n + Real.logb 2 (d ^ 2 / Δ)) ∧
      πLast.bobVarRound (prodPMF μ n₁) (sumFoldReal g) +
          πInit.obsVarRound (prodPMF μ n₀) (sumFoldReal g) ≤
        π.obsVarRound (prodPMF μ n) (sumFoldReal g) + Δ / 32 := by
  classical
  set ν := π.fullLaw (prodPMF μ n)
  set B : ℝ := (n : ℝ) * d
  set δ : ℝ := Δ / 32
  have hB : 0 ≤ B := by positivity
  have hδ : 0 < δ := by positivity
  let Z : (π.Transcript × π.Pub × A × (Fin n₁ → Y)) × (Fin n₀ → X) → ℝ := fun cx ↦
    pmfExpect (conditionalSnd (ν.map fun ω ↦
      (((π.transcriptOf ω, ω.2.2.1, π.outOf ω, projRight e ω.2.1), projLeft e ω.1), ω)) cx)
      (fun ω ↦ sumFoldReal g (projLeft e ω.1) (projLeft e ω.2.1))
  let γ := Bool × Fin (roundBucketCount B δ)
  have hne : Nonempty γ := ⟨(false, ⟨0, Nat.succ_pos _⟩)⟩
  let msg : π.Transcript → π.Pub → (Fin n₀ → X) → (Fin n₁ → Y) → A → γ :=
    fun m pub x₀ y₁ a ↦ signRoundSq B δ (Z ((m, pub, a, y₁), x₀))
  refine ⟨π.decompInit e μ msg, π.decompLast e μ, rfl, rfl,
    aliceSpeaksLast_decompInit e π μ msg hlast, aliceSpeaksLast_decompLast e π μ hlast, ?_, ?_⟩
  · have hIC := infoCost_decompInit_add_decompLast_le e π μ msg hlast
    have hcard : (Fintype.card γ : ℝ) ≤ 128 * (n : ℝ) ^ 2 * (d ^ 2 / Δ) := by
      have h1 : (Fintype.card γ : ℝ) = 2 * ((Nat.floor (B ^ 2 / δ) : ℝ) + 1) := by
        exact_mod_cast card_signRoundSq B δ
      have hfl : (Nat.floor (B ^ 2 / δ) : ℝ) ≤ B ^ 2 / δ := Nat.floor_le (by positivity)
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      have hrat : 1 ≤ (n : ℝ) ^ 2 * (d ^ 2 / Δ) := by
        have hdd : 1 ≤ d ^ 2 / Δ := (one_le_div hΔ0).mpr hΔ1.le
        have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        nlinarith
      have hBδ : B ^ 2 / δ = 32 * (n : ℝ) ^ 2 * (d ^ 2 / Δ) := by
        dsimp only [B, δ]; field_simp [hΔ0.ne']
      linarith
    have hcard_pos : (0 : ℝ) < Fintype.card γ := Nat.cast_pos.mpr Fintype.card_pos
    have hlog : Real.logb 2 (Fintype.card γ) ≤
        7 + 2 * Real.logb 2 n + Real.logb 2 (d ^ 2 / Δ) := by
      calc Real.logb 2 (Fintype.card γ)
          ≤ Real.logb 2 (128 * (n : ℝ) ^ 2 * (d ^ 2 / Δ)) :=
            Real.logb_le_logb_of_le one_lt_two hcard_pos hcard
        _ = Real.logb 2 128 + Real.logb 2 ((n : ℝ) ^ 2) + Real.logb 2 (d ^ 2 / Δ) := by
            rw [Real.logb_mul (by positivity) (by positivity),
              Real.logb_mul (by positivity) (by positivity)]
        _ = 7 + 2 * Real.logb 2 n + Real.logb 2 (d ^ 2 / Δ) := by
            have h128 : Real.logb 2 (128 : ℝ) = 7 := by
              rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, Real.logb_pow,
                Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
            rw [h128, Real.logb_pow]; norm_num
    have hmul : 2 * (Fintype.card A : ℝ) * Real.logb 2 (Fintype.card γ) ≤
        2 * (Fintype.card A : ℝ) * (7 + 2 * Real.logb 2 n + Real.logb 2 (d ^ 2 / Δ)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    linarith
  · have hcardE := Fintype.card_congr e
    simp only [Fintype.card_fin, Fintype.card_sum] at hcardE
    have hB₀ : ∀ ω : π.Outcome, |sumFoldReal g (projLeft e ω.1) (projLeft e ω.2.1)| ≤ B :=
      fun ω ↦ (abs_sumFoldReal_le g hg _ _).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hd.le)
    have hv₀ : (π.decompInit e μ msg).obsVarRound (prodPMF μ n₀) (sumFoldReal g) ≤
        condVarMap ν
          (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, π.outOf ω, projLeft e ω.1, projRight e ω.2.1))
          (fun ω ↦ sumFoldReal g (projLeft e ω.1) (projLeft e ω.2.1)) + Δ / 32 := by
      refine (obsVarRound_decompInit_le e π μ msg hlast (sumFoldReal g)).trans ?_
      have hsq := condVarMap_signRoundSq_le ν
        (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, π.outOf ω, projRight e ω.2.1))
        (fun ω ↦ projLeft e ω.1)
        (fun ω ↦ sumFoldReal g (projLeft e ω.1) (projLeft e ω.2.1)) hB hδ hB₀
      refine hsq.trans (le_of_eq ?_)
      congr 1
      exact condVarMap_congr_obs ν _ _
        (fun t : (π.Transcript × π.Pub × A × (Fin n₁ → Y)) × (Fin n₀ → X) ↦
          (t.1.1, t.1.2.1, t.1.2.2.1, t.2, t.1.2.2.2)) (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl) _
    have hv₁ := bobVarRound_decompLast_eq e π μ (sumFoldReal g)
    have hsplit := condVarMap_split_add_le_obsVarRound e π μ g
    dsimp only [ν, δ] at hv₀ ⊢
    linarith

/-- `uncurryOne` preserves `rounds`, `AliceSpeaksLast`, `infoCost`, `obsVarRound`, and
`bobVarRound`. -/
private theorem uncurryOne_preserves_round [Fintype X] [Fintype Y] [Fintype A]
    (π : CommProtocol (Fin 1 → X) (Fin 1 → Y) A) (μ : PMF (X × Y)) (g : X → Y → ℝ) :
    (uncurryOne π).rounds = π.rounds ∧
    (π.AliceSpeaksLast → (uncurryOne π).AliceSpeaksLast) ∧
    (uncurryOne π).infoCost μ = π.infoCost (prodPMF μ 1) ∧
    (uncurryOne π).obsVarRound μ g = π.obsVarRound (prodPMF μ 1) (sumFoldReal g) ∧
    (uncurryOne π).bobVarRound μ g = π.bobVarRound (prodPMF μ 1) (sumFoldReal g) := by
  let eX : X ≃ (Fin 1 → X) := (Equiv.funUnique (Fin 1) X).symm
  let eY : Y ≃ (Fin 1 → Y) := (Equiv.funUnique (Fin 1) Y).symm
  let eO : (uncurryOne π).Outcome ≃ π.Outcome :=
    { toFun := fun ω ↦ (eX ω.1, eY ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2)
      invFun := fun ω ↦ (ω.1 0, ω.2.1 0, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun ω ↦ Prod.ext (funext fun i ↦ by fin_cases i; rfl)
        (Prod.ext (funext fun i ↦ by fin_cases i; rfl) rfl) }
  have hlaw : π.fullLaw (prodPMF μ 1) = ((uncurryOne π).fullLaw μ).map eO := by
    ext ω
    rcases ω with ⟨x, y, pub, ra, rb⟩
    rw [map_equiv_apply, π.fullLaw_apply, (uncurryOne π).fullLaw_apply, prodPMF_apply]
    simp only [Fin.prod_univ_one]; rfl
  have htr : ∀ ω : (uncurryOne π).Outcome,
      π.transcriptOf (eO ω) = (uncurryOne π).transcriptOf ω := fun ω ↦ by
    have h := ((uncurryOne π).transcript_eq_iff ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2
      ((uncurryOne π).transcriptOf ω)).mp rfl
    exact (π.transcript_eq_iff _ _ _ _ _ _).mpr ⟨fun t hsp ↦ h.1 t hsp, fun t hsp ↦ h.2 t hsp⟩
  have hout : ∀ ω : (uncurryOne π).Outcome,
      π.outOf (eO ω) = (uncurryOne π).outOf ω := fun ω ↦ by
    dsimp only [outOf]
    rw [htr ω]; rfl
  refine ⟨rfl, id, ?_, ?_, ?_⟩
  · rw [infoCost, infoCost, hlaw, PMF.map_comp, PMF.map_comp]
    let tr : (uncurryOne π).Outcome → (uncurryOne π).Transcript := fun ω ↦ π.transcriptOf (eO ω)
    set ν₀ := (uncurryOne π).fullLaw μ
    congr 1
    · change condMutualInfo (ν₀.map fun ω ↦
          ((ω.2.1, ω.2.2.1), ω.1, (uncurryOne π).transcriptOf ω)) =
        condMutualInfo (ν₀.map fun ω ↦ ((eY ω.2.1, ω.2.2.1), eX ω.1, tr ω))
      rw [condMutualInfo_map_congr_cond ν₀ (fun ω ↦ eX ω.1) tr
        (C := fun ω ↦ (ω.2.1, ω.2.2.1)) (C' := fun ω ↦ (eY ω.2.1, ω.2.2.1))
        (e := Prod.map eY id) (eY.injective.prodMap Function.injective_id) (fun _ _ ↦ rfl),
        condMutualInfo_map_congr ν₀ _ (fun ω ↦ eX ω.1) Function.injective_id
          (T := (uncurryOne π).transcriptOf) (T' := tr) (fun ω _ ↦ htr ω),
        condMutualInfo_map_symm ν₀ _ (fun ω ↦ eX ω.1),
        condMutualInfo_map_congr ν₀ _ (uncurryOne π).transcriptOf eX.injective
          (T := fun ω ↦ ω.1) (T' := fun ω ↦ eX ω.1) (fun _ _ ↦ rfl), condMutualInfo_map_symm]
    · change condMutualInfo (ν₀.map fun ω ↦
          ((ω.1, ω.2.2.1), ω.2.1, (uncurryOne π).transcriptOf ω)) =
        condMutualInfo (ν₀.map fun ω ↦ ((eX ω.1, ω.2.2.1), eY ω.2.1, tr ω))
      rw [condMutualInfo_map_congr_cond ν₀ (fun ω ↦ eY ω.2.1) tr
        (C := fun ω ↦ (ω.1, ω.2.2.1)) (C' := fun ω ↦ (eX ω.1, ω.2.2.1))
        (e := Prod.map eX id) (eX.injective.prodMap Function.injective_id) (fun _ _ ↦ rfl),
        condMutualInfo_map_congr ν₀ _ (fun ω ↦ eY ω.2.1) Function.injective_id
          (T := (uncurryOne π).transcriptOf) (T' := tr) (fun ω _ ↦ htr ω),
        condMutualInfo_map_symm ν₀ _ (fun ω ↦ eY ω.2.1),
        condMutualInfo_map_congr ν₀ _ (uncurryOne π).transcriptOf eY.injective
          (T := fun ω ↦ ω.2.1) (T' := fun ω ↦ eY ω.2.1) (fun _ _ ↦ rfl), condMutualInfo_map_symm]
  · rw [obsVarRound_eq_condVarMap, obsVarRound_eq_condVarMap, hlaw, condVarMap_map]
    refine (condVarMap_congr_obs ((uncurryOne π).fullLaw μ)
      (fun ω ↦ ((uncurryOne π).transcriptOf ω, ω.2.2.1, (uncurryOne π).outOf ω))
      (fun ω ↦ (π.transcriptOf (eO ω), (eO ω).2.2.1, π.outOf (eO ω))) id Function.injective_id
      (fun ω _ ↦ Prod.ext (htr ω) (Prod.ext rfl (hout ω))) _).trans ?_
    exact condVarMap_congr_fun _ _ fun ω _ ↦ by
      dsimp only [Function.comp_apply, eO, Equiv.coe_fn_mk]; rw [sumFoldReal_fin_one]; rfl
  · rw [bobVarRound_eq_condVarMap, bobVarRound_eq_condVarMap, hlaw, condVarMap_map]
    let eB : (uncurryOne π).Transcript × π.Pub × A × Y →
        π.Transcript × π.Pub × A × (Fin 1 → Y) :=
      fun t ↦ (t.1, t.2.1, t.2.2.1, eY t.2.2.2)
    have heB : Function.Injective eB := fun p₁ p₂ h ↦
      Prod.ext (congrArg (fun t : π.Transcript × π.Pub × A × (Fin 1 → Y) ↦ t.1) h)
        (Prod.ext (congrArg (fun t ↦ t.2.1) h)
          (Prod.ext (congrArg (fun t ↦ t.2.2.1) h)
            (eY.injective (congrArg (fun t ↦ t.2.2.2) h))))
    refine (condVarMap_congr_obs ((uncurryOne π).fullLaw μ)
      (fun ω ↦ ((uncurryOne π).transcriptOf ω, ω.2.2.1, (uncurryOne π).outOf ω, ω.2.1))
      (fun ω ↦ (π.transcriptOf (eO ω), (eO ω).2.2.1, π.outOf (eO ω), (eO ω).2.1)) eB heB
      (fun ω _ ↦ Prod.ext (htr ω) (Prod.ext rfl (Prod.ext (hout ω) rfl))) _).trans ?_
    exact condVarMap_congr_fun _ _ fun ω _ ↦ by
      dsimp only [Function.comp_apply, eO, Equiv.coe_fn_mk]; rw [sumFoldReal_fin_one]; rfl

/-- **Lemma 5.3 (`lem:one_step_one_way`, `5-variance-1way.tex:162-164`)** for `{±1}`-valued `f`
splitting off the final coordinate (`n ≥ 2`). -/
theorem one_step_decomp_round [Fintype X] [Fintype Y] [Fintype A] {n : ℕ} (hn : 2 ≤ n)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (hlast : π.AliceSpeaksLast)
    (μ : PMF (X × Y)) {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (f : X → Y → Bool) :
    ∃ (πInit : CommProtocol (Fin (n - 1) → X) (Fin (n - 1) → Y) A)
      (πLast : CommProtocol X Y A),
      πInit.rounds = π.rounds ∧ πLast.rounds = π.rounds ∧
      πInit.AliceSpeaksLast ∧ πLast.AliceSpeaksLast ∧
      πLast.infoCost μ + πInit.infoCost (prodPMF μ (n - 1)) ≤
        π.infoCost (prodPMF μ n) +
          2 * (Fintype.card A : ℝ) * (7 + 2 * Real.logb 2 n + Real.logb 2 (1 / Δ)) ∧
      πLast.bobVarRound μ (fun x y ↦ sign (f x y)) +
          πInit.obsVarRound (prodPMF μ (n - 1)) (sumFold f) ≤
        π.obsVarRound (prodPMF μ n) (sumFold f) + Δ / 32 := by
  let e : Fin n ≃ Fin (n - 1) ⊕ Fin 1 := finSplitEquiv (Nat.sub_add_cancel (by omega))
  obtain ⟨πInit, πLast1, hrI, hrL, hlI, hlL, hIC, hV⟩ := one_step_decomp_round_bounded (by omega)
    e π hlast μ (d := 1) zero_lt_one hΔ0 (by simpa using hΔ1)
    (fun x y ↦ sign (f x y)) (fun x y ↦ (abs_sign _).le)
  have hu := uncurryOne_preserves_round πLast1 μ (fun x y ↦ sign (f x y))
  refine ⟨πInit, uncurryOne πLast1, hrI, hu.1.trans hrL, hlI, hu.2.1 hlL, ?_, ?_⟩
  · rw [hu.2.2.1]; simpa only [one_pow] using hIC
  · rw [hu.2.2.2.2]; exact hV

/-- Inductive family of `n` single-coordinate `r`-round protocols obtained by iterating Lemma 5.3
`n - 1` times. -/
private theorem direct_sum_round_family_bounded [Fintype X] [Fintype Y] [Fintype A]
    (μ : PMF (X × Y)) {d Δ : ℝ} (hd : 0 < d) (hΔ0 : 0 < Δ) (hΔ1 : Δ < d ^ 2)
    (g : X → Y → ℝ) (hg : ∀ x y, |g x y| ≤ d) :
    ∀ n : ℕ, 1 ≤ n → ∀ (π : CommProtocol (Fin n → X) (Fin n → Y) A),
      π.AliceSpeaksLast →
      ∃ η : Fin n → CommProtocol X Y A,
        (∀ i, (η i).rounds = π.rounds) ∧
        (∀ i, (η i).AliceSpeaksLast) ∧
        (∑ i : Fin n, (η i).infoCost μ) ≤
          π.infoCost (prodPMF μ n) +
            ((n : ℝ) - 1) *
              (2 * (Fintype.card A : ℝ) * (7 + 2 * Real.logb 2 n + Real.logb 2 (d ^ 2 / Δ))) ∧
        (∑ i : Fin n, (η i).bobVarRound μ g) ≤
          π.obsVarRound (prodPMF μ n) (sumFoldReal g) + ((n : ℝ) - 1) * (Δ / 32) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _ π hlast
    by_cases hm : m = 0
    · subst hm
      have hu := uncurryOne_preserves_round π μ g
      refine ⟨fun _ ↦ uncurryOne π, fun _ ↦ hu.1, fun _ ↦ hu.2.1 hlast, ?_, ?_⟩
      · simp [hu.2.2.1]
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.zero_add, one_nsmul,
          Nat.cast_one, sub_self, zero_mul, add_zero]
        exact (bobVarRound_le_obsVarRound (uncurryOne π) μ g).trans (le_of_eq hu.2.2.2.1)
    · have hm1 : 1 ≤ m := by omega
      let e : Fin (m + 1) ≃ Fin m ⊕ Fin 1 := finSplitEquiv rfl
      obtain ⟨πInit, πLast1, hrI, hrL, hlI, hlL, hIC_step, hV_step⟩ :=
        one_step_decomp_round_bounded (by omega) e π hlast μ hd hΔ0 hΔ1 g hg
      have hu := uncurryOne_preserves_round πLast1 μ g
      obtain ⟨ηInit, hrInit, hlInit, hICInit, hVInit⟩ := ih hm1 πInit hlI
      let η : Fin (m + 1) → CommProtocol X Y A := fun k ↦
        match e k with
        | .inl i => ηInit i
        | .inr _ => uncurryOne πLast1
      have hrounds : ∀ k, (η k).rounds = π.rounds := fun k ↦ by
        dsimp only [η]; cases e k with
        | inl i => exact (hrInit i).trans hrI
        | inr _ => exact hu.1.trans hrL
      have hal : ∀ k, (η k).AliceSpeaksLast := fun k ↦ by
        dsimp only [η]; cases e k with
        | inl i => exact hlInit i
        | inr _ => exact hu.2.1 hlL
      have hsumIC : ∑ k : Fin (m + 1), (η k).infoCost μ =
          (∑ i : Fin m, (ηInit i).infoCost μ) + (uncurryOne πLast1).infoCost μ := by
        rw [← Fintype.sum_equiv e.symm (fun ab ↦ (η (e.symm ab)).infoCost μ)
          (fun k ↦ (η k).infoCost μ) (fun _ ↦ by simp), Fintype.sum_sum_type]
        congr 1
        · refine Finset.sum_congr rfl fun _ _ ↦ by simp [η]
        · simp [η]
      have hsumV : ∑ k : Fin (m + 1), (η k).bobVarRound μ g =
          (∑ i : Fin m, (ηInit i).bobVarRound μ g) + (uncurryOne πLast1).bobVarRound μ g := by
        rw [← Fintype.sum_equiv e.symm (fun ab ↦ (η (e.symm ab)).bobVarRound μ g)
          (fun k ↦ (η k).bobVarRound μ g) (fun _ ↦ by simp), Fintype.sum_sum_type]
        congr 1
        · refine Finset.sum_congr rfl fun _ _ ↦ by simp [η]
        · simp [η]
      have hlog_mono : Real.logb 2 (m : ℝ) ≤ Real.logb 2 ((m + 1 : ℕ) : ℝ) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) (by exact_mod_cast Nat.le_succ m)
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) - 1 := by
        have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1
        linarith
      have hmono_term : ((m : ℝ) - 1) *
            (2 * (Fintype.card A : ℝ) * (7 + 2 * Real.logb 2 m + Real.logb 2 (d ^ 2 / Δ))) ≤
          ((m : ℝ) - 1) *
            (2 * (Fintype.card A : ℝ) *
              (7 + 2 * Real.logb 2 ((m + 1 : ℕ) : ℝ) + Real.logb 2 (d ^ 2 / Δ))) := by
        refine mul_le_mul_of_nonneg_left ?_ hm_nonneg
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
      refine ⟨η, hrounds, hal, ?_, ?_⟩
      · rw [hsumIC, hu.2.2.1]
        have hcast : (((m + 1 : ℕ) : ℝ) - 1) = ((m : ℝ) - 1) + 1 := by push_cast; ring
        rw [hcast]
        linarith
      · rw [hsumV, hu.2.2.2.2]
        have hcast : (((m + 1 : ℕ) : ℝ) - 1) = ((m : ℝ) - 1) + 1 := by push_cast; ring
        rw [hcast]
        linarith

/-- **Lemma 3.6 (`lem:main_lemma_oneway`, `3x2-GapMAJ_Rd_pf_sketch.tex:24-30`)** in full
`[-d, d]`-bounded generality: round-preserving direct-sum theorem for Bob's variance and internal
information cost. -/
theorem direct_sum_round_bounded [Fintype X] [Fintype Y] [Fintype A] {n : ℕ} (hn : 1 ≤ n)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (hlast : π.AliceSpeaksLast)
    (μ : PMF (X × Y)) {d Δ : ℝ} (hd : 0 < d) (hΔ0 : 0 < Δ) (hΔ1 : Δ < d ^ 2)
    (g : X → Y → ℝ) (hg : ∀ x y, |g x y| ≤ d) :
    ∃ η : CommProtocol X Y A,
      η.rounds = π.rounds ∧
      η.AliceSpeaksLast ∧
      η.infoCost μ ≤ π.infoCost (prodPMF μ n) / n +
        2 * (Fintype.card A : ℝ) * (7 + 2 * Real.logb 2 n + Real.logb 2 (d ^ 2 / Δ)) ∧
      η.bobVarRound μ g ≤ π.obsVarRound (prodPMF μ n) (sumFoldReal g) / n + Δ := by
  obtain ⟨⟨x₀, y₀⟩, _⟩ := μ.support_nonempty
  let _ : Nonempty X := ⟨x₀⟩
  let _ : Nonempty Y := ⟨y₀⟩
  obtain ⟨η, hr, hal, hIC, hV⟩ := direct_sum_round_family_bounded μ hd hΔ0 hΔ1 g hg n hn π hlast
  have hnpos : 0 < n := Nat.pos_of_ne_zero (by omega)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
  refine ⟨mixSameRounds hnpos η hr, rfl, aliceSpeaksLast_mixSameRounds hnpos η hr hal, ?_, ?_⟩
  · rw [infoCost_mixSameRounds]
    set C : ℝ := 2 * (Fintype.card A : ℝ) * (7 + 2 * Real.logb 2 n + Real.logb 2 (d ^ 2 / Δ))
    have hC0 : 0 ≤ C := by
      have h1 : 0 ≤ Real.logb 2 n := Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr hn)
      have h2 : 0 ≤ Real.logb 2 (d ^ 2 / Δ) :=
        Real.logb_nonneg one_lt_two ((one_le_div hΔ0).mpr hΔ1.le)
      have h3 : 0 ≤ 7 + 2 * Real.logb 2 n + Real.logb 2 (d ^ 2 / Δ) := by linarith
      exact mul_nonneg (by positivity) h3
    have hnum : ∑ i : Fin n, (η i).infoCost μ ≤ π.infoCost (prodPMF μ n) + (n : ℝ) * C := by
      linarith
    calc (∑ i : Fin n, (η i).infoCost μ) / n
        ≤ (π.infoCost (prodPMF μ n) + (n : ℝ) * C) / n := div_le_div_of_nonneg_right hnum hnR.le
      _ = π.infoCost (prodPMF μ n) / n + C := by field_simp [hnR.ne']
  · rw [bobVarRound_mixSameRounds]
    have hnum : ∑ i : Fin n, (η i).bobVarRound μ g ≤
        π.obsVarRound (prodPMF μ n) (sumFoldReal g) + (n : ℝ) * Δ := by nlinarith
    calc (∑ i : Fin n, (η i).bobVarRound μ g) / n
        ≤ (π.obsVarRound (prodPMF μ n) (sumFoldReal g) + (n : ℝ) * Δ) / n :=
          div_le_div_of_nonneg_right hnum hnR.le
      _ = π.obsVarRound (prodPMF μ n) (sumFoldReal g) / n + Δ := by field_simp [hnR.ne']

/-- **Lemma 3.6 (`lem:main_lemma_oneway`, `3x2-GapMAJ_Rd_pf_sketch.tex:24-30`)**: round-preserving
direct-sum theorem for Bob's variance and internal information cost of `{±1}`-valued `f`. -/
theorem direct_sum_round [Fintype X] [Fintype Y] [Fintype A] {n : ℕ} (hn : 1 ≤ n)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (hlast : π.AliceSpeaksLast)
    (μ : PMF (X × Y)) {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (f : X → Y → Bool) :
    ∃ η : CommProtocol X Y A,
      η.rounds = π.rounds ∧
      η.AliceSpeaksLast ∧
      η.infoCost μ ≤ π.infoCost (prodPMF μ n) / n +
        2 * (Fintype.card A : ℝ) * (7 + 2 * Real.logb 2 n + Real.logb 2 (1 / Δ)) ∧
      η.bobVarRound μ (fun x y ↦ sign (f x y)) ≤
        π.obsVarRound (prodPMF μ n) (sumFold f) / n + Δ := by
  obtain ⟨η, hr, hal, hIC, hV⟩ := direct_sum_round_bounded hn π hlast μ (d := 1) zero_lt_one hΔ0
    (by simpa using hΔ1) (fun x y ↦ sign (f x y)) (fun x y ↦ (abs_sign _).le)
  exact ⟨η, hr, hal, by simpa only [one_pow] using hIC, hV⟩

/-- Shared round-preserving extraction from any `c`-gap-majority protocol (`c ∈ [0, 1/20]`) with
`AliceSpeaksLast` to a single-instance protocol with the exact same round count,
`successProb ≥ 0.501`, and `IC(η) ≤ IC(π) / n + 56 + 8 log₂ n`. -/
private theorem round_gap_majority_extract [Fintype X] [Fintype Y] {n : ℕ} (hn : 1 ≤ n)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 20)
    (f : X → Y → Bool) (μ : PMF (X × Y))
    (hbal : pmfExpect μ (fun xy ↦ sign (f xy.1 xy.2)) = 0)
    (π : CommProtocol (Fin n → X) (Fin n → Y) Bool) (hlast : π.AliceSpeaksLast)
    (hcorr : (99 / 100 : ℝ) ≤ π.successProb (prodPMF μ n) (GapMajRel f c)) :
    ∃ η : CommProtocol X Y Bool,
      η.rounds = π.rounds ∧
      η.AliceSpeaksLast ∧
      (501 / 1000 : ℝ) ≤ η.successProb μ (fun x y a ↦ a = f x y) ∧
      η.infoCost μ ≤ π.infoCost (prodPMF μ n) / n + 56 + 8 * Real.logb 2 n := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hvar : π.obsVarRound (prodPMF μ n) (sumFold f) ≤ (99 / 100 : ℝ) * n :=
    gapmaj_then_low_variance_general hc0 hc f μ hbal π hcorr
  obtain ⟨η₀, hr₀, hal₀, hIC₀, hV₀⟩ := direct_sum_round hn π hlast μ
    (Δ := 8 / 1000) (by norm_num) (by norm_num) f
  let guess : η₀.Transcript × η₀.Pub × Bool × Y → Bool :=
    mapBoolGuess (η₀.fullLaw μ)
      (fun ω ↦ (η₀.transcriptOf ω, ω.2.2.1, η₀.outOf ω, ω.2.1)) (fun ω ↦ f ω.1 ω.2.1)
  let η : CommProtocol X Y Bool :=
    η₀.withOut (fun m y pub rb ↦ guess (m, pub, η₀.out m y pub rb, y))
  refine ⟨η, hr₀, (aliceSpeaksLast_withOut η₀ _).mpr hal₀, ?_, ?_⟩
  · have hV_le : η₀.bobVarRound μ (fun x y ↦ sign (f x y)) ≤ 998 / 1000 := by
      have hdiv : π.obsVarRound (prodPMF μ n) (sumFold f) / n ≤ 99 / 100 :=
        (div_le_iff₀ hnR).mpr hvar
      linarith
    have hout : ∀ ω : η₀.Outcome,
        η.outOf ω = guess (η₀.transcriptOf ω, ω.2.2.1, η₀.outOf ω, ω.2.1) := fun ω ↦
      congrArg (fun m ↦ guess (m, ω.2.2.1, η₀.out m ω.2.1 ω.2.2.1 ω.2.2.2.2, ω.2.1))
        (η₀.transcript_withOut _ ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2)
    have herr_eq : η.errorProb μ (fun x y a ↦ a = f x y) =
        ((η₀.fullLaw μ).toOuterMeasure
          {ω | guess (η₀.transcriptOf ω, ω.2.2.1, η₀.outOf ω, ω.2.1) ≠ f ω.1 ω.2.1}).toReal := by
      rw [CommProtocol.errorProb_eq_toOuterMeasure]
      congr 2
      ext ω
      exact (by rw [hout ω] : (¬η.outOf ω = f ω.1 ω.2.1) ↔
        guess (η₀.transcriptOf ω, ω.2.2.1, η₀.outOf ω, ω.2.1) ≠ f ω.1 ω.2.1)
    have h2err : 2 * η.errorProb μ (fun x y a ↦ a = f x y) ≤
        η₀.bobVarRound μ (fun x y ↦ sign (f x y)) := by
      rw [herr_eq, bobVarRound_eq_condVarMap]
      exact two_mul_mapBoolGuess_error_le_condVar (η₀.fullLaw μ)
        (fun ω ↦ (η₀.transcriptOf ω, ω.2.2.1, η₀.outOf ω, ω.2.1)) (fun ω ↦ f ω.1 ω.2.1)
    have herr_le : η.errorProb μ (fun x y a ↦ a = f x y) ≤ 499 / 1000 := by linarith
    have hsuc := (η.errorProb_le_iff_successProb_ge μ (fun x y a ↦ a = f x y) (499 / 1000)).mp
      herr_le
    linarith
  · rw [infoCost_withOut]
    have hlog125 : Real.logb 2 (1 / (8 / 1000 : ℝ)) ≤ 7 := by
      calc Real.logb 2 (1 / (8 / 1000 : ℝ))
          ≤ Real.logb 2 (128 : ℝ) :=
            Real.logb_le_logb_of_le one_lt_two (by norm_num) (by norm_num)
        _ = 7 := by
            rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, Real.logb_pow,
              Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
    rw [Fintype.card_bool, Nat.cast_ofNat] at hIC₀
    linarith

/-- **Theorem 1.2 (`thm:round_gap_majority`, `1x1-main_results.tex:36-39`)**: Round-Preserving
Gap-Majority Lemma over any balanced distribution `μ`. -/
theorem round_gap_majority_lemma [Fintype X] [Fintype Y] {n : ℕ} (hn : 1 ≤ n)
    (f : X → Y → Bool) (μ : PMF (X × Y))
    (hbal : pmfExpect μ (fun xy ↦ sign (f xy.1 xy.2)) = 0)
    (π : CommProtocol (Fin n → X) (Fin n → Y) Bool) (hlast : π.AliceSpeaksLast)
    (hcorr : (99 / 100 : ℝ) ≤ π.successProb (prodPMF μ n) (GapMajRel f (1 / 100))) :
    ∃ η : CommProtocol X Y Bool,
      η.rounds = π.rounds ∧
      η.AliceSpeaksLast ∧
      (501 / 1000 : ℝ) ≤ η.successProb μ (fun x y a ↦ a = f x y) ∧
      η.infoCost μ ≤ π.infoCost (prodPMF μ n) / n + 56 + 8 * Real.logb 2 n :=
  round_gap_majority_extract hn (by norm_num) (by norm_num) f μ hbal π hlast hcorr

/-- **Corollary 1.4 (`cor:good_approx_1way`, `1x2-implications.tex:18-20`)**: any `r`-round
protocol computing a `± 0.01 √n` additive approximation to `f^{+n}` with probability `≥ 0.99` over
`μ^n` yields an `r`-round protocol deciding `f` with probability `≥ 0.501` over `μ` and
`IC(η) ≤ IC(π) / n + 56 + 8 log₂ n`. -/
theorem good_approx_lemma_round [Fintype X] [Fintype Y] {n : ℕ} (hn : 1 ≤ n)
    (f : X → Y → Bool) (μ : PMF (X × Y))
    (hbal : pmfExpect μ (fun xy ↦ sign (f xy.1 xy.2)) = 0)
    (π : CommProtocol (Fin n → X) (Fin n → Y) ℝ) (hlast : π.AliceSpeaksLast)
    (hcorr : (99 / 100 : ℝ) ≤ π.successProb (prodPMF μ n) (ApproxSumRel f (1 / 100))) :
    ∃ η : CommProtocol X Y Bool,
      η.rounds = π.rounds ∧
      η.AliceSpeaksLast ∧
      (501 / 1000 : ℝ) ≤ η.successProb μ (fun x y a ↦ a = f x y) ∧
      η.infoCost μ ≤ π.infoCost (prodPMF μ n) / n + 56 + 8 * Real.logb 2 n := by
  classical
  let πB : CommProtocol (Fin n → X) (Fin n → Y) Bool :=
    π.withOut (fun m y pub rb ↦ decide (0 ≤ π.out m y pub rb))
  have hout : ∀ ω : π.Outcome, πB.outOf ω = decide (0 ≤ π.outOf ω) := fun ω ↦
    congrArg (fun m ↦ decide (0 ≤ π.out m ω.2.1 ω.2.2.1 ω.2.2.2.2))
      (π.transcript_withOut (fun m y pub rb ↦ decide (0 ≤ π.out m y pub rb)) ω.1 ω.2.1 ω.2.2.1
        ω.2.2.2.1 ω.2.2.2.2)
  have hcorrB : (99 / 100 : ℝ) ≤ πB.successProb (prodPMF μ n) (GapMajRel f (2 / 100)) := by
    refine hcorr.trans ?_
    rw [successProb, successProb, toOuterMeasure_toReal_eq_sum_ite,
      toOuterMeasure_toReal_eq_sum_ite]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    have hmem : (ω ∈ {ω' : πB.Outcome | GapMajRel f (2 / 100) ω'.1 ω'.2.1 (πB.outOf ω')}) ↔
        GapMajRel f (2 / 100) ω.1 ω.2.1 (decide (0 ≤ π.outOf ω)) := by
      change GapMajRel f (2 / 100) ω.1 ω.2.1 (πB.outOf ω) ↔ _
      rw [hout ω]
    have hmem1 : (ω ∈ {ω' : π.Outcome | ApproxSumRel f (1 / 100) ω'.1 ω'.2.1 (π.outOf ω')}) ↔
        ApproxSumRel f (1 / 100) ω.1 ω.2.1 (π.outOf ω) := Iff.rfl
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (approxSumRel_imp_gapMajRel hn f ω.1 ω.2.1 (π.outOf ω) (hmem1.mp h1))
        (mt hmem.mpr h2)
    · rw [mul_zero, mul_one]; exact ENNReal.toReal_nonneg
    · exact le_rfl
  obtain ⟨η, hr, hal, hsuc, hIC⟩ := round_gap_majority_extract hn (by norm_num) (by norm_num) f μ
    hbal πB ((aliceSpeaksLast_withOut π _).mpr hlast) hcorrB
  rw [infoCost_withOut] at hIC
  exact ⟨η, hr, hal, hsuc, hIC⟩

end DirectSumRoundProof

end

end Papers.arxiv_2607_07396
