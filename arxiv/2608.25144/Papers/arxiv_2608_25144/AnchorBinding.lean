module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmytro Diikun, "CA-less Mutual Co-Signing
   of Documents over a Unidirectional Visual Channel with Transported Hardware Attestation",
   arXiv:2608.25144, https://arxiv.org/abs/2608.25144. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25144.Protocol
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind

/-!
# Anchor Binding (Definition 1 and Theorem 1)

This module formalizes Section 6.1 (Definition 1 `def:bind` and Theorem 1 `thm:bind`) of
Dmytro Diikun, *"CA-less Mutual Co-Signing of Documents over a Unidirectional Visual Channel
with Transported Hardware Attestation"* (`arXiv:2608.25144`).

## Main definitions

* `Papers.arxiv_2608_25144.BindOutput`: adversary output choosing either a stage-1 collision
  `(C, C')` or a stage-2 binding collision `((h_1, id_B), (h_1', id_B'))`.
* `Papers.arxiv_2608_25144.bindWins`, `anchorBindingExperiment`, `advBind`: the anchor-binding
  security game and advantage `Adv^{bind}` (Definition 1).
* `Papers.arxiv_2608_25144.bindExtractCollision`, `bindToCR`: the black-box collision-finding
  reduction `B` mapping any anchor-binding adversary to an `H`-collision finder.

## Main results

* `Papers.arxiv_2608_25144.theorem1_anchor_binding`: exact concrete reduction
  `Adv^{bind}_A ≤ Adv^{cr}_{B(A), H}` for any encoding injective on its admissible domain.
* `Papers.arxiv_2608_25144.theorem1_anchor_binding_escaped`: instantiation with the
  control-byte-escaped encoding of Lemma 1 (`lem:inj`).
* `Papers.arxiv_2608_25144.theorem1_anchor_binding_tlv`: unconditional instantiation with
  length-prefixed (TLV) serialization (Remark 2).
* `Papers.arxiv_2608_25144.theorem1_anchor_binding_cslib`: bridge directly to
  `Cslib.Crypto.collisionExperiment`.
* `Papers.arxiv_2608_25144.theorem1_anchor_binding_withSetup`,
  `Papers.arxiv_2608_25144.theorem1_anchor_binding_negligible`: keyed setup-parameterized game
  bound (`Cslib.Crypto.collisionGameFor`) and negligible-advantage security consequence.
-/

public section

namespace Papers.arxiv_2608_25144

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Definition 1 (Anchor binding, `def:bind`) -/

/-- Output of an anchor-binding adversary (Definition 1): either (i) two A-content vectors
`c₁, c₂` for `h_1`, or (ii) two stage-2 bindings `(h₁, idB₁)` and `(h₁', idB₂)` for `h_2`. -/
inductive BindOutput (d : ℕ) (α β : Type)
  | stage1 (c₁ c₂ : α)
  | stage2 (h₁ : FixedBytes d) (idB₁ : β) (h₁' : FixedBytes d) (idB₂ : β)

/-- Winning condition of Definition 1 (`def:bind`):
(i) two distinct admissible A-content vectors with `h_1(c₁) = h_1(c₂)`, or
(ii) two distinct admissible bindings `(h₁, idB₁) ≠ (h₁', idB₂)` with `h_2 = h_2'`. -/
def bindWins {d : ℕ} {α β : Type} [DecidableEq α] [DecidableEq β]
    (H : List Byte → FixedBytes d) (ver : List Byte)
    (encC : α → List Byte) (admC : α → Bool)
    (encB : β → List Byte) (admB : β → Bool) : BindOutput d α β → Bool
  | .stage1 c₁ c₂ =>
      admC c₁ && admC c₂ && decide (c₁ ≠ c₂) &&
        decide (anchor1 H ver encC c₁ = anchor1 H ver encC c₂)
  | .stage2 h₁ idB₁ h₁' idB₂ =>
      admB idB₁ && admB idB₂ && decide ((h₁, idB₁) ≠ (h₁', idB₂)) &&
        decide (anchor2 H ver encB h₁ idB₁ = anchor2 H ver encB h₁' idB₂)

/-- The anchor-binding experiment of Definition 1 (`def:bind`). -/
def anchorBindingExperiment {d : ℕ} {α β : Type} [DecidableEq α] [DecidableEq β]
    (H : List Byte → FixedBytes d) (ver : List Byte)
    (encC : α → List Byte) (admC : α → Bool)
    (encB : β → List Byte) (admB : β → Bool)
    (adversary : ProbComp (BindOutput d α β)) : Experiment := do
  let out ← adversary
  return bindWins H ver encC admC encB admB out

/-- Concrete anchor-binding advantage `Adv^{bind}` (Definition 1). -/
noncomputable abbrev advBind {d : ℕ} {α β : Type} [DecidableEq α] [DecidableEq β]
    (H : List Byte → FixedBytes d) (ver : List Byte)
    (encC : α → List Byte) (admC : α → Bool)
    (encB : β → List Byte) (admB : β → Bool)
    (adversary : ProbComp (BindOutput d α β)) : ℝ≥0 :=
  (anchorBindingExperiment H ver encC admC encB admB adversary).succProbability

/-! ### Reduction to collision resistance and Theorem 1 (`thm:bind`) -/

/-- Deterministic extraction of a candidate `H`-colliding preimage pair from a `BindOutput`. -/
def bindExtractCollision {d : ℕ} {α β : Type}
    (ver : List Byte) (encC : α → List Byte) (encB : β → List Byte) :
    BindOutput d α β → List Byte × List Byte
  | .stage1 c₁ c₂ =>
      (anchor1Preimage ver (encC c₁), anchor1Preimage ver (encC c₂))
  | .stage2 h₁ idB₁ h₁' idB₂ =>
      (anchor2Preimage ver h₁ (encB idB₁), anchor2Preimage ver h₁' (encB idB₂))

/-- Black-box reduction turning any anchor-binding adversary into a collision finder for `H`. -/
def bindToCR {d : ℕ} {α β : Type}
    (ver : List Byte) (encC : α → List Byte) (encB : β → List Byte)
    (adversary : ProbComp (BindOutput d α β)) : ProbComp (List Byte × List Byte) :=
  bindExtractCollision ver encC encB <$> adversary

/-- Pointwise soundness of `bindExtractCollision`: every winning `BindOutput` maps to a genuine
collision of `H`. -/
theorem isByteCollision_bindExtractCollision {d : ℕ} {α β : Type} [DecidableEq α] [DecidableEq β]
    (H : List Byte → FixedBytes d) (ver : List Byte)
    (encC : α → List Byte) (admC : α → Bool)
    (encB : β → List Byte) (admB : β → Bool)
    (hInjC : ∀ c₁ c₂, admC c₁ = true → admC c₂ = true → encC c₁ = encC c₂ → c₁ = c₂)
    (hInjB : ∀ b₁ b₂, admB b₁ = true → admB b₂ = true → encB b₁ = encB b₂ → b₁ = b₂)
    (out : BindOutput d α β)
    (hwin : bindWins H ver encC admC encB admB out = true) :
    let pair := bindExtractCollision ver encC encB out
    isByteCollision H pair.1 pair.2 = true := by
  rw [isByteCollision_eq_true_iff]
  cases out with
  | stage1 c₁ c₂ =>
    simp only [bindWins, Bool.and_eq_true, decide_eq_true_eq] at hwin
    obtain ⟨⟨⟨ha₁, ha₂⟩, hne⟩, hh⟩ := hwin
    refine ⟨fun heq => hne (hInjC c₁ c₂ ha₁ ha₂ (anchor1Preimage_inj heq)), hh⟩
  | stage2 h₁ idB₁ h₁' idB₂ =>
    simp only [bindWins, Bool.and_eq_true, decide_eq_true_eq] at hwin
    obtain ⟨⟨⟨ha₁, ha₂⟩, hne⟩, hh⟩ := hwin
    refine ⟨fun heq => ?_, hh⟩
    have ⟨hhEq, hbEq⟩ := anchor2Preimage_inj heq
    exact hne (Prod.ext hhEq (hInjB idB₁ idB₂ ha₁ ha₂ hbEq))

/-- **Theorem 1 (Anchor binding, `thm:bind`)**: if `encC` and `encB` are injective on their
admissible domains, then every anchor-binding adversary's advantage is bounded by the `H`-collision
advantage of the explicit reduction `bindToCR`:
`Adv^{bind}_A ≤ Adv^{cr}_{B(A), H}`. -/
theorem theorem1_anchor_binding {d : ℕ} {α β : Type} [DecidableEq α] [DecidableEq β]
    (H : List Byte → FixedBytes d) (ver : List Byte)
    (encC : α → List Byte) (admC : α → Bool)
    (encB : β → List Byte) (admB : β → Bool)
    (hInjC : ∀ c₁ c₂, admC c₁ = true → admC c₂ = true → encC c₁ = encC c₂ → c₁ = c₂)
    (hInjB : ∀ b₁ b₂, admB b₁ = true → admB b₂ = true → encB b₁ = encB b₂ → b₁ = b₂)
    (adversary : ProbComp (BindOutput d α β)) :
    advBind H ver encC admC encB admB adversary ≤
      (byteCollisionExperiment H (bindToCR ver encC encB adversary)).succProbability := by
  apply Game.succProbability_mono
  simp only [anchorBindingExperiment, eval_byteCollisionExperiment, bindToCR, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map, Function.comp_def]
  refine PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
  by_cases hwin : bindWins H ver encC admC encB admB out = true
  · have hcol := isByteCollision_bindExtractCollision H ver encC admC encB admB hInjC hInjB out hwin
    simp [hwin, hcol]
  · simp [hwin]

/-- **Theorem 1 instantiated with Lemma 1 (`encodeEscaped`)**: anchor binding for fixed field
schemas `schemaC` and `schemaB` under the control-byte-escaped encoding on the admissible domain. -/
theorem theorem1_anchor_binding_escaped {d : ℕ} (H : List Byte → FixedBytes d) (ver : List Byte)
    (schemaC schemaB : FieldSchema)
    (adversary : ProbComp (BindOutput d (FieldVector schemaC) (FieldVector schemaB))) :
    advBind H ver encodeEscaped admissibleBool encodeEscaped admissibleBool adversary ≤
      (byteCollisionExperiment H
        (bindToCR ver encodeEscaped encodeEscaped adversary)).succProbability :=
  theorem1_anchor_binding H ver encodeEscaped admissibleBool encodeEscaped admissibleBool
    (fun _ _ h₁ h₂ heq => encodeEscaped_injective_on_admissible
      ((admissibleBool_eq_true_iff _).mp h₁) ((admissibleBool_eq_true_iff _).mp h₂) heq)
    (fun _ _ h₁ h₂ heq => encodeEscaped_injective_on_admissible
      ((admissibleBool_eq_true_iff _).mp h₁) ((admissibleBool_eq_true_iff _).mp h₂) heq)
    adversary

/-- **Theorem 1 instantiated with TLV encoding (Remark 2)**: unconditional anchor binding with no
admissible-domain restriction. -/
theorem theorem1_anchor_binding_tlv {d : ℕ} (H : List Byte → FixedBytes d) (ver : List Byte)
    (adversary : ProbComp (BindOutput d (List (List Byte)) (List (List Byte)))) :
    advBind H ver encodeTLV (fun _ => true) encodeTLV (fun _ => true) adversary ≤
      (byteCollisionExperiment H (bindToCR ver encodeTLV encodeTLV adversary)).succProbability :=
  theorem1_anchor_binding H ver encodeTLV (fun _ => true) encodeTLV (fun _ => true)
    (fun _ _ _ _ heq => encodeTLV_injective heq)
    (fun _ _ _ _ heq => encodeTLV_injective heq)
    adversary

/-- **Theorem 1 bridged to `Cslib.Crypto.collisionExperiment`**: direct bound against the upstream
`CslibFrontier` bit-level collision experiment. -/
theorem theorem1_anchor_binding_cslib {d : ℕ} {α β : Type} [DecidableEq α] [DecidableEq β]
    (H : List Byte → FixedBytes d) (Hbits : List Bool → FixedBytes d)
    (hagree : ∀ x, Hbits (bytesToBitsBE x) = H x)
    (ver : List Byte)
    (encC : α → List Byte) (admC : α → Bool)
    (encB : β → List Byte) (admB : β → Bool)
    (hInjC : ∀ c₁ c₂, admC c₁ = true → admC c₂ = true → encC c₁ = encC c₂ → c₁ = c₂)
    (hInjB : ∀ b₁ b₂, admB b₁ = true → admB b₂ = true → encB b₁ = encB b₂ → b₁ = b₂)
    (adversary : ProbComp (BindOutput d α β)) :
    advBind H ver encC admC encB admB adversary ≤
      (Cslib.Crypto.collisionExperiment (Param := Unit) (Digest := fun _ => FixedBytes d)
        (fun _ => Hbits) (fun _ _ _ => true)
        (fun _ _ => (fun p => (bytesToBitsBE p.1, bytesToBitsBE p.2)) <$>
          bindToCR ver encC encB adversary)
        0 ()).succProbability := by
  rw [← succProbability_byteCollisionExperiment_eq_cslib H Hbits hagree]
  exact theorem1_anchor_binding H ver encC admC encB admB hInjC hInjB adversary

/-- Keyed setup-parameterized anchor-binding game (matching `Cslib.Crypto.collisionGameFor`). -/
noncomputable def anchorBindingGameFor {Param : Type} {d : Param → ℕ} {α β : Type}
    [DecidableEq α] [DecidableEq β]
    (setup : ℕ → PMF Param) (H : (p : Param) → List Byte → FixedBytes (d p))
    (ver : List Byte)
    (encC : α → List Byte) (admC : α → Bool)
    (encB : β → List Byte) (admB : β → Bool)
    (adversary : ℕ → (p : Param) → ProbComp (BindOutput (d p) α β)) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun p =>
    anchorBindingExperiment (H p) ver encC admC encB admB (adversary n p)

/-- **Theorem 1 under keyed hash setup (`Cslib.Crypto.collisionGameFor`)**: averaging over any
setup distribution `setup n` preserves `Adv^{bind} ≤ Adv^{cr}_H`. -/
theorem theorem1_anchor_binding_withSetup {Param : Type} {d : Param → ℕ} {α β : Type}
    [DecidableEq α] [DecidableEq β]
    (setup : ℕ → PMF Param) (H : (p : Param) → List Byte → FixedBytes (d p))
    (Hbits : (p : Param) → List Bool → FixedBytes (d p))
    (hagree : ∀ p x, Hbits p (bytesToBitsBE x) = H p x)
    (ver : List Byte)
    (encC : α → List Byte) (admC : α → Bool)
    (encB : β → List Byte) (admB : β → Bool)
    (hInjC : ∀ c₁ c₂, admC c₁ = true → admC c₂ = true → encC c₁ = encC c₂ → c₁ = c₂)
    (hInjB : ∀ b₁ b₂, admB b₁ = true → admB b₂ = true → encB b₁ = encB b₂ → b₁ = b₂)
    (adversary : ℕ → (p : Param) → ProbComp (BindOutput (d p) α β)) (n : ℕ) :
    Game.succProbability
        (anchorBindingGameFor setup H ver encC admC encB admB adversary n) ≤
      Game.succProbability
        (Cslib.Crypto.collisionGameFor (Digest := fun p => FixedBytes (d p))
          setup Hbits (fun _ _ _ => true)
          (fun m p => (fun q => (bytesToBitsBE q.1, bytesToBitsBE q.2)) <$>
            bindToCR ver encC encB (adversary m p)) n) := by
  apply Game.succProbability_mono
  simp only [anchorBindingGameFor, Cslib.Crypto.collisionGameFor, Game.withSetup]
  refine PMF.bind_apply_mono_on_support _ _ fun p _ => ?_
  have hle := theorem1_anchor_binding_cslib (H p) (Hbits p) (hagree p) ver encC admC encB admB
    hInjC hInjB (adversary n p)
  exact (ENNReal.toNNReal_le_toNNReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp hle

/-- Asymptotic negligible-advantage consequence of Theorem 1: if the reduced collision finder has
negligible success probability in `Cslib.Crypto.collisionGameFor`, then the anchor-binding
adversary has negligible advantage. -/
theorem theorem1_anchor_binding_negligible {Param : Type} {d : Param → ℕ} {α β : Type}
    [DecidableEq α] [DecidableEq β]
    (setup : ℕ → PMF Param) (H : (p : Param) → List Byte → FixedBytes (d p))
    (Hbits : (p : Param) → List Bool → FixedBytes (d p))
    (hagree : ∀ p x, Hbits p (bytesToBitsBE x) = H p x)
    (ver : List Byte)
    (encC : α → List Byte) (admC : α → Bool)
    (encB : β → List Byte) (admB : β → Bool)
    (hInjC : ∀ c₁ c₂, admC c₁ = true → admC c₂ = true → encC c₁ = encC c₂ → c₁ = c₂)
    (hInjB : ∀ b₁ b₂, admB b₁ = true → admB b₂ = true → encB b₁ = encB b₂ → b₁ = b₂)
    (adversary : ℕ → (p : Param) → ProbComp (BindOutput (d p) α β))
    (hCR : Cslib.Crypto.Negligible fun n => Game.succProbability
      (Cslib.Crypto.collisionGameFor (Digest := fun p => FixedBytes (d p))
        setup Hbits (fun _ _ _ => true)
        (fun m p => (fun q => (bytesToBitsBE q.1, bytesToBitsBE q.2)) <$>
          bindToCR ver encC encB (adversary m p)) n)) :
    Cslib.Crypto.Negligible fun n =>
      Game.succProbability (anchorBindingGameFor setup H ver encC admC encB admB adversary n) :=
  Cslib.Crypto.negligible_of_le hCR fun n =>
    theorem1_anchor_binding_withSetup setup H Hbits hagree ver encC admC encB admB hInjC hInjB
      adversary n

end Papers.arxiv_2608_25144
