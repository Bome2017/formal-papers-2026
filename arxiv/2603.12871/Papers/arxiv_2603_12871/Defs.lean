module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Schadt, Christoph Coijanovic,
   Thorsten Strufe, "FoSAM: Forward Secret Messaging in Ad-Hoc Networks", arXiv:2603.12871,
   https://arxiv.org/abs/2603.12871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Game.HiddenBit
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Papers.arxiv_2603_12871.EpochTree
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm

/-!
# Core Cryptographic Definitions and Security Games for FoSAM

This module formalizes the mathematical definitions and security games from
*FoSAM: Forward Secret Messaging in Ad-Hoc Networks* (`arXiv:2603.12871`):

* Section 3 (`main.tex:202–212`): cyclic bilinear groups and non-degenerate bilinear maps.
* Definition 1 (`main.tex:222–240`): key-evolving public-key encryption (`ke-PKE`) and correctness.
* Definition 2 (`main.tex:244–265`): forward-secure chosen-plaintext security (`fs-CPA`).
* Definition 3 (`main.tex:322–348`): Kuhn's privacy game and receiver-message unlinkability
  (`RM\bar{L}`).
* Definition 4 (`main.tex:472–491`): hierarchical identity-based encryption (`HIBE`), delegation
  invariance, `PR-HID-CPA` (Blazy et al. 2014), and `IND-HID-CPA`.
* Definition 5 (`main.tex:711–742`): forward-secret anonymity (`FS-ANON`), both for epoch `0`
  with one update and for arbitrary challenge/break-in epochs `tChal < tBreak`.

All probabilistic algorithms use `Cslib.ProbComp` and `Cslib.Probability.WordOracleComp` with
uniform strict PPT admissibility (`Cslib.Probability.IsPPTOn`, `Cslib.Probability.IsOraclePPT`)
and `Cslib.Crypto.Negligible` / `Cslib.Crypto.Game`.
-/

public section

namespace Papers.arxiv_2603_12871

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Section 3: Bilinear Maps (`main.tex:202–212`) -/

/-- A bilinear pairing `e : G₁ × G₂ → Gₜ` between cyclic groups `G₁`, `G₂`, `Gₜ` with
distinguished generators `g₁`, `g₂`, `gₜ` (`main.tex:202–212`, Boneh et al. 2005). -/
structure BilinearGroupPairing (G₁ G₂ Gₜ : Type*) [Group G₁] [Group G₂] [Group Gₜ] where
  /-- Generator of `G₁`. -/
  g₁ : G₁
  /-- Generator of `G₂`. -/
  g₂ : G₂
  /-- Generator of `Gₜ`. -/
  gₜ : Gₜ
  /-- `g₁` generates `G₁`. -/
  gen₁ : Subgroup.zpowers g₁ = ⊤
  /-- `g₂` generates `G₂`. -/
  gen₂ : Subgroup.zpowers g₂ = ⊤
  /-- `gₜ` generates `Gₜ`. -/
  genₜ : Subgroup.zpowers gₜ = ⊤
  /-- The bilinear map `e : G₁ × G₂ → Gₜ`. -/
  pair : G₁ → G₂ → Gₜ
  /-- Bilinearity: `e(u^a, v^b) = e(u, v)^(a * b)` for all `u ∈ G₁`, `v ∈ G₂`, `a, b ∈ ℤ`. -/
  bilinear : ∀ (u : G₁) (v : G₂) (a b : ℤ), pair (u ^ a) (v ^ b) = (pair u v) ^ (a * b)
  /-- Non-degeneracy: `e(g₁, g₂) ≠ 1`. -/
  nondegenerate : pair g₁ g₂ ≠ 1

namespace BilinearGroupPairing

variable {G₁ G₂ Gₜ : Type*} [Group G₁] [Group G₂] [Group Gₜ]

/-- `G₁` is cyclic. -/
theorem isCyclic₁ (P : BilinearGroupPairing G₁ G₂ Gₜ) : IsCyclic G₁ :=
  ⟨P.g₁, fun x => by
    have hx : x ∈ Subgroup.zpowers P.g₁ := by rw [P.gen₁]; exact Subgroup.mem_top x
    exact hx⟩

/-- `G₂` is cyclic. -/
theorem isCyclic₂ (P : BilinearGroupPairing G₁ G₂ Gₜ) : IsCyclic G₂ :=
  ⟨P.g₂, fun x => by
    have hx : x ∈ Subgroup.zpowers P.g₂ := by rw [P.gen₂]; exact Subgroup.mem_top x
    exact hx⟩

/-- `Gₜ` is cyclic. -/
theorem isCyclicₜ (P : BilinearGroupPairing G₁ G₂ Gₜ) : IsCyclic Gₜ :=
  ⟨P.gₜ, fun x => by
    have hx : x ∈ Subgroup.zpowers P.gₜ := by rw [P.genₜ]; exact Subgroup.mem_top x
    exact hx⟩

variable (P : BilinearGroupPairing G₁ G₂ Gₜ)

/-- Pairing with the identity element on the left yields `1`. -/
@[simp] theorem pair_one_left (v : G₂) : P.pair 1 v = 1 := by
  have h := P.bilinear 1 v 0 1
  simpa using h

/-- Pairing with the identity element on the right yields `1`. -/
@[simp] theorem pair_one_right (u : G₁) : P.pair u 1 = 1 := by
  have h := P.bilinear u 1 1 0
  simpa using h

/-- Bilinearity in the left exponent alone. -/
theorem pair_zpow_left (u : G₁) (v : G₂) (a : ℤ) : P.pair (u ^ a) v = (P.pair u v) ^ a := by
  have h := P.bilinear u v a 1
  simpa using h

/-- Bilinearity in the right exponent alone. -/
theorem pair_zpow_right (u : G₁) (v : G₂) (b : ℤ) : P.pair u (v ^ b) = (P.pair u v) ^ b := by
  have h := P.bilinear u v 1 b
  simpa using h

/-- Multiplicativity in the left argument. -/
theorem pair_mul_left (u₁ u₂ : G₁) (v : G₂) : P.pair (u₁ * u₂) v = P.pair u₁ v * P.pair u₂ v := by
  obtain ⟨a₁, rfl⟩ : u₁ ∈ Subgroup.zpowers P.g₁ := P.gen₁.symm ▸ Subgroup.mem_top u₁
  obtain ⟨a₂, rfl⟩ : u₂ ∈ Subgroup.zpowers P.g₁ := P.gen₁.symm ▸ Subgroup.mem_top u₂
  rw [← zpow_add, P.pair_zpow_left, P.pair_zpow_left, P.pair_zpow_left, zpow_add]

/-- Multiplicativity in the right argument. -/
theorem pair_mul_right (u : G₁) (v₁ v₂ : G₂) : P.pair u (v₁ * v₂) = P.pair u v₁ * P.pair u v₂ := by
  obtain ⟨b₁, rfl⟩ : v₁ ∈ Subgroup.zpowers P.g₂ := P.gen₂.symm ▸ Subgroup.mem_top v₁
  obtain ⟨b₂, rfl⟩ : v₂ ∈ Subgroup.zpowers P.g₂ := P.gen₂.symm ▸ Subgroup.mem_top v₂
  rw [← zpow_add, P.pair_zpow_right, P.pair_zpow_right, P.pair_zpow_right, zpow_add]

end BilinearGroupPairing

/-! ### Definition 1: Key-Evolving Public-Key Encryption (`ke-PKE`, `main.tex:222–240`) -/

/-- A key-evolving public-key encryption scheme (`ke-PKE`, Definition 1, `main.tex:222–240`,
Canetti et al. 2003), parameterized by a unary security parameter `n : ℕ` and epoch `i : ℕ`. -/
structure KePKE where
  /-- `FS.KeyGen(n) → (pk, sk₀)`. -/
  keyGen : ℕ → ProbComp (List Bool × List Bool)
  /-- `FS.Update(n, i, sk_i) → sk_{i+1}`. -/
  update : ℕ → ℕ → List Bool → ProbComp (List Bool)
  /-- `FS.Encrypt(n, i, pk, m) → c`. -/
  encrypt : ℕ → ℕ → List Bool → List Bool → ProbComp (List Bool)
  /-- `FS.Decrypt(n, i, sk_i, c) → Option m`. -/
  decrypt : ℕ → ℕ → List Bool → List Bool → Option (List Bool)

namespace KePKE

/-- Iterate `FS.Update` `i` times starting from `(0, sk₀)` to obtain `sk_i`. -/
def updateIter (S : KePKE) (n : ℕ) : ℕ → List Bool → ProbComp (List Bool)
  | 0, sk => pure sk
  | i + 1, sk => do
    let sk' ← S.updateIter n i sk
    S.update n i sk'

@[simp] theorem updateIter_zero (S : KePKE) (n : ℕ) (sk : List Bool) :
    S.updateIter n 0 sk = pure sk := by rfl

@[simp] theorem updateIter_succ (S : KePKE) (n i : ℕ) (sk : List Bool) :
    S.updateIter n (i + 1) sk = (S.updateIter n i sk >>= S.update n i) := by rfl

/-- Correctness of a `ke-PKE` scheme (`main.tex:239`): for every epoch `i < maxEpochs n`, every
valid message `m`, every `(pk, sk₀)` from `FS.KeyGen`, every `sk_i` obtained via `i` calls to
`FS.Update`, and every ciphertext `c` from `FS.Encrypt`, `FS.Decrypt` recovers `some m`. -/
def Correct (S : KePKE) (maxEpochs : ℕ → ℕ)
    (validMsg : ℕ → List Bool → Prop := fun _ _ => True) : Prop :=
  ∀ n pk sk₀, (pk, sk₀) ∈ (ProbComp.eval (S.keyGen n)).support →
    ∀ i < maxEpochs n, ∀ skᵢ, skᵢ ∈ (ProbComp.eval (S.updateIter n i sk₀)).support →
      ∀ m, validMsg n m → ∀ c, c ∈ (ProbComp.eval (S.encrypt n i pk m)).support →
        S.decrypt n i skᵢ c = some m

theorem correct_iff (S : KePKE) (maxEpochs : ℕ → ℕ) (validMsg : ℕ → List Bool → Prop) :
    S.Correct maxEpochs validMsg ↔
      ∀ n pk sk₀, (pk, sk₀) ∈ (ProbComp.eval (S.keyGen n)).support →
        ∀ i < maxEpochs n, ∀ skᵢ, skᵢ ∈ (ProbComp.eval (S.updateIter n i sk₀)).support →
          ∀ m, validMsg n m → ∀ c, c ∈ (ProbComp.eval (S.encrypt n i pk m)).support →
            S.decrypt n i skᵢ c = some m :=
  Iff.rfl

/-- Uniform strict PPT efficiency for the four algorithms of a `ke-PKE` scheme. -/
structure IsPPT (S : KePKE) : Prop where
  /-- `FS.KeyGen` is uniform strict PPT. -/
  keyGen : IsPPTOn encUnary (encPair encBits encBits) S.keyGen
  /-- `FS.Update` is uniform strict PPT. -/
  update : IsPPTOn (encPair encUnary (encPair encNat encBits)) encBits
    (fun ⟨n, i, sk⟩ => S.update n i sk)
  /-- `FS.Encrypt` is uniform strict PPT. -/
  encrypt : IsPPTOn (encPair encUnary (encPair encNat (encPair encBits encBits))) encBits
    (fun ⟨n, i, pk, m⟩ => S.encrypt n i pk m)
  /-- `FS.Decrypt` is deterministic polynomial-time computable. -/
  decrypt : ComputableInPolyTime (fun ⟨n, i, sk, c⟩ => S.decrypt n i sk c)
    (encPair encUnary (encPair encNat (encPair encBits encBits))) (encOption encBits)

end KePKE

/-! ### Definition 2: Forward-Secure CPA Security (`fs-CPA`, `main.tex:244–265`) -/

/-- A forward-secure chosen-plaintext (`fs-CPA`, Definition 2, `main.tex:244–265`) adversary
choosing a challenge epoch `j`, two challenge messages `(m₀, m₁)`, and a break-in epoch `i`,
subject to `0 ≤ j < i`, then guessing the challenge bit given `(c, sk_i)`. -/
structure FSCPAAdversary where
  /-- Phase 1: given `(n, pk)`, choose `(j, i, (m₀, m₁))` and saved state `st`. -/
  choose : ℕ → List Bool → ProbComp (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool)
  /-- Phase 2: given `(n, st, c, sk_i)`, output a guess bit `b'`. -/
  guess : ℕ → List Bool → List Bool → List Bool → ProbComp Bool

/-- Encoding of the Phase-1 output `(((j, i), (m₀, m₁)), st)` of an `FSCPAAdversary`. -/
abbrev encFSCPAChoiceOut : (((ℕ × ℕ) × (List Bool × List Bool)) × List Bool) ↪ List Bool :=
  encPair (encPair (encPair encNat encNat) (encPair encBits encBits)) encBits

/-- Encoding of the Phase-2 input `(n, st, c, sk_i)` of an `FSCPAAdversary`. -/
abbrev encFSCPAGuessInput : (ℕ × List Bool × List Bool × List Bool) ↪ List Bool :=
  encPair encUnary (encPair encBits (encPair encBits encBits))

/-- Uniform strict PPT admissibility for both stages of an `FSCPAAdversary`. -/
structure FSCPAAdversary.IsPPT (A : FSCPAAdversary) : Prop where
  /-- Phase 1 is uniform strict PPT. -/
  choose : IsPPTOn (encPair encUnary encBits) encFSCPAChoiceOut (fun ⟨n, pk⟩ => A.choose n pk)
  /-- Phase 2 is uniform strict PPT. -/
  guess : IsPPTOn encFSCPAGuessInput encBool (fun ⟨n, st, c, sk⟩ => A.guess n st c sk)

/-- Single-sided `fs-CPA` trial for challenge bit `b` (`main.tex:244–265`):
samples `(pk, sk₀) ← FS.KeyGen`, receives `((j, i), (m₀, m₁), st)` from `A.choose`, checks
`j < i < maxEpochs n` and `validMsg n m₀ m₁`, encrypts `m_b` at epoch `j`, evolves `sk₀` to
epoch `i`, and returns `A.guess`. Invalid queries return `false` in both worlds. -/
def KePKE.fsCPATrial (S : KePKE) (maxEpochs : ℕ → ℕ)
    (validMsg : ℕ → List Bool → List Bool → Bool)
    (A : FSCPAAdversary) (b : Bool) (n : ℕ) : ProbComp Bool := do
  let keys ← S.keyGen n
  let choice ← A.choose n keys.1
  let j := choice.1.1.1
  let i := choice.1.1.2
  let m₀ := choice.1.2.1
  let m₁ := choice.1.2.2
  if j < i ∧ i < maxEpochs n ∧ validMsg n m₀ m₁ = true then
    let c ← S.encrypt n j keys.1 (if b then m₁ else m₀)
    let skᵢ ← S.updateIter n i keys.2
    A.guess n choice.2 c skᵢ
  else
    return false

/-- The bit-guessing `fs-CPA` game (`main.tex:244–265`): sample `b ←^R Bool`, run
`S.fsCPATrial ... b n`, and win iff `b' == b`. -/
noncomputable def KePKE.fsCPAGame (S : KePKE) (maxEpochs : ℕ → ℕ)
    (validMsg : ℕ → List Bool → List Bool → Bool)
    (A : FSCPAAdversary) (n : ℕ) : ProbComp Bool :=
  Experiment.guessBit (fun b => S.fsCPATrial maxEpochs validMsg A b n)

/-- `eval` characterization of `KePKE.fsCPATrial`. -/
theorem KePKE.eval_fsCPATrial (S : KePKE) (maxEpochs : ℕ → ℕ)
    (validMsg : ℕ → List Bool → List Bool → Bool)
    (A : FSCPAAdversary) (b : Bool) (n : ℕ) :
    ProbComp.eval (S.fsCPATrial maxEpochs validMsg A b n) =
      (ProbComp.eval (S.keyGen n)).bind fun keys =>
        (ProbComp.eval (A.choose n keys.1)).bind fun choice =>
          if choice.1.1.1 < choice.1.1.2 ∧ choice.1.1.2 < maxEpochs n ∧
              validMsg n choice.1.2.1 choice.1.2.2 = true then
            (ProbComp.eval (S.encrypt n choice.1.1.1 keys.1
              (if b then choice.1.2.2 else choice.1.2.1))).bind fun c =>
              (ProbComp.eval (S.updateIter n choice.1.1.2 keys.2)).bind fun skᵢ =>
                ProbComp.eval (A.guess n choice.2 c skᵢ)
          else
            PMF.pure false := by
  simp only [KePKE.fsCPATrial, ProbComp.eval_bind]
  congr 1; funext keys; congr 1; funext choice
  split_ifs <;> simp only [ProbComp.eval_bind, ProbComp.eval_pure]

/-- `eval` characterization of `KePKE.fsCPAGame`. -/
theorem KePKE.eval_fsCPAGame (S : KePKE) (maxEpochs : ℕ → ℕ)
    (validMsg : ℕ → List Bool → List Bool → Bool)
    (A : FSCPAAdversary) (n : ℕ) :
    ProbComp.eval (S.fsCPAGame maxEpochs validMsg A n) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbComp.eval (S.fsCPATrial maxEpochs validMsg A b n)).map (· == b) :=
  Experiment.eval_guessBit _

/-- Forward-secure CPA security (`fs-CPA`, Definition 2, `main.tex:244–265`): every PPT
adversary has negligible winning advantage in `S.fsCPAGame`. -/
def KePKE.IsFSCPA (S : KePKE) (maxEpochs : ℕ → ℕ)
    (validMsg : ℕ → List Bool → List Bool → Bool := fun _ m₀ m₁ => m₀.length == m₁.length) :
    Prop :=
  ∀ A : FSCPAAdversary, A.IsPPT →
    Negligible (fun n =>
      Game.guessingAdvantage (ProbComp.eval (S.fsCPAGame maxEpochs validMsg A n)))

/-- `KePKE.IsFSCPA` holds iff the `false` and `true` trials are computationally
indistinguishable. -/
theorem KePKE.isFSCPA_iff_indistinguishable (S : KePKE) (maxEpochs : ℕ → ℕ)
    (validMsg : ℕ → List Bool → List Bool → Bool) :
    S.IsFSCPA maxEpochs validMsg ↔
      Game.Indistinguishable
        (fun A n => ProbComp.eval (S.fsCPATrial maxEpochs validMsg A false n))
        (fun A n => ProbComp.eval (S.fsCPATrial maxEpochs validMsg A true n))
        FSCPAAdversary.IsPPT := by
  constructor
  · intro h A hA
    have hmul : Negligible (fun n =>
        2 * Game.guessingAdvantage (ProbComp.eval (S.fsCPAGame maxEpochs validMsg A n))) :=
      (h A hA).const_mul 2
    refine negligible_of_le hmul fun n => ?_
    dsimp only
    have heq := Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit
      (fun b => S.fsCPATrial maxEpochs validMsg A b n)
    exact le_of_eq heq
  · intro h A hA
    have hneg : Negligible (fun n =>
        Game.advantage
          (ProbComp.eval (S.fsCPATrial maxEpochs validMsg A false n))
          (ProbComp.eval (S.fsCPATrial maxEpochs validMsg A true n))) := h A hA
    refine negligible_of_le hneg fun n => ?_
    have heq := Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit
      (fun b => S.fsCPATrial maxEpochs validMsg A b n)
    change _ ≤ Experiment.advantage _ _
    rw [heq, KePKE.fsCPAGame]
    have hle : (1 : ℝ≥0) ≤ 2 := by norm_num
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hle (zero_le (a := _))

/-! ### Definition 3: Kuhn's Privacy Game and `RM\bar{L}` (`main.tex:322–348`) -/

/-- A message event in a conversation scenario transcript (`main.tex:330, 348`). -/
@[ext] structure ConversationMessage where
  /-- Sender identifier. -/
  sender : ℕ
  /-- Intended recipient identifier. -/
  recipient : ℕ
  /-- Epoch in which the message is sent. -/
  epoch : ℕ
  /-- Message payload. -/
  payload : List Bool
  deriving DecidableEq

/-- A conversation scenario is a list of message events (`main.tex:330`). -/
abbrev Scenario : Type := List ConversationMessage

/-- Encoding of a single `ConversationMessage`. -/
def encConversationMessage : ConversationMessage ↪ List Bool where
  toFun m := encPair encNat (encPair encNat (encPair encNat encBits))
    (m.sender, m.recipient, m.epoch, m.payload)
  inj' a b h := by
    have hp := (encPair encNat (encPair encNat (encPair encNat encBits))).injective h
    rcases a with ⟨s₁, r₁, e₁, p₁⟩
    rcases b with ⟨s₂, r₂, e₂, p₂⟩
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- Encoding of a `Scenario`. -/
abbrev encScenario : Scenario ↪ List Bool := encList encConversationMessage

/-- A Kuhn privacy adversary (`main.tex:322–346`) parameterized by scenario type `Scen` and
protocol observation type `Obs`. -/
structure KuhnAdversary (Scen Obs : Type) where
  /-- Send two challenge scenarios `(r₀, r₁)` and save state `st`. -/
  choose : ℕ → ProbComp ((Scen × Scen) × List Bool)
  /-- Given saved state `st` and protocol output `Π(r_b)`, guess `b'`. -/
  guess : ℕ → List Bool → Obs → ProbComp Bool

/-- Uniform strict PPT admissibility for a `KuhnAdversary`. -/
structure KuhnAdversary.IsPPT {Scen Obs : Type}
    (encScen : Scen ↪ List Bool) (encObs : Obs ↪ List Bool)
    (A : KuhnAdversary Scen Obs) : Prop where
  /-- Scenario selection is uniform strict PPT. -/
  choose : IsPPTOn encUnary (encPair (encPair encScen encScen) encBits) A.choose
  /-- Guessing stage is uniform strict PPT. -/
  guess : IsPPTOn (encPair encUnary (encPair encBits encObs)) encBool
    (fun ⟨n, st, out⟩ => A.guess n st out)

/-- Single-sided Kuhn privacy trial for fixed challenge bit `b` (`main.tex:322–346`). -/
def kuhnPrivacyTrial {Scen Obs : Type}
    (valid : ℕ → Scen → Scen → Bool) (proto : ℕ → Scen → ProbComp Obs)
    (A : KuhnAdversary Scen Obs) (b : Bool) (n : ℕ) : ProbComp Bool := do
  let choice ← A.choose n
  if valid n choice.1.1 choice.1.2 then
    let out ← proto n (if b then choice.1.2 else choice.1.1)
    A.guess n choice.2 out
  else
    return false

/-- Kuhn's Privacy Game (`main.tex:322–346`, Kuhn et al. 2019): challenger samples `b ←^R Bool`,
validates `(r₀, r₁)` under notion `X`, runs `proto n r_b`, and checks `b' == b`. -/
noncomputable def kuhnPrivacyGame {Scen Obs : Type}
    (valid : ℕ → Scen → Scen → Bool) (proto : ℕ → Scen → ProbComp Obs)
    (A : KuhnAdversary Scen Obs) (n : ℕ) : ProbComp Bool :=
  Experiment.guessBit (fun b => kuhnPrivacyTrial valid proto A b n)

/-- A protocol `proto` fulfills privacy notion `valid` (Definition 3, `main.tex:345`) if every
PPT adversary has negligible winning advantage in Kuhn's privacy game. -/
def SatisfiesPrivacyNotion {Scen Obs : Type}
    (encScen : Scen ↪ List Bool) (encObs : Obs ↪ List Bool)
    (valid : ℕ → Scen → Scen → Bool) (proto : ℕ → Scen → ProbComp Obs) : Prop :=
  ∀ A : KuhnAdversary Scen Obs, A.IsPPT encScen encObs →
    Negligible (fun n => Game.guessingAdvantage (ProbComp.eval (kuhnPrivacyGame valid proto A n)))

/-- `eval` characterization of `kuhnPrivacyTrial`. -/
theorem eval_kuhnPrivacyTrial {Scen Obs : Type}
    (valid : ℕ → Scen → Scen → Bool) (proto : ℕ → Scen → ProbComp Obs)
    (A : KuhnAdversary Scen Obs) (b : Bool) (n : ℕ) :
    ProbComp.eval (kuhnPrivacyTrial valid proto A b n) =
      (ProbComp.eval (A.choose n)).bind fun choice =>
        if valid n choice.1.1 choice.1.2 then
          (ProbComp.eval (proto n (if b then choice.1.2 else choice.1.1))).bind fun out =>
            ProbComp.eval (A.guess n choice.2 out)
        else
          PMF.pure false := by
  simp only [kuhnPrivacyTrial, ProbComp.eval_bind]
  congr 1; funext choice
  split_ifs <;> simp only [ProbComp.eval_bind, ProbComp.eval_pure]

/-- `eval` characterization of `kuhnPrivacyGame`. -/
theorem eval_kuhnPrivacyGame {Scen Obs : Type}
    (valid : ℕ → Scen → Scen → Bool) (proto : ℕ → Scen → ProbComp Obs)
    (A : KuhnAdversary Scen Obs) (n : ℕ) :
    ProbComp.eval (kuhnPrivacyGame valid proto A n) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbComp.eval (kuhnPrivacyTrial valid proto A b n)).map (· == b) :=
  Experiment.eval_guessBit _

/-- Kuhn privacy holds iff the `false` and `true` trials are computationally indistinguishable. -/
theorem satisfiesPrivacyNotion_iff_indistinguishable {Scen Obs : Type}
    (encScen : Scen ↪ List Bool) (encObs : Obs ↪ List Bool)
    (valid : ℕ → Scen → Scen → Bool) (proto : ℕ → Scen → ProbComp Obs) :
    SatisfiesPrivacyNotion encScen encObs valid proto ↔
      Game.Indistinguishable
        (fun A n => ProbComp.eval (kuhnPrivacyTrial valid proto A false n))
        (fun A n => ProbComp.eval (kuhnPrivacyTrial valid proto A true n))
        (KuhnAdversary.IsPPT encScen encObs) := by
  constructor
  · intro h A hA
    have hmul : Negligible (fun n =>
        2 * Game.guessingAdvantage (ProbComp.eval (kuhnPrivacyGame valid proto A n))) :=
      (h A hA).const_mul 2
    refine negligible_of_le hmul fun n => ?_
    dsimp only
    exact le_of_eq (Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit
      (fun b => kuhnPrivacyTrial valid proto A b n))
  · intro h A hA
    have hneg : Negligible (fun n =>
        Game.advantage
          (ProbComp.eval (kuhnPrivacyTrial valid proto A false n))
          (ProbComp.eval (kuhnPrivacyTrial valid proto A true n))) := h A hA
    refine negligible_of_le hneg fun n => ?_
    have heq := Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit
      (fun b => kuhnPrivacyTrial valid proto A b n)
    change _ ≤ Experiment.advantage _ _
    rw [heq, kuhnPrivacyGame]
    have hle : (1 : ℝ≥0) ≤ 2 := by norm_num
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hle (zero_le (a := _))

/-- Validity predicate for Receiver-Message Unlinkability `RM\bar{L}` (`main.tex:348`):
1. Neither scenario is empty;
2. Scenarios have equal length and differ only in the recipients of messages;
3. Each recipient receives the same number of messages in `r₀` and `r₁`. -/
def rmlValid (r₀ r₁ : Scenario) : Bool :=
  !r₀.isEmpty &&
  !r₁.isEmpty &&
  (r₀.length == r₁.length) &&
  ((r₀.zip r₁).all fun p =>
    (p.1.sender == p.2.sender) &&
    (p.1.epoch == p.2.epoch) &&
    (p.1.payload == p.2.payload)) &&
  ((r₀.map (·.recipient) ++ r₁.map (·.recipient)).all fun u =>
    (r₀.filter (fun m => m.recipient == u)).length ==
    (r₁.filter (fun m => m.recipient == u)).length)

/-- Logical characterization of `rmlValid`. -/
theorem rmlValid_eq_true_iff (r₀ r₁ : Scenario) :
    rmlValid r₀ r₁ = true ↔
      r₀ ≠ [] ∧ r₁ ≠ [] ∧ r₀.length = r₁.length ∧
      (∀ p ∈ r₀.zip r₁, p.1.sender = p.2.sender ∧ p.1.epoch = p.2.epoch ∧
        p.1.payload = p.2.payload) ∧
      (∀ u ∈ r₀.map (·.recipient) ++ r₁.map (·.recipient),
        (r₀.filter (fun m => m.recipient == u)).length =
          (r₁.filter (fun m => m.recipient == u)).length) := by
  simp only [rmlValid, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    beq_iff_eq, List.all_eq_true, and_assoc]

/-! ### Definition 4: HIBE, Delegation Invariance, and `PR-HID-CPA` (`main.tex:472–491, 778–817`) -/

/-- A hierarchical identity-based encryption KEM (`HIBE`, Definition 4, `main.tex:472–491`,
Blazy et al. 2014), together with the public-parameter key/ciphertext sampler `sampleKC`
(`main.tex:757, 780–782`) that depends only on the security parameter and public group
parameters. -/
structure HIBE where
  /-- `HIBE.KeyGen(n) → (pk, msk)`. -/
  keyGen : ℕ → ProbComp (List Bool × List Bool)
  /-- `HIBE.SkGen(n, msk, id) → (usk_id, udk_id)`. -/
  skGen : ℕ → List Bool → EpochId → ProbComp (List Bool × List Bool)
  /-- `HIBE.Del(n, usk_id, udk_id, id, id') → (usk_{id'}, udk_{id'})`. -/
  del : ℕ → List Bool → List Bool → EpochId → EpochId → ProbComp (List Bool × List Bool)
  /-- `HIBE.Enc(n, pk, id) → (K, C)`. -/
  enc : ℕ → List Bool → EpochId → ProbComp (List Bool × List Bool)
  /-- `HIBE.Dec(n, usk_id, id, C) → Option K`. -/
  dec : ℕ → List Bool → EpochId → List Bool → Option (List Bool)
  /-- Uniform sampling `(K, C) ←^R K × C` from the public-parameter key and ciphertext spaces
  (`main.tex:757, 780–782`). -/
  sampleKC : ℕ → ProbComp (List Bool × List Bool)

namespace HIBE

/-- Decapsulation correctness of a HIBE up to hierarchy depth `depth n`. -/
def Correct (H : HIBE) (depth : ℕ → ℕ) : Prop :=
  ∀ n pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
    ∀ id : EpochId, id.length ≤ depth n →
      ∀ usk udk, (usk, udk) ∈ (ProbComp.eval (H.skGen n msk id)).support →
        ∀ k ct, (k, ct) ∈ (ProbComp.eval (H.enc n pk id)).support →
          H.dec n usk id ct = some k

theorem correct_iff (H : HIBE) (depth : ℕ → ℕ) :
    H.Correct depth ↔
      ∀ n pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
        ∀ id : EpochId, id.length ≤ depth n →
          ∀ usk udk, (usk, udk) ∈ (ProbComp.eval (H.skGen n msk id)).support →
            ∀ k ct, (k, ct) ∈ (ProbComp.eval (H.enc n pk id)).support →
              H.dec n usk id ct = some k :=
  Iff.rfl

/-- Rerandomizing delegation invariance (Blazy et al. 2014; Canetti et al. 2003): delegating a
supported key `(usk, udk)` for `id` to a child `id ++ [c]` produces the exact same distribution
as freshly extracting a key via `HIBE.SkGen(msk, id ++ [c])`. -/
def DelegationInvariant (H : HIBE) (depth : ℕ → ℕ) : Prop :=
  ∀ n pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
    ∀ id : EpochId, id.length < depth n →
      ∀ usk udk, (usk, udk) ∈ (ProbComp.eval (H.skGen n msk id)).support →
        ∀ c : Bool,
          ProbComp.eval (H.del n usk udk id (id ++ [c])) =
            ProbComp.eval (H.skGen n msk (id ++ [c]))

theorem delegationInvariant_iff (H : HIBE) (depth : ℕ → ℕ) :
    H.DelegationInvariant depth ↔
      ∀ n pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
        ∀ id : EpochId, id.length < depth n →
          ∀ usk udk, (usk, udk) ∈ (ProbComp.eval (H.skGen n msk id)).support →
            ∀ c : Bool,
              ProbComp.eval (H.del n usk udk id (id ++ [c])) =
                ProbComp.eval (H.skGen n msk (id ++ [c])) :=
  Iff.rfl

/-- Uniform strict PPT efficiency for all algorithms of a HIBE scheme. -/
structure IsPPT (H : HIBE) : Prop where
  /-- `HIBE.KeyGen` is uniform strict PPT. -/
  keyGen : IsPPTOn encUnary (encPair encBits encBits) H.keyGen
  /-- `HIBE.SkGen` is uniform strict PPT. -/
  skGen : IsPPTOn (encPair encUnary (encPair encBits encBits)) (encPair encBits encBits)
    (fun ⟨n, msk, id⟩ => H.skGen n msk id)
  /-- `HIBE.Del` is uniform strict PPT. -/
  del : IsPPTOn
    (encPair encUnary (encPair encBits (encPair encBits (encPair encBits encBits))))
    (encPair encBits encBits)
    (fun ⟨n, usk, udk, id, id'⟩ => H.del n usk udk id id')
  /-- `HIBE.Enc` is uniform strict PPT. -/
  enc : IsPPTOn (encPair encUnary (encPair encBits encBits)) (encPair encBits encBits)
    (fun ⟨n, pk, id⟩ => H.enc n pk id)
  /-- `HIBE.Dec` is deterministic polynomial-time computable. -/
  dec : ComputableInPolyTime (fun ⟨n, usk, id, c⟩ => H.dec n usk id c)
    (encPair encUnary (encPair encBits (encPair encBits encBits))) (encOption encBits)
  /-- `sampleKC` is uniform strict PPT. -/
  sampleKC : IsPPTOn encUnary (encPair encBits encBits) H.sampleKC

end HIBE

/-- Oracle operations of the `PR-HID-CPA` and `IND-HID-CPA` HIBE security games
(`main.tex:786–816`, Blazy et al. 2014). -/
inductive PRHIDOp : Type
  /-- Secret-key extraction oracle `USKGen(id)`. -/
  | uskGen
  /-- Single challenge encapsulation oracle `Enc(id*)`. -/
  | enc
  deriving DecidableEq

instance : Fintype PRHIDOp where
  elems := {.uskGen, .enc}
  complete x := by cases x <;> simp

/-- State tracked by the `PR-HID-CPA` / `IND-HID-CPA` challenger. -/
@[ext] structure PRHIDState where
  /-- Identities queried to `USKGen`. -/
  queriedIds : List EpochId
  /-- Challenge identity submitted to `Enc` (at most one challenge). -/
  challengeId : Option EpochId

/-- Post-condition of the `PR-HID-CPA` game (`main.tex:815–816`): a challenge identity `id*`
was submitted, and no queried `USKGen` identity is a prefix of `id*`. -/
def PRHIDState.admissible (st : PRHIDState) : Bool :=
  match st.challengeId with
  | none => false
  | some idStar => st.queriedIds.all (fun q => !decide (q <+: idStar))

@[simp] theorem PRHIDState.admissible_none (qs : List EpochId) :
    PRHIDState.admissible { queriedIds := qs, challengeId := none } = false := by rfl

theorem PRHIDState.admissible_some (qs : List EpochId) (idStar : EpochId) :
    PRHIDState.admissible { queriedIds := qs, challengeId := some idStar } =
      qs.all (fun q => !decide (q <+: idStar)) := by rfl

theorem PRHIDState.admissible_eq_true_iff (st : PRHIDState) :
    st.admissible = true ↔
      ∃ idStar, st.challengeId = some idStar ∧ ∀ q ∈ st.queriedIds, ¬ (q <+: idStar) := by
  rcases st with ⟨qs, cid⟩
  cases cid with
  | none => simp [PRHIDState.admissible]
  | some idStar =>
    simp [PRHIDState.admissible, List.all_eq_true]

/-- An adaptive oracle adversary playing `PR-HID-CPA` (or `IND-HID-CPA`) against a HIBE. -/
structure PRHIDAdversary where
  /-- Given `(n, pk)`, interact with `USKGen` and `Enc` oracles and output a guess bit. -/
  run : ℕ → List Bool → WordOracleComp PRHIDOp Bool

/-- Uniform strict oracle PPT admissibility for a `PRHIDAdversary`. -/
def PRHIDAdversary.IsPPT (A : PRHIDAdversary) : Prop :=
  IsOraclePPT (Operation := PRHIDOp) encBool A.run

theorem PRHIDAdversary.isPPT_iff (A : PRHIDAdversary) :
    A.IsPPT ↔ IsOraclePPT (Operation := PRHIDOp) encBool A.run :=
  Iff.rfl

/-- Stateful oracle handler for the `PR-HID-CPA` game (`bit = false`: real `HIBE.Enc`;
`bit = true`: random `(K, C) ←^R K × C` via `H.sampleKC`). -/
def prHIDOracle (H : HIBE) (bit : Bool) (n : ℕ) (pk msk : List Bool) :
    PRHIDOp × List Bool → PRHIDState → ProbComp (List Bool × PRHIDState)
  | (PRHIDOp.uskGen, id), st => do
    let key ← H.skGen n msk id
    return (encPair encBits encBits key, { st with queriedIds := id :: st.queriedIds })
  | (PRHIDOp.enc, idStar), st =>
    match st.challengeId with
    | none => do
      let kc ← if bit then H.sampleKC n else H.enc n pk idStar
      return (encPair encBits encBits kc, { st with challengeId := some idStar })
    | some _ =>
      return ([], st)

@[simp] theorem prHIDOracle_uskGen (H : HIBE) (bit : Bool) (n : ℕ) (pk msk id : List Bool)
    (st : PRHIDState) :
    prHIDOracle H bit n pk msk (PRHIDOp.uskGen, id) st = do
      let key ← H.skGen n msk id
      return (encPair encBits encBits key, { st with queriedIds := id :: st.queriedIds }) := by
  rfl

theorem prHIDOracle_enc_none (H : HIBE) (bit : Bool) (n : ℕ) (pk msk idStar : List Bool)
    (qs : List EpochId) :
    prHIDOracle H bit n pk msk (PRHIDOp.enc, idStar) { queriedIds := qs, challengeId := none } = do
      let kc ← if bit then H.sampleKC n else H.enc n pk idStar
      return (encPair encBits encBits kc, { queriedIds := qs, challengeId := some idStar }) := by
  rfl

theorem prHIDOracle_enc_some (H : HIBE) (bit : Bool) (n : ℕ) (pk msk idStar prev : List Bool)
    (qs : List EpochId) :
    prHIDOracle H bit n pk msk (PRHIDOp.enc, idStar)
      { queriedIds := qs, challengeId := some prev } =
      pure ([], { queriedIds := qs, challengeId := some prev }) := by
  rfl

/-- Single-sided `PR-HID-CPA` experiment (`bit = false`: real encapsulation; `bit = true`:
random `(K, C) ← H.sampleKC n`). Returns `false` if the prefix post-condition is violated. -/
def prHIDCPAGame (H : HIBE) (A : PRHIDAdversary) (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let keys ← H.keyGen n
  let res ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (prHIDOracle H bit n keys.1 keys.2))
    (A.run n keys.1)).run { queriedIds := [], challengeId := none }
  return (if res.2.admissible then res.1 else false)

/-- `eval` characterization of `prHIDCPAGame`. -/
theorem eval_prHIDCPAGame (H : HIBE) (A : PRHIDAdversary) (bit : Bool) (n : ℕ) :
    ProbComp.eval (prHIDCPAGame H A bit n) =
      (ProbComp.eval (H.keyGen n)).bind fun keys =>
        (ProbOracleComp.runWith
          (fun req st => ProbComp.eval (prHIDOracle H bit n keys.1 keys.2 req st))
          (A.run n keys.1) { queriedIds := [], challengeId := none }).map fun res =>
            if res.2.admissible then res.1 else false := by
  simp only [prHIDCPAGame, ProbComp.eval_bind, ProbComp.eval_pure]
  congr 1; funext keys
  rw [ProbOracleComp.eval_run_interpret, ← ProbOracleComp.runWith_eq_run_interpret]
  rfl

/-- **PR-HID-CPA security** (Blazy et al. 2014, cited in `main.tex:778–821`): real and random
HIBE encapsulations are computationally indistinguishable to every oracle-PPT adversary
satisfying the non-prefix post-condition. -/
def HIBE.IsPRHIDCPA (H : HIBE) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (prHIDCPAGame H A false n))
    (fun A n => ProbComp.eval (prHIDCPAGame H A true n))
    PRHIDAdversary.IsPPT

theorem HIBE.isPRHIDCPA_iff (H : HIBE) :
    H.IsPRHIDCPA ↔
      Game.Indistinguishable
        (fun A n => ProbComp.eval (prHIDCPAGame H A false n))
        (fun A n => ProbComp.eval (prHIDCPAGame H A true n))
        PRHIDAdversary.IsPPT :=
  Iff.rfl

/-- Stateful oracle handler for key-indistinguishability `IND-HID-CPA` (`bit = false`: real
`(K, C) ← H.enc`; `bit = true`: `(K_rand, C)` with real `C` and independent random `K_rand`
drawn from `Prod.fst <$> H.sampleKC n`). -/
def indHIDOracle (H : HIBE) (bit : Bool) (n : ℕ) (pk msk : List Bool) :
    PRHIDOp × List Bool → PRHIDState → ProbComp (List Bool × PRHIDState)
  | (PRHIDOp.uskGen, id), st => do
    let key ← H.skGen n msk id
    return (encPair encBits encBits key, { st with queriedIds := id :: st.queriedIds })
  | (PRHIDOp.enc, idStar), st =>
    match st.challengeId with
    | none => do
      let kc ← H.enc n pk idStar
      if bit then
        let kRand ← H.sampleKC n
        return (encPair encBits encBits (kRand.1, kc.2), { st with challengeId := some idStar })
      else
        return (encPair encBits encBits kc, { st with challengeId := some idStar })
    | some _ =>
      return ([], st)

@[simp] theorem indHIDOracle_uskGen (H : HIBE) (bit : Bool) (n : ℕ) (pk msk id : List Bool)
    (st : PRHIDState) :
    indHIDOracle H bit n pk msk (PRHIDOp.uskGen, id) st = do
      let key ← H.skGen n msk id
      return (encPair encBits encBits key, { st with queriedIds := id :: st.queriedIds }) := by
  rfl

theorem indHIDOracle_enc_none (H : HIBE) (bit : Bool) (n : ℕ) (pk msk idStar : List Bool)
    (qs : List EpochId) :
    indHIDOracle H bit n pk msk (PRHIDOp.enc, idStar) { queriedIds := qs, challengeId := none } =
      do
        let kc ← H.enc n pk idStar
        if bit then
          let kRand ← H.sampleKC n
          return (encPair encBits encBits (kRand.1, kc.2),
            { queriedIds := qs, challengeId := some idStar })
        else
          return (encPair encBits encBits kc,
            { queriedIds := qs, challengeId := some idStar }) := by
  rfl

theorem indHIDOracle_enc_some (H : HIBE) (bit : Bool) (n : ℕ) (pk msk idStar prev : List Bool)
    (qs : List EpochId) :
    indHIDOracle H bit n pk msk (PRHIDOp.enc, idStar)
      { queriedIds := qs, challengeId := some prev } =
      pure ([], { queriedIds := qs, challengeId := some prev }) := by
  rfl

/-- Single-sided `IND-HID-CPA` experiment (real key vs. independent random key with real
ciphertext `C`). -/
def indHIDCPAGame (H : HIBE) (A : PRHIDAdversary) (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let keys ← H.keyGen n
  let res ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (indHIDOracle H bit n keys.1 keys.2))
    (A.run n keys.1)).run { queriedIds := [], challengeId := none }
  return (if res.2.admissible then res.1 else false)

/-- `eval` characterization of `indHIDCPAGame`. -/
theorem eval_indHIDCPAGame (H : HIBE) (A : PRHIDAdversary) (bit : Bool) (n : ℕ) :
    ProbComp.eval (indHIDCPAGame H A bit n) =
      (ProbComp.eval (H.keyGen n)).bind fun keys =>
        (ProbOracleComp.runWith
          (fun req st => ProbComp.eval (indHIDOracle H bit n keys.1 keys.2 req st))
          (A.run n keys.1) { queriedIds := [], challengeId := none }).map fun res =>
            if res.2.admissible then res.1 else false := by
  simp only [indHIDCPAGame, ProbComp.eval_bind, ProbComp.eval_pure]
  congr 1; funext keys
  rw [ProbOracleComp.eval_run_interpret, ← ProbOracleComp.runWith_eq_run_interpret]
  rfl

/-- **IND-HID-CPA security** (key indistinguishability for a HIBE-KEM): the encapsulated key is
indistinguishable from an independent random key even given the real ciphertext `C` and
non-prefix secret keys. -/
def HIBE.IsINDHIDCPA (H : HIBE) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (indHIDCPAGame H A false n))
    (fun A n => ProbComp.eval (indHIDCPAGame H A true n))
    PRHIDAdversary.IsPPT

theorem HIBE.isINDHIDCPA_iff (H : HIBE) :
    H.IsINDHIDCPA ↔
      Game.Indistinguishable
        (fun A n => ProbComp.eval (indHIDCPAGame H A false n))
        (fun A n => ProbComp.eval (indHIDCPAGame H A true n))
        PRHIDAdversary.IsPPT :=
  Iff.rfl

/-! ### Symmetric Cipher and KDF (Algorithms 4–5, `main.tex:534–552`) -/

/-- Symmetric data-encapsulation mechanism (`AES.Encrypt`, `AES.Decrypt`) together with the key
derivation function `h` (`main.tex:538, 548`). -/
structure SymCipher where
  /-- Key derivation function `h(K)` mapping a HIBE-encapsulated key to a symmetric key. -/
  kdf : ℕ → List Bool → List Bool
  /-- Symmetric encryption `AES.Encrypt(k, m) → C'`. -/
  encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)
  /-- Symmetric decryption `AES.Decrypt(k, C') → Option m`. -/
  decrypt : ℕ → List Bool → List Bool → Option (List Bool)

namespace SymCipher

/-- Decryption correctness of a symmetric cipher (for keys derived via `kdf`). -/
def Correct (E : SymCipher) (validMsg : ℕ → List Bool → Prop := fun _ _ => True) : Prop :=
  ∀ n k m, validMsg n m →
    ∀ c, c ∈ (ProbComp.eval (E.encrypt n (E.kdf n k) m)).support →
      E.decrypt n (E.kdf n k) c = some m

theorem correct_iff (E : SymCipher) (validMsg : ℕ → List Bool → Prop) :
    E.Correct validMsg ↔
      ∀ n k m, validMsg n m →
        ∀ c, c ∈ (ProbComp.eval (E.encrypt n (E.kdf n k) m)).support →
          E.decrypt n (E.kdf n k) c = some m :=
  Iff.rfl

/-- Uniform strict PPT efficiency of `kdf`, `encrypt`, and `decrypt`. -/
structure IsPPT (E : SymCipher) : Prop where
  /-- `kdf` is computable in polynomial time. -/
  kdf : ComputableInPolyTime (fun ⟨n, k⟩ => E.kdf n k) (encPair encUnary encBits) encBits
  /-- `encrypt` is uniform strict PPT. -/
  encrypt : IsPPTOn (encPair encUnary (encPair encBits encBits)) encBits
    (fun ⟨n, k, m⟩ => E.encrypt n k m)
  /-- `decrypt` is deterministic polynomial-time computable. -/
  decrypt : ComputableInPolyTime (fun ⟨n, k, c⟩ => E.decrypt n k c)
    (encPair encUnary (encPair encBits encBits)) (encOption encBits)

/-- A one-time symmetric-encryption adversary choosing `(m₀, m₁)` and guessing `b'` from `C'`. -/
structure OneTimeAdversary where
  /-- Choose challenge message pair `(m₀, m₁)` and save state `st`. -/
  choose : ℕ → ProbComp ((List Bool × List Bool) × List Bool)
  /-- Given `(n, st, C')`, guess `b'`. -/
  guess : ℕ → List Bool → List Bool → ProbComp Bool

/-- Uniform strict PPT admissibility for a `SymCipher.OneTimeAdversary`. -/
structure OneTimeAdversary.IsPPT (A : OneTimeAdversary) : Prop where
  /-- Phase 1 is uniform strict PPT. -/
  choose : IsPPTOn encUnary (encPair (encPair encBits encBits) encBits) A.choose
  /-- Phase 2 is uniform strict PPT. -/
  guess : IsPPTOn (encPair encUnary (encPair encBits encBits)) encBool
    (fun ⟨n, st, c⟩ => A.guess n st c)

/-- One-time DEM experiment using key distribution `sampleK` and `kdf`. -/
def oneTimeGame (E : SymCipher) (sampleK : ℕ → ProbComp (List Bool))
    (validMsg : ℕ → List Bool → List Bool → Bool)
    (A : OneTimeAdversary) (b : Bool) (n : ℕ) : ProbComp Bool := do
  let choice ← A.choose n
  if validMsg n choice.1.1 choice.1.2 then
    let k ← sampleK n
    let c ← E.encrypt n (E.kdf n k) (if b then choice.1.2 else choice.1.1)
    A.guess n choice.2 c
  else
    return false

/-- `eval` characterization of `SymCipher.oneTimeGame`. -/
theorem eval_oneTimeGame (E : SymCipher) (sampleK : ℕ → ProbComp (List Bool))
    (validMsg : ℕ → List Bool → List Bool → Bool)
    (A : OneTimeAdversary) (b : Bool) (n : ℕ) :
    ProbComp.eval (E.oneTimeGame sampleK validMsg A b n) =
      (ProbComp.eval (A.choose n)).bind fun choice =>
        if validMsg n choice.1.1 choice.1.2 then
          (ProbComp.eval (sampleK n)).bind fun k =>
            (ProbComp.eval (E.encrypt n (E.kdf n k)
              (if b then choice.1.2 else choice.1.1))).bind fun c =>
                ProbComp.eval (A.guess n choice.2 c)
        else
          PMF.pure false := by
  simp only [SymCipher.oneTimeGame, ProbComp.eval_bind]
  congr 1; funext choice
  split_ifs <;> simp only [ProbComp.eval_bind, ProbComp.eval_pure]

/-- One-time IND-CPA security of `E.encrypt ∘ E.kdf` under key sampler `sampleK`. -/
def IsOneTimeINDCPA (E : SymCipher) (sampleK : ℕ → ProbComp (List Bool))
    (validMsg : ℕ → List Bool → List Bool → Bool := fun _ m₀ m₁ => m₀.length == m₁.length) :
    Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (E.oneTimeGame sampleK validMsg A false n))
    (fun A n => ProbComp.eval (E.oneTimeGame sampleK validMsg A true n))
    OneTimeAdversary.IsPPT

theorem isOneTimeINDCPA_iff (E : SymCipher) (sampleK : ℕ → ProbComp (List Bool))
    (validMsg : ℕ → List Bool → List Bool → Bool) :
    E.IsOneTimeINDCPA sampleK validMsg ↔
      Game.Indistinguishable
        (fun A n => ProbComp.eval (E.oneTimeGame sampleK validMsg A false n))
        (fun A n => ProbComp.eval (E.oneTimeGame sampleK validMsg A true n))
        OneTimeAdversary.IsPPT :=
  Iff.rfl

end SymCipher

/-! ### Definition 5: Forward-Secret Anonymity (`FS-ANON`, `main.tex:711–742`) -/

/-- An adversary against the `FS-ANON` game (Definition 5, `main.tex:711–742`). -/
structure FSAnonAdversary where
  /-- Steps 2–3: given `(n, pk₀, pk₁)`, choose challenge message `m` and save state `st`. -/
  choose : ℕ → List Bool → List Bool → ProbComp (List Bool × List Bool)
  /-- Steps 5–7: given `(n, st, c, sk'₀, sk'₁)`, output guess bit `b'`. -/
  guess : ℕ → List Bool → List Bool → List Bool → List Bool → ProbComp Bool

/-- Encoding of the guessing-stage input `(n, st, c, sk'₀, sk'₁)` of an `FSAnonAdversary`. -/
abbrev encFSAnonGuessInput :
    (ℕ × List Bool × List Bool × List Bool × List Bool) ↪ List Bool :=
  encPair encUnary (encPair encBits (encPair encBits (encPair encBits encBits)))

/-- Uniform strict PPT admissibility for both stages of an `FSAnonAdversary`. -/
structure FSAnonAdversary.IsPPT (A : FSAnonAdversary) : Prop where
  /-- Message-selection stage is uniform strict PPT. -/
  choose : IsPPTOn (encPair encUnary (encPair encBits encBits)) (encPair encBits encBits)
    (fun ⟨n, pk₀, pk₁⟩ => A.choose n pk₀ pk₁)
  /-- Guessing stage is uniform strict PPT. -/
  guess : IsPPTOn encFSAnonGuessInput encBool
    (fun ⟨n, st, c, sk₀, sk₁⟩ => A.guess n st c sk₀ sk₁)

namespace KePKE

/-- Single-sided `FS-ANON` trial at challenge epoch `tChal` and break-in epoch `tBreak`
(`main.tex:711–742` is `tChal = 0`, `tBreak = 1`). Generates two key pairs, asks `A.choose` for
message `m`, encrypts `m` at epoch `tChal` under `pk_b`, evolves both secret keys to epoch
`tBreak`, and returns `A.guess`. -/
def fsAnonTrial (S : KePKE) (tChal tBreak : ℕ) (A : FSAnonAdversary) (b : Bool) (n : ℕ) :
    ProbComp Bool := do
  let keys₀ ← S.keyGen n
  let keys₁ ← S.keyGen n
  let choice ← A.choose n keys₀.1 keys₁.1
  let pkB := if b then keys₁.1 else keys₀.1
  let c ← S.encrypt n tChal pkB choice.1
  let sk'₀ ← S.updateIter n tBreak keys₀.2
  let sk'₁ ← S.updateIter n tBreak keys₁.2
  A.guess n choice.2 c sk'₀ sk'₁

/-- The generalized `FS-ANON` bit-guessing game at challenge epoch `tChal` and break-in epoch
`tBreak`: samples `b ←^R Bool`, runs `S.fsAnonTrial tChal tBreak A b n`, and wins iff
`b' == b`. -/
noncomputable def fsAnonGameAt (S : KePKE) (tChal tBreak : ℕ) (A : FSAnonAdversary) (n : ℕ) :
    ProbComp Bool :=
  Experiment.guessBit (fun b => S.fsAnonTrial tChal tBreak A b n)

/-- `eval` characterization of `KePKE.fsAnonTrial`. -/
theorem eval_fsAnonTrial (S : KePKE) (tChal tBreak : ℕ) (A : FSAnonAdversary) (b : Bool) (n : ℕ) :
    ProbComp.eval (S.fsAnonTrial tChal tBreak A b n) =
      (ProbComp.eval (S.keyGen n)).bind fun keys₀ =>
        (ProbComp.eval (S.keyGen n)).bind fun keys₁ =>
          (ProbComp.eval (A.choose n keys₀.1 keys₁.1)).bind fun choice =>
            (ProbComp.eval (S.encrypt n tChal (if b then keys₁.1 else keys₀.1) choice.1)).bind
              fun c =>
                (ProbComp.eval (S.updateIter n tBreak keys₀.2)).bind fun sk'₀ =>
                  (ProbComp.eval (S.updateIter n tBreak keys₁.2)).bind fun sk'₁ =>
                    ProbComp.eval (A.guess n choice.2 c sk'₀ sk'₁) := by
  simp only [KePKE.fsAnonTrial, ProbComp.eval_bind]

/-- `eval` characterization of `KePKE.fsAnonGameAt`. -/
theorem eval_fsAnonGameAt (S : KePKE) (tChal tBreak : ℕ) (A : FSAnonAdversary) (n : ℕ) :
    ProbComp.eval (S.fsAnonGameAt tChal tBreak A n) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbComp.eval (S.fsAnonTrial tChal tBreak A b n)).map (· == b) :=
  Experiment.eval_guessBit _

/-- The literal `FS-ANON` game of Definition 5 (`main.tex:711–742`): challenge at epoch `0`,
secret keys updated once to epoch `1`. -/
noncomputable def fsAnonGame (S : KePKE) (A : FSAnonAdversary) (n : ℕ) : ProbComp Bool :=
  S.fsAnonGameAt 0 1 A n

theorem fsAnonGame_eq (S : KePKE) (A : FSAnonAdversary) (n : ℕ) :
    S.fsAnonGame A n = S.fsAnonGameAt 0 1 A n := by rfl

/-- Generalized multi-epoch `FS-ANON` secrecy at `(tChal, tBreak)` (`main.tex:356`): every PPT
adversary has negligible winning advantage in `S.fsAnonGameAt tChal tBreak`. -/
def IsFSAnonAt (S : KePKE) (tChal tBreak : ℕ) : Prop :=
  ∀ A : FSAnonAdversary, A.IsPPT →
    Negligible (fun n => Game.guessingAdvantage (ProbComp.eval (S.fsAnonGameAt tChal tBreak A n)))

theorem isFSAnonAt_iff (S : KePKE) (tChal tBreak : ℕ) :
    S.IsFSAnonAt tChal tBreak ↔
      ∀ A : FSAnonAdversary, A.IsPPT →
        Negligible (fun n =>
          Game.guessingAdvantage (ProbComp.eval (S.fsAnonGameAt tChal tBreak A n))) :=
  Iff.rfl

/-- **FS-ANON secrecy** (Definition 5, `main.tex:741`): every PPT adversary has negligible
winning advantage in `S.fsAnonGame`. -/
def IsFSAnon (S : KePKE) : Prop := S.IsFSAnonAt 0 1

theorem isFSAnon_iff (S : KePKE) : S.IsFSAnon ↔ S.IsFSAnonAt 0 1 := Iff.rfl

end KePKE

end Papers.arxiv_2603_12871
