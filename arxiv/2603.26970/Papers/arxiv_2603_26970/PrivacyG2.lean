module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Sheng Wang, "HFIPay:
   Privacy-Preserving, Cross-Chain Cryptocurrency Payments to Human-Friendly Identifiers",
   arXiv:2603.26970, https://arxiv.org/abs/2603.26970. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Game.HiddenBit
public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import CslibFrontier.Crypto.Primitives.PRF.MultiKey
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Papers.arxiv_2603_26970.Defs
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# HFIPay Pre-Claim Address Unlinkability (G2) — Section 5.3 (`prop:unlink`)

Formalizes Definition (G2 Metadata-Conditioned Challenge) (`main.tex:765-777`), Proposition 5.2
(Pre-Claim Address Unlinkability, `prop:unlink`, `main.tex:779-792`) in the standard PRF model,
and a sharp separation counterexample showing why collision resistance and handle
non-recoverability alone do not suffice for same-epoch G2 unlinkability without PRF or Random
Oracle pseudorandomness of $H(\texttt{"hfipay:bind"} \| u \| \cdot)$.

The companion module `Papers.arxiv_2603_26970.PrivacyG2Rom` proves the Random Oracle Model
version of Proposition 5.2 with explicit `q / 2^κ + 1 / 2^λ` bounds.

## Main definitions

* `Papers.arxiv_2603_26970.G2Observer`, `g2SameRecipientBranch`, `g2DiffRecipientBranch`,
  `g2ChallengeGame`, `g2Advantage`: exact G2 metadata-conditioned bit-guessing challenge and
  advantage $|\Pr[b' = b] - 1/2|$ (`main.tex:765-777`).
* `Papers.arxiv_2603_26970.bitLeakBind`, `firstBitG2Observer`: explicit 1-bit-leaking domain-
  separated hash construction and $O(1)$ distinguisher separating collision/preimage resistance
  from same-epoch G2 unlinkability (`## Formalization Notes`).
* `Papers.arxiv_2603_26970.g2SamePrfReduction`, `g2DiffPrfReduction`: 2-query single-key and
  2-key PRF reductions wiring G2 directly to `Cslib.Crypto.PRF.Finite` and
  `Cslib.Crypto.PRF.MultiKey`.

## Main results

* `Papers.arxiv_2603_26970.bitLeakBind_collision_implies_base_collision`,
  `bitLeakBind_zero_tail_recovery_le`, `bitLeakBind_g2Advantage_eq_quarter`,
  `bitLeakBind_g2Advantage_not_negligible`: formal separation counterexample showing that a hash
  preserving collision resistance and negligible handle-recovery probability (`≤ 2 / 2^(k+1)`)
  can still suffer constant G2 advantage `1 / 4`.
* `Papers.arxiv_2603_26970.g2Advantage_eq_zero_of_indep_epochs`: exact zero advantage across
  independent binding epochs ($e_1 \ne e_2$).
* `Papers.arxiv_2603_26970.g2Advantage_le_prf` and `g2Advantage_negligible_of_prf`: concrete
  and asymptotic standard-model PRF bounds for Proposition 5.2 (`prop:unlink`).
-/

public section

namespace Papers.arxiv_2603_26970

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Definition (G2 Metadata-Conditioned Challenge, `main.tex:765-777`) -/

/-- Type of a G2 pre-claim observer receiving two funded unclaimed tuples matching public metadata
`m₁` and `m₂` (`main.tex:765-770`). -/
abbrev G2Observer (IntentId Digest : Type) :=
  IntentId → List Byte → Digest → PublicMetadata →
  IntentId → List Byte → Digest → PublicMetadata →
  ProbComp Bool

/-- Same-recipient branch (`b = 0`) of the G2 challenge in a shared epoch (`main.tex:768`):
draw one hidden handle `u`, two independent intent IDs `id₁, id₂`, and form both blinded bindings
under `u`. -/
noncomputable def g2SameRecipientBranch {Handle IntentId Digest : Type}
    (bindFn : Handle → IntentId → Digest)
    (deriveAddr : List Byte → IntentId → List Byte)
    (handleDist : PMF Handle)
    (intentIdDist : PMF IntentId)
    (m₁ m₂ : PublicMetadata)
    (obs : G2Observer IntentId Digest) : Game :=
  handleDist.bind fun u =>
    intentIdDist.bind fun id₁ =>
      intentIdDist.bind fun id₂ =>
        ProbComp.eval (obs id₁ (deriveAddr m₁.chain id₁) (bindFn u id₁) m₁
          id₂ (deriveAddr m₂.chain id₂) (bindFn u id₂) m₂)

/-- Different-recipient branch (`b = 1`) of the G2 challenge (`main.tex:769`):
draw two independent hidden handles `u₁, u₂`, two independent intent IDs `id₁, id₂`, and form the
first blinded binding under `u₁` and the second under `u₂`. -/
noncomputable def g2DiffRecipientBranch {Handle IntentId Digest : Type}
    (bindFn : Handle → IntentId → Digest)
    (deriveAddr : List Byte → IntentId → List Byte)
    (handleDist : PMF Handle)
    (intentIdDist : PMF IntentId)
    (m₁ m₂ : PublicMetadata)
    (obs : G2Observer IntentId Digest) : Game :=
  handleDist.bind fun u₁ =>
    handleDist.bind fun u₂ =>
      intentIdDist.bind fun id₁ =>
        intentIdDist.bind fun id₂ =>
          ProbComp.eval (obs id₁ (deriveAddr m₁.chain id₁) (bindFn u₁ id₁) m₁
            id₂ (deriveAddr m₂.chain id₂) (bindFn u₂ id₂) m₂)

/-- Full bit-guessing G2 experiment (`main.tex:765-777`): sample uniform `b ∈ {false, true}`
(`false` = same recipient, `true` = independent recipients) and return whether `obs`'s guess equals
`b`. -/
noncomputable def g2ChallengeGame {Handle IntentId Digest : Type}
    (bindFn : Handle → IntentId → Digest)
    (deriveAddr : List Byte → IntentId → List Byte)
    (handleDist : PMF Handle)
    (intentIdDist : PMF IntentId)
    (m₁ m₂ : PublicMetadata)
    (obs : G2Observer IntentId Digest) : Game :=
  (PMF.uniformOfFintype Bool).bind fun b =>
    (if b then
      g2DiffRecipientBranch bindFn deriveAddr handleDist intentIdDist m₁ m₂ obs
    else
      g2SameRecipientBranch bindFn deriveAddr handleDist intentIdDist m₁ m₂ obs).map (· == b)

/-- Unlinkability advantage $\mathsf{Adv}^{\mathsf{unlink}}_{\mathsf{HFIPay},\mathcal{O}}
= |\Pr[b' = b] - \frac{1}{2}|$ (`main.tex:773-776`). -/
noncomputable def g2Advantage {Handle IntentId Digest : Type}
    (bindFn : Handle → IntentId → Digest)
    (deriveAddr : List Byte → IntentId → List Byte)
    (handleDist : PMF Handle)
    (intentIdDist : PMF IntentId)
    (m₁ m₂ : PublicMetadata)
    (obs : G2Observer IntentId Digest) : ℝ≥0 :=
  Game.guessingAdvantage
    (g2ChallengeGame bindFn deriveAddr handleDist intentIdDist m₁ m₂ obs)

/-- Coercion identity matching `main.tex:773-776`:
`(g2Advantage ... : ℝ) = |(Pr[b' = b] : ℝ) - 1 / 2|`. -/
theorem coe_g2Advantage {Handle IntentId Digest : Type}
    (bindFn : Handle → IntentId → Digest)
    (deriveAddr : List Byte → IntentId → List Byte)
    (handleDist : PMF Handle)
    (intentIdDist : PMF IntentId)
    (m₁ m₂ : PublicMetadata)
    (obs : G2Observer IntentId Digest) :
    (g2Advantage bindFn deriveAddr handleDist intentIdDist m₁ m₂ obs : ℝ) =
      |(Game.succProbability (g2ChallengeGame bindFn deriveAddr handleDist intentIdDist
          m₁ m₂ obs) : ℝ) - 1 / 2| :=
  Game.coe_guessingAdvantage _

/-- Different-epoch G2 unlinkability: when `m₁` and `m₂` lie in distinct epochs whose handles
`u_{B,e₁}` and `u_{B,e₂}` are drawn independently from the same distribution `handleDist` as
independent recipients, both branches are identical and the advantage is `0`. -/
theorem g2Advantage_eq_zero_of_indep_epochs {Handle IntentId Digest : Type}
    (bindFn : Handle → IntentId → Digest)
    (deriveAddr : List Byte → IntentId → List Byte)
    (handleDist : PMF Handle)
    (intentIdDist : PMF IntentId)
    (m₁ m₂ : PublicMetadata)
    (obs : G2Observer IntentId Digest) :
    Game.guessingAdvantage
      ((PMF.uniformOfFintype Bool).bind fun b =>
        (g2DiffRecipientBranch bindFn deriveAddr handleDist intentIdDist m₁ m₂ obs).map
          (· == b)) = 0 := by
  have h2 := Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq
    (fun _ : Bool => g2DiffRecipientBranch bindFn deriveAddr handleDist intentIdDist m₁ m₂ obs)
  rw [Game.advantage_self] at h2
  exact (mul_eq_zero.mp h2.symm).resolve_left (by norm_num)

/-- Auxiliary-randomness reduction for G2: any observer receiving two fresh independent uniform
auxiliary values (such as freshly sampled destination addresses in Proposition 5.3) has exact
guessing advantage equal to `g2Advantage` of the pre-claim observer that samples those auxiliary
values internally. -/
theorem g2Advantage_with_fresh_aux {Handle IntentId Digest Aux : Type}
    [Fintype Aux] [Nonempty Aux]
    (bindFn : Handle → IntentId → Digest)
    (deriveAddr : List Byte → IntentId → List Byte)
    (handleDist : PMF Handle)
    (intentIdDist : PMF IntentId)
    (m₁ m₂ : PublicMetadata)
    (auxObs : IntentId → List Byte → Digest → PublicMetadata → Aux →
      IntentId → List Byte → Digest → PublicMetadata → Aux → ProbComp Bool) :
    Game.guessingAdvantage
      ((PMF.uniformOfFintype Bool).bind fun b =>
        (if b then
          handleDist.bind fun u₁ =>
            handleDist.bind fun u₂ =>
              intentIdDist.bind fun id₁ =>
                intentIdDist.bind fun id₂ =>
                  (PMF.uniformOfFintype Aux).bind fun a₁ =>
                    (PMF.uniformOfFintype Aux).bind fun a₂ =>
                      ProbComp.eval (auxObs id₁ (deriveAddr m₁.chain id₁) (bindFn u₁ id₁) m₁ a₁
                        id₂ (deriveAddr m₂.chain id₂) (bindFn u₂ id₂) m₂ a₂)
        else
          handleDist.bind fun u =>
            intentIdDist.bind fun id₁ =>
              intentIdDist.bind fun id₂ =>
                (PMF.uniformOfFintype Aux).bind fun a₁ =>
                  (PMF.uniformOfFintype Aux).bind fun a₂ =>
                    ProbComp.eval (auxObs id₁ (deriveAddr m₁.chain id₁) (bindFn u id₁) m₁ a₁
                      id₂ (deriveAddr m₂.chain id₂) (bindFn u id₂) m₂ a₂)).map (· == b)) =
    g2Advantage bindFn deriveAddr handleDist intentIdDist m₁ m₂
      (fun id₁ addr₁ r₁ meta₁ id₂ addr₂ r₂ meta₂ => do
        let a₁ ← ProbComp.uniform Aux
        let a₂ ← ProbComp.uniform Aux
        auxObs id₁ addr₁ r₁ meta₁ a₁ id₂ addr₂ r₂ meta₂ a₂) := by
  unfold g2Advantage g2ChallengeGame g2SameRecipientBranch g2DiffRecipientBranch
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform]

/-! ### Separation Counterexample: Collision + Preimage Resistance Do Not Imply G2 Unlinkability -/

/-- A 1-bit-leaking domain-separated blinding function over `(k + 1)`-bit handles and digests:
prepends the first bit `u 0` of the handle to any `k`-bit base hash `base u id`. -/
@[expose] def bitLeakBind {IntentId : Type} {k : ℕ}
    (base : BitString (k + 1) → IntentId → BitString k)
    (u : BitString (k + 1)) (id : IntentId) : BitString (k + 1) :=
  Fin.cons (u 0) (base u id)

/-- Prepending `u 0` never introduces new collisions: any collision of `bitLeakBind base` is
immediately a collision of `base`. -/
theorem bitLeakBind_collision_implies_base_collision {IntentId : Type} {k : ℕ}
    (base : BitString (k + 1) → IntentId → BitString k)
    {u₁ u₂ : BitString (k + 1)} {id₁ id₂ : IntentId}
    (hEq : bitLeakBind base u₁ id₁ = bitLeakBind base u₂ id₂) :
    base u₁ id₁ = base u₂ id₂ := by
  funext i
  have h := congrFun hEq i.succ
  simpa only [bitLeakBind, Fin.cons_succ] using h

/-- Trivial $O(1)$ G2 observer attacking `bitLeakBind`: outputs `false` (same recipient) iff
`ρ₁ 0 = ρ₂ 0`, and `true` (different recipients) otherwise. -/
@[expose] def firstBitG2Observer {IntentId : Type} {k : ℕ} :
    G2Observer IntentId (BitString (k + 1)) :=
  fun _ _ rho₁ _ _ _ rho₂ _ => pure (!(rho₁ 0 == rho₂ 0))

/-- For the all-zero tail `base₀ := fun _ _ _ => false`, even a computationally unbounded adversary
given `(id, bitLeakBind base₀ u id)` recovers a uniformly sampled `(k + 1)`-bit handle `u` with
probability at most `2 / 2 ^ (k + 1)` (information-theoretically negligible in `k`). -/
theorem bitLeakBind_zero_tail_recovery_le {IntentId : Type} {k : ℕ}
    (id : IntentId) (attacker : BitString (k + 1) → BitString (k + 1)) :
    (PMF.uniformOfFintype (BitString (k + 1))).toOuterMeasure
        {u : BitString (k + 1) |
          attacker (bitLeakBind (fun _ _ => fun _ => false) u id) = u} ≤
      (2 : ℝ≥0∞) / (2 ^ (k + 1) : ℝ≥0∞) := by
  classical
  let z : BitString k := fun _ => false
  let cF : BitString (k + 1) := attacker (Fin.cons false z)
  let cT : BitString (k + 1) := attacker (Fin.cons true z)
  let S : Finset (BitString (k + 1)) := {cF, cT}
  have hsub : {u : BitString (k + 1) |
      attacker (bitLeakBind (fun _ _ => z) u id) = u} ⊆ (S : Set (BitString (k + 1))) := by
    intro u hu
    simp only [Set.mem_ofPred_eq, bitLeakBind] at hu
    simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton]
    cases hb : u 0
    · left
      rw [hb] at hu
      exact hu.symm
    · right
      rw [hb] at hu
      exact hu.symm
  have hcard : (S.card : ℝ≥0∞) ≤ 2 := by
    exact_mod_cast Finset.card_le_two (a := cF) (b := cT)
  calc (PMF.uniformOfFintype (BitString (k + 1))).toOuterMeasure
        {u : BitString (k + 1) | attacker (bitLeakBind (fun _ _ => z) u id) = u}
      ≤ (PMF.uniformOfFintype (BitString (k + 1))).toOuterMeasure
          (S : Set (BitString (k + 1))) :=
        MeasureTheory.OuterMeasure.mono _ hsub
    _ = ∑ u ∈ S, (PMF.uniformOfFintype (BitString (k + 1))) u :=
        PMF.toOuterMeasure_apply_finset _ _
    _ = (S.card : ℝ≥0∞) / (Fintype.card (BitString (k + 1)) : ℝ≥0∞) := by
        simp [PMF.uniformOfFintype_apply, div_eq_mul_inv]
    _ = (S.card : ℝ≥0∞) / (2 ^ (k + 1) : ℝ≥0∞) := by
        simp [BitString]
    _ ≤ (2 : ℝ≥0∞) / (2 ^ (k + 1) : ℝ≥0∞) := by
        gcongr

/-- Separation counterexample (`## Formalization Notes` for `prop:unlink`, `main.tex:779-792`):
for **any** base hash `base` (including any collision-resistant and preimage-resistant hash),
`bitLeakBind base` suffers exact constant G2 unlinkability advantage `1 / 4` against the $O(1)$
observer `firstBitG2Observer` in any same-epoch challenge. -/
theorem bitLeakBind_g2Advantage_eq_quarter {IntentId : Type} {k : ℕ}
    (base : BitString (k + 1) → IntentId → BitString k)
    (deriveAddr : List Byte → IntentId → List Byte)
    (intentIdDist : PMF IntentId)
    (m₁ m₂ : PublicMetadata) :
    g2Advantage (bitLeakBind base) deriveAddr
      (PMF.uniformOfFintype (BitString (k + 1))) intentIdDist m₁ m₂
      firstBitG2Observer = 1 / 4 := by
  have hSame :
      g2SameRecipientBranch (bitLeakBind base) deriveAddr
        (PMF.uniformOfFintype (BitString (k + 1))) intentIdDist m₁ m₂
        firstBitG2Observer = PMF.pure false := by
    unfold g2SameRecipientBranch firstBitG2Observer
    have hinner : ∀ (u : BitString (k + 1)) (id₁ id₂ : IntentId),
        ProbComp.eval (pure (!(bitLeakBind base u id₁ 0 == bitLeakBind base u id₂ 0))) =
          PMF.pure false := by
      intro u id₁ id₂
      simp [bitLeakBind, ProbComp.eval_pure]
    simp_rw [hinner, PMF.bind_const]
  have hHeadDist :
      (PMF.uniformOfFintype (BitString (k + 1))).map (fun u : BitString (k + 1) => u 0) =
        PMF.uniformOfFintype Bool := by
    let e : BitString (k + 1) ≃ Bool × BitString k :=
      { toFun := fun u => (u 0, fun i => u i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun u => by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp
        right_inv := fun ⟨b, t⟩ => by
          ext <;> simp }
    have hmap : (PMF.uniformOfFintype (BitString (k + 1))).map (fun u => u 0) =
        ((PMF.uniformOfFintype (BitString (k + 1))).map e).map Prod.fst := by
      rw [PMF.map_comp]
      rfl
    rw [hmap, PMF.uniformOfFintype_map_equiv e]
    ext b
    rw [PMF.map_apply, PMF.uniformOfFintype_apply]
    trans (∑ p ∈ Finset.univ.filter (fun p : Bool × BitString k => b = p.1),
        (Fintype.card (Bool × BitString k) : ℝ≥0∞)⁻¹)
    · rw [tsum_eq_sum (s := Finset.univ) (fun _ h => absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> simp [PMF.uniformOfFintype_apply]
    · rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun p : Bool × BitString k => b = p.1)).card =
          Fintype.card (BitString k) := by
        have hbij : Finset.univ.filter (fun p : Bool × BitString k => b = p.1) =
            Finset.univ.image (fun t : BitString k => (b, t)) := by
          ext ⟨b', t⟩
          simp [eq_comm]
        rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          Finset.card_univ]
      rw [hcard, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by simp))
        (Or.inl (by simp))]
      have hne0 : (Fintype.card (BitString k) : ℝ≥0∞) ≠ 0 := by simp [BitString]
      have hnetop : (Fintype.card (BitString k) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [← mul_assoc, mul_comm (Fintype.card (BitString k) : ℝ≥0∞), mul_assoc,
        ENNReal.mul_inv_cancel hne0 hnetop, mul_one]
  have hDiff :
      g2DiffRecipientBranch (bitLeakBind base) deriveAddr
        (PMF.uniformOfFintype (BitString (k + 1))) intentIdDist m₁ m₂
        firstBitG2Observer = PMF.uniformOfFintype Bool := by
    unfold g2DiffRecipientBranch firstBitG2Observer
    have hinner : ∀ (u₁ u₂ : BitString (k + 1)) (id₁ id₂ : IntentId),
        ProbComp.eval (pure (!(bitLeakBind base u₁ id₁ 0 == bitLeakBind base u₂ id₂ 0))) =
          PMF.pure (!(u₁ 0 == u₂ 0)) := by
      intro u₁ u₂ id₁ id₂
      simp [bitLeakBind, ProbComp.eval_pure]
    simp_rw [hinner, PMF.bind_const]
    have hfact :
        ((PMF.uniformOfFintype (BitString (k + 1))).bind fun u₁ =>
          (PMF.uniformOfFintype (BitString (k + 1))).bind fun u₂ =>
            PMF.pure (!(u₁ 0 == u₂ 0))) =
        ((PMF.uniformOfFintype (BitString (k + 1))).map (fun u => u 0)).bind fun b₁ =>
          ((PMF.uniformOfFintype (BitString (k + 1))).map (fun u => u 0)).map fun b₂ =>
            !(b₁ == b₂) := by
      simp [PMF.map]
    rw [hfact, hHeadDist]
    have hrow : ∀ b₁ : Bool,
        (PMF.uniformOfFintype Bool).map (fun b₂ => !(b₁ == b₂)) = PMF.uniformOfFintype Bool := by
      intro b₁
      exact PMF.uniformOfFintype_map_equiv
        (Equiv.ofBijective (fun b₂ => !(b₁ == b₂)) (by cases b₁ <;> decide))
    simp_rw [hrow, PMF.bind_const]
  have h2 := Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq
    (fun b : Bool => if b then
      g2DiffRecipientBranch (bitLeakBind base) deriveAddr
        (PMF.uniformOfFintype (BitString (k + 1))) intentIdDist m₁ m₂ firstBitG2Observer
    else
      g2SameRecipientBranch (bitLeakBind base) deriveAddr
        (PMF.uniformOfFintype (BitString (k + 1))) intentIdDist m₁ m₂ firstBitG2Observer)
  have h2' :
      Game.advantage (PMF.pure false) (PMF.uniformOfFintype Bool) =
        2 * g2Advantage (bitLeakBind base) deriveAddr
          (PMF.uniformOfFintype (BitString (k + 1))) intentIdDist m₁ m₂ firstBitG2Observer := by
    simpa only [g2Advantage, g2ChallengeGame, Bool.false_eq_true, ↓reduceIte, hSame, hDiff] using h2
  have hadv : Game.advantage (PMF.pure false) (PMF.uniformOfFintype Bool) = 1 / 2 := by
    apply NNReal.coe_injective
    rw [Game.coe_advantage]
    have h0 : (Game.succProbability (PMF.pure false) : ℝ) = 0 := by
      simp [Game.succProbability]
    have h1 : (Game.succProbability (PMF.uniformOfFintype Bool) : ℝ) = 1 / 2 := by
      simp [Game.succProbability, PMF.uniformOfFintype_apply, ENNReal.toNNReal_ofNat]
    rw [h0, h1]
    norm_num
  rw [hadv] at h2'
  apply NNReal.coe_injective
  have hcoe := congrArg (fun x : ℝ≥0 => (x : ℝ)) h2'
  push_cast at hcoe ⊢
  linarith

/-- The constant G2 advantage `1 / 4` of `bitLeakBind` is **not** `Cslib.Crypto.Negligible`. -/
theorem bitLeakBind_g2Advantage_not_negligible
    {IntentId : ℕ → Type}
    (base : ∀ n, BitString (n + 1) → IntentId n → BitString n)
    (deriveAddr : ∀ n, List Byte → IntentId n → List Byte)
    (intentIdDist : ∀ n, PMF (IntentId n))
    (m₁ m₂ : PublicMetadata) :
    ¬ Negligible fun n =>
        g2Advantage (bitLeakBind (base n)) (deriveAddr n)
          (PMF.uniformOfFintype (BitString (n + 1))) (intentIdDist n) m₁ m₂
          firstBitG2Observer := by
  have hconst : (fun n => g2Advantage (bitLeakBind (base n)) (deriveAddr n)
      (PMF.uniformOfFintype (BitString (n + 1))) (intentIdDist n) m₁ m₂
      firstBitG2Observer) = fun _ => (1 / 4 : ℝ≥0) := by
    funext n
    exact bitLeakBind_g2Advantage_eq_quarter (base n) (deriveAddr n) (intentIdDist n) m₁ m₂
  rw [hconst]
  exact not_negligible_const (by norm_num)

/-! ### Proposition 5.2 (Repaired): Concrete & Asymptotic Finite-PRF Unlinkability (`prop:unlink`)
-/

/-- 2-query single-key `Cslib.Crypto.PRF.Adversary` corresponding to the same-recipient G2 branch
(`b = 0`). -/
noncomputable def g2SamePrfReduction {IntentId Digest : Type}
    [Fintype IntentId] [Nonempty IntentId]
    (deriveAddr : List Byte → IntentId → List Byte)
    (m₁ m₂ : PublicMetadata)
    (obs : G2Observer IntentId Digest) :
    ProbOracleComp (fun _ : IntentId => Digest) Bool := do
  let id₁ ← ProbOracleComp.sample (ProbComp.uniform IntentId)
  let id₂ ← ProbOracleComp.sample (ProbComp.uniform IntentId)
  let rho₁ ← ProbOracleComp.query id₁
  let rho₂ ← ProbOracleComp.query id₂
  ProbOracleComp.sample
    (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁ id₂ (deriveAddr m₂.chain id₂) rho₂ m₂)

/-- 2-query 2-key `Cslib.Crypto.PRF.MultiKeyAdversary 2` corresponding to the different-recipient
G2 branch (`b = 1`). -/
noncomputable def g2DiffPrfReduction {IntentId Digest : Type}
    [Fintype IntentId] [Nonempty IntentId]
    (deriveAddr : List Byte → IntentId → List Byte)
    (m₁ m₂ : PublicMetadata)
    (obs : G2Observer IntentId Digest) :
    ProbOracleComp (fun _ : Fin 2 × IntentId => Digest) Bool := do
  let id₁ ← ProbOracleComp.sample (ProbComp.uniform IntentId)
  let id₂ ← ProbOracleComp.sample (ProbComp.uniform IntentId)
  let rho₁ ← ProbOracleComp.query ((0 : Fin 2), id₁)
  let rho₂ ← ProbOracleComp.query ((1 : Fin 2), id₂)
  ProbOracleComp.sample
    (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁ id₂ (deriveAddr m₂.chain id₂) rho₂ m₂)

/-- Ideal independent-bindings G2 game: sample `id₁, id₂` uniformly and sample `ρ₁, ρ₂`
independently and uniformly from `Digest` (ignoring any `id₁ = id₂` collision). -/
noncomputable def g2IdealIndepGame {IntentId Digest : Type}
    [Fintype IntentId] [Nonempty IntentId]
    [Fintype Digest] [Nonempty Digest]
    (deriveAddr : List Byte → IntentId → List Byte)
    (m₁ m₂ : PublicMetadata)
    (obs : G2Observer IntentId Digest) : Game :=
  (PMF.uniformOfFintype IntentId).bind fun id₁ =>
    (PMF.uniformOfFintype IntentId).bind fun id₂ =>
      (PMF.uniformOfFintype Digest).bind fun rho₁ =>
        (PMF.uniformOfFintype Digest).bind fun rho₂ =>
          ProbComp.eval (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
            id₂ (deriveAddr m₂.chain id₂) rho₂ m₂)

private theorem g2SameIdeal_closeTo_indep {IntentId Digest : Type}
    [Fintype IntentId] [Nonempty IntentId] [DecidableEq IntentId]
    [Fintype Digest] [Nonempty Digest]
    (deriveAddr : List Byte → IntentId → List Byte)
    (m₁ m₂ : PublicMetadata)
    (obs : G2Observer IntentId Digest) :
    Game.advantage
      (ProbComp.eval (PRF.idealExperiment (g2SamePrfReduction deriveAddr m₁ m₂ obs)))
      (g2IdealIndepGame deriveAddr m₁ m₂ obs) ≤
    (1 : ℝ≥0) / (Fintype.card IntentId : ℝ≥0) := by
  have hideal :
      ProbComp.eval (PRF.idealExperiment (g2SamePrfReduction deriveAddr m₁ m₂ obs)) =
      (PMF.uniformOfFintype IntentId).bind fun id₁ =>
        (PMF.uniformOfFintype IntentId).bind fun id₂ =>
          (PMF.uniformOfFintype Digest).bind fun rho₁ =>
            if id₂ = id₁ then
              ProbComp.eval (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                id₂ (deriveAddr m₂.chain id₂) rho₁ m₂)
            else
              (PMF.uniformOfFintype Digest).bind fun rho₂ =>
                ProbComp.eval (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                  id₂ (deriveAddr m₂.chain id₂) rho₂ m₂) := by
    rw [PRF.eval_idealExperiment_eq_runWith_memoize]
    unfold g2SamePrfReduction
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_sample, ProbComp.eval_uniform, memoize, List.lookup_nil,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.bind_map,
      PMF.bind_bind, PMF.pure_bind, PMF.map_comp, Function.comp_def]
    refine congrArg _ (funext fun id₁ => congrArg _ (funext fun id₂ =>
      congrArg _ (funext fun rho₁ => ?_)))
    by_cases hEq : id₂ = id₁
    · subst hEq
      simp only [List.lookup, beq_self_eq_true, ↓reduceIte, PMF.pure_bind]
      exact PMF.map_id _
    · have hbeq : (id₂ == id₁) = false := beq_false_of_ne hEq
      simp only [hEq, ↓reduceIte, List.lookup, hbeq, PMF.bind_bind, PMF.pure_bind]
      refine congrArg _ (funext fun rho₂ => ?_)
      exact PMF.map_id _
  rw [hideal]
  have hclose : CloseTo
      ((PMF.uniformOfFintype IntentId).bind fun id₁ =>
        (PMF.uniformOfFintype IntentId).bind fun id₂ =>
          (PMF.uniformOfFintype Digest).bind fun rho₁ =>
            if id₂ = id₁ then
              ProbComp.eval (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                id₂ (deriveAddr m₂.chain id₂) rho₁ m₂)
            else
              (PMF.uniformOfFintype Digest).bind fun rho₂ =>
                ProbComp.eval (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                  id₂ (deriveAddr m₂.chain id₂) rho₂ m₂))
      (g2IdealIndepGame deriveAddr m₁ m₂ obs)
      (((1 : ℝ≥0) / (Fintype.card IntentId : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    unfold g2IdealIndepGame
    refine CloseTo.bind_right (PMF.uniformOfFintype IntentId) fun id₁ _ => ?_
    have hstep : ∀ id₂ ∈ (PMF.uniformOfFintype IntentId).support,
        CloseTo
          ((PMF.uniformOfFintype Digest).bind fun rho₁ =>
            if id₂ = id₁ then
              ProbComp.eval (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                id₂ (deriveAddr m₂.chain id₂) rho₁ m₂)
            else
              (PMF.uniformOfFintype Digest).bind fun rho₂ =>
                ProbComp.eval (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                  id₂ (deriveAddr m₂.chain id₂) rho₂ m₂))
          ((PMF.uniformOfFintype Digest).bind fun rho₁ =>
            (PMF.uniformOfFintype Digest).bind fun rho₂ =>
              ProbComp.eval (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                id₂ (deriveAddr m₂.chain id₂) rho₂ m₂))
          (if id₂ = id₁ then 1 else 0) := by
      intro id₂ _
      by_cases hEq : id₂ = id₁
      · simp only [hEq, ↓reduceIte]
        rw [closeTo_iff_tsum_tsub_le]
        calc ∑' b : Bool,
              (((PMF.uniformOfFintype Digest).bind fun rho₁ =>
                  ProbComp.eval (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                    id₁ (deriveAddr m₂.chain id₁) rho₁ m₂)) b -
               ((PMF.uniformOfFintype Digest).bind fun rho₁ =>
                  (PMF.uniformOfFintype Digest).bind fun rho₂ =>
                    ProbComp.eval (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                      id₁ (deriveAddr m₂.chain id₁) rho₂ m₂)) b)
            ≤ ∑' b : Bool,
              ((PMF.uniformOfFintype Digest).bind fun rho₁ =>
                  ProbComp.eval (obs id₁ (deriveAddr m₁.chain id₁) rho₁ m₁
                    id₁ (deriveAddr m₂.chain id₁) rho₁ m₂)) b :=
              tsum_le_tsum fun _ => tsub_le_self
          _ = 1 := PMF.tsum_coe _
      · simp only [hEq, ↓reduceIte]
        exact CloseTo.refl _
    refine (CloseTo.bind_right_tsum (PMF.uniformOfFintype IntentId) hstep).mono ?_
    have hsum :
        (∑' id₂ : IntentId,
          (PMF.uniformOfFintype IntentId) id₂ * (if id₂ = id₁ then (1 : ℝ≥0∞) else 0)) =
        (Fintype.card IntentId : ℝ≥0∞)⁻¹ := by
      trans (∑' id₂ : IntentId, if id₂ = id₁ then (PMF.uniformOfFintype IntentId) id₂ else 0)
      · refine tsum_congr fun id₂ => ?_
        split_ifs <;> simp
      · rw [tsum_ite_eq, PMF.uniformOfFintype_apply]
    rw [hsum]
    have hpos : (Fintype.card IntentId : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [ENNReal.coe_div hpos, ENNReal.coe_one, ENNReal.coe_natCast, one_div]
  have hadv := (Game.closeTo_iff_forall_advantage_map_le.mp hclose) id
  simpa only [PMF.map_id] using hadv

/-- Concrete PRF-based Proposition 5.2 (`prop:unlink`, `main.tex:779-792`):
in a shared binding epoch, the G2 unlinkability advantage is bounded by half the sum of the
single-key 2-query PRF advantage, the `intentId` collision bound `1 / |IntentId|`, and the two
multi-key hybrid PRF advantages. -/
theorem g2Advantage_le_prf {Handle IntentId Digest : Type}
    [Fintype Handle] [Nonempty Handle]
    [Fintype IntentId] [Nonempty IntentId] [DecidableEq IntentId]
    [Fintype Digest] [Nonempty Digest]
    (bindFn : Handle → IntentId → Digest)
    (deriveAddr : List Byte → IntentId → List Byte)
    (m₁ m₂ : PublicMetadata)
    (obs : G2Observer IntentId Digest) :
    2 * g2Advantage bindFn deriveAddr (PMF.uniformOfFintype Handle)
          (PMF.uniformOfFintype IntentId) m₁ m₂ obs ≤
      PRF.advantage bindFn (g2SamePrfReduction deriveAddr m₁ m₂ obs) +
      (1 : ℝ≥0) / (Fintype.card IntentId : ℝ≥0) +
      PRF.advantage bindFn
        (PRF.multiKeyReduction bindFn 0 (g2DiffPrfReduction deriveAddr m₁ m₂ obs)) +
      PRF.advantage bindFn
        (PRF.multiKeyReduction bindFn 1 (g2DiffPrfReduction deriveAddr m₁ m₂ obs)) := by
  have heval : ∀ {α : Type} (p : ProbComp α),
      OracleComp.interpret ProbComp.unifOracle p = ProbComp.eval p :=
    fun p => (OracleComp.evalWith_eq_interpret ProbComp.unifOracle p).symm
  have hSameReal :
      ProbComp.eval (PRF.realExperiment bindFn (g2SamePrfReduction deriveAddr m₁ m₂ obs)) =
      g2SameRecipientBranch bindFn deriveAddr (PMF.uniformOfFintype Handle)
        (PMF.uniformOfFintype IntentId) m₁ m₂ obs := by
    rw [PRF.eval_realExperiment]
    simp only [g2SamePrfReduction, g2SameRecipientBranch, OracleComp.interpret_bind,
      ProbOracleComp.interpret_sample, ProbOracleComp.interpret_query,
      PMF.monad_bind_eq_bind, PMF.pure_bind, heval, ProbComp.eval_uniform]
  have hDiffReal :
      ProbComp.eval (PRF.multiKeyRealExperiment bindFn
        (g2DiffPrfReduction deriveAddr m₁ m₂ obs)) =
      g2DiffRecipientBranch bindFn deriveAddr (PMF.uniformOfFintype Handle)
        (PMF.uniformOfFintype IntentId) m₁ m₂ obs := by
    unfold PRF.multiKeyRealExperiment g2DiffPrfReduction g2DiffRecipientBranch
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbOracleComp.eval_run,
      ProbComp.eval_pure, OracleComp.interpret_bind, ProbOracleComp.interpret_sample,
      ProbOracleComp.interpret_query, PMF.monad_bind_eq_bind, PMF.pure_bind, heval]
    let e : (Fin 2 → Handle) ≃ Handle × Handle :=
      { toFun := fun f => (f 0, f 1)
        invFun := fun p i => if i = 0 then p.1 else p.2
        left_inv := fun f => by
          funext i
          fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hprod :
        (PMF.uniformOfFintype (Fin 2 → Handle)).bind (fun keys =>
          (PMF.uniformOfFintype IntentId).bind fun id₁ =>
            (PMF.uniformOfFintype IntentId).bind fun id₂ =>
              ProbComp.eval (obs id₁ (deriveAddr m₁.chain id₁) (bindFn (keys 0) id₁) m₁
                id₂ (deriveAddr m₂.chain id₂) (bindFn (keys 1) id₂) m₂)) =
        ((PMF.uniformOfFintype (Fin 2 → Handle)).map e).bind (fun p =>
          (PMF.uniformOfFintype IntentId).bind fun id₁ =>
            (PMF.uniformOfFintype IntentId).bind fun id₂ =>
              ProbComp.eval (obs id₁ (deriveAddr m₁.chain id₁) (bindFn p.1 id₁) m₁
                id₂ (deriveAddr m₂.chain id₂) (bindFn p.2 id₂) m₂)) := by
      rw [PMF.bind_map]
      rfl
    rw [hprod, PMF.uniformOfFintype_map_equiv e, ← PMF.uniformOfFintype_prod]
    simp [PMF.bind_bind, PMF.map, PMF.pure_bind]
  have hDiffIdeal :
      ProbComp.eval (PRF.multiKeyIdealExperiment
        (g2DiffPrfReduction deriveAddr m₁ m₂ obs)) =
      g2IdealIndepGame deriveAddr m₁ m₂ obs := by
    have hmem :
        ProbComp.eval (PRF.multiKeyIdealExperiment
          (g2DiffPrfReduction deriveAddr m₁ m₂ obs)) =
        (ProbOracleComp.runWith
          (memoize fun _ : Fin 2 × IntentId => PMF.uniformOfFintype Digest)
          (g2DiffPrfReduction deriveAddr m₁ m₂ obs) []).map Prod.fst := by
      unfold PRF.multiKeyIdealExperiment
      simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbOracleComp.eval_run,
        ProbComp.eval_pure]
      have hcurry :
          ((PMF.uniformOfFintype (Fin 2 → IntentId → Digest)).bind fun f =>
            OracleComp.interpret
              (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (f q.1 q.2))
              (g2DiffPrfReduction deriveAddr m₁ m₂ obs)) =
          (PMF.uniformOfFintype (Fin 2 × IntentId → Digest)).bind fun table =>
            OracleComp.interpret
              (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (table q))
              (g2DiffPrfReduction deriveAddr m₁ m₂ obs) := by
        rw [← PMF.uniformOfFintype_map_equiv (Equiv.curry (Fin 2) IntentId Digest).symm,
          PMF.bind_map]
        rfl
      rw [hcurry]
      simpa only [PMF.pi_uniformOfFintype, PMF.monad_bind_eq_bind] using
        RandomOracle.interpret_prob_eq_memoize
          (fun _ : Fin 2 × IntentId => PMF.uniformOfFintype Digest)
          (g2DiffPrfReduction deriveAddr m₁ m₂ obs)
    rw [hmem]
    unfold g2DiffPrfReduction g2IdealIndepGame
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_sample, ProbComp.eval_uniform, memoize, List.lookup_nil,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.bind_map,
      PMF.bind_bind, PMF.pure_bind, PMF.map_comp, Function.comp_def]
    refine congrArg _ (funext fun id₁ => congrArg _ (funext fun id₂ =>
      congrArg _ (funext fun rho₁ => ?_)))
    have h01 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
    have hne : ((1 : Fin 2), id₂) ≠ ((0 : Fin 2), id₁) := fun h => h01 (congrArg Prod.fst h)
    have hbeq : (((1 : Fin 2), id₂) == ((0 : Fin 2), id₁)) = false := beq_false_of_ne hne
    simp only [List.lookup, hbeq, PMF.bind_bind, PMF.pure_bind]
    refine congrArg _ (funext fun rho₂ => ?_)
    exact PMF.map_id _
  have hbit := Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq
    (fun b : Bool => if b then
      g2DiffRecipientBranch bindFn deriveAddr (PMF.uniformOfFintype Handle)
        (PMF.uniformOfFintype IntentId) m₁ m₂ obs
    else
      g2SameRecipientBranch bindFn deriveAddr (PMF.uniformOfFintype Handle)
        (PMF.uniformOfFintype IntentId) m₁ m₂ obs)
  have hgoal :
      2 * g2Advantage bindFn deriveAddr (PMF.uniformOfFintype Handle)
            (PMF.uniformOfFintype IntentId) m₁ m₂ obs =
        Game.advantage
          (ProbComp.eval (PRF.realExperiment bindFn (g2SamePrfReduction deriveAddr m₁ m₂ obs)))
          (ProbComp.eval (PRF.multiKeyRealExperiment bindFn
            (g2DiffPrfReduction deriveAddr m₁ m₂ obs))) := by
    rw [hSameReal, hDiffReal]
    simpa only [g2Advantage, g2ChallengeGame, Bool.false_eq_true, ↓reduceIte] using hbit.symm
  rw [hgoal]
  have hmk := PRF.multiKeyAdvantage_le_sum bindFn (g2DiffPrfReduction deriveAddr m₁ m₂ obs)
  have hmk' :
      Game.advantage
          (g2IdealIndepGame deriveAddr m₁ m₂ obs)
          (ProbComp.eval (PRF.multiKeyRealExperiment bindFn
            (g2DiffPrfReduction deriveAddr m₁ m₂ obs))) ≤
        PRF.advantage bindFn
          (PRF.multiKeyReduction bindFn 0 (g2DiffPrfReduction deriveAddr m₁ m₂ obs)) +
        PRF.advantage bindFn
          (PRF.multiKeyReduction bindFn 1 (g2DiffPrfReduction deriveAddr m₁ m₂ obs)) := by
    rw [Game.advantage_comm, ← hDiffIdeal]
    simpa [PRF.multiKeyAdvantage, Finset.sum_range_succ] using hmk
  calc Game.advantage
          (ProbComp.eval (PRF.realExperiment bindFn (g2SamePrfReduction deriveAddr m₁ m₂ obs)))
          (ProbComp.eval (PRF.multiKeyRealExperiment bindFn
            (g2DiffPrfReduction deriveAddr m₁ m₂ obs)))
      ≤ Game.advantage
          (ProbComp.eval (PRF.realExperiment bindFn (g2SamePrfReduction deriveAddr m₁ m₂ obs)))
          (ProbComp.eval (PRF.idealExperiment (g2SamePrfReduction deriveAddr m₁ m₂ obs))) +
        Game.advantage
          (ProbComp.eval (PRF.idealExperiment (g2SamePrfReduction deriveAddr m₁ m₂ obs)))
          (ProbComp.eval (PRF.multiKeyRealExperiment bindFn
            (g2DiffPrfReduction deriveAddr m₁ m₂ obs))) := Game.advantage_triangle _ _ _
    _ ≤ PRF.advantage bindFn (g2SamePrfReduction deriveAddr m₁ m₂ obs) +
        (Game.advantage
          (ProbComp.eval (PRF.idealExperiment (g2SamePrfReduction deriveAddr m₁ m₂ obs)))
          (g2IdealIndepGame deriveAddr m₁ m₂ obs) +
         Game.advantage
          (g2IdealIndepGame deriveAddr m₁ m₂ obs)
          (ProbComp.eval (PRF.multiKeyRealExperiment bindFn
            (g2DiffPrfReduction deriveAddr m₁ m₂ obs)))) := by
        gcongr
        exact Game.advantage_triangle _ _ _
    _ ≤ PRF.advantage bindFn (g2SamePrfReduction deriveAddr m₁ m₂ obs) +
        ((1 : ℝ≥0) / (Fintype.card IntentId : ℝ≥0) +
         (PRF.advantage bindFn
            (PRF.multiKeyReduction bindFn 0 (g2DiffPrfReduction deriveAddr m₁ m₂ obs)) +
          PRF.advantage bindFn
            (PRF.multiKeyReduction bindFn 1 (g2DiffPrfReduction deriveAddr m₁ m₂ obs)))) := by
        gcongr
        exact g2SameIdeal_closeTo_indep deriveAddr m₁ m₂ obs
    _ = PRF.advantage bindFn (g2SamePrfReduction deriveAddr m₁ m₂ obs) +
        (1 : ℝ≥0) / (Fintype.card IntentId : ℝ≥0) +
        PRF.advantage bindFn
          (PRF.multiKeyReduction bindFn 0 (g2DiffPrfReduction deriveAddr m₁ m₂ obs)) +
        PRF.advantage bindFn
          (PRF.multiKeyReduction bindFn 1 (g2DiffPrfReduction deriveAddr m₁ m₂ obs)) := by
        ring

/-- Asymptotic PRF-based Proposition 5.2 (`prop:unlink`, `main.tex:779-792`):
when `n ≤ min (lam n) (kap n)` and the single-key PRF advantages of the three 2-query reductions
are negligible, the same-epoch G2 unlinkability advantage is `Cslib.Crypto.Negligible`. -/
theorem g2Advantage_negligible_of_prf
    (lam kap : ℕ → ℕ)
    (hmin : ∀ n, n ≤ min (lam n) (kap n))
    (bindFn : ∀ n, BitString (kap n) → BitString (lam n) → BitString (kap n))
    (deriveAddr : ∀ n, List Byte → BitString (lam n) → List Byte)
    (m₁ m₂ : PublicMetadata)
    (obs : ∀ n, G2Observer (BitString (lam n)) (BitString (kap n)))
    (hSame : Negligible fun n =>
      PRF.advantage (bindFn n) (g2SamePrfReduction (deriveAddr n) m₁ m₂ (obs n)))
    (hDiff0 : Negligible fun n =>
      PRF.advantage (bindFn n)
        (PRF.multiKeyReduction (bindFn n) 0 (g2DiffPrfReduction (deriveAddr n) m₁ m₂ (obs n))))
    (hDiff1 : Negligible fun n =>
      PRF.advantage (bindFn n)
        (PRF.multiKeyReduction (bindFn n) 1 (g2DiffPrfReduction (deriveAddr n) m₁ m₂ (obs n)))) :
    Negligible fun n =>
      g2Advantage (bindFn n) (deriveAddr n)
        (PMF.uniformOfFintype (BitString (kap n)))
        (PMF.uniformOfFintype (BitString (lam n))) m₁ m₂ (obs n) := by
  have hcol : Negligible fun n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ (lam n) :=
    negligible_inv_two_pow_of_le fun n => le_trans (hmin n) (min_le_left _ _)
  have hsum : Negligible fun n =>
      PRF.advantage (bindFn n) (g2SamePrfReduction (deriveAddr n) m₁ m₂ (obs n)) +
      (1 : ℝ≥0) / (2 : ℝ≥0) ^ (lam n) +
      PRF.advantage (bindFn n)
        (PRF.multiKeyReduction (bindFn n) 0 (g2DiffPrfReduction (deriveAddr n) m₁ m₂ (obs n))) +
      PRF.advantage (bindFn n)
        (PRF.multiKeyReduction (bindFn n) 1 (g2DiffPrfReduction (deriveAddr n) m₁ m₂ (obs n))) :=
    ((hSame.add hcol).add hDiff0).add hDiff1
  refine negligible_of_le (hsum.div_const_right 2) fun n => ?_
  have hbound := g2Advantage_le_prf (bindFn n) (deriveAddr n) m₁ m₂ (obs n)
  have hcard : Fintype.card (BitString (lam n)) = 2 ^ (lam n) := by
    simp [BitString]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at hbound
  calc g2Advantage (bindFn n) (deriveAddr n)
          (PMF.uniformOfFintype (BitString (kap n)))
          (PMF.uniformOfFintype (BitString (lam n))) m₁ m₂ (obs n)
      = (2 * g2Advantage (bindFn n) (deriveAddr n)
          (PMF.uniformOfFintype (BitString (kap n)))
          (PMF.uniformOfFintype (BitString (lam n))) m₁ m₂ (obs n)) / 2 := by
        rw [mul_div_cancel_left₀ _ (by norm_num)]
    _ ≤ _ := by gcongr

end Papers.arxiv_2603_26970
