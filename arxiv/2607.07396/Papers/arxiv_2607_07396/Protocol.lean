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

public import Papers.arxiv_2607_07396.CondVar
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Communication Protocols, Information Cost, and Rectangle Property

Operational model of finite-round two-player randomized communication protocols with public and
conditional private randomness, together with their internal information cost, observer's and
Bob's variances, the rectangle property, and information-vs-communication bounds.

Formalizes Section 2 (`2-prelim.tex`), Definition (Observer's variance,
`3x1_GapMAJ_pf_sketch.tex:6-9`), and Definition (Variances in `r`-round communication,
`3x2-GapMAJ_Rd_pf_sketch.tex:8-12`) of *Gap-Majority Lemmas in Communication Complexity*
(`arXiv:2607.07396`).

## Main definitions

* `Papers.arxiv_2607_07396.prodPMF`: `n`-fold i.i.d. product input distribution `μ^n`.
* `Papers.arxiv_2607_07396.sumFold`: `n`-fold summation
  `f^{+n}(x, y) = ∑ i, sign (f (x i) (y i))`.
* `Papers.arxiv_2607_07396.GapMajRel`, `ApproxSumRel`: gap-majority composition and additive
  approximation relations.
* `Papers.arxiv_2607_07396.CommProtocol`: operational `r`-round randomized protocol with public
  and private randomness.
* `Papers.arxiv_2607_07396.CommProtocol.infoCost`, `commCost`, `obsVar`, `obsVarRound`,
  `bobVarRound`, `errorProb`, `successProb`.

## Main results

* `Papers.arxiv_2607_07396.CommProtocol.transcript_eq_iff`: exact rectangle characterization
  of protocol transcripts.
* `Papers.arxiv_2607_07396.CommProtocol.rectangle_factorization_obs`,
  `rectangle_factorization_round`, `rectangle_condMutualInfo_obs`,
  `rectangle_condMutualInfo_round`: Proposition 2.2 (`prop:rectangle`, `2-prelim.tex:38-40`).
* `Papers.arxiv_2607_07396.CommProtocol.infoCost_le_externalInfoCost`,
  `infoCost_le_commCost`, `infoCost_eq_externalInfoCost`: internal information cost bounds
  (`IC(π) ≤ CC(π)` and equality for product inputs).
-/

public section

namespace Papers.arxiv_2607_07396

open Finset Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-- Strong induction on `Fin m`. -/
theorem fin_strong_ind {m : ℕ} {P : Fin m → Prop}
    (h : ∀ t : Fin m, (∀ s : Fin m, s < t → P s) → P t) (t : Fin m) : P t := by
  rcases t with ⟨k, hk⟩
  induction k using Nat.strongRecOn with
  | _ k ih => exact h ⟨k, hk⟩ fun s hs ↦ ih s.val hs s.isLt

section InputProducts

variable {X Y : Type}

/-- The `n`-fold i.i.d. product input distribution `μ^n` on `(Fin n → X) × (Fin n → Y)`. -/
@[expose] noncomputable def prodPMF [Finite X] [Finite Y] (μ : PMF (X × Y)) (n : ℕ) :
    PMF ((Fin n → X) × (Fin n → Y)) :=
  (pi (fun _ : Fin n ↦ μ)).map fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)

/-- Product-distribution mass formula: `prodPMF μ n (x, y) = ∏ i, μ (x i, y i)`. -/
theorem prodPMF_apply [Finite X] [Finite Y] (μ : PMF (X × Y)) (n : ℕ)
    (x : Fin n → X) (y : Fin n → Y) :
    prodPMF μ n (x, y) = ∏ i : Fin n, μ (x i, y i) := by
  let e : (Fin n → X × Y) ≃ (Fin n → X) × (Fin n → Y) :=
    { toFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
      invFun := fun p i ↦ (p.1 i, p.2 i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [prodPMF, show (fun f : Fin n → X × Y ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)) = e from rfl,
    map_equiv_apply, pi_apply]
  rfl

/-- `n`-fold summation `f^{+n}(x, y) = ∑ i : Fin n, sign (f (x i) (y i))`
(`2-prelim.tex:5`). -/
@[expose] def sumFold {n : ℕ} (f : X → Y → Bool) (x : Fin n → X) (y : Fin n → Y) : ℝ :=
  ∑ i : Fin n, sign (f (x i) (y i))

/-- Sum expansion of `sumFold`. -/
theorem sumFold_eq_sum {n : ℕ} (f : X → Y → Bool) (x : Fin n → X) (y : Fin n → Y) :
    sumFold f x y = ∑ i : Fin n, sign (f (x i) (y i)) := rfl

/-- `|f^{+n}(x, y)| ≤ n`. -/
theorem abs_sumFold_le {n : ℕ} (f : X → Y → Bool) (x : Fin n → X) (y : Fin n → Y) :
    |sumFold f x y| ≤ n := by
  calc |sumFold f x y|
      ≤ ∑ i : Fin n, |sign (f (x i) (y i))| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _i : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ abs_sign _
    _ = n := by simp

/-- The `c`-gap-majority composition relation `GapMAJ_n ∘ f^n` (`1x1-main_results.tex:6-12`):
output `true` (`+1`) when `f^{+n}(x, y) ≥ c √n` and `false` (`-1`) when
`f^{+n}(x, y) ≤ -c √n`. The paper's standard threshold is `c = 1 / 100`. -/
@[expose] def GapMajRel {n : ℕ} (f : X → Y → Bool) (c : ℝ)
    (x : Fin n → X) (y : Fin n → Y) (a : Bool) : Prop :=
  (c * Real.sqrt n ≤ sumFold f x y → a = true) ∧
    (sumFold f x y ≤ -(c * Real.sqrt n) → a = false)

/-- Characterization of `GapMajRel`. -/
theorem gapMajRel_iff {n : ℕ} (f : X → Y → Bool) (c : ℝ)
    (x : Fin n → X) (y : Fin n → Y) (a : Bool) :
    GapMajRel f c x y a ↔
      (c * Real.sqrt n ≤ sumFold f x y → a = true) ∧
        (sumFold f x y ≤ -(c * Real.sqrt n) → a = false) := Iff.rfl

/-- Additive `± c √n` approximation relation for `f^{+n}` (`1x2-implications.tex:14-20`). -/
@[expose] def ApproxSumRel {n : ℕ} (f : X → Y → Bool) (c : ℝ)
    (x : Fin n → X) (y : Fin n → Y) (s : ℝ) : Prop :=
  |s - sumFold f x y| ≤ c * Real.sqrt n

/-- Characterization of `ApproxSumRel`. -/
theorem approxSumRel_iff {n : ℕ} (f : X → Y → Bool) (c : ℝ)
    (x : Fin n → X) (y : Fin n → Y) (s : ℝ) :
    ApproxSumRel f c x y s ↔ |s - sumFold f x y| ≤ c * Real.sqrt n := Iff.rfl

end InputProducts

/-- A finite-round randomized two-player communication protocol over inputs `X` (Alice) and `Y`
(Bob) with output type `A`, allowing arbitrary finite public randomness and conditional private
randomness for each player (`2-prelim.tex:19-26`). -/
structure CommProtocol (X Y A : Type) where
  /-- Number of communication rounds `r`. -/
  rounds : ℕ
  /-- Message alphabet sent in round `t`. -/
  Msg : Fin rounds → Type
  /-- Finiteness of each round's message alphabet. -/
  [instFintypeMsg : ∀ t, Fintype (Msg t)]
  /-- Public randomness space `R`. -/
  Pub : Type
  /-- Finiteness of the public randomness space. -/
  [instFintypePub : Fintype Pub]
  /-- Alice's private randomness space. -/
  PrivA : Type
  /-- Finiteness of Alice's private randomness space. -/
  [instFintypePrivA : Fintype PrivA]
  /-- Bob's private randomness space. -/
  PrivB : Type
  /-- Finiteness of Bob's private randomness space. -/
  [instFintypePrivB : Fintype PrivB]
  /-- Distribution of the public randomness `R`. -/
  pubDist : PMF Pub
  /-- Alice's private randomness distribution given `R`. -/
  privADist : Pub → PMF PrivA
  /-- Bob's private randomness distribution given `R`. -/
  privBDist : Pub → PMF PrivB
  /-- Speaker at round `t`: `true` for Alice, `false` for Bob, determined by `R` and prior
  messages. -/
  speaker : (t : Fin rounds) → Pub → (∀ s : Fin rounds, s < t → Msg s) → Bool
  /-- Alice's message function at round `t`. -/
  sendA : (t : Fin rounds) → (∀ s : Fin rounds, s < t → Msg s) → X → Pub → PrivA → Msg t
  /-- Bob's message function at round `t`. -/
  sendB : (t : Fin rounds) → (∀ s : Fin rounds, s < t → Msg s) → Y → Pub → PrivB → Msg t
  /-- Output function computed at the end of the protocol (by Bob from `(M, Y, R, PrivB)`;
  in observer-visible unbounded-round protocols, independent of `(Y, PrivB)`). -/
  out : (∀ t : Fin rounds, Msg t) → Y → Pub → PrivB → A

namespace CommProtocol

variable {X Y A : Type}

instance fintypeMsg (π : CommProtocol X Y A) (t : Fin π.rounds) : Fintype (π.Msg t) :=
  π.instFintypeMsg t

instance fintypePub (π : CommProtocol X Y A) : Fintype π.Pub :=
  π.instFintypePub

instance fintypePrivA (π : CommProtocol X Y A) : Fintype π.PrivA :=
  π.instFintypePrivA

instance fintypePrivB (π : CommProtocol X Y A) : Fintype π.PrivB :=
  π.instFintypePrivB

/-- Full transcript type `∀ t : Fin π.rounds, π.Msg t`. -/
abbrev Transcript (π : CommProtocol X Y A) : Type :=
  ∀ t : Fin π.rounds, π.Msg t

/-- Full sample space `X × Y × Pub × PrivA × PrivB` of a run of `π`. -/
abbrev Outcome (π : CommProtocol X Y A) : Type :=
  X × Y × π.Pub × π.PrivA × π.PrivB

/-- Deterministic transcript produced on inputs `(x, y)` and coins `(pub, ra, rb)`. -/
def transcript (π : CommProtocol X Y A) (x : X) (y : Y) (pub : π.Pub)
    (ra : π.PrivA) (rb : π.PrivB) (t : Fin π.rounds) : π.Msg t :=
  if π.speaker t pub (fun s _ ↦ π.transcript x y pub ra rb s) then
    π.sendA t (fun s _ ↦ π.transcript x y pub ra rb s) x pub ra
  else
    π.sendB t (fun s _ ↦ π.transcript x y pub ra rb s) y pub rb
termination_by t.val

/-- Unfolding equation for `transcript` at round `t`. -/
theorem transcript_apply (π : CommProtocol X Y A) (x : X) (y : Y) (pub : π.Pub)
    (ra : π.PrivA) (rb : π.PrivB) (t : Fin π.rounds) :
    π.transcript x y pub ra rb t =
      if π.speaker t pub (fun s _ ↦ π.transcript x y pub ra rb s) then
        π.sendA t (fun s _ ↦ π.transcript x y pub ra rb s) x pub ra
      else
        π.sendB t (fun s _ ↦ π.transcript x y pub ra rb s) y pub rb := by
  rw [transcript]

/-- Alice's consistency condition with transcript `m` on `(x, pub, ra)`. -/
@[expose] def aliceConsistent (π : CommProtocol X Y A) (m : π.Transcript) (x : X) (pub : π.Pub)
    (ra : π.PrivA) : Prop :=
  ∀ t : Fin π.rounds, π.speaker t pub (fun s _ ↦ m s) = true →
    π.sendA t (fun s _ ↦ m s) x pub ra = m t

/-- Bob's consistency condition with transcript `m` on `(y, pub, rb)`. -/
@[expose] def bobConsistent (π : CommProtocol X Y A) (m : π.Transcript) (y : Y) (pub : π.Pub)
    (rb : π.PrivB) : Prop :=
  ∀ t : Fin π.rounds, π.speaker t pub (fun s _ ↦ m s) = false →
    π.sendB t (fun s _ ↦ m s) y pub rb = m t

/-- **Rectangle characterization of transcripts**: a run produces transcript `m` iff Alice and
Bob are independently consistent with `m`. -/
theorem transcript_eq_iff (π : CommProtocol X Y A) (x : X) (y : Y) (pub : π.Pub)
    (ra : π.PrivA) (rb : π.PrivB) (m : π.Transcript) :
    π.transcript x y pub ra rb = m ↔
      π.aliceConsistent m x pub ra ∧ π.bobConsistent m y pub rb := by
  constructor
  · rintro rfl
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [transcript_apply, ht]; rfl
    · rw [transcript_apply, ht]; rfl
  · rintro ⟨hA, hB⟩
    funext t
    refine fin_strong_ind (P := fun t ↦ π.transcript x y pub ra rb t = m t) (fun t ih ↦ ?_) t
    rw [transcript_apply]
    have hprev : (fun (s : Fin π.rounds) (_ : s < t) ↦ π.transcript x y pub ra rb s) =
        (fun s _ ↦ m s) := by
      funext s hs
      exact ih s hs
    rw [hprev]
    cases hsp : π.speaker t pub (fun s _ ↦ m s)
    · exact hB t hsp
    · exact hA t hsp

/-- Alice's prefix consistency for rounds `< k`. -/
def aliceConsistentBefore (π : CommProtocol X Y A) (k : ℕ)
    (m : ∀ t : Fin π.rounds, t.val < k → π.Msg t)
    (x : X) (pub : π.Pub) (ra : π.PrivA) : Prop :=
  ∀ (t : Fin π.rounds) (ht : t.val < k),
    π.speaker t pub (fun s hs ↦ m s (lt_trans hs ht)) = true →
      π.sendA t (fun s hs ↦ m s (lt_trans hs ht)) x pub ra = m t ht

/-- Bob's prefix consistency for rounds `< k`. -/
def bobConsistentBefore (π : CommProtocol X Y A) (k : ℕ)
    (m : ∀ t : Fin π.rounds, t.val < k → π.Msg t)
    (y : Y) (pub : π.Pub) (rb : π.PrivB) : Prop :=
  ∀ (t : Fin π.rounds) (ht : t.val < k),
    π.speaker t pub (fun s hs ↦ m s (lt_trans hs ht)) = false →
      π.sendB t (fun s hs ↦ m s (lt_trans hs ht)) y pub rb = m t ht

/-- Prefix rectangle characterization for the first `k` rounds. -/
theorem transcript_prefix_eq_iff (π : CommProtocol X Y A) (k : ℕ) (x : X) (y : Y) (pub : π.Pub)
    (ra : π.PrivA) (rb : π.PrivB) (m : ∀ t : Fin π.rounds, t.val < k → π.Msg t) :
    (fun (t : Fin π.rounds) (_ : t.val < k) ↦ π.transcript x y pub ra rb t) = m ↔
      π.aliceConsistentBefore k m x pub ra ∧ π.bobConsistentBefore k m y pub rb := by
  constructor
  · rintro rfl
    refine ⟨fun t ht hsp ↦ ?_, fun t ht hsp ↦ ?_⟩
    · dsimp only at hsp ⊢; rw [transcript_apply, hsp]; rfl
    · dsimp only at hsp ⊢; rw [transcript_apply, hsp]; rfl
  · rintro ⟨hA, hB⟩
    funext t ht
    revert ht
    refine fin_strong_ind
      (P := fun t ↦ ∀ ht : t.val < k, π.transcript x y pub ra rb t = m t ht)
      (fun t ih ht ↦ ?_) t
    rw [transcript_apply]
    have hprev : (fun (s : Fin π.rounds) (_ : s < t) ↦ π.transcript x y pub ra rb s) =
        (fun s hs ↦ m s (lt_trans hs ht)) := by
      funext s hs
      exact ih s hs (lt_trans hs ht)
    rw [hprev]
    cases hsp : π.speaker t pub (fun s hs ↦ m s (lt_trans hs ht))
    · exact hB t ht hsp
    · exact hA t ht hsp

/-- Full joint distribution of `(X, Y, R, PrivA, PrivB)` on input distribution `μ`. -/
@[expose] noncomputable def fullLaw (π : CommProtocol X Y A) (μ : PMF (X × Y)) : PMF π.Outcome :=
  μ.bind fun xy ↦
    π.pubDist.bind fun pub ↦
      (π.privADist pub).bind fun ra ↦
        (π.privBDist pub).map fun rb ↦
          (xy.1, xy.2, pub, ra, rb)

/-- Bind expansion of `fullLaw`. -/
theorem fullLaw_eq_bind (π : CommProtocol X Y A) (μ : PMF (X × Y)) :
    π.fullLaw μ = μ.bind fun xy ↦
      π.pubDist.bind fun pub ↦
        (π.privADist pub).bind fun ra ↦
          (π.privBDist pub).map fun rb ↦
            (xy.1, xy.2, pub, ra, rb) := rfl

/-- `fullLaw` commutes with monadic `bind` on the input distribution. -/
theorem fullLaw_bind {ι : Type} (π : CommProtocol X Y A) (ν : PMF ι) (k : ι → PMF (X × Y)) :
    π.fullLaw (ν.bind k) = ν.bind fun z ↦ π.fullLaw (k z) := by
  simp only [fullLaw, PMF.bind_bind]

/-- `fullLaw` on a mapped input distribution binds `fullLaw (PMF.pure _)`. -/
theorem fullLaw_map {ι : Type} (π : CommProtocol X Y A) (ν : PMF ι) (g : ι → X × Y) :
    π.fullLaw (ν.map g) = ν.bind fun z ↦ π.fullLaw (PMF.pure (g z)) := by
  simp only [fullLaw, PMF.bind_map, PMF.pure_bind]; rfl

/-- Marginal of any function of `(X, Y, R)` under `fullLaw` integrates out private randomness. -/
theorem map_fullLaw_of_inputs_pub {γ : Type} (π : CommProtocol X Y A) (μ : PMF (X × Y))
    (g : X → Y → π.Pub → γ) :
    (π.fullLaw μ).map (fun ω ↦ g ω.1 ω.2.1 ω.2.2.1) =
      μ.bind fun xy ↦ π.pubDist.map fun pub ↦ g xy.1 xy.2 pub := by
  simp only [fullLaw, PMF.map_bind, PMF.map_comp]
  refine congrArg (PMF.bind μ) (funext fun xy ↦ ?_)
  refine congrArg (PMF.bind π.pubDist) (funext fun pub ↦ ?_)
  have hconst (ra : π.PrivA) :
      (π.privBDist pub).map ((fun ω : π.Outcome ↦ g ω.1 ω.2.1 ω.2.2.1) ∘
        fun rb ↦ (xy.1, xy.2, pub, ra, rb)) = PMF.pure (g xy.1 xy.2 pub) :=
    PMF.map_const (π.privBDist pub) (g xy.1 xy.2 pub)
  simp_rw [hconst, PMF.bind_const]
  rfl

/-- Pointwise mass formula for `fullLaw`. -/
theorem fullLaw_apply (π : CommProtocol X Y A) (μ : PMF (X × Y))
    (x : X) (y : Y) (pub : π.Pub) (ra : π.PrivA) (rb : π.PrivB) :
    π.fullLaw μ (x, y, pub, ra, rb) =
      μ (x, y) * π.pubDist pub * π.privADist pub ra * π.privBDist pub rb := by
  classical
  simp only [fullLaw, PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single (x, y)]
  · rw [tsum_eq_single pub]
    · rw [tsum_eq_single ra]
      · rw [tsum_eq_single rb]
        · simp [mul_assoc]
        · intro rb' hrb'
          rw [ite_eq_right]
          intro h
          exact absurd (congrArg (fun t ↦ t.2.2.2.2) h.symm) hrb'
      · intro ra' hra'
        rw [mul_eq_zero]; right
        refine tsum_eq_zero_iff.mpr fun rb' ↦ ?_
        rw [ite_eq_right]
        intro h
        exact absurd (congrArg (fun t ↦ t.2.2.2.1) h.symm) hra'
    · intro pub' hpub'
      rw [mul_eq_zero]; right
      refine tsum_eq_zero_iff.mpr fun ra' ↦ ?_
      rw [mul_eq_zero]; right
      refine tsum_eq_zero_iff.mpr fun rb' ↦ ?_
      rw [ite_eq_right]
      intro h
      exact absurd (congrArg (fun t ↦ t.2.2.1) h.symm) hpub'
  · intro xy' hxy'
    rw [mul_eq_zero]; right
    refine tsum_eq_zero_iff.mpr fun pub' ↦ ?_
    rw [mul_eq_zero]; right
    refine tsum_eq_zero_iff.mpr fun ra' ↦ ?_
    rw [mul_eq_zero]; right
    refine tsum_eq_zero_iff.mpr fun rb' ↦ ?_
    rw [ite_eq_right]
    intro h
    simp only [Prod.mk.injEq] at h
    exact absurd (Prod.ext h.1.symm h.2.1.symm) hxy'

/-- Transcript projection from an outcome `ω`. -/
@[expose] def transcriptOf (π : CommProtocol X Y A) (ω : π.Outcome) : π.Transcript :=
  π.transcript ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2

/-- Projection formula for `transcriptOf`. -/
theorem transcriptOf_eq (π : CommProtocol X Y A) (ω : π.Outcome) :
    π.transcriptOf ω = π.transcript ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2 := rfl

/-- Output projection from an outcome `ω`. -/
@[expose] def outOf (π : CommProtocol X Y A) (ω : π.Outcome) : A :=
  π.out (π.transcriptOf ω) ω.2.1 ω.2.2.1 ω.2.2.2.2

/-- Projection formula for `outOf`. -/
theorem outOf_eq (π : CommProtocol X Y A) (ω : π.Outcome) :
    π.outOf ω = π.out (π.transcriptOf ω) ω.2.1 ω.2.2.1 ω.2.2.2.2 := rfl

/-- Input pair marginal of `fullLaw` is `μ`. -/
theorem map_inputs_fullLaw (π : CommProtocol X Y A) (μ : PMF (X × Y)) :
    (π.fullLaw μ).map (fun ω ↦ (ω.1, ω.2.1)) = μ := by
  simp only [fullLaw, PMF.map_bind, PMF.map_comp]
  have h1 : ∀ (xy : X × Y) (pub : π.Pub) (ra : π.PrivA),
      (π.privBDist pub).map ((fun ω : π.Outcome ↦ (ω.1, ω.2.1)) ∘
        fun rb ↦ (xy.1, xy.2, pub, ra, rb)) = PMF.pure xy := fun xy pub ra ↦ by
    change (π.privBDist pub).map (fun _ ↦ xy) = PMF.pure xy
    exact PMF.map_const _ _
  simp_rw [h1, PMF.bind_const]
  exact PMF.bind_pure μ

/-- Observer-visibility predicate: the protocol output depends only on `(M, R)`. -/
@[expose] def IsObsOutput (π : CommProtocol X Y A) : Prop :=
  ∀ m y₁ y₂ pub rb₁ rb₂, π.out m y₁ pub rb₁ = π.out m y₂ pub rb₂

/-- Predicate that `π` has at least one round and Alice sends the final message `M_r`
(as in odd-round protocols, `2-prelim.tex:26`). -/
@[expose] def AliceSpeaksLast (π : CommProtocol X Y A) : Prop :=
  ∃ h : 0 < π.rounds, ∀ pub prev,
    π.speaker ⟨π.rounds - 1, Nat.sub_lt h Nat.zero_lt_one⟩ pub prev = true

/-- **Internal information cost** `IC(π) = I(M : X | Y R) + I(M : Y | X R)` (`2-prelim.tex:29`). -/
@[expose] noncomputable def infoCost [Finite X] [Finite Y] (π : CommProtocol X Y A)
    (μ : PMF (X × Y)) : ℝ :=
  condMutualInfo ((π.fullLaw μ).map fun ω ↦ ((ω.2.1, ω.2.2.1), ω.1, π.transcriptOf ω)) +
    condMutualInfo ((π.fullLaw μ).map fun ω ↦ ((ω.1, ω.2.2.1), ω.2.1, π.transcriptOf ω))

/-- Two-term expansion of `infoCost`. -/
theorem infoCost_eq_add [Finite X] [Finite Y] (π : CommProtocol X Y A) (μ : PMF (X × Y)) :
    π.infoCost μ =
      condMutualInfo ((π.fullLaw μ).map fun ω ↦ ((ω.2.1, ω.2.2.1), ω.1, π.transcriptOf ω)) +
        condMutualInfo ((π.fullLaw μ).map fun ω ↦ ((ω.1, ω.2.2.1), ω.2.1, π.transcriptOf ω)) :=
  rfl

/-- **External information cost** `I(M : X Y | R)`. -/
@[expose] noncomputable def externalInfoCost [Finite X] [Finite Y]
    (π : CommProtocol X Y A) (μ : PMF (X × Y)) : ℝ :=
  condMutualInfo ((π.fullLaw μ).map fun ω ↦ (ω.2.2.1, (ω.1, ω.2.1), π.transcriptOf ω))

/-- **Communication cost** `CC(π) = ∑_t log₂ |Msg t|` (`2-prelim.tex:21`). -/
@[expose] noncomputable def commCost (π : CommProtocol X Y A) : ℝ :=
  ∑ t : Fin π.rounds, Real.logb 2 (Fintype.card (π.Msg t))

/-- Sum expansion of `commCost`. -/
theorem commCost_eq_sum (π : CommProtocol X Y A) :
    π.commCost = ∑ t : Fin π.rounds, Real.logb 2 (Fintype.card (π.Msg t)) := rfl

/-- **Observer's variance** `Φ_obs(π @ g) = E_{MR}[Var_{XY}[g(X, Y) | MR]]`
(`3x1_GapMAJ_pf_sketch.tex:6-9`). -/
@[expose] noncomputable def obsVar [Fintype X] [Fintype Y] (π : CommProtocol X Y A)
    (μ : PMF (X × Y)) (g : X → Y → ℝ) : ℝ :=
  condVarMap (π.fullLaw μ) (fun ω ↦ (π.transcriptOf ω, ω.2.2.1)) (fun ω ↦ g ω.1 ω.2.1)

/-- Conditional-variance formula for `obsVar`. -/
theorem obsVar_eq_condVarMap [Fintype X] [Fintype Y] (π : CommProtocol X Y A)
    (μ : PMF (X × Y)) (g : X → Y → ℝ) :
    π.obsVar μ g =
      condVarMap (π.fullLaw μ) (fun ω ↦ (π.transcriptOf ω, ω.2.2.1)) (fun ω ↦ g ω.1 ω.2.1) := rfl

/-- **Bounded-round observer's variance** `Φ̄_obs(π @ g) = E_{MRA}[Var_{XY}[g(X, Y) | MRA]]`
(`3x2-GapMAJ_Rd_pf_sketch.tex:8-9`, `def:1-way-var`). -/
@[expose] noncomputable def obsVarRound [Fintype X] [Fintype Y] [Fintype A] (π : CommProtocol X Y A)
    (μ : PMF (X × Y)) (g : X → Y → ℝ) : ℝ :=
  condVarMap (π.fullLaw μ) (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, π.outOf ω)) (fun ω ↦ g ω.1 ω.2.1)

/-- Conditional-variance formula for `obsVarRound`. -/
theorem obsVarRound_eq_condVarMap [Fintype X] [Fintype Y] [Fintype A] (π : CommProtocol X Y A)
    (μ : PMF (X × Y)) (g : X → Y → ℝ) :
    π.obsVarRound μ g =
      condVarMap (π.fullLaw μ) (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, π.outOf ω))
        (fun ω ↦ g ω.1 ω.2.1) := rfl

/-- **Bob's variance** `Φ̄_Bob(π @ g) = E_{MRAY}[Var_X[g(X, Y) | MRAY]]`
(`3x2-GapMAJ_Rd_pf_sketch.tex:10-11`, `def:1-way-var`). -/
@[expose] noncomputable def bobVarRound [Fintype X] [Fintype Y] [Fintype A] (π : CommProtocol X Y A)
    (μ : PMF (X × Y)) (g : X → Y → ℝ) : ℝ :=
  condVarMap (π.fullLaw μ) (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, π.outOf ω, ω.2.1))
    (fun ω ↦ g ω.1 ω.2.1)

/-- Conditional-variance formula for `bobVarRound`. -/
theorem bobVarRound_eq_condVarMap [Fintype X] [Fintype Y] [Fintype A] (π : CommProtocol X Y A)
    (μ : PMF (X × Y)) (g : X → Y → ℝ) :
    π.bobVarRound μ g =
      condVarMap (π.fullLaw μ) (fun ω ↦ (π.transcriptOf ω, ω.2.2.1, π.outOf ω, ω.2.1))
        (fun ω ↦ g ω.1 ω.2.1) := rfl

/-- Distributional error probability of `π` on relation `R` over input distribution `μ`. -/
@[expose] noncomputable def errorProb (π : CommProtocol X Y A) (μ : PMF (X × Y))
    (R : X → Y → A → Prop) : ℝ :=
  ((π.fullLaw μ).toOuterMeasure {ω | ¬R ω.1 ω.2.1 (π.outOf ω)}).toReal

/-- Outer-measure formula for `errorProb`. -/
theorem errorProb_eq_toOuterMeasure (π : CommProtocol X Y A) (μ : PMF (X × Y))
    (R : X → Y → A → Prop) :
    π.errorProb μ R = ((π.fullLaw μ).toOuterMeasure {ω | ¬R ω.1 ω.2.1 (π.outOf ω)}).toReal := rfl

/-- Distributional success probability `1 - errorProb` of `π` on `R` over `μ`. -/
@[expose] noncomputable def successProb (π : CommProtocol X Y A) (μ : PMF (X × Y))
    (R : X → Y → A → Prop) : ℝ :=
  ((π.fullLaw μ).toOuterMeasure {ω | R ω.1 ω.2.1 (π.outOf ω)}).toReal

/-- Error probability and success probability sum to `1`. -/
theorem errorProb_add_successProb (π : CommProtocol X Y A) (μ : PMF (X × Y))
    (R : X → Y → A → Prop) :
    π.errorProb μ R + π.successProb μ R = 1 := by
  have hcompl : {ω : π.Outcome | ¬R ω.1 ω.2.1 (π.outOf ω)} =
      {ω : π.Outcome | R ω.1 ω.2.1 (π.outOf ω)}ᶜ := rfl
  rw [errorProb, successProb, hcompl, add_comm]
  exact toOuterMeasure_toReal_add_compl _ _

/-- Equivalence between `errorProb ≤ ε` and `1 - ε ≤ successProb`. -/
theorem errorProb_le_iff_successProb_ge (π : CommProtocol X Y A) (μ : PMF (X × Y))
    (R : X → Y → A → Prop) (ε : ℝ) :
    π.errorProb μ R ≤ ε ↔ 1 - ε ≤ π.successProb μ R := by
  have := π.errorProb_add_successProb μ R
  constructor <;> intro h <;> linarith

/-- Internal information cost is nonnegative. -/
theorem infoCost_nonneg [Finite X] [Finite Y] (π : CommProtocol X Y A) (μ : PMF (X × Y)) :
    0 ≤ π.infoCost μ :=
  add_nonneg (condMutualInfo_nonneg _) (condMutualInfo_nonneg _)

/-- Bob's variance is at most bounded-round observer's variance. -/
theorem bobVarRound_le_obsVarRound [Fintype X] [Fintype Y] [Fintype A]
    (π : CommProtocol X Y A) (μ : PMF (X × Y)) (g : X → Y → ℝ) :
    π.bobVarRound μ g ≤ π.obsVarRound μ g :=
  condVarMap_le_of_comp _ _ _
    (fun t : π.Transcript × π.Pub × A × Y ↦ (t.1, t.2.1, t.2.2.1)) (fun _ _ ↦ rfl) _

/-- Bounded-round observer's variance is at most observer's variance. -/
theorem obsVarRound_le_obsVar [Fintype X] [Fintype Y] [Fintype A]
    (π : CommProtocol X Y A) (μ : PMF (X × Y)) (g : X → Y → ℝ) :
    π.obsVarRound μ g ≤ π.obsVar μ g :=
  condVarMap_le_of_comp _ _ _
    (fun t : π.Transcript × π.Pub × A ↦ (t.1, t.2.1)) (fun _ _ ↦ rfl) _

/-- When the output is observer-visible, `obsVar = obsVarRound`. -/
theorem obsVar_eq_obsVarRound_of_isObsOutput [Fintype X] [Fintype Y] [Fintype A]
    (π : CommProtocol X Y A) (hobs : π.IsObsOutput) (μ : PMF (X × Y)) (g : X → Y → ℝ) :
    π.obsVar μ g = π.obsVarRound μ g := by
  obtain ⟨ω₀, _⟩ := (π.fullLaw μ).support_nonempty
  let e : π.Transcript × π.Pub → π.Transcript × π.Pub × A :=
    fun mp ↦ (mp.1, mp.2, π.out mp.1 ω₀.2.1 mp.2 ω₀.2.2.2.2)
  have he : Function.Injective e := fun p₁ p₂ h ↦ by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun t ↦ t.2.1) h
    exact Prod.ext h1 h2
  exact condVarMap_congr_obs (π.fullLaw μ) _ _ e he (fun ω _ ↦ by
    simp only [e, outOf, hobs (π.transcriptOf ω) ω.2.1 ω₀.2.1 ω.2.2.1 ω.2.2.2.2 ω₀.2.2.2.2]) _

/-! ### Factorization and Rectangle Property (Proposition 2.2) -/

/-- Alice's marginal consistency weight `α(m, pub, x)` for transcript `m`. -/
noncomputable def aliceWeight (π : CommProtocol X Y A) (m : π.Transcript) (pub : π.Pub) (x : X) :
    ℝ≥0∞ := by
  classical
  exact ∑' ra : π.PrivA, if π.aliceConsistent m x pub ra then π.privADist pub ra else 0

/-- Bob's marginal consistency weight `β(m, pub, a, y)` for transcript `m` and output `a`. -/
noncomputable def bobWeight (π : CommProtocol X Y A) (m : π.Transcript) (pub : π.Pub) (a : A)
    (y : Y) : ℝ≥0∞ := by
  classical
  exact ∑' rb : π.PrivB,
    if π.bobConsistent m y pub rb ∧ π.out m y pub rb = a then π.privBDist pub rb else 0

/-- Bob's marginal consistency weight `β₀(m, pub, y)` for transcript `m` (summing over output). -/
noncomputable def bobWeightObs (π : CommProtocol X Y A) (m : π.Transcript) (pub : π.Pub) (y : Y) :
    ℝ≥0∞ := by
  classical
  exact ∑' rb : π.PrivB, if π.bobConsistent m y pub rb then π.privBDist pub rb else 0

/-- Joint law of `(X, Y, R, M, A)` factors into input weight, public coin, Alice weight, and
Bob weight. -/
theorem joint_X_Y_R_M_A_apply (π : CommProtocol X Y A) (μ : PMF (X × Y))
    (x : X) (y : Y) (pub : π.Pub) (m : π.Transcript) (a : A) :
    ((π.fullLaw μ).map fun ω ↦ (ω.1, ω.2.1, ω.2.2.1, π.transcriptOf ω, π.outOf ω))
        (x, y, pub, m, a) =
      μ (x, y) * π.pubDist pub * π.aliceWeight m pub x * π.bobWeight m pub a y := by
  classical
  rw [PMF.map_apply]
  trans ∑' ra : π.PrivA, ∑' rb : π.PrivB,
      if π.transcript x y pub ra rb = m ∧ π.out m y pub rb = a then
        μ (x, y) * π.pubDist pub * π.privADist pub ra * π.privBDist pub rb
      else 0
  · rw [tsum_prod', tsum_eq_single x]
    · rw [tsum_prod', tsum_eq_single y]
      · rw [tsum_prod', tsum_eq_single pub]
        · rw [tsum_prod']
          refine tsum_congr fun ra ↦ tsum_congr fun rb ↦ ?_
          rw [fullLaw_apply]
          by_cases htm : π.transcript x y pub ra rb = m
          · simp [transcriptOf, outOf, htm, eq_comm]
          · simp [transcriptOf, outOf, htm, Ne.symm htm]
        · intro pub' hpub'
          exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [Ne.symm hpub']
      · intro y' hy'
        exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [Ne.symm hy']
    · intro x' hx'
      exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [Ne.symm hx']
  · rw [aliceWeight, bobWeight]
    simp_rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_congr fun rb ↦ tsum_congr fun ra ↦ ?_
    simp only [transcript_eq_iff]
    by_cases hA : π.aliceConsistent m x pub ra <;>
      by_cases hB : π.bobConsistent m y pub rb ∧ π.out m y pub rb = a
    · simp [hA, hB, mul_assoc]
    · simp [hA, hB]
    · simp [hA, hB]
    · simp [hA, hB]

/-- Joint law of `(X, Y, R, M)` factors into input weight, public coin, Alice weight, and
Bob weight. -/
theorem joint_X_Y_R_M_apply (π : CommProtocol X Y A) (μ : PMF (X × Y))
    (x : X) (y : Y) (pub : π.Pub) (m : π.Transcript) :
    ((π.fullLaw μ).map fun ω ↦ (ω.1, ω.2.1, ω.2.2.1, π.transcriptOf ω)) (x, y, pub, m) =
      μ (x, y) * π.pubDist pub * π.aliceWeight m pub x * π.bobWeightObs m pub y := by
  classical
  rw [PMF.map_apply]
  trans ∑' ra : π.PrivA, ∑' rb : π.PrivB,
      if π.transcript x y pub ra rb = m then
        μ (x, y) * π.pubDist pub * π.privADist pub ra * π.privBDist pub rb
      else 0
  · rw [tsum_prod', tsum_eq_single x]
    · rw [tsum_prod', tsum_eq_single y]
      · rw [tsum_prod', tsum_eq_single pub]
        · rw [tsum_prod']
          refine tsum_congr fun ra ↦ tsum_congr fun rb ↦ ?_
          rw [fullLaw_apply]
          simp [transcriptOf, eq_comm]
        · intro pub' hpub'
          exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [Ne.symm hpub']
      · intro y' hy'
        exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [Ne.symm hy']
    · intro x' hx'
      exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [Ne.symm hx']
  · rw [aliceWeight, bobWeightObs]
    simp_rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_congr fun rb ↦ tsum_congr fun ra ↦ ?_
    simp only [transcript_eq_iff]
    by_cases hA : π.aliceConsistent m x pub ra <;> by_cases hB : π.bobConsistent m y pub rb
    · simp [hA, hB, mul_assoc]
    · simp [hA, hB]
    · simp [hA, hB]
    · simp [hA, hB]

/-- **Proposition 2.2 (`prop:rectangle`, `2-prelim.tex:38-40`)**, bounded-round factorization form:
for any partition `e : Fin n ≃ α ⊕ β` of product coordinates `(X, Y) ~ μ^n`, the law of
`((M, R, A, X_β, Y_α), X_α, Y_β)` factors into a product `F c x_α * G c y_β`, witnessing
`X_α ⊥ Y_β | M R A X_β Y_α`. -/
theorem rectangle_factorization_round {n : ℕ} {α β : Type} [Finite X] [Finite Y]
    [Finite α] [Finite β] (e : Fin n ≃ α ⊕ β)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y)) :
    ∃ (F : (π.Transcript × π.Pub × A × (β → X) × (α → Y)) → (α → X) → ℝ≥0∞)
      (G : (π.Transcript × π.Pub × A × (β → X) × (α → Y)) → (β → Y) → ℝ≥0∞),
      ∀ c xA yB,
        ((π.fullLaw (prodPMF μ n)).map fun ω ↦
          ((π.transcriptOf ω, ω.2.2.1, π.outOf ω,
            fun j : β ↦ ω.1 (e.symm (.inr j)), fun i : α ↦ ω.2.1 (e.symm (.inl i))),
           (fun i : α ↦ ω.1 (e.symm (.inl i))),
           (fun j : β ↦ ω.2.1 (e.symm (.inr j))))) (c, xA, yB) =
        F c xA * G c yB := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  let combX : (α → X) → (β → X) → (Fin n → X) := fun xA xB k ↦
    match e k with
    | .inl i => xA i
    | .inr j => xB j
  let combY : (α → Y) → (β → Y) → (Fin n → Y) := fun yA yB k ↦
    match e k with
    | .inl i => yA i
    | .inr j => yB j
  refine ⟨fun c xA ↦ (∏ i : α, μ (xA i, c.2.2.2.2 i)) * π.pubDist c.2.1 *
      π.aliceWeight c.1 c.2.1 (combX xA c.2.2.2.1),
    fun c yB ↦ (∏ j : β, μ (c.2.2.2.1 j, yB j)) *
      π.bobWeight c.1 c.2.1 c.2.2.1 (combY c.2.2.2.2 yB), ?_⟩
  rintro ⟨m, pub, a, xB, yA⟩ xA yB
  let ψ : (Fin n → X) × (Fin n → Y) × π.Pub × π.Transcript × A ≃
      (π.Transcript × π.Pub × A × (β → X) × (α → Y)) × (α → X) × (β → Y) :=
    { toFun := fun t ↦
        ((t.2.2.2.1, t.2.2.1, t.2.2.2.2,
          fun j ↦ t.1 (e.symm (.inr j)), fun i ↦ t.2.1 (e.symm (.inl i))),
         (fun i ↦ t.1 (e.symm (.inl i))),
         (fun j ↦ t.2.1 (e.symm (.inr j))))
      invFun := fun s ↦
        (combX s.2.1 s.1.2.2.2.1, combY s.1.2.2.2.2 s.2.2, s.1.2.1, s.1.1, s.1.2.2.1)
      left_inv := fun t ↦ by
        rcases t with ⟨x, y, pub', m', a'⟩
        refine Prod.ext (funext fun k ↦ ?_) (Prod.ext (funext fun k ↦ ?_) rfl)
        · simp only [combX]; cases hk : e k <;> simp [← hk]
        · simp only [combY]; cases hk : e k <;> simp [← hk]
      right_inv := fun s ↦ by
        rcases s with ⟨⟨m', pub', a', xB', yA'⟩, xA', yB'⟩
        simp [combX, combY] }
  have hcomp :
      ((π.fullLaw (prodPMF μ n)).map fun ω ↦
        ((π.transcriptOf ω, ω.2.2.1, π.outOf ω,
          fun j : β ↦ ω.1 (e.symm (.inr j)), fun i : α ↦ ω.2.1 (e.symm (.inl i))),
         (fun i : α ↦ ω.1 (e.symm (.inl i))),
         (fun j : β ↦ ω.2.1 (e.symm (.inr j))))) =
      ((π.fullLaw (prodPMF μ n)).map fun ω ↦
        (ω.1, ω.2.1, ω.2.2.1, π.transcriptOf ω, π.outOf ω)).map ψ := by
    rw [PMF.map_comp]; rfl
  rw [hcomp, map_equiv_apply]
  change ((π.fullLaw (prodPMF μ n)).map fun ω ↦
      (ω.1, ω.2.1, ω.2.2.1, π.transcriptOf ω, π.outOf ω))
      (combX xA xB, combY yA yB, pub, m, a) = _
  rw [joint_X_Y_R_M_A_apply, prodPMF_apply]
  have hprod : (∏ k : Fin n, μ (combX xA xB k, combY yA yB k)) =
      (∏ i : α, μ (xA i, yA i)) * (∏ j : β, μ (xB j, yB j)) := by
    rw [← Fintype.prod_equiv e.symm
      (fun ab ↦ μ (combX xA xB (e.symm ab), combY yA yB (e.symm ab)))
      (fun k ↦ μ (combX xA xB k, combY yA yB k)) (fun ab ↦ by simp)]
    rw [Fintype.prod_sum_type]
    congr 1 <;> refine Finset.prod_congr rfl fun _ _ ↦ by simp [combX, combY]
  rw [hprod]
  ring

/-- **Proposition 2.2 (`prop:rectangle`, `2-prelim.tex:38-40`)**, observer-only factorization form:
`X_α ⊥ Y_β | M R X_β Y_α`. -/
theorem rectangle_factorization_obs {n : ℕ} {α β : Type} [Finite X] [Finite Y]
    [Finite α] [Finite β] (e : Fin n ≃ α ⊕ β)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y)) :
    ∃ (F : (π.Transcript × π.Pub × (β → X) × (α → Y)) → (α → X) → ℝ≥0∞)
      (G : (π.Transcript × π.Pub × (β → X) × (α → Y)) → (β → Y) → ℝ≥0∞),
      ∀ c xA yB,
        ((π.fullLaw (prodPMF μ n)).map fun ω ↦
          ((π.transcriptOf ω, ω.2.2.1,
            fun j : β ↦ ω.1 (e.symm (.inr j)), fun i : α ↦ ω.2.1 (e.symm (.inl i))),
           (fun i : α ↦ ω.1 (e.symm (.inl i))),
           (fun j : β ↦ ω.2.1 (e.symm (.inr j))))) (c, xA, yB) =
        F c xA * G c yB := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  let combX : (α → X) → (β → X) → (Fin n → X) := fun xA xB k ↦
    match e k with
    | .inl i => xA i
    | .inr j => xB j
  let combY : (α → Y) → (β → Y) → (Fin n → Y) := fun yA yB k ↦
    match e k with
    | .inl i => yA i
    | .inr j => yB j
  refine ⟨fun c xA ↦ (∏ i : α, μ (xA i, c.2.2.2 i)) * π.pubDist c.2.1 *
      π.aliceWeight c.1 c.2.1 (combX xA c.2.2.1),
    fun c yB ↦ (∏ j : β, μ (c.2.2.1 j, yB j)) *
      π.bobWeightObs c.1 c.2.1 (combY c.2.2.2 yB), ?_⟩
  rintro ⟨m, pub, xB, yA⟩ xA yB
  let ψ : (Fin n → X) × (Fin n → Y) × π.Pub × π.Transcript ≃
      (π.Transcript × π.Pub × (β → X) × (α → Y)) × (α → X) × (β → Y) :=
    { toFun := fun t ↦
        ((t.2.2.2, t.2.2.1,
          fun j ↦ t.1 (e.symm (.inr j)), fun i ↦ t.2.1 (e.symm (.inl i))),
         (fun i ↦ t.1 (e.symm (.inl i))),
         (fun j ↦ t.2.1 (e.symm (.inr j))))
      invFun := fun s ↦ (combX s.2.1 s.1.2.2.1, combY s.1.2.2.2 s.2.2, s.1.2.1, s.1.1)
      left_inv := fun t ↦ by
        rcases t with ⟨x, y, pub', m'⟩
        refine Prod.ext (funext fun k ↦ ?_) (Prod.ext (funext fun k ↦ ?_) rfl)
        · simp only [combX]; cases hk : e k <;> simp [← hk]
        · simp only [combY]; cases hk : e k <;> simp [← hk]
      right_inv := fun s ↦ by
        rcases s with ⟨⟨m', pub', xB', yA'⟩, xA', yB'⟩
        simp [combX, combY] }
  have hcomp :
      ((π.fullLaw (prodPMF μ n)).map fun ω ↦
        ((π.transcriptOf ω, ω.2.2.1,
          fun j : β ↦ ω.1 (e.symm (.inr j)), fun i : α ↦ ω.2.1 (e.symm (.inl i))),
         (fun i : α ↦ ω.1 (e.symm (.inl i))),
         (fun j : β ↦ ω.2.1 (e.symm (.inr j))))) =
      ((π.fullLaw (prodPMF μ n)).map fun ω ↦
        (ω.1, ω.2.1, ω.2.2.1, π.transcriptOf ω)).map ψ := by
    rw [PMF.map_comp]; rfl
  rw [hcomp, map_equiv_apply]
  change ((π.fullLaw (prodPMF μ n)).map fun ω ↦
      (ω.1, ω.2.1, ω.2.2.1, π.transcriptOf ω))
      (combX xA xB, combY yA yB, pub, m) = _
  rw [joint_X_Y_R_M_apply, prodPMF_apply]
  have hprod : (∏ k : Fin n, μ (combX xA xB k, combY yA yB k)) =
      (∏ i : α, μ (xA i, yA i)) * (∏ j : β, μ (xB j, yB j)) := by
    rw [← Fintype.prod_equiv e.symm
      (fun ab ↦ μ (combX xA xB (e.symm ab), combY yA yB (e.symm ab)))
      (fun k ↦ μ (combX xA xB k, combY yA yB k)) (fun ab ↦ by simp)]
    rw [Fintype.prod_sum_type]
    congr 1 <;> refine Finset.prod_congr rfl fun _ _ ↦ by simp [combX, combY]
  rw [hprod]
  ring

/-- **Proposition 2.2 (`prop:rectangle`, `2-prelim.tex:38-40`)**, mutual-information form:
`I(X_α ; Y_β | M R X_β Y_α) = 0`. -/
theorem rectangle_condMutualInfo_obs {n : ℕ} {α β : Type} [Finite X] [Finite Y]
    [Finite α] [Finite β] (e : Fin n ≃ α ⊕ β)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y)) :
    condMutualInfo ((π.fullLaw (prodPMF μ n)).map fun ω ↦
      ((π.transcriptOf ω, ω.2.2.1,
        fun j : β ↦ ω.1 (e.symm (.inr j)), fun i : α ↦ ω.2.1 (e.symm (.inl i))),
       (fun i : α ↦ ω.1 (e.symm (.inl i))),
       (fun j : β ↦ ω.2.1 (e.symm (.inr j))))) = 0 := by
  obtain ⟨F, G, hFG⟩ := rectangle_factorization_obs e π μ
  exact condMutualInfo_eq_zero_of_apply_eq_mul _ F G hFG

/-- **Proposition 2.2 (`prop:rectangle`, `2-prelim.tex:38-40`)**, bounded-round mutual-information
form: `I(X_α ; Y_β | M R A X_β Y_α) = 0`. -/
theorem rectangle_condMutualInfo_round {n : ℕ} {α β : Type} [Finite X] [Finite Y] [Finite A]
    [Finite α] [Finite β] (e : Fin n ≃ α ⊕ β)
    (π : CommProtocol (Fin n → X) (Fin n → Y) A) (μ : PMF (X × Y)) :
    condMutualInfo ((π.fullLaw (prodPMF μ n)).map fun ω ↦
      ((π.transcriptOf ω, ω.2.2.1, π.outOf ω,
        fun j : β ↦ ω.1 (e.symm (.inr j)), fun i : α ↦ ω.2.1 (e.symm (.inl i))),
       (fun i : α ↦ ω.1 (e.symm (.inl i))),
       (fun j : β ↦ ω.2.1 (e.symm (.inr j))))) = 0 := by
  obtain ⟨F, G, hFG⟩ := rectangle_factorization_round e π μ
  exact condMutualInfo_eq_zero_of_apply_eq_mul _ F G hFG

/-! ### Information Cost vs. External Information and Communication Cost -/

/-- Chain rule for conditional mutual information:
`I(A ; (B₁, B₂) | C) = I(A ; B₁ | C) + I(A ; B₂ | (C, B₁))`. -/
theorem condMutualInfo_map_pair_right {Ω γ α β₁ β₂ : Type*}
    [Finite γ] [Finite α] [Finite β₁] [Finite β₂]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B₁ : Ω → β₁) (B₂ : Ω → β₂) :
    condMutualInfo (ν.map fun ω ↦ (C ω, A ω, (B₁ ω, B₂ ω))) =
      condMutualInfo (ν.map fun ω ↦ (C ω, A ω, B₁ ω)) +
        condMutualInfo (ν.map fun ω ↦ ((C ω, B₁ ω), A ω, B₂ ω)) := by
  rw [condMutualInfo_map, condMutualInfo_map, condMutualInfo_map]
  have e1 := entropy_map_eq_of_comp ν
    (F := fun ω ↦ (C ω, B₁ ω, B₂ ω)) (G := fun ω ↦ ((C ω, B₁ ω), B₂ ω))
    (e := fun t ↦ ((t.1, t.2.1), t.2.2)) (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
  have e2 := entropy_map_eq_of_comp ν
    (F := fun ω ↦ (C ω, A ω, B₁ ω, B₂ ω)) (G := fun ω ↦ ((C ω, B₁ ω), A ω, B₂ ω))
    (e := fun t ↦ ((t.1, t.2.2.1), t.2.1, t.2.2.2)) (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
  have e3 := entropy_map_eq_of_comp ν
    (F := fun ω ↦ (C ω, A ω, B₁ ω)) (G := fun ω ↦ ((C ω, B₁ ω), A ω))
    (e := fun t ↦ ((t.1, t.2.2), t.2.1)) (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
  linarith

/-- Symmetry of conditional mutual information in its two non-conditioned arguments:
`I(A ; B | C) = I(B ; A | C)`. -/
theorem condMutualInfo_map_symm {Ω γ α β : Type*} [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    condMutualInfo (ν.map fun ω ↦ (C ω, A ω, B ω)) =
      condMutualInfo (ν.map fun ω ↦ (C ω, B ω, A ω)) := by
  rw [condMutualInfo_map, condMutualInfo_map]
  have e := entropy_map_eq_of_comp ν
    (F := fun ω ↦ (C ω, A ω, B ω)) (G := fun ω ↦ (C ω, B ω, A ω))
    (e := fun t ↦ (t.1, t.2.2, t.2.1)) (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
  linarith

/-- Conditioning on a further variable `B` alongside `C` bounds `I(A ; B | C) ≤ log₂ |β|`. -/
theorem condMutualInfo_map_le_logb_card {Ω γ α β : Type*} [Finite γ] [Finite α] [Fintype β]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    condMutualInfo (ν.map fun ω ↦ (C ω, A ω, B ω)) ≤ Real.logb 2 (Fintype.card β) :=
  (condMutualInfo_le_conditionalEntropy_snd _).trans (conditionalEntropy_le_log_card _)

/-- Injective re-encoding of the conditioning variable on the support preserves
`condMutualInfo`. -/
theorem condMutualInfo_map_congr_cond {Ω γ γ' α β : Type*}
    [Finite γ] [Finite γ'] [Finite α] [Finite β]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) {C : Ω → γ} {C' : Ω → γ'} {e : γ → γ'}
    (he : Function.Injective e) (h : ∀ ω ∈ ν.support, C' ω = e (C ω)) :
    condMutualInfo (ν.map fun ω ↦ (C' ω, A ω, B ω)) =
      condMutualInfo (ν.map fun ω ↦ (C ω, A ω, B ω)) := by
  rw [condMutualInfo_map, condMutualInfo_map,
    entropy_map_eq_of_comp ν (F := C) he h,
    entropy_map_eq_of_comp ν (F := fun ω ↦ (C ω, A ω)) (e := Prod.map e id)
      (he.prodMap Function.injective_id) (fun ω hω ↦ by rw [h ω hω]; rfl),
    entropy_map_eq_of_comp ν (F := fun ω ↦ (C ω, B ω)) (e := Prod.map e id)
      (he.prodMap Function.injective_id) (fun ω hω ↦ by rw [h ω hω]; rfl),
    entropy_map_eq_of_comp ν (F := fun ω ↦ (C ω, A ω, B ω))
      (e := Prod.map e (Prod.map id id))
      (he.prodMap (Function.injective_id.prodMap Function.injective_id))
      (fun ω hω ↦ by rw [h ω hω]; rfl)]

/-- When `I(D ; B | C) = 0` and `I(D ; B | C, A) = 0`, we have
`I(A ; B | C) = I(A ; B | C, D)`. -/
theorem condMutualInfo_eq_of_zero_zero {Ω γ δ α β : Type*}
    [Finite γ] [Finite δ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (D : Ω → δ) (A : Ω → α) (B : Ω → β)
    (h1 : condMutualInfo (ν.map fun ω ↦ (C ω, D ω, B ω)) = 0)
    (h2 : condMutualInfo (ν.map fun ω ↦ ((C ω, A ω), D ω, B ω)) = 0) :
    condMutualInfo (ν.map fun ω ↦ (C ω, A ω, B ω)) =
      condMutualInfo (ν.map fun ω ↦ ((C ω, D ω), A ω, B ω)) := by
  have c1 := condMutualInfo_map_pair_right ν C B A D
  have c2 := condMutualInfo_map_pair_right ν C B D A
  have s0 : condMutualInfo (ν.map fun ω ↦ (C ω, B ω, (A ω, D ω))) =
      condMutualInfo (ν.map fun ω ↦ (C ω, B ω, (D ω, A ω))) :=
    condMutualInfo_map_congr ν C B Prod.swap_injective (fun _ _ ↦ rfl)
  rw [condMutualInfo_map_symm ν C B A] at c1
  rw [condMutualInfo_map_symm ν C B D, h1, zero_add,
    condMutualInfo_map_symm ν (fun ω ↦ (C ω, D ω)) B A] at c2
  rw [condMutualInfo_map_symm ν (fun ω ↦ (C ω, A ω)) B D, h2, add_zero] at c1
  linarith

/-- One-step prefix independence: at round `t`, conditioned on `(R, M_{<t})` and the speaker's
input, the message `M_t` is independent of the other player's input. -/
private theorem round_step_condMutualInfo_zero [Finite X] [Finite Y]
    (π : CommProtocol X Y A) (μ : PMF (X × Y)) (t : Fin π.rounds) :
    let pref : π.Outcome → (∀ s : Fin π.rounds, s.val < t.val → π.Msg s) :=
      fun ω s _ ↦ π.transcriptOf ω s
    ∀ pub (p : ∀ s : Fin π.rounds, s.val < t.val → π.Msg s),
      ((π.fullLaw μ).map fun ω ↦ (ω.2.2.1, pref ω)) (pub, p) ≠ 0 →
      (π.speaker t pub (fun s hs ↦ p s hs) = true →
        condMutualInfo ((conditionalSnd ((π.fullLaw μ).map fun ω ↦ ((ω.2.2.1, pref ω), ω))
          (pub, p)).map fun ω ↦ (ω.1, ω.2.1, π.transcriptOf ω t)) = 0) ∧
      (π.speaker t pub (fun s hs ↦ p s hs) = false →
        condMutualInfo ((conditionalSnd ((π.fullLaw μ).map fun ω ↦ ((ω.2.2.1, pref ω), ω))
          (pub, p)).map fun ω ↦ (ω.2.1, ω.1, π.transcriptOf ω t)) = 0) := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  intro pref pub p hp
  set νp := conditionalSnd ((π.fullLaw μ).map fun ω ↦ ((ω.2.2.1, pref ω), ω)) (pub, p)
  set P := ((π.fullLaw μ).map fun ω ↦ (ω.2.2.1, pref ω)) (pub, p)
  constructor
  · intro hsp
    refine condMutualInfo_eq_zero_of_apply_eq_mul _
      (fun x y ↦ (μ (x, y) * π.pubDist pub / P) *
        ∑' rb : π.PrivB,
          if π.bobConsistentBefore t.val p y pub rb then π.privBDist pub rb else 0)
      (fun x msg ↦ ∑' ra : π.PrivA,
        if π.aliceConsistentBefore t.val p x pub ra ∧
            π.sendA t (fun s hs ↦ p s hs) x pub ra = msg then π.privADist pub ra else 0)
      fun x y msg ↦ ?_
    rw [PMF.map_apply]
    trans ∑' ω : π.Outcome,
        if ω.1 = x ∧ ω.2.1 = y ∧ ω.2.2.1 = pub ∧ pref ω = p ∧ π.transcriptOf ω t = msg then
          π.fullLaw μ ω / P else 0
    · refine tsum_congr fun ω ↦ ?_
      rw [conditionalSnd_map_prodMk_apply (π.fullLaw μ) (fun ω ↦ (ω.2.2.1, pref ω)) hp ω]
      by_cases h1 : (x, y, msg) = (ω.1, ω.2.1, π.transcriptOf ω t)
      · rw [ite_eq_left h1]
        simp only [Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl, rfl⟩
        by_cases h2 : (ω.2.2.1, pref ω) = (pub, p)
        · have h2' : ω.2.2.1 = pub ∧ pref ω = p := Prod.mk.inj h2
          rw [ite_eq_left h2, ite_eq_left ⟨rfl, rfl, h2'.1, h2'.2, rfl⟩]
        · have hnot : ¬(ω.1 = ω.1 ∧ ω.2.1 = ω.2.1 ∧ ω.2.2.1 = pub ∧ pref ω = p ∧
              π.transcriptOf ω t = π.transcriptOf ω t) :=
            fun h ↦ h2 (Prod.ext h.2.2.1 h.2.2.2.1)
          rw [ite_eq_right (fun h ↦ absurd h h2), ENNReal.zero_div,
            ite_eq_right (fun h ↦ absurd h hnot)]
      · have hnot : ¬(ω.1 = x ∧ ω.2.1 = y ∧ ω.2.2.1 = pub ∧ pref ω = p ∧
            π.transcriptOf ω t = msg) :=
          fun h ↦ h1 (by simp [h.1, h.2.1, h.2.2.2.2])
        rw [ite_eq_right (fun h ↦ absurd h h1), ite_eq_right (fun h ↦ absurd h hnot)]
    trans ∑' ra : π.PrivA, ∑' rb : π.PrivB,
        if π.aliceConsistentBefore t.val p x pub ra ∧ π.bobConsistentBefore t.val p y pub rb ∧
            π.sendA t (fun s hs ↦ p s hs) x pub ra = msg then
          (μ (x, y) * π.pubDist pub / P) * π.privADist pub ra * π.privBDist pub rb else 0
    · rw [tsum_prod', tsum_eq_single x]
      · rw [tsum_prod', tsum_eq_single y]
        · rw [tsum_prod', tsum_eq_single pub]
          · rw [tsum_prod']
            refine tsum_congr fun ra ↦ tsum_congr fun rb ↦ ?_
            rw [fullLaw_apply]
            have hiff :
                (pref (x, y, pub, ra, rb) = p ∧ π.transcriptOf (x, y, pub, ra, rb) t = msg) ↔
                π.aliceConsistentBefore t.val p x pub ra ∧
                π.bobConsistentBefore t.val p y pub rb ∧
                π.sendA t (fun s hs ↦ p s hs) x pub ra = msg := by
              rw [show pref (x, y, pub, ra, rb) = p ↔
                  π.aliceConsistentBefore t.val p x pub ra ∧
                  π.bobConsistentBefore t.val p y pub rb
                from π.transcript_prefix_eq_iff t.val x y pub ra rb p]
              constructor
              · rintro ⟨⟨hA, hB⟩, ht⟩
                refine ⟨hA, hB, ?_⟩
                have hp' :
                    (fun (s : Fin π.rounds) (_ : s < t) ↦ π.transcript x y pub ra rb s) =
                    (fun s hs ↦ p s hs) := funext fun s ↦ funext fun hs ↦
                  congrFun (congrFun
                    ((π.transcript_prefix_eq_iff t.val x y pub ra rb p).mpr ⟨hA, hB⟩) s) hs
                dsimp only [transcriptOf] at ht
                rw [transcript_apply, hp'] at ht
                split_ifs at ht with h
                · exact ht
                · exact absurd hsp h
              · rintro ⟨hA, hB, hmsg⟩
                refine ⟨⟨hA, hB⟩, ?_⟩
                have hp' :
                    (fun (s : Fin π.rounds) (_ : s < t) ↦ π.transcript x y pub ra rb s) =
                    (fun s hs ↦ p s hs) := funext fun s ↦ funext fun hs ↦
                  congrFun (congrFun
                    ((π.transcript_prefix_eq_iff t.val x y pub ra rb p).mpr ⟨hA, hB⟩) s) hs
                dsimp only [transcriptOf]
                rw [transcript_apply, hp']
                split_ifs with h
                · exact hmsg
                · exact absurd hsp h
            have hmul :
                μ (x, y) * π.pubDist pub * π.privADist pub ra * π.privBDist pub rb / P =
                μ (x, y) * π.pubDist pub / P * π.privADist pub ra * π.privBDist pub rb := by
              rw [ENNReal.mul_div_right_comm, ENNReal.mul_div_right_comm]
            by_cases hcond :
                pref (x, y, pub, ra, rb) = p ∧ π.transcriptOf (x, y, pub, ra, rb) t = msg
            · have hcond' := hiff.mp hcond
              simp only [true_and, hcond.1, hcond.2, hcond'.1, hcond'.2.1, hcond'.2.2,
                ite_true, hmul]
            · have hcond' : ¬(π.aliceConsistentBefore t.val p x pub ra ∧
                  π.bobConsistentBefore t.val p y pub rb ∧
                  π.sendA t (fun s hs ↦ p s hs) x pub ra = msg) := fun h ↦ hcond (hiff.mpr h)
              simp [hcond, hcond']
          · intro pub' hpub'; exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [hpub']
        · intro y' hy'; exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [hy']
      · intro x' hx'; exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [hx']
    · simp_rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun ra ↦ tsum_congr fun rb ↦ ?_
      by_cases hA : π.aliceConsistentBefore t.val p x pub ra ∧
          π.sendA t (fun s hs ↦ p s hs) x pub ra = msg <;>
        by_cases hB : π.bobConsistentBefore t.val p y pub rb
      · simp only [hA.1, hA.2, hB, and_self, ite_true]
        ring
      · simp [hA.1, hA.2, hB]
      · simp [hA, hB]
      · simp [hA, hB]
  · intro hsp
    refine condMutualInfo_eq_zero_of_apply_eq_mul _
      (fun y x ↦ (μ (x, y) * π.pubDist pub / P) *
        ∑' ra : π.PrivA,
          if π.aliceConsistentBefore t.val p x pub ra then π.privADist pub ra else 0)
      (fun y msg ↦ ∑' rb : π.PrivB,
        if π.bobConsistentBefore t.val p y pub rb ∧
            π.sendB t (fun s hs ↦ p s hs) y pub rb = msg then π.privBDist pub rb else 0)
      fun y x msg ↦ ?_
    rw [PMF.map_apply]
    trans ∑' ω : π.Outcome,
        if ω.1 = x ∧ ω.2.1 = y ∧ ω.2.2.1 = pub ∧ pref ω = p ∧ π.transcriptOf ω t = msg then
          π.fullLaw μ ω / P else 0
    · refine tsum_congr fun ω ↦ ?_
      rw [conditionalSnd_map_prodMk_apply (π.fullLaw μ) (fun ω ↦ (ω.2.2.1, pref ω)) hp ω]
      by_cases h1 : (y, x, msg) = (ω.2.1, ω.1, π.transcriptOf ω t)
      · rw [ite_eq_left h1]
        simp only [Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl, rfl⟩
        by_cases h2 : (ω.2.2.1, pref ω) = (pub, p)
        · have h2' : ω.2.2.1 = pub ∧ pref ω = p := Prod.mk.inj h2
          rw [ite_eq_left h2, ite_eq_left ⟨rfl, rfl, h2'.1, h2'.2, rfl⟩]
        · have hnot : ¬(ω.1 = ω.1 ∧ ω.2.1 = ω.2.1 ∧ ω.2.2.1 = pub ∧ pref ω = p ∧
              π.transcriptOf ω t = π.transcriptOf ω t) :=
            fun h ↦ h2 (Prod.ext h.2.2.1 h.2.2.2.1)
          rw [ite_eq_right (fun h ↦ absurd h h2), ENNReal.zero_div,
            ite_eq_right (fun h ↦ absurd h hnot)]
      · have hnot : ¬(ω.1 = x ∧ ω.2.1 = y ∧ ω.2.2.1 = pub ∧ pref ω = p ∧
            π.transcriptOf ω t = msg) :=
          fun h ↦ h1 (by simp [h.1, h.2.1, h.2.2.2.2])
        rw [ite_eq_right (fun h ↦ absurd h h1), ite_eq_right (fun h ↦ absurd h hnot)]
    trans ∑' ra : π.PrivA, ∑' rb : π.PrivB,
        if π.aliceConsistentBefore t.val p x pub ra ∧ π.bobConsistentBefore t.val p y pub rb ∧
            π.sendB t (fun s hs ↦ p s hs) y pub rb = msg then
          (μ (x, y) * π.pubDist pub / P) * π.privADist pub ra * π.privBDist pub rb else 0
    · rw [tsum_prod', tsum_eq_single x]
      · rw [tsum_prod', tsum_eq_single y]
        · rw [tsum_prod', tsum_eq_single pub]
          · rw [tsum_prod']
            refine tsum_congr fun ra ↦ tsum_congr fun rb ↦ ?_
            rw [fullLaw_apply]
            have hiff :
                (pref (x, y, pub, ra, rb) = p ∧ π.transcriptOf (x, y, pub, ra, rb) t = msg) ↔
                π.aliceConsistentBefore t.val p x pub ra ∧
                π.bobConsistentBefore t.val p y pub rb ∧
                π.sendB t (fun s hs ↦ p s hs) y pub rb = msg := by
              rw [show pref (x, y, pub, ra, rb) = p ↔
                  π.aliceConsistentBefore t.val p x pub ra ∧
                  π.bobConsistentBefore t.val p y pub rb
                from π.transcript_prefix_eq_iff t.val x y pub ra rb p]
              constructor
              · rintro ⟨⟨hA, hB⟩, ht⟩
                refine ⟨hA, hB, ?_⟩
                have hp' :
                    (fun (s : Fin π.rounds) (_ : s < t) ↦ π.transcript x y pub ra rb s) =
                    (fun s hs ↦ p s hs) := funext fun s ↦ funext fun hs ↦
                  congrFun (congrFun
                    ((π.transcript_prefix_eq_iff t.val x y pub ra rb p).mpr ⟨hA, hB⟩) s) hs
                dsimp only [transcriptOf] at ht
                rw [transcript_apply, hp'] at ht
                split_ifs at ht with h
                · exact absurd (hsp.symm.trans h) Bool.false_ne_true
                · exact ht
              · rintro ⟨hA, hB, hmsg⟩
                refine ⟨⟨hA, hB⟩, ?_⟩
                have hp' :
                    (fun (s : Fin π.rounds) (_ : s < t) ↦ π.transcript x y pub ra rb s) =
                    (fun s hs ↦ p s hs) := funext fun s ↦ funext fun hs ↦
                  congrFun (congrFun
                    ((π.transcript_prefix_eq_iff t.val x y pub ra rb p).mpr ⟨hA, hB⟩) s) hs
                dsimp only [transcriptOf]
                rw [transcript_apply, hp']
                split_ifs with h
                · exact absurd (hsp.symm.trans h) Bool.false_ne_true
                · exact hmsg
            have hmul :
                μ (x, y) * π.pubDist pub * π.privADist pub ra * π.privBDist pub rb / P =
                μ (x, y) * π.pubDist pub / P * π.privADist pub ra * π.privBDist pub rb := by
              rw [ENNReal.mul_div_right_comm, ENNReal.mul_div_right_comm]
            by_cases hcond :
                pref (x, y, pub, ra, rb) = p ∧ π.transcriptOf (x, y, pub, ra, rb) t = msg
            · have hcond' := hiff.mp hcond
              simp only [true_and, hcond.1, hcond.2, hcond'.1, hcond'.2.1, hcond'.2.2,
                ite_true, hmul]
            · have hcond' : ¬(π.aliceConsistentBefore t.val p x pub ra ∧
                  π.bobConsistentBefore t.val p y pub rb ∧
                  π.sendB t (fun s hs ↦ p s hs) y pub rb = msg) := fun h ↦ hcond (hiff.mpr h)
              simp [hcond, hcond']
          · intro pub' hpub'; exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [hpub']
        · intro y' hy'; exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [hy']
      · intro x' hx'; exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [hx']
    · simp_rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
      rw [tsum_comm]
      refine tsum_congr fun rb ↦ tsum_congr fun ra ↦ ?_
      by_cases hA : π.aliceConsistentBefore t.val p x pub ra <;>
        by_cases hB : π.bobConsistentBefore t.val p y pub rb ∧
          π.sendB t (fun s hs ↦ p s hs) y pub rb = msg
      · simp [hA, hB.1, hB.2, mul_assoc]
      · simp [hA, hB]
      · simp [hA, hB.1, hB.2]
      · simp [hA, hB]

/-- Helper: conditioning on `C` splits `I(A ; B | (C, D))` as a weighted average over `c : C`
of `I(A ; B | D, C = c)`. -/
theorem condMutualInfo_map_eq_sum_cond {Ω γ δ α β : Type*}
    [Fintype γ] [Finite δ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (D : Ω → δ) (A : Ω → α) (B : Ω → β) :
    condMutualInfo (ν.map fun ω ↦ ((C ω, D ω), A ω, B ω)) =
      ∑ c : γ, ((ν.map C) c).toReal *
        condMutualInfo ((conditionalSnd (ν.map fun ω ↦ (C ω, ω)) c).map
          fun ω ↦ (D ω, A ω, B ω)) := by
  rw [condMutualInfo_map]
  simp_rw [condMutualInfo_map, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have e1 := entropy_map_prodMk_eq_add_sum ν C (fun ω ↦ (D ω, A ω))
  have e2 := entropy_map_prodMk_eq_add_sum ν C (fun ω ↦ (D ω, B ω))
  have e3 := entropy_map_prodMk_eq_add_sum ν C (fun ω ↦ (D ω, A ω, B ω))
  have e4 := entropy_map_prodMk_eq_add_sum ν C D
  have r1 := entropy_map_eq_of_comp ν
    (F := fun ω ↦ (C ω, D ω, A ω)) (G := fun ω ↦ ((C ω, D ω), A ω))
    (e := fun t ↦ ((t.1, t.2.1), t.2.2)) (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
  have r2 := entropy_map_eq_of_comp ν
    (F := fun ω ↦ (C ω, D ω, B ω)) (G := fun ω ↦ ((C ω, D ω), B ω))
    (e := fun t ↦ ((t.1, t.2.1), t.2.2)) (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
  have r3 := entropy_map_eq_of_comp ν
    (F := fun ω ↦ (C ω, D ω, A ω, B ω)) (G := fun ω ↦ ((C ω, D ω), A ω, B ω))
    (e := fun t ↦ ((t.1, t.2.1), t.2.2.1, t.2.2.2)) (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
  linarith

/-- Helper: conditioning on `C` splits `I(A ; B | C)` as a weighted average over `c : C`
of `I(A ; B | C = c)`. -/
theorem condMutualInfo_eq_sum_mutualInfo {Ω γ α β : Type*}
    [Fintype γ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    condMutualInfo (ν.map fun ω ↦ (C ω, A ω, B ω)) =
      ∑ c : γ, ((ν.map C) c).toReal *
        mutualInfo ((conditionalSnd (ν.map fun ω ↦ (C ω, ω)) c).map
          fun ω ↦ (A ω, B ω)) := by
  rw [condMutualInfo_map]
  simp_rw [mutualInfo_map, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have e1 := entropy_map_prodMk_eq_add_sum ν C A
  have e2 := entropy_map_prodMk_eq_add_sum ν C B
  have e3 := entropy_map_prodMk_eq_add_sum ν C (fun ω ↦ (A ω, B ω))
  linarith

/-- **Internal information cost is at most external information cost**:
`IC(π) ≤ I(M : X Y | R)`. -/
theorem infoCost_le_externalInfoCost [Finite X] [Finite Y]
    (π : CommProtocol X Y A) (μ : PMF (X × Y)) :
    π.infoCost μ ≤ π.externalInfoCost μ := by
  classical
  have hprefix : ∀ k (hk : k ≤ π.rounds),
      let P : π.Outcome → (∀ s : Fin π.rounds, s.val < k → π.Msg s) :=
        fun ω s _ ↦ π.transcriptOf ω s
      condMutualInfo ((π.fullLaw μ).map fun ω ↦ ((ω.2.1, ω.2.2.1), ω.1, P ω)) +
        condMutualInfo ((π.fullLaw μ).map fun ω ↦ ((ω.1, ω.2.2.1), ω.2.1, P ω)) ≤
      condMutualInfo ((π.fullLaw μ).map fun ω ↦ (ω.2.2.1, (ω.1, ω.2.1), P ω)) := by
    intro k hk
    induction k with
    | zero =>
      dsimp only
      have h1 : condMutualInfo ((π.fullLaw μ).map fun ω ↦
          ((ω.2.1, ω.2.2.1), ω.1,
            fun (s : Fin π.rounds) (hs : s.val < 0) ↦ π.transcriptOf ω s)) = 0 :=
        condMutualInfo_map_eq_zero_of_determined _ _ _ _
          (fun _ s hs ↦ absurd hs (Nat.not_lt_zero _))
          (fun _ _ ↦ funext fun _ ↦ funext fun hs ↦ absurd hs (Nat.not_lt_zero _))
      have h2 : condMutualInfo ((π.fullLaw μ).map fun ω ↦
          ((ω.1, ω.2.2.1), ω.2.1,
            fun (s : Fin π.rounds) (hs : s.val < 0) ↦ π.transcriptOf ω s)) = 0 :=
        condMutualInfo_map_eq_zero_of_determined _ _ _ _
          (fun _ s hs ↦ absurd hs (Nat.not_lt_zero _))
          (fun _ _ ↦ funext fun _ ↦ funext fun hs ↦ absurd hs (Nat.not_lt_zero _))
      rw [h1, h2, add_zero]
      exact condMutualInfo_nonneg _
    | succ k ih =>
      dsimp only
      have hk' : k ≤ π.rounds := Nat.le_of_succ_le hk
      let t : Fin π.rounds := ⟨k, hk⟩
      let Pk : π.Outcome → (∀ s : Fin π.rounds, s.val < k → π.Msg s) :=
        fun ω s _ ↦ π.transcriptOf ω s
      let Pk1 : π.Outcome → (∀ s : Fin π.rounds, s.val < k + 1 → π.Msg s) :=
        fun ω s _ ↦ π.transcriptOf ω s
      let e : (∀ s : Fin π.rounds, s.val < k → π.Msg s) × π.Msg t →
          (∀ s : Fin π.rounds, s.val < k + 1 → π.Msg s) :=
        fun pm s hs ↦
          if hlt : s.val < k then pm.1 s hlt
          else (show t = s from Fin.ext (show k = s.val by omega)) ▸ pm.2
      have he : Function.Injective e := by
        intro pm₁ pm₂ h
        apply Prod.ext
        · funext s hs
          have h' := congrFun (congrFun h s) (Nat.lt_succ_of_lt hs)
          simpa [e, hs] using h'
        · have h' := congrFun (congrFun h t) (Nat.lt_succ_self k)
          simpa [e, t] using h'
      have heq (ω : π.Outcome) : Pk1 ω = e (Pk ω, π.transcriptOf ω t) := by
        funext s hs
        by_cases hlt : s.val < k
        · simp [e, Pk1, Pk, hlt]
        · have hts : t = s := Fin.ext (show k = s.val by omega)
          subst hts
          simp [e, Pk1, t]
      rw [condMutualInfo_map_congr _ _ _ he (fun ω _ ↦ heq ω),
        condMutualInfo_map_congr _ _ _ he (fun ω _ ↦ heq ω),
        condMutualInfo_map_congr _ _ _ he (fun ω _ ↦ heq ω),
        condMutualInfo_map_pair_right, condMutualInfo_map_pair_right,
        condMutualInfo_map_pair_right]
      have hbase := ih hk'
      have hinc :
          condMutualInfo ((π.fullLaw μ).map fun ω ↦
            (((ω.2.1, ω.2.2.1), Pk ω), ω.1, π.transcriptOf ω t)) +
          condMutualInfo ((π.fullLaw μ).map fun ω ↦
            (((ω.1, ω.2.2.1), Pk ω), ω.2.1, π.transcriptOf ω t)) ≤
          condMutualInfo ((π.fullLaw μ).map fun ω ↦
            ((ω.2.2.1, Pk ω), (ω.1, ω.2.1), π.transcriptOf ω t)) := by
        have hre1 := condMutualInfo_map_congr_cond (π.fullLaw μ)
          (fun ω ↦ ω.1) (fun ω ↦ π.transcriptOf ω t)
          (C := fun ω ↦ ((ω.2.2.1, Pk ω), ω.2.1))
          (C' := fun ω ↦ ((ω.2.1, ω.2.2.1), Pk ω))
          (e := fun q ↦ ((q.2, q.1.1), q.1.2))
          (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
        have hre2 := condMutualInfo_map_congr_cond (π.fullLaw μ)
          (fun ω ↦ ω.2.1) (fun ω ↦ π.transcriptOf ω t)
          (C := fun ω ↦ ((ω.2.2.1, Pk ω), ω.1))
          (C' := fun ω ↦ ((ω.1, ω.2.2.1), Pk ω))
          (e := fun q ↦ ((q.2, q.1.1), q.1.2))
          (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
        rw [hre1, hre2,
          condMutualInfo_map_eq_sum_cond _ (fun ω ↦ (ω.2.2.1, Pk ω)) (fun ω ↦ ω.2.1),
          condMutualInfo_map_eq_sum_cond _ (fun ω ↦ (ω.2.2.1, Pk ω)) (fun ω ↦ ω.1),
          condMutualInfo_eq_sum_mutualInfo _ (fun ω ↦ (ω.2.2.1, Pk ω)),
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun cp _ ↦ ?_
        by_cases hcp : ((π.fullLaw μ).map fun ω ↦ (ω.2.2.1, Pk ω)) cp = 0
        · simp [hcp]
        · rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hstep := round_step_condMutualInfo_zero π μ t cp.1 cp.2 hcp
          cases hsp : π.speaker t cp.1 (fun s hs ↦ cp.2 s hs)
          · rw [hstep.2 hsp, zero_add]
            exact condMutualInfo_map_le_mutualInfo _ _ _ _
          · rw [hstep.1 hsp, add_zero, ← mutualInfo_map_swap_left]
            exact condMutualInfo_map_le_mutualInfo _ _ _ _
      linarith
  have htop := hprefix π.rounds le_rfl
  dsimp only at htop
  let e : (∀ s : Fin π.rounds, s.val < π.rounds → π.Msg s) → π.Transcript :=
    fun f s ↦ f s s.isLt
  have he : Function.Injective e :=
    fun f₁ f₂ h ↦ funext fun s ↦ funext fun _ ↦ congrFun h s
  have h1 := condMutualInfo_map_congr (π.fullLaw μ) (fun ω ↦ (ω.2.1, ω.2.2.1)) (fun ω ↦ ω.1) he
    (T := fun ω s _ ↦ π.transcriptOf ω s) (T' := π.transcriptOf) (fun _ _ ↦ rfl)
  have h2 := condMutualInfo_map_congr (π.fullLaw μ) (fun ω ↦ (ω.1, ω.2.2.1)) (fun ω ↦ ω.2.1) he
    (T := fun ω s _ ↦ π.transcriptOf ω s) (T' := π.transcriptOf) (fun _ _ ↦ rfl)
  have h3 := condMutualInfo_map_congr (π.fullLaw μ) (fun ω ↦ ω.2.2.1) (fun ω ↦ (ω.1, ω.2.1)) he
    (T := fun ω s _ ↦ π.transcriptOf ω s) (T' := π.transcriptOf) (fun _ _ ↦ rfl)
  rw [infoCost, externalInfoCost, h1, h2, h3]
  exact htop

/-- **External information cost is at most communication cost**:
`I(M : X Y | R) ≤ ∑_t log₂ |Msg t|`. -/
theorem externalInfoCost_le_commCost [Finite X] [Finite Y]
    (π : CommProtocol X Y A) (μ : PMF (X × Y)) :
    π.externalInfoCost μ ≤ π.commCost := by
  have h1 : π.externalInfoCost μ ≤ Real.logb 2 (Fintype.card π.Transcript) :=
    condMutualInfo_map_le_logb_card _ _ _ _
  have hcard :
      (Fintype.card π.Transcript : ℝ) = ∏ t : Fin π.rounds, (Fintype.card (π.Msg t) : ℝ) := by
    rw [Fintype.card_pi, Nat.cast_prod]
  have hpos : ∀ t : Fin π.rounds, (Fintype.card (π.Msg t) : ℝ) ≠ 0 := by
    intro t
    obtain ⟨ω₀, _⟩ := (π.fullLaw μ).support_nonempty
    have : Nonempty (π.Msg t) := ⟨π.transcriptOf ω₀ t⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc π.externalInfoCost μ
      ≤ Real.logb 2 (Fintype.card π.Transcript) := h1
    _ = Real.logb 2 (∏ t : Fin π.rounds, (Fintype.card (π.Msg t) : ℝ)) := by rw [hcard]
    _ = ∑ t : Fin π.rounds, Real.logb 2 (Fintype.card (π.Msg t)) := by
        simp only [Real.logb, Real.log_prod (fun t _ ↦ hpos t), Finset.sum_div]
    _ = π.commCost := rfl

/-- **Information is at most communication** (`2-prelim.tex:32`): `IC(π) ≤ CC(π)`. -/
theorem infoCost_le_commCost [Finite X] [Finite Y]
    (π : CommProtocol X Y A) (μ : PMF (X × Y)) :
    π.infoCost μ ≤ π.commCost :=
  (π.infoCost_le_externalInfoCost μ).trans (π.externalInfoCost_le_commCost μ)

/-- **Product-input equality**: when `X ⊥ Y` under `μ` (`mutualInfo μ = 0`), internal and
external information costs coincide (`IC(π) = I(M : X Y | R)`). -/
theorem infoCost_eq_externalInfoCost [Finite X] [Finite Y]
    (π : CommProtocol X Y A) (μ : PMF (X × Y)) (hμ : mutualInfo μ = 0) :
    π.infoCost μ = π.externalInfoCost μ := by
  have hle := π.infoCost_le_externalInfoCost μ
  have hdiff : π.externalInfoCost μ - π.infoCost μ =
      condMutualInfo ((π.fullLaw μ).map fun ω ↦ (ω.2.2.1, ω.1, ω.2.1)) -
        condMutualInfo ((π.fullLaw μ).map fun ω ↦ ((ω.2.2.1, π.transcriptOf ω), ω.1, ω.2.1)) := by
    rw [externalInfoCost, infoCost, condMutualInfo_map, condMutualInfo_map, condMutualInfo_map,
      condMutualInfo_map, condMutualInfo_map]
    have e1 := entropy_map_eq_of_comp (π.fullLaw μ)
      (F := fun ω ↦ (ω.2.2.1, ω.1, ω.2.1)) (G := fun ω ↦ (ω.2.2.1, (ω.1, ω.2.1)))
      (e := fun t ↦ (t.1, (t.2.1, t.2.2))) (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
    have e2 := entropy_map_eq_of_comp (π.fullLaw μ)
      (F := fun ω ↦ (ω.2.2.1, ω.1, ω.2.1, π.transcriptOf ω))
      (G := fun ω ↦ (ω.2.2.1, (ω.1, ω.2.1), π.transcriptOf ω))
      (e := fun t ↦ (t.1, (t.2.1, t.2.2.1), t.2.2.2)) (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
    have e3 := entropy_map_eq_of_comp (π.fullLaw μ)
      (F := fun ω ↦ (ω.2.2.1, ω.1, ω.2.1, π.transcriptOf ω))
      (G := fun ω ↦ ((ω.2.1, ω.2.2.1), ω.1, π.transcriptOf ω))
      (e := fun t ↦ ((t.2.2.1, t.1), t.2.1, t.2.2.2)) (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
    have e4 := entropy_map_eq_of_comp (π.fullLaw μ)
      (F := fun ω ↦ (ω.2.2.1, ω.1, ω.2.1, π.transcriptOf ω))
      (G := fun ω ↦ ((ω.1, ω.2.2.1), ω.2.1, π.transcriptOf ω))
      (e := fun t ↦ ((t.2.1, t.1), t.2.2.1, t.2.2.2)) (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
    have e5 := entropy_map_eq_of_comp (π.fullLaw μ)
      (F := fun ω ↦ (ω.2.2.1, ω.1, ω.2.1, π.transcriptOf ω))
      (G := fun ω ↦ ((ω.2.2.1, π.transcriptOf ω), ω.1, ω.2.1))
      (e := fun t ↦ ((t.1, t.2.2.2), t.2.1, t.2.2.1)) (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
    have e6 := entropy_map_eq_of_comp (π.fullLaw μ)
      (F := fun ω ↦ (ω.2.2.1, ω.1, π.transcriptOf ω))
      (G := fun ω ↦ ((ω.1, ω.2.2.1), π.transcriptOf ω))
      (e := fun t ↦ ((t.2.1, t.1), t.2.2)) (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
    have e7 := entropy_map_eq_of_comp (π.fullLaw μ)
      (F := fun ω ↦ (ω.2.2.1, ω.1, π.transcriptOf ω))
      (G := fun ω ↦ ((ω.2.2.1, π.transcriptOf ω), ω.1))
      (e := fun t ↦ ((t.1, t.2.2), t.2.1)) (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
    have e8 := entropy_map_eq_of_comp (π.fullLaw μ)
      (F := fun ω ↦ (ω.2.2.1, ω.2.1, π.transcriptOf ω))
      (G := fun ω ↦ ((ω.2.1, ω.2.2.1), π.transcriptOf ω))
      (e := fun t ↦ ((t.2.1, t.1), t.2.2)) (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
    have e9 := entropy_map_eq_of_comp (π.fullLaw μ)
      (F := fun ω ↦ (ω.2.2.1, ω.2.1, π.transcriptOf ω))
      (G := fun ω ↦ ((ω.2.2.1, π.transcriptOf ω), ω.2.1))
      (e := fun t ↦ ((t.1, t.2.2), t.2.1)) (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
    have e10 := entropy_map_eq_of_comp (π.fullLaw μ)
      (F := fun ω ↦ (ω.2.2.1, ω.1)) (G := fun ω ↦ (ω.1, ω.2.2.1))
      (e := Prod.swap) Prod.swap_injective (fun _ _ ↦ rfl)
    have e11 := entropy_map_eq_of_comp (π.fullLaw μ)
      (F := fun ω ↦ (ω.2.2.1, ω.2.1)) (G := fun ω ↦ (ω.2.1, ω.2.2.1))
      (e := Prod.swap) Prod.swap_injective (fun _ _ ↦ rfl)
    have e12 := entropy_map_eq_of_comp (π.fullLaw μ)
      (F := fun ω ↦ (ω.2.2.1, ω.1, ω.2.1)) (G := fun ω ↦ ((ω.2.1, ω.2.2.1), ω.1))
      (e := fun t ↦ ((t.2.2, t.1), t.2.1)) (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
    have e13 := entropy_map_eq_of_comp (π.fullLaw μ)
      (F := fun ω ↦ (ω.2.2.1, ω.1, ω.2.1)) (G := fun ω ↦ ((ω.1, ω.2.2.1), ω.2.1))
      (e := fun t ↦ ((t.2.1, t.1), t.2.2)) (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
    linarith
  have h0 : condMutualInfo ((π.fullLaw μ).map fun ω ↦ (ω.2.2.1, ω.1, ω.2.1)) = 0 := by
    have hind := (mutualInfo_eq_zero_iff μ).mp hμ
    refine condMutualInfo_eq_zero_of_apply_eq_mul _
      (fun pub x ↦ π.pubDist pub * (μ.map Prod.fst) x) (fun _ y ↦ (μ.map Prod.snd) y)
      fun pub x y ↦ ?_
    have hlaw : ((π.fullLaw μ).map fun ω ↦ (ω.2.2.1, ω.1, ω.2.1)) =
        π.pubDist.bind fun pub ↦ μ.map fun xy ↦ (pub, xy.1, xy.2) := by
      simp only [fullLaw, PMF.map_bind, PMF.map_comp]
      have hinner : ∀ (xy : X × Y) (pub : π.Pub) (ra : π.PrivA),
          (π.privBDist pub).map ((fun ω : π.Outcome ↦ (ω.2.2.1, ω.1, ω.2.1)) ∘
            fun rb ↦ (xy.1, xy.2, pub, ra, rb)) = PMF.pure (pub, xy.1, xy.2) := fun xy pub ra ↦ by
        change (π.privBDist pub).map (fun _ ↦ (pub, xy.1, xy.2)) = PMF.pure (pub, xy.1, xy.2)
        exact PMF.map_const _ _
      simp_rw [hinner, PMF.bind_const]
      rw [PMF.bind_comm]
      rfl
    rw [hlaw, PMF.bind_apply, tsum_eq_single pub]
    · rw [show (pub, x, y) = (fun xy : X × Y ↦ (pub, xy.1, xy.2)) (x, y) from rfl,
        map_apply_of_injective μ (fun _ _ h ↦ by simpa using h)]
      have hμxy : μ (x, y) = (μ.map Prod.fst) x * (μ.map Prod.snd) y := by
        conv_lhs => rw [hind]
        exact bind_map_prodMk_apply (μ.map Prod.fst) (fun _ ↦ μ.map Prod.snd) (x, y)
      rw [hμxy, mul_assoc]
    · intro pub' hpub'
      have h0' : (μ.map fun xy ↦ (pub', xy.1, xy.2)) (pub, x, y) = 0 := by
        rw [PMF.map_apply]
        exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [Ne.symm hpub']
      simp [h0']
  have hnonneg := condMutualInfo_nonneg
    ((π.fullLaw μ).map fun ω ↦ ((ω.2.2.1, π.transcriptOf ω), ω.1, ω.2.1))
  linarith

end CommProtocol

end Papers.arxiv_2607_07396
