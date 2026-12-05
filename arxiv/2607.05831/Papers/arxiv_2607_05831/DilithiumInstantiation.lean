module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramses Fernandez-Valencia, "Withdrawability
   in Fiat-Shamir with aborts constructions", arXiv:2607.05831,
   https://arxiv.org/abs/2607.05831. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.MLDSA.Basic
public import Papers.arxiv_2607_05831.Withdrawability

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.RejectionSampling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# No-Hint Dilithium Instantiation and Perfect naHVZK (Section 3.2)

This module formalizes Section 3.2 of *Withdrawability in Fiat–Shamir with aborts constructions*
(`arXiv:2607.05831`), instantiating the publicly-verifiable withdrawable core on the
uncompressed full-`t`, no-hint Dilithium scheme (`Cslib.Crypto.MLDSA`) and proving exact
perfect naHVZK (`ε_zk = 0`) together with Table 1 parameter bounds and Corollary 1 under
standard Lean axioms.

## Main definitions

* `Papers.arxiv_2607_05831.DilithiumValid`: parameter side conditions for the no-hint
  Dilithium instantiation (extending `Cslib.Crypto.MLDSA.Params.Valid`).
* `Papers.arxiv_2607_05831.shortBoxFinset`, `Papers.arxiv_2607_05831.dilAcceptedBranch`:
  centered `ℓ∞`-norm boxes and the accepted low-order challenge-response set.
* `Papers.arxiv_2607_05831.dilBaseSig`: underlying no-hint Dilithium ROM signature scheme
  (Algorithm 12, `alg:dilithium`).
* `Papers.arxiv_2607_05831.dilRealAttempt`, `Papers.arxiv_2607_05831.dilSimAttempt`,
  `Papers.arxiv_2607_05831.dilWSignRealFresh`, `Papers.arxiv_2607_05831.dilSimComp`,
  `Papers.arxiv_2607_05831.dilWSVerifyPub`: Algorithms 13–17 (`alg:dil-keygen` through
  `alg:dil-cverify`) and witness-free simulator.
* `Papers.arxiv_2607_05831.dilithiumPublicCore`: concrete `PublicCoreScheme` instantiation.

## Main results

* `Papers.arxiv_2607_05831.dilAcceptedBranch_nonempty`: every honest `η`-short key admits
  an accepted transcript (witness `(c, c · s₁)`).
* `Papers.arxiv_2607_05831.dilRealAttempt_eq_dilSimAttempt`: exact single-attempt
  distribution equality for every fresh challenge `c ∈ B_τ`.
* `Papers.arxiv_2607_05831.dil_perfect_naHVZK`: Lemma 2 (`lem:perfectzk`), proving exact
  equality of the real fresh-point signing transcript distribution and the witness-free
  simulator (`ε_zk = 0`) for both signer and verifier branches, plus Remark `rem:sym`.
* `Papers.arxiv_2607_05831.dilWSVerifyPub_correct`,
  `Papers.arxiv_2607_05831.dilBaseSig_verify_sign`: Remark `rem:rr` (correctness).
* `Papers.arxiv_2607_05831.dilithiumValid_mldsa44`, `dilithiumValid_mldsa65`,
  `dilithiumValid_mldsa87`, `table1_mldsa44_entropy`, `table1_mldsa65_entropy`,
  `table1_mldsa87_entropy`: Table 1 parameter validity and commitment min-entropy bounds.
* `Papers.arxiv_2607_05831.dilithium_concrete_unforge`,
  `Papers.arxiv_2607_05831.dilithium_concrete_withdraw`: Corollary 1 (`cor:concrete`).
-/

public section

namespace Papers.arxiv_2607_05831

open Cslib Cslib.Crypto Cslib.Probability Cslib.RandomOracle
open scoped NNReal ENNReal

/-! ### Parameter conditions, `ℓ∞` boxes, and sampling helpers -/

/-- Parameter side conditions for the no-hint Dilithium withdrawable instantiation (Section 3.2):
extends `MLDSA.Params.Valid` with non-wraparound (`2 γ₁ < q`), non-emptiness of accepted boxes
(`2 β < γ₁`, `2 β < γ₂`), challenge-set non-emptiness (`2 < q`, `τ ≤ n`), and positive
dimensions. -/
structure DilithiumValid (P : MLDSA.Params) : Prop where
  /-- Standard ML-DSA correctness side conditions (`1 < q`, `0 < γ₂`, `2 γ₂ ∣ q - 1`,
  `τ η ≤ β`, `2 β < q`). -/
  mldsa : P.Valid
  /-- `2 < q` so `±1 ∈ ZMod q` are distinct and `|B_τ| = 2^τ * C(n, τ)`. -/
  two_lt_q : 2 < P.q
  /-- `2 γ₁ < q` so mask and response centered representatives do not wrap mod `q`. -/
  two_mul_γ₁_lt_q : 2 * P.γ₁ < P.q
  /-- `2 β < γ₁` so `c · s₁` lies strictly inside the acceptance box `S_{γ₁ - β - 1}`. -/
  two_mul_β_lt_γ₁ : 2 * P.β < P.γ₁
  /-- `2 β < γ₂` so `-c · s₂` passes the low-bits acceptance check `|LowBits| < γ₂ - β`. -/
  two_mul_β_lt_γ₂ : 2 * P.β < P.γ₂
  /-- `τ ≤ n` so the challenge ball `B_τ` is nonempty. -/
  τ_le_n : P.τ ≤ P.n
  /-- Positive ring degree `n`. -/
  n_pos : 0 < P.n
  /-- Positive module row rank `k`. -/
  k_pos : 0 < P.k
  /-- Positive module column rank `ℓ`. -/
  ℓ_pos : 0 < P.ℓ

/-- Every `DilithiumValid` parameter set has `NeZero P.q`. -/
theorem DilithiumValid.neZero_q {P : MLDSA.Params} (hP : DilithiumValid P) : NeZero P.q :=
  ⟨by have := hP.two_lt_q; omega⟩

/-- Every `DilithiumValid` parameter set has a nonempty challenge set `B_τ`. -/
theorem DilithiumValid.challengeSet_nonempty {P : MLDSA.Params}
    (hP : DilithiumValid P) : Nonempty (ChallengeSet P) :=
  Papers.arxiv_2607_05831.challengeSet_nonempty P hP.τ_le_n (by have := hP.two_lt_q; omega)

/-- Non-instance decidable equality builder for `MLDSA.PublicKey P` (avoids orphan instances on
upstream `Cslib` types while letting concrete callers supply `DecidableEq`). -/
def decidableEqMLDSAPublicKey (P : MLDSA.Params) :
    DecidableEq (MLDSA.PublicKey P) :=
  fun a b => decidable_of_iff (a.A = b.A ∧ a.t = b.t) (by cases a; cases b; simp)

/-- Honest `η`-short secret-key predicate: `‖s₁‖_∞ ≤ η` and `‖s₂‖_∞ ≤ η`. -/
def IsShortSecret (P : MLDSA.Params) (sk : MLDSA.SecretKey P) : Prop :=
  (∀ i j, |(sk.s₁ i j).valMinAbs| ≤ P.η) ∧ (∀ i j, |(sk.s₂ i j).valMinAbs| ≤ P.η)

/-- Characterization of `IsShortSecret`. -/
theorem isShortSecret_iff {P : MLDSA.Params} {sk : MLDSA.SecretKey P} :
    IsShortSecret P sk ↔
      (∀ i j, |(sk.s₁ i j).valMinAbs| ≤ P.η) ∧ (∀ i j, |(sk.s₂ i j).valMinAbs| ≤ P.η) :=
  Iff.rfl

/-- Finite box `S_B^r = {v ∈ R_q^r | ‖v‖_∞ ≤ B}` of `B`-short polynomial vectors. -/
def shortBoxFinset (P : MLDSA.Params) [NeZero P.q] (r B : ℕ) :
    Finset (Fin r → Fin P.n → ZMod P.q) :=
  Finset.univ.filter fun v => ∀ i j, |(v i j).valMinAbs| ≤ (B : ℤ)

/-- Membership characterization for `shortBoxFinset`. -/
theorem mem_shortBoxFinset {P : MLDSA.Params} [NeZero P.q] {r B : ℕ}
    {v : Fin r → Fin P.n → ZMod P.q} :
    v ∈ shortBoxFinset P r B ↔ ∀ i j, |(v i j).valMinAbs| ≤ (B : ℤ) := by
  simp [shortBoxFinset]

/-- The zero vector belongs to every `shortBoxFinset`. -/
theorem zero_mem_shortBoxFinset (P : MLDSA.Params) [NeZero P.q] (r B : ℕ) :
    (0 : Fin r → Fin P.n → ZMod P.q) ∈ shortBoxFinset P r B := by
  rw [mem_shortBoxFinset]
  intro i j
  simp

/-- Every `shortBoxFinset` is nonempty. -/
theorem shortBoxFinset_nonempty (P : MLDSA.Params) [NeZero P.q] (r B : ℕ) :
    (shortBoxFinset P r B).Nonempty :=
  ⟨0, zero_mem_shortBoxFinset P r B⟩

/-- Mask box `S_{γ₁ - 1}^ℓ` of Algorithms 14 and 16. -/
abbrev maskBox (P : MLDSA.Params) [NeZero P.q] : Finset (Fin P.ℓ → Fin P.n → ZMod P.q) :=
  shortBoxFinset P P.ℓ (P.γ₁ - 1)

/-- Membership characterization for `maskBox P`. -/
theorem mem_maskBox_iff {P : MLDSA.Params} [NeZero P.q] (v : Fin P.ℓ → Fin P.n → ZMod P.q) :
    v ∈ maskBox P ↔ ∀ i j, |(v i j).valMinAbs| ≤ ((P.γ₁ - 1 : ℕ) : ℤ) :=
  mem_shortBoxFinset

/-- Accepted response box `S_{γ₁ - β - 1}^ℓ` of Algorithms 12 and 14. -/
abbrev responseBox (P : MLDSA.Params) [NeZero P.q] : Finset (Fin P.ℓ → Fin P.n → ZMod P.q) :=
  shortBoxFinset P P.ℓ (P.γ₁ - P.β - 1)

/-- Membership in `responseBox P` is equivalent to `MLDSA.ResponseShort P` when `β < γ₁`. -/
theorem mem_responseBox_iff {P : MLDSA.Params} [NeZero P.q] (hβ : P.β < P.γ₁)
    (z : Fin P.ℓ → Fin P.n → ZMod P.q) :
    z ∈ responseBox P ↔ MLDSA.ResponseShort P z := by
  rw [mem_shortBoxFinset]
  constructor
  · intro hz i j; have h := hz i j; omega
  · intro hz i j; have h := hz i j; omega

/-- Shifting an accepted response `z ∈ responseBox P` back by any `β`-short vector `v` lands
inside `maskBox P`. -/
theorem sub_mem_maskBox {P : MLDSA.Params} [NeZero P.q] (hβ : P.β < P.γ₁)
    {z v : Fin P.ℓ → Fin P.n → ZMod P.q}
    (hz : z ∈ responseBox P) (hv : ∀ i j, |(v i j).valMinAbs| ≤ (P.β : ℤ)) :
    z - v ∈ maskBox P := by
  rw [mem_shortBoxFinset] at hz ⊢
  intro i j
  have heq : z i j - v i j = (((z i j).valMinAbs - (v i j).valMinAbs : ℤ) : ZMod P.q) := by
    simp [ZMod.coe_valMinAbs]
  have htri : |(z i j).valMinAbs - (v i j).valMinAbs| ≤ (P.γ₁ - 1 : ℕ) := by
    have h1 := hz i j
    have h2 := hv i j
    have habs : |(z i j).valMinAbs - (v i j).valMinAbs| ≤
        |(z i j).valMinAbs| + |(v i j).valMinAbs| := abs_sub _ _
    omega
  calc |((z - v) i j).valMinAbs|
      = |(z i j - v i j).valMinAbs| := rfl
    _ = |(((z i j).valMinAbs - (v i j).valMinAbs : ℤ) : ZMod P.q).valMinAbs| := by rw [heq]
    _ ≤ |(z i j).valMinAbs - (v i j).valMinAbs| := ZMod.abs_valMinAbs_intCast_le _
    _ ≤ (P.γ₁ - 1 : ℕ) := htri

/-- Constructive `ProbComp` sampler whose evaluation is `PMF.uniformOfFinset S hS`. -/
noncomputable def uniformOfFinsetComp {α : Type} (S : Finset α) (hS : S.Nonempty) : ProbComp α :=
  have : Nonempty {x // x ∈ S} := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  Subtype.val <$> ProbComp.uniform {x // x ∈ S}

/-- `ProbComp.eval` of `uniformOfFinsetComp S hS` is `PMF.uniformOfFinset S hS`. -/
theorem eval_uniformOfFinsetComp {α : Type} (S : Finset α) (hS : S.Nonempty) :
    ProbComp.eval (uniformOfFinsetComp S hS) = PMF.uniformOfFinset S hS := by
  classical
  have : Nonempty {x // x ∈ S} := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  unfold uniformOfFinsetComp
  rw [ProbComp.eval_map, ProbComp.eval_uniform]
  ext a
  rw [PMF.map_apply, PMF.uniformOfFinset_apply]
  by_cases ha : a ∈ S
  · simp only [ha, ↓reduceIte]
    rw [tsum_eq_single (⟨a, ha⟩ : {x // x ∈ S})]
    · simp [PMF.uniformOfFintype_apply, Fintype.card_coe]
    · intro x hx
      have hne : a ≠ x.1 := fun h => hx (Subtype.ext h.symm)
      simp [hne]
  · simp only [ha, ↓reduceIte]
    refine tsum_eq_zero_iff.mpr fun x => ?_
    have hne : a ≠ x.1 := fun h => ha (h ▸ x.2)
    simp [hne]

/-- Conditioning an `Option α`-valued `PMF` on `Option.isSome` (the stationary distribution of
an unbounded repeat-until-accept rejection loop). -/
noncomputable def condAccept {α : Type} (p : PMF (Option α)) (h : ∃ a, some a ∈ p.support) :
    PMF α :=
  (p.filter {o | o.isSome} ⟨some h.choose, rfl, h.choose_spec⟩).map fun o => o.getD h.choose

/-- Pointwise evaluation formula for `condAccept`. -/
theorem condAccept_apply {α : Type} (p : PMF (Option α)) (h : ∃ a, some a ∈ p.support) (a : α) :
    condAccept p h a = p (some a) / p.toOuterMeasure {o | o.isSome} := by
  classical
  unfold condAccept
  rw [PMF.map_apply, tsum_eq_single (some a)]
  · simp only [Option.getD_some, ↓reduceIte]
    rw [PMF.filter_apply, PMF.toOuterMeasure_apply, div_eq_mul_inv]
    simp [Set.indicator_of_mem]
  · intro o ho
    cases o with
    | none =>
      have h0 : p.filter {o | o.isSome} ⟨some h.choose, rfl, h.choose_spec⟩ none = 0 := by
        rw [PMF.filter_apply]
        simp [Set.indicator_of_notMem]
      simp [h0]
    | some b =>
      have hne : a ≠ b := fun hEq => ho (congrArg some hEq.symm)
      simp [hne]

/-- `condAccept` is invariant under replacing `p` with an equal `PMF`. -/
theorem condAccept_congr {α : Type} {p₁ p₂ : PMF (Option α)} (hp : p₁ = p₂)
    (h₁ : ∃ a, some a ∈ p₁.support) (h₂ : ∃ a, some a ∈ p₂.support) :
    condAccept p₁ h₁ = condAccept p₂ h₂ := by
  subst hp
  ext a
  simp only [condAccept_apply]

/-- If `p : PMF (Option β)` assigns constant nonzero finite mass `C` to `some (f a)` for `a ∈ S`
(with `f` injective) and `0` to all other `some b`, then `condAccept p _` equals
`(PMF.uniformOfFinset S hne).map f`. -/
private theorem condAccept_uniform_of_const_some {α β : Type} (p : PMF (Option β))
    (S : Finset α) (hne : S.Nonempty) (f : α → β) (hf : Function.Injective f)
    (C : ℝ≥0∞) (hC0 : C ≠ 0) (hCtop : C ≠ ⊤)
    (happly : ∀ b, p (some b) =
      @ite ℝ≥0∞ (∃ a ∈ S, f a = b) (Classical.propDecidable _) C 0)
    (hhas : ∃ b, some b ∈ p.support) :
    condAccept p hhas = (PMF.uniformOfFinset S hne).map f := by
  classical
  have hmass : p.toOuterMeasure {o | o.isSome} = (S.card : ℝ≥0∞) * C := by
    rw [PMF.toOuterMeasure_apply]
    have hsf_inj : Function.Injective (fun a => some (f a)) := fun _ _ h =>
      hf (Option.some.inj h)
    rw [tsum_eq_sum (s := S.image (fun a => some (f a)))]
    · rw [Finset.sum_image (fun x _ y _ h => hsf_inj h)]
      calc ∑ a ∈ S, Set.indicator {o | o.isSome} p (some (f a))
          = ∑ _a ∈ S, C := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [Set.indicator_of_mem (show (some (f a) : Option β) ∈ {o | o.isSome} from rfl)]
            rw [happly (f a)]
            simp [show ∃ a' ∈ S, f a' = f a from ⟨a, ha, rfl⟩]
        _ = (S.card : ℝ≥0∞) * C := by simp [Finset.sum_const, nsmul_eq_mul]
    · intro o ho
      cases o with
      | none => simp [Set.indicator_of_notMem]
      | some b =>
        rw [Set.indicator_of_mem (show (some b : Option β) ∈ {o | o.isSome} from rfl), happly b]
        split_ifs with hex
        · exfalso
          obtain ⟨a, ha, rfl⟩ := hex
          exact ho (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
        · rfl
  ext b
  rw [condAccept_apply, happly b, hmass, PMF.map_apply]
  by_cases hex : ∃ a ∈ S, f a = b
  · obtain ⟨a, ha, rfl⟩ := hex
    simp only [show ∃ a' ∈ S, f a' = f a from ⟨a, ha, rfl⟩, ↓reduceIte]
    have hcard0 : (S.card : ℝ≥0∞) ≠ 0 := by simp [(Finset.card_pos.mpr hne).ne']
    rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hcard0) (Or.inl (ENNReal.natCast_ne_top _)),
      mul_comm (S.card : ℝ≥0∞)⁻¹, ← mul_assoc, ENNReal.mul_inv_cancel hC0 hCtop, one_mul]
    rw [tsum_eq_single a]
    · simp [PMF.uniformOfFinset_apply, ha]
    · intro a' ha'
      have hne' : f a ≠ f a' := fun h => ha' (hf h.symm)
      simp [hne']
  · simp only [hex, ↓reduceIte, ENNReal.zero_div]
    symm
    refine tsum_eq_zero_iff.mpr fun a => ?_
    by_cases ha : a ∈ S
    · have hne' : b ≠ f a := fun h => hex ⟨a, ha, h.symm⟩
      simp [hne']
    · simp [PMF.uniformOfFinset_apply, ha]

/-- Law of total probability: decomposing any `p : PMF α` along a projection `f : α → β` via
its pushforward `p.map f` and conditional fiber distributions recovers `p` identically. -/
theorem pmf_bind_condFiber {α β : Type} (p : PMF α) (f : α → β) :
    (p.map f).bind (fun b =>
      @dite (PMF α) (∃ a ∈ p.support, f a = b) (Classical.propDecidable _)
        (fun h => p.filter {a | f a = b} ⟨h.choose, h.choose_spec.2, h.choose_spec.1⟩)
        (fun _ => p)) = p := by
  classical
  ext a
  rw [PMF.bind_apply]
  have hmap_eq : ∀ b, p.map f b = p.toOuterMeasure {x | f x = b} := by
    intro b
    rw [PMF.map_apply, PMF.toOuterMeasure_apply]
    congr 1 with x
    by_cases hx : f x = b <;> simp [Set.indicator, hx, eq_comm]
  rw [tsum_eq_single (f a)]
  · by_cases ha : a ∈ p.support
    · have hex : ∃ x ∈ p.support, f x = f a := ⟨a, ha, rfl⟩
      simp only [hex, ↓reduceDIte]
      rw [PMF.filter_apply, hmap_eq (f a)]
      rw [Set.indicator_of_mem (show a ∈ {x | f x = f a} from rfl), ← PMF.toOuterMeasure_apply]
      have hne0 : p.toOuterMeasure {x | f x = f a} ≠ 0 := by
        rw [← hmap_eq, ← PMF.mem_support_iff, PMF.mem_support_map_iff]
        exact ⟨a, ha, rfl⟩
      have hnetop : p.toOuterMeasure {x | f x = f a} ≠ ⊤ :=
        Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
      rw [mul_comm (p a), ← mul_assoc, ENNReal.mul_inv_cancel hne0 hnetop, one_mul]
    · have hp0 : p a = 0 := by simpa [PMF.mem_support_iff] using ha
      by_cases hex : ∃ x ∈ p.support, f x = f a
      · simp only [hex, ↓reduceDIte]
        rw [PMF.filter_apply]
        simp [hp0]
      · simp only [hex, ↓reduceDIte, hp0, mul_zero]
  · intro b hb
    by_cases hex : ∃ x ∈ p.support, f x = b
    · simp only [hex, ↓reduceDIte]
      rw [PMF.filter_apply]
      have hnot : a ∉ {x | f x = b} := fun h => hb h.symm
      simp [Set.indicator_of_notMem hnot]
    · have h0 : p.map f b = 0 := by
        by_contra hne
        change p.map f b ≠ 0 at hne
        rw [← PMF.mem_support_iff, PMF.mem_support_map_iff] at hne
        exact hex hne
      simp [h0]

/-! ### Accepted branches and non-emptiness for honest keys -/

/-- Accepted challenge-response pairs `(c, z) ∈ B_τ × S_{γ₁-β-1}^ℓ` passing the public low-bits
check `‖LowBits(A z - c t, 2 γ₂)‖_∞ < γ₂ - β` (Algorithm 14 lines 598–600). -/
def dilAcceptedBranch (P : MLDSA.Params) [NeZero P.q] (pk : MLDSA.PublicKey P) :
    Finset (ChallengeSet P × (Fin P.ℓ → Fin P.n → ZMod P.q)) :=
  Finset.univ.filter fun p =>
    MLDSA.ResponseShort P p.2 ∧
      MLDSA.LowBitsShort P (MLDSA.verifierCommitment P pk p.2 p.1.val)

/-- Membership characterization for `dilAcceptedBranch`. -/
theorem mem_dilAcceptedBranch {P : MLDSA.Params} [NeZero P.q] {pk : MLDSA.PublicKey P}
    {p : ChallengeSet P × (Fin P.ℓ → Fin P.n → ZMod P.q)} :
    p ∈ dilAcceptedBranch P pk ↔
      MLDSA.ResponseShort P p.2 ∧
        MLDSA.LowBitsShort P (MLDSA.verifierCommitment P pk p.2 p.1.val) := by
  simp [dilAcceptedBranch]

/-- For every honest `η`-short secret key `sk` and any challenge `c ∈ B_τ`, the response
`z = c · s₁` (corresponding to `y = 0`) passes both the response-norm and low-bits checks. -/
theorem honest_branch_mem_dilAcceptedBranch {P : MLDSA.Params} [NeZero P.q]
    (hP : DilithiumValid P) {sk : MLDSA.SecretKey P} (hsk : IsShortSecret P sk)
    (c : ChallengeSet P) :
    (c, fun j => negacyclicMul c.val (sk.s₁ j)) ∈ dilAcceptedBranch P sk.publicKey := by
  rw [mem_dilAcceptedBranch]
  constructor
  · intro i j
    dsimp only
    have h1 : |(negacyclicMul c.val (sk.s₁ i) j).valMinAbs| ≤ P.τ * P.η :=
      MLDSA.abs_valMinAbs_negacyclicMul_le c.2 (hsk.1 i) j
    have h2 : P.τ * P.η ≤ P.β := hP.mldsa.τ_mul_η_le_β
    have h3 : 2 * P.β < P.γ₁ := hP.two_mul_β_lt_γ₁
    omega
  · dsimp only
    have hvc :
        MLDSA.verifierCommitment P sk.publicKey (fun j => negacyclicMul c.val (sk.s₁ j)) c.val =
          -(fun i => negacyclicMul c.val (sk.s₂ i)) := by
      have h0 := MLDSA.verifierCommitment_publicKey sk 0 c.val
      have hsis0 : moduleSISMap sk.A 0 = 0 := by
        funext i j
        simp [moduleSISMap, negacyclicMul]
      simpa [hsis0] using h0
    rw [hvc]
    intro i j
    have h1 : |(negacyclicMul c.val (sk.s₂ i) j).valMinAbs| ≤ P.τ * P.η :=
      MLDSA.abs_valMinAbs_negacyclicMul_le c.2 (hsk.2 i) j
    have h2 : P.τ * P.η ≤ P.β := hP.mldsa.τ_mul_η_le_β
    have h3 : 2 * P.β < P.γ₂ := hP.two_mul_β_lt_γ₂
    set x : ℤ := (-(negacyclicMul c.val (sk.s₂ i) j)).valMinAbs
    have hxabs : |x| ≤ P.β := by
      have hneg : |(-(negacyclicMul c.val (sk.s₂ i) j)).valMinAbs| =
          |(negacyclicMul c.val (sk.s₂ i) j).valMinAbs| := by
        rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, ZMod.natAbs_valMinAbs_neg]
      have hx' : |x| = |(negacyclicMul c.val (sk.s₂ i) j).valMinAbs| := hneg
      omega
    have hqsub : 1 ≤ (P.q - 1) / (2 * P.γ₂) := by
      have hmul : 2 * P.γ₂ ≤ P.q - 1 := by
        obtain ⟨d, hd⟩ := hP.mldsa.two_mul_γ₂_dvd
        have hq1 := hP.mldsa.one_lt_q
        have hγ2 := hP.mldsa.γ₂_pos
        have hd0 : 1 ≤ d := by
          by_contra hd0
          have hdzero : d = 0 := by omega
          subst hdzero
          omega
        nlinarith
      exact (Nat.le_div_iff_mul_le (by have := hP.mldsa.γ₂_pos; omega)).mpr (by omega)
    have hlow : MLDSA.lowBits P.q P.γ₂ (-(negacyclicMul c.val (sk.s₂ i) j)) = x := by
      have hcast : ((0 * (2 * P.γ₂ : ℕ) + x : ℤ) : ZMod P.q) =
          -(negacyclicMul c.val (sk.s₂ i) j) := by
        simp [x, ZMod.coe_valMinAbs]
      rw [← hcast]
      exact MLDSA.lowBits_intCast_mul_add hP.mldsa.γ₂_pos hP.mldsa.two_mul_γ₂_dvd
        (a := 0) (b := x) (le_refl 0) (by exact_mod_cast hqsub)
        (by have := abs_le.mp hxabs; omega) (by have := abs_le.mp hxabs; omega)
    change |MLDSA.lowBits P.q P.γ₂ (-(negacyclicMul c.val (sk.s₂ i) j))| < (P.γ₂ : ℤ) - P.β
    rw [hlow]
    omega

/-- Every honest `η`-short key pair has a nonempty accepted branch set `dilAcceptedBranch`. -/
theorem dilAcceptedBranch_nonempty {P : MLDSA.Params} [NeZero P.q] (hP : DilithiumValid P)
    {sk : MLDSA.SecretKey P} (hsk : IsShortSecret P sk) :
    (dilAcceptedBranch P sk.publicKey).Nonempty := by
  obtain ⟨c⟩ := hP.challengeSet_nonempty
  exact ⟨(c, fun j => negacyclicMul c.val (sk.s₁ j)),
    honest_branch_mem_dilAcceptedBranch hP hsk c⟩

/-! ### Single-branch real attempt, simulator attempt, and exact equality -/

/-- One real signing attempt for a fixed fresh challenge `c ∈ B_τ` (Algorithm 14 lines 601–605):
draws `y ← S_{γ₁-1}^ℓ`, sets `w = HighBits(A y, 2 γ₂)` and `z = y + c s₁`, and accepts
`some (z, w)` iff `‖z‖_∞ < γ₁ - β` and `‖LowBits(A y - c s₂, 2 γ₂)‖_∞ < γ₂ - β`. -/
noncomputable def dilRealAttempt (P : MLDSA.Params) [NeZero P.q]
    (sk : MLDSA.SecretKey P) (c : ChallengeSet P) :
    PMF (Option ((Fin P.ℓ → Fin P.n → ZMod P.q) × (Fin P.k → Fin P.n → ℤ))) :=
  (PMF.uniformOfFinset (maskBox P) (shortBoxFinset_nonempty P P.ℓ _)).map fun y =>
    let w := moduleSISMap sk.A y
    let z := y + fun j => negacyclicMul c.val (sk.s₁ j)
    if MLDSA.ResponseShort P z ∧
        MLDSA.LowBitsShort P (w - fun i => negacyclicMul c.val (sk.s₂ i)) then
      some (z, MLDSA.highBitsVec P w)
    else none

/-- One public simulated attempt for a fixed fresh challenge `c ∈ B_τ`:
accepts with exact box ratio `|responseBox| / |maskBox|`, draws `z ← responseBox`, and accepts
`some (z, HighBits(A z - c t, 2 γ₂))` iff `‖LowBits(A z - c t, 2 γ₂)‖_∞ < γ₂ - β`. -/
noncomputable def dilSimAttempt (P : MLDSA.Params) [NeZero P.q]
    (pk : MLDSA.PublicKey P) (c : ChallengeSet P) :
    PMF (Option ((Fin P.ℓ → Fin P.n → ZMod P.q) × (Fin P.k → Fin P.n → ℤ))) :=
  (PMF.sampleWithRatio
    (PMF.uniformOfFinset (responseBox P) (shortBoxFinset_nonempty P P.ℓ _))
    (responseBox P).card (maskBox P).card
    (Finset.card_pos.mpr (shortBoxFinset_nonempty P P.ℓ _))).map fun oz =>
    oz.bind fun z =>
      let r := MLDSA.verifierCommitment P pk z c.val
      if MLDSA.LowBitsShort P r then some (z, MLDSA.highBitsVec P r) else none

/-- **Exact single-attempt simulation equality (core of Lemma 2 `lem:perfectzk`)**:
for every valid parameter set, every honest `η`-short key `sk`, and every fresh challenge
`c ∈ B_τ`, the real attempt distribution `dilRealAttempt P sk c` is identically equal to the
public simulated attempt distribution `dilSimAttempt P sk.publicKey c` (including aborts). -/
theorem dilRealAttempt_eq_dilSimAttempt {P : MLDSA.Params} [NeZero P.q] (hP : DilithiumValid P)
    {sk : MLDSA.SecretKey P} (hsk : IsShortSecret P sk) (c : ChallengeSet P) :
    dilRealAttempt P sk c = dilSimAttempt P sk.publicKey c := by
  classical
  have hβ : P.β < P.γ₁ := by have := hP.two_mul_β_lt_γ₁; omega
  let v : Fin P.ℓ → Fin P.n → ZMod P.q := fun j => negacyclicMul c.val (sk.s₁ j)
  have hv : ∀ i j, |(v i j).valMinAbs| ≤ (P.β : ℤ) := fun i j =>
    (MLDSA.abs_valMinAbs_negacyclicMul_le c.2 (hsk.1 i) j).trans
      (by exact_mod_cast hP.mldsa.τ_mul_η_le_β)
  have hshift := PMF.shiftReject_eq_sampleWithRatio
    (B := maskBox P) (S := responseBox P)
    (hB := shortBoxFinset_nonempty P P.ℓ _)
    (v := v)
    (fun z hz => sub_mem_maskBox hβ hz hv)
    (shortBoxFinset_nonempty P P.ℓ _)
  unfold dilSimAttempt dilRealAttempt
  rw [← hshift, PMF.shiftReject, PMF.map_comp]
  refine congrArg (fun f => PMF.map f _) (funext fun y => ?_)
  simp only [Function.comp_def]
  let r := moduleSISMap sk.A y - fun i => negacyclicMul c.val (sk.s₂ i)
  have hvc : MLDSA.verifierCommitment P sk.publicKey (y + v) c.val = r :=
    MLDSA.verifierCommitment_publicKey sk y c.val
  by_cases hz : MLDSA.ResponseShort P (y + v)
  · have hmem : y + v ∈ responseBox P := (mem_responseBox_iff hβ _).mpr hz
    simp only [hmem, ↓reduceIte, Option.bind_some, hvc]
    by_cases hl : MLDSA.LowBitsShort P r
    · have hh := MLDSA.highBitsVec_sub_challenge hP.mldsa c.2 hsk.2 hl
      change (if MLDSA.ResponseShort P (y + v) ∧ MLDSA.LowBitsShort P r then
          some (y + v, MLDSA.highBitsVec P (moduleSISMap sk.A y)) else none) =
        if MLDSA.LowBitsShort P r then some (y + v, MLDSA.highBitsVec P r) else none
      simp only [hz, hl, and_self, ↓reduceIte]
      exact congrArg (fun x => some (y + v, x)) hh.symm
    · change (if MLDSA.ResponseShort P (y + v) ∧ MLDSA.LowBitsShort P r then
          some (y + v, MLDSA.highBitsVec P (moduleSISMap sk.A y)) else none) =
        if MLDSA.LowBitsShort P r then some (y + v, MLDSA.highBitsVec P r) else none
      simp only [hl, and_false, ↓reduceIte]
  · have hnot : y + v ∉ responseBox P := fun h => hz ((mem_responseBox_iff hβ _).mp h)
    change (if MLDSA.ResponseShort P (y + v) ∧ MLDSA.LowBitsShort P r then
        some (y + v, MLDSA.highBitsVec P (moduleSISMap sk.A y)) else none) =
      (if y + v ∈ responseBox P then some (y + v) else none).bind _
    simp only [hz, false_and, hnot, ↓reduceIte, Option.bind_none]

/-- Joint `(c, z, w)` real single-attempt distribution with fresh uniform `c ∈ B_τ`. -/
noncomputable def dilJointRealAttempt (P : MLDSA.Params) [NeZero P.q]
    [Nonempty (ChallengeSet P)] (sk : MLDSA.SecretKey P) :
    PMF (Option (ChallengeSet P × (Fin P.ℓ → Fin P.n → ZMod P.q) × (Fin P.k → Fin P.n → ℤ))) :=
  (PMF.uniformOfFintype (ChallengeSet P)).bind fun c =>
    (dilRealAttempt P sk c).map (Option.map fun (z, w) => (c, z, w))

/-- Joint `(c, z, w)` simulated single-attempt distribution with fresh uniform `c ∈ B_τ`. -/
noncomputable def dilJointSimAttempt (P : MLDSA.Params) [NeZero P.q]
    [Nonempty (ChallengeSet P)] (pk : MLDSA.PublicKey P) :
    PMF (Option (ChallengeSet P × (Fin P.ℓ → Fin P.n → ZMod P.q) × (Fin P.k → Fin P.n → ℤ))) :=
  (PMF.uniformOfFintype (ChallengeSet P)).bind fun c =>
    (dilSimAttempt P pk c).map (Option.map fun (z, w) => (c, z, w))

/-- Single-attempt joint equality:
`dilJointRealAttempt P sk = dilJointSimAttempt P sk.publicKey`. -/
theorem dilJointRealAttempt_eq_sim (P : MLDSA.Params) [NeZero P.q] [Nonempty (ChallengeSet P)]
    (hP : DilithiumValid P) {sk : MLDSA.SecretKey P} (hsk : IsShortSecret P sk) :
    dilJointRealAttempt P sk = dilJointSimAttempt P sk.publicKey := by
  unfold dilJointRealAttempt dilJointSimAttempt
  congr 1 with c
  rw [dilRealAttempt_eq_dilSimAttempt hP hsk c]

/-- Direct single-attempt probability of `dilJointSimAttempt` on any `some (c, z, w)`:
constant `(|B_τ| * |maskBox P|)⁻¹` on accepted transcripts, `0` otherwise. -/
theorem dilJointSimAttempt_apply_some (P : MLDSA.Params) [NeZero P.q]
    [Nonempty (ChallengeSet P)] (hβ : P.β < P.γ₁)
    (pk : MLDSA.PublicKey P) (c : ChallengeSet P)
    (z : Fin P.ℓ → Fin P.n → ZMod P.q) (w : Fin P.k → Fin P.n → ℤ) :
    dilJointSimAttempt P pk (some (c, z, w)) =
      if (c, z) ∈ dilAcceptedBranch P pk ∧
          w = MLDSA.highBitsVec P (MLDSA.verifierCommitment P pk z c.val) then
        ((Fintype.card (ChallengeSet P) : ℝ≥0∞) * (maskBox P).card)⁻¹
      else 0 := by
  classical
  have hshift_zero := PMF.shiftReject_eq_sampleWithRatio
    (B := maskBox P) (S := responseBox P)
    (hB := shortBoxFinset_nonempty P P.ℓ _) (v := 0)
    (fun z hz => sub_mem_maskBox hβ hz (fun _ _ => by simp))
    (shortBoxFinset_nonempty P P.ℓ _)
  have hsim_eval : ∀ c' : ChallengeSet P,
      dilSimAttempt P pk c' (some (z, w)) =
        if (c', z) ∈ dilAcceptedBranch P pk ∧
            w = MLDSA.highBitsVec P (MLDSA.verifierCommitment P pk z c'.val) then
          ((maskBox P).card : ℝ≥0∞)⁻¹
        else 0 := by
    intro c'
    unfold dilSimAttempt
    rw [← hshift_zero, PMF.map_apply, tsum_eq_single (some z)]
    · rw [PMF.shiftReject_apply_some (fun z' hz' => sub_mem_maskBox hβ hz' (fun _ _ => by simp))]
      by_cases hmem : z ∈ responseBox P
      · have hshort : MLDSA.ResponseShort P z := (mem_responseBox_iff hβ z).mp hmem
        simp only [hmem, ↓reduceIte, Option.bind_some, mem_dilAcceptedBranch, hshort, true_and]
        by_cases hlow : MLDSA.LowBitsShort P (MLDSA.verifierCommitment P pk z c'.val)
        · simp only [hlow, ↓reduceIte, true_and, Option.some.injEq, Prod.mk.injEq]
        · simp [hlow]
      · have hnot : ¬MLDSA.ResponseShort P z := fun h => hmem ((mem_responseBox_iff hβ z).mpr h)
        simp [hmem, mem_dilAcceptedBranch, hnot]
    · intro oz hoz
      cases oz with
      | none => simp
      | some z' =>
        have hne : z ≠ z' := fun h => hoz (congrArg some h.symm)
        by_cases hlow : MLDSA.LowBitsShort P (MLDSA.verifierCommitment P pk z' c'.val) <;>
          simp [hlow, hne]
  unfold dilJointSimAttempt
  rw [PMF.bind_apply, tsum_eq_single c]
  · rw [PMF.uniformOfFintype_apply, PMF.map_apply, tsum_eq_single (some (z, w))]
    · simp only [Option.map_some, ↓reduceIte, hsim_eval c]
      split_ifs
      · rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (ENNReal.natCast_ne_top _))]
      · simp
    · intro x hx
      cases x with
      | none => simp
      | some p =>
        have hne : (z, w) ≠ p := fun h => hx (congrArg some h.symm)
        simp [hne]
  · intro c' hc'
    have h0 : ((dilSimAttempt P pk c').map (Option.map fun (z, w) => (c', z, w)))
        (some (c, z, w)) = 0 := by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun x => ?_
      cases x with
      | none => simp
      | some p => simp [hc'.symm]
    simp [h0]

/-- Every key with a nonempty accepted branch has nonzero acceptance mass in
`dilJointSimAttempt`. -/
theorem dilJointSimAttempt_has_some (P : MLDSA.Params) [NeZero P.q] [Nonempty (ChallengeSet P)]
    (hP : DilithiumValid P) {pk : MLDSA.PublicKey P} (hne : (dilAcceptedBranch P pk).Nonempty) :
    ∃ a, some a ∈ (dilJointSimAttempt P pk).support := by
  have hβ : P.β < P.γ₁ := by have := hP.two_mul_β_lt_γ₁; omega
  obtain ⟨⟨c, z⟩, hcz⟩ := hne
  refine ⟨(c, z, MLDSA.highBitsVec P (MLDSA.verifierCommitment P pk z c.val)), ?_⟩
  rw [PMF.mem_support_iff, dilJointSimAttempt_apply_some P hβ]
  simp only [hcz, and_self, ↓reduceIte, ne_eq, ENNReal.inv_eq_zero]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)

/-- Conditioning `dilJointSimAttempt P pk` on acceptance gives the exact uniform distribution over
`dilAcceptedBranch P pk`, pushed forward with `w = HighBits(A z - c t, 2 γ₂)`. -/
theorem condAccept_dilJointSimAttempt (P : MLDSA.Params) [NeZero P.q] [Nonempty (ChallengeSet P)]
    (hP : DilithiumValid P) {pk : MLDSA.PublicKey P} (hne : (dilAcceptedBranch P pk).Nonempty) :
    condAccept (dilJointSimAttempt P pk) (dilJointSimAttempt_has_some P hP hne) =
      (PMF.uniformOfFinset (dilAcceptedBranch P pk) hne).map fun p =>
        (p.1, p.2, MLDSA.highBitsVec P (MLDSA.verifierCommitment P pk p.2 p.1.val)) := by
  classical
  have hβ : P.β < P.γ₁ := by have := hP.two_mul_β_lt_γ₁; omega
  set C : ℝ≥0∞ := ((Fintype.card (ChallengeSet P) : ℝ≥0∞) * (maskBox P).card)⁻¹
  have hC0 : C ≠ 0 := by
    simp only [C, ne_eq, ENNReal.inv_eq_zero]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  have hCtop : C ≠ ⊤ := by
    have hcpos : 0 < Fintype.card (ChallengeSet P) := Fintype.card_pos
    have hmpos : 0 < (maskBox P).card := Finset.card_pos.mpr (shortBoxFinset_nonempty P P.ℓ _)
    simp only [C, ne_eq, ENNReal.inv_eq_top, mul_eq_zero, Nat.cast_eq_zero]
    omega
  let f : ChallengeSet P × (Fin P.ℓ → Fin P.n → ZMod P.q) →
      ChallengeSet P × (Fin P.ℓ → Fin P.n → ZMod P.q) × (Fin P.k → Fin P.n → ℤ) :=
    fun p => (p.1, p.2, MLDSA.highBitsVec P (MLDSA.verifierCommitment P pk p.2 p.1.val))
  have hf : Function.Injective f := fun ⟨c₁, z₁⟩ ⟨c₂, z₂⟩ h => by
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1
  refine condAccept_uniform_of_const_some (dilJointSimAttempt P pk) (dilAcceptedBranch P pk) hne
    f hf C hC0 hCtop (fun ⟨c, z, w⟩ => ?_) _
  rw [dilJointSimAttempt_apply_some P hβ]
  have hiff : (∃ a ∈ dilAcceptedBranch P pk, f a = (c, z, w)) ↔
      (c, z) ∈ dilAcceptedBranch P pk ∧
        w = MLDSA.highBitsVec P (MLDSA.verifierCommitment P pk z c.val) := by
    constructor
    · rintro ⟨⟨c', z'⟩, ha, hEq⟩
      simp only [f, Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl, rfl⟩ := hEq
      exact ⟨ha, rfl⟩
    · rintro ⟨hmem, rfl⟩
      exact ⟨(c, z), hmem, rfl⟩
  simp [hiff, C]

/-- Direct single-attempt simulated verifier branch of Algorithm 14 (lines 598–600):
draws `(c, z) ← B_τ × S_{γ₁-β-1}^ℓ` and accepts iff `‖LowBits(A z - c t, 2 γ₂)‖_∞ < γ₂ - β`. -/
noncomputable def dilSimBranchAttempt (P : MLDSA.Params) [NeZero P.q]
    [Nonempty (ChallengeSet P)] (pk : MLDSA.PublicKey P) :
    PMF (Option (ChallengeSet P × (Fin P.ℓ → Fin P.n → ZMod P.q) × (Fin P.k → Fin P.n → ℤ))) :=
  (PMF.uniformOfFintype (ChallengeSet P)).bind fun c =>
    (PMF.uniformOfFinset (responseBox P) (shortBoxFinset_nonempty P P.ℓ _)).map fun z =>
      let r := MLDSA.verifierCommitment P pk z c.val
      if MLDSA.LowBitsShort P r then some (c, z, MLDSA.highBitsVec P r) else none

/-- Conditioning `dilSimBranchAttempt P pk` (Algorithm 14 lines 598–600) on acceptance produces
the exact same uniform distribution over `dilAcceptedBranch P pk`. -/
theorem condAccept_dilSimBranchAttempt (P : MLDSA.Params) [NeZero P.q] [Nonempty (ChallengeSet P)]
    (hP : DilithiumValid P) {pk : MLDSA.PublicKey P} (hne : (dilAcceptedBranch P pk).Nonempty)
    (hhas : ∃ a, some a ∈ (dilSimBranchAttempt P pk).support) :
    condAccept (dilSimBranchAttempt P pk) hhas =
      (PMF.uniformOfFinset (dilAcceptedBranch P pk) hne).map fun p =>
        (p.1, p.2, MLDSA.highBitsVec P (MLDSA.verifierCommitment P pk p.2 p.1.val)) := by
  classical
  have hβ : P.β < P.γ₁ := by have := hP.two_mul_β_lt_γ₁; omega
  set C : ℝ≥0∞ := ((Fintype.card (ChallengeSet P) : ℝ≥0∞) * (responseBox P).card)⁻¹
  have hC0 : C ≠ 0 := by
    simp only [C, ne_eq, ENNReal.inv_eq_zero]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  have hCtop : C ≠ ⊤ := by
    have hcpos : 0 < Fintype.card (ChallengeSet P) := Fintype.card_pos
    have hrpos : 0 < (responseBox P).card := Finset.card_pos.mpr (shortBoxFinset_nonempty P P.ℓ _)
    simp only [C, ne_eq, ENNReal.inv_eq_top, mul_eq_zero, Nat.cast_eq_zero]
    omega
  let f : ChallengeSet P × (Fin P.ℓ → Fin P.n → ZMod P.q) →
      ChallengeSet P × (Fin P.ℓ → Fin P.n → ZMod P.q) × (Fin P.k → Fin P.n → ℤ) :=
    fun p => (p.1, p.2, MLDSA.highBitsVec P (MLDSA.verifierCommitment P pk p.2 p.1.val))
  have hf : Function.Injective f := fun ⟨c₁, z₁⟩ ⟨c₂, z₂⟩ h => by
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1
  refine condAccept_uniform_of_const_some (dilSimBranchAttempt P pk) (dilAcceptedBranch P pk) hne
    f hf C hC0 hCtop (fun ⟨c, z, w⟩ => ?_) hhas
  have hiff : (∃ a ∈ dilAcceptedBranch P pk, f a = (c, z, w)) ↔
      (c, z) ∈ dilAcceptedBranch P pk ∧
        w = MLDSA.highBitsVec P (MLDSA.verifierCommitment P pk z c.val) := by
    constructor
    · rintro ⟨⟨c', z'⟩, ha, hEq⟩
      simp only [f, Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl, rfl⟩ := hEq
      exact ⟨ha, rfl⟩
    · rintro ⟨hmem, rfl⟩
      exact ⟨(c, z), hmem, rfl⟩
  simp only [hiff]
  unfold dilSimBranchAttempt
  rw [PMF.bind_apply, tsum_eq_single c]
  · rw [PMF.uniformOfFintype_apply, PMF.map_apply, tsum_eq_single z]
    · rw [PMF.uniformOfFinset_apply]
      by_cases hmem : z ∈ responseBox P
      · have hshort : MLDSA.ResponseShort P z := (mem_responseBox_iff hβ z).mp hmem
        simp only [hmem, ↓reduceIte, mem_dilAcceptedBranch, hshort, true_and]
        by_cases hlow : MLDSA.LowBitsShort P (MLDSA.verifierCommitment P pk z c.val)
        · simp only [hlow, ↓reduceIte, true_and, Option.some.injEq, Prod.mk.injEq, true_and]
          by_cases hw : w = MLDSA.highBitsVec P (MLDSA.verifierCommitment P pk z c.val)
          · simp only [hw, ↓reduceIte, C]
            rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (ENNReal.natCast_ne_top _))]
          · simp [hw]
        · simp [hlow]
      · have hnot : ¬MLDSA.ResponseShort P z := fun h => hmem ((mem_responseBox_iff hβ z).mpr h)
        simp [hmem, mem_dilAcceptedBranch, hnot]
    · intro z' hz'
      by_cases hlow : MLDSA.LowBitsShort P (MLDSA.verifierCommitment P pk z' c.val) <;>
        simp [hlow, hz'.symm]
  · intro c' hc'
    have h0 : ((PMF.uniformOfFinset (responseBox P) (shortBoxFinset_nonempty P P.ℓ _)).map
        fun z' => if MLDSA.LowBitsShort P (MLDSA.verifierCommitment P pk z' c'.val) then
          some (c', z', MLDSA.highBitsVec P (MLDSA.verifierCommitment P pk z' c'.val))
        else none) (some (c, z, w)) = 0 := by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun z' => ?_
      by_cases hlow : MLDSA.LowBitsShort P (MLDSA.verifierCommitment P pk z' c'.val) <;>
        simp [hlow, hc'.symm]
    simp [h0]

/-! ### Algorithms 12–17: KeyGen, Base Dilithium, WSign, WSVerify, Sim, and PublicCoreScheme -/

/-- Core Dilithium withdrawable signature `σ = (c_s, c_v, z_s, z_v)` (Algorithm 14, L606). -/
@[ext] structure DilCoreSig (P : MLDSA.Params) : Type where
  /-- Signer-branch challenge `c_s ∈ B_τ`. -/
  c_s : ChallengeSet P
  /-- Verifier-branch challenge `c_v ∈ B_τ`. -/
  c_v : ChallengeSet P
  /-- Signer-branch response `z_s ∈ R_q^ℓ`. -/
  z_s : Fin P.ℓ → Fin P.n → ZMod P.q
  /-- Verifier-branch response `z_v ∈ R_q^ℓ`. -/
  z_v : Fin P.ℓ → Fin P.n → ZMod P.q

/-- Decidable equality on `DilCoreSig P`. -/
instance instDecidableEqDilCoreSig (P : MLDSA.Params) : DecidableEq (DilCoreSig P) :=
  fun a b =>
    decidable_of_iff
      (a.c_s = b.c_s ∧ a.c_v = b.c_v ∧ a.z_s = b.z_s ∧ a.z_v = b.z_v)
      (DilCoreSig.ext_iff.symm)

/-- High-bits commitment type `w ∈ ℤ^{k × n}` (Algorithms 12, 14, 15). -/
abbrev DilComm (P : MLDSA.Params) : Type :=
  Fin P.k → Fin P.n → ℤ

/-- Public-parameter type `pp = A ∈ R_q^{k × ℓ}` (Algorithm 13, L586). -/
abbrev DilPP (P : MLDSA.Params) : Type :=
  Matrix (Fin P.k) (Fin P.ℓ) (Fin P.n → ZMod P.q)

/-- Clash fallback kernel type for `dilithiumPublicCore`. -/
abbrev DilClashFallback (P : MLDSA.Params) (EK DK Msg : Type) (M : ℕ) : Type :=
  Bool →
    FullSK (MLDSA.PublicKey P) (MLDSA.SecretKey P) EK DK →
    FullPK (MLDSA.PublicKey P) EK × FullPK (MLDSA.PublicKey P) EK →
    Msg → DilComm P × DilComm P → ZMod M → PMF (DilCoreSig P)

/-- Key generation `DilKeyGen(A)` (Algorithm 13 lines 586–588): draws `(s₁, s₂) ← S_η^ℓ × S_η^k`
and sets `t = A s₁ + s₂`. -/
noncomputable def dilKeyGenComp (P : MLDSA.Params) [NeZero P.q] (A : DilPP P) :
    ProbComp (MLDSA.PublicKey P × MLDSA.SecretKey P) := do
  let s₁ ← uniformOfFinsetComp (shortBoxFinset P P.ℓ P.η) (shortBoxFinset_nonempty P P.ℓ P.η)
  let s₂ ← uniformOfFinsetComp (shortBoxFinset P P.k P.η) (shortBoxFinset_nonempty P P.k P.η)
  let sk : MLDSA.SecretKey P := ⟨A, s₁, s₂⟩
  return (sk.publicKey, sk)

/-- Every key pair in the support of `dilKeyGenComp P A` has `pk = sk.publicKey`, `sk.A = A`,
and `IsShortSecret P sk`. -/
theorem dilKeyGenComp_support {P : MLDSA.Params} [NeZero P.q] (A : DilPP P)
    {pk : MLDSA.PublicKey P} {sk : MLDSA.SecretKey P}
    (h : (pk, sk) ∈ (ProbComp.eval (dilKeyGenComp P A)).support) :
    pk = sk.publicKey ∧ sk.A = A ∧ IsShortSecret P sk := by
  unfold dilKeyGenComp at h
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, eval_uniformOfFinsetComp,
    PMF.mem_support_bind_iff, PMF.mem_support_uniformOfFinset_iff, PMF.support_pure,
    Set.mem_singleton_iff] at h
  obtain ⟨s₁, hs₁, s₂, hs₂, hEq⟩ := h
  cases hEq
  exact ⟨rfl, rfl, (mem_shortBoxFinset.mp hs₁), (mem_shortBoxFinset.mp hs₂)⟩

/-- Underlying no-hint Dilithium signing loop in the ROM with `K` rejection attempts
(Algorithm 12, `alg:dilithium`). -/
noncomputable def dilBaseSignLoop (P : MLDSA.Params) [NeZero P.q] (BaseMsg : Type)
    (sk : MLDSA.SecretKey P) (msg : BaseMsg) :
    ℕ → ProbOracleComp (fun _ : DilComm P × BaseMsg => ChallengeSet P) (Option (MLDSA.Signature P))
  | 0 => pure none
  | K + 1 => do
      let y ← ProbOracleComp.sample
        (uniformOfFinsetComp (maskBox P) (shortBoxFinset_nonempty P P.ℓ _))
      let w := moduleSISMap sk.A y
      let c ← ProbOracleComp.query (MLDSA.highBitsVec P w, msg)
      let z := y + fun j => negacyclicMul c.val (sk.s₁ j)
      if MLDSA.ResponseShort P z ∧
          MLDSA.LowBitsShort P (w - fun i => negacyclicMul c.val (sk.s₂ i)) then
        pure (some ⟨z, c.val⟩)
      else
        dilBaseSignLoop P BaseMsg sk msg K

/-- Underlying no-hint Dilithium verification in the ROM (Algorithm 14, `alg:dilithium`). -/
def dilBaseVerify (P : MLDSA.Params) (BaseMsg : Type)
    (pk : MLDSA.PublicKey P) (msg : BaseMsg) :
    Option (MLDSA.Signature P) →
    OracleComp (fun _ : DilComm P × BaseMsg => ChallengeSet P) Bool
  | none => pure false
  | some σ => do
      let w' := MLDSA.highBitsVec P (MLDSA.verifierCommitment P pk σ.z σ.c)
      let c ← OracleComp.query (w', msg)
      return decide (MLDSA.ResponseShort P σ.z) && decide (MLDSA.InBall P.τ σ.c) &&
        decide (c.val = σ.c)

/-- Underlying no-hint Dilithium ROM signature scheme `DS` (Algorithm 12, `alg:dilithium`). -/
noncomputable def dilBaseSig (P : MLDSA.Params) [NeZero P.q] (BaseMsg : Type) (K : ℕ) :
    BaseROMSigScheme (DilPP P) (MLDSA.PublicKey P) (MLDSA.SecretKey P)
      BaseMsg (Option (MLDSA.Signature P)) (DilComm P × BaseMsg) (ChallengeSet P) where
  keyGen := dilKeyGenComp P
  sign sk msg := dilBaseSignLoop P BaseMsg sk msg K
  verify := dilBaseVerify P BaseMsg

/-- **Correctness of `dilBaseSig` in the lazy ROM (Remark `rem:rr` for `Sign`/`Verify`)**:
for any valid parameters and honest `η`-short secret key `sk`, if `dilBaseSignLoop` accepts and
outputs `some σ` with final `H_DS` cache `cache'`, then `dilBaseVerify` accepts `σ` with
probability `1` under that same cache `cache'`. -/
theorem dilBaseSig_verify_sign {P : MLDSA.Params} [NeZero P.q] (hP : DilithiumValid P)
    {BaseMsg : Type} [BEq (DilComm P × BaseMsg)] [LawfulBEq (DilComm P × BaseMsg)]
    (distHDS : PMF (ChallengeSet P)) {sk : MLDSA.SecretKey P} (hsk : IsShortSecret P sk)
    (msg : BaseMsg) (K : ℕ) (cache : List ((DilComm P × BaseMsg) × ChallengeSet P))
    {σ : MLDSA.Signature P} {cache' : List ((DilComm P × BaseMsg) × ChallengeSet P)}
    (hsupp : (some σ, cache') ∈
      (ProbOracleComp.runWith (memoize fun _ => distHDS)
        (dilBaseSignLoop P BaseMsg sk msg K) cache).support) :
    ((OracleComp.interpret (memoize fun _ => distHDS)
      (dilBaseVerify P BaseMsg sk.publicKey msg (some σ))).run cache').map Prod.fst =
      PMF.pure true := by
  induction K generalizing cache with
  | zero =>
    simp [dilBaseSignLoop, ProbOracleComp.runWith_pure] at hsupp
  | succ K ih =>
    unfold dilBaseSignLoop at hsupp
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      PMF.mem_support_bind_iff] at hsupp
    obtain ⟨⟨y, c0⟩, hy, hrest⟩ := hsupp
    simp only [PMF.mem_support_map_iff] at hy
    obtain ⟨y', _, hyEq⟩ := hy
    cases hyEq
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      PMF.mem_support_bind_iff] at hrest
    obtain ⟨⟨c, cache1⟩, hc, hbranch⟩ := hrest
    dsimp only at hc hbranch
    have hlookup1 : cache1.lookup (MLDSA.highBitsVec P (moduleSISMap sk.A y), msg) = some c := by
      rcases (Cslib.RandomOracle.mem_support_memoize_iff _ _ _ _).mp hc with
        ⟨hl, hcache⟩ | ⟨_, _, hcache⟩
      · dsimp only at hcache
        rw [hcache]
        exact hl
      · dsimp only at hcache
        rw [hcache]
        simp [List.lookup]
    split_ifs at hbranch with hacc
    · rw [ProbOracleComp.runWith_pure, PMF.support_pure, Set.mem_singleton_iff] at hbranch
      cases hbranch
      unfold dilBaseVerify
      rw [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
      have hcomm :
          MLDSA.highBitsVec P
              (MLDSA.verifierCommitment P sk.publicKey
                (y + fun j => negacyclicMul c.val (sk.s₁ j)) c.val) =
            MLDSA.highBitsVec P (moduleSISMap sk.A y) := by
        rw [MLDSA.verifierCommitment_publicKey,
          MLDSA.highBitsVec_sub_challenge hP.mldsa c.2 hsk.2 hacc.2]
      rw [hcomm]
      change ((memoize (fun _ => distHDS) (MLDSA.highBitsVec P (moduleSISMap sk.A y), msg)
        cache').bind fun x => PMF.pure _).map Prod.fst = PMF.pure true
      simp only [memoize, hlookup1, Pure.pure, PMF.pure_bind, PMF.map, Function.comp_def,
        hacc.1, c.2, decide_true, Bool.and_true]
    · exact ih cache1 hbranch

/-- Public withdrawable verification `WSVerify^{pub}(μ, π, σ)` for no-hint Dilithium
(Algorithm 17, `alg:dil-wsverify`). -/
def dilWSVerifyPub (P : MLDSA.Params) {EK Msg : Type}
    {M : ℕ} (ι : ZMod M ≃ ChallengeSet P)
    (μ : Msg) (π : FullPK (MLDSA.PublicKey P) EK × FullPK (MLDSA.PublicKey P) EK)
    (σ : DilCoreSig P) :
    OracleComp (fun _ : CoreHashQuery Msg (DilComm P) (FullPK (MLDSA.PublicKey P) EK) => ZMod M)
      Bool := do
  let w_s' := MLDSA.highBitsVec P (MLDSA.verifierCommitment P π.1.sigPK σ.z_s σ.c_s.val)
  let w_v' := MLDSA.highBitsVec P (MLDSA.verifierCommitment P π.2.sigPK σ.z_v σ.c_v.val)
  let g ← OracleComp.query ⟨μ, w_s', w_v', π⟩
  return decide (ι.symm σ.c_s + ι.symm σ.c_v = g) &&
    decide (MLDSA.ResponseShort P σ.z_s) && decide (MLDSA.ResponseShort P σ.z_v)

/-- Constructive `ProbComp` sampler for one accepted branch `(c, z, w)` of `pk`
(uniform over `dilAcceptedBranch P pk` whenever nonempty). -/
noncomputable def dilSimBranchComp (P : MLDSA.Params) [NeZero P.q]
    [Nonempty (ChallengeSet P)] (pk : MLDSA.PublicKey P) :
    ProbComp (ChallengeSet P × (Fin P.ℓ → Fin P.n → ZMod P.q) × DilComm P) := by
  classical
  exact if hne : (dilAcceptedBranch P pk).Nonempty then
    (fun p => (p.1, p.2, MLDSA.highBitsVec P (MLDSA.verifierCommitment P pk p.2 p.1.val))) <$>
      uniformOfFinsetComp (dilAcceptedBranch P pk) hne
  else
    let c₀ : ChallengeSet P := Classical.arbitrary (ChallengeSet P)
    pure (c₀, 0, MLDSA.highBitsVec P (MLDSA.verifierCommitment P pk 0 c₀.val))

/-- Evaluation of `dilSimBranchComp` on any key with nonempty accepted branch. -/
theorem eval_dilSimBranchComp (P : MLDSA.Params) [NeZero P.q] [Nonempty (ChallengeSet P)]
    {pk : MLDSA.PublicKey P} (hne : (dilAcceptedBranch P pk).Nonempty) :
    ProbComp.eval (dilSimBranchComp P pk) =
      (PMF.uniformOfFinset (dilAcceptedBranch P pk) hne).map fun p =>
        (p.1, p.2, MLDSA.highBitsVec P (MLDSA.verifierCommitment P pk p.2 p.1.val)) := by
  classical
  unfold dilSimBranchComp
  simp only [hne, ↓reduceDIte, ProbComp.eval_map, eval_uniformOfFinsetComp]

/-- Witness-free simulator `Sim(μ, π)` for no-hint Dilithium (Lemma 1 & Lemma 2):
draws both accepted branches independently from `dilSimBranchComp` and sets
`g = ι⁻¹(c_s) + ι⁻¹(c_v) (mod M)`. -/
noncomputable def dilSimComp (P : MLDSA.Params) [NeZero P.q] [Nonempty (ChallengeSet P)]
    {EK Msg : Type} {M : ℕ} (ι : ZMod M ≃ ChallengeSet P)
    (π : FullPK (MLDSA.PublicKey P) EK × FullPK (MLDSA.PublicKey P) EK) (_μ : Msg) :
    ProbComp (CoreTranscript (DilCoreSig P) (DilComm P) (ZMod M)) := do
  let (c_s, z_s, w_s) ← dilSimBranchComp P π.1.sigPK
  let (c_v, z_v, w_v) ← dilSimBranchComp P π.2.sigPK
  return ⟨⟨c_s, c_v, z_s, z_v⟩, w_s, w_v, ι.symm c_s + ι.symm c_v⟩

/-- Evaluation of `dilSimComp`. -/
theorem eval_dilSimComp (P : MLDSA.Params) [NeZero P.q] [Nonempty (ChallengeSet P)]
    {EK Msg : Type} {M : ℕ} (ι : ZMod M ≃ ChallengeSet P)
    (π : FullPK (MLDSA.PublicKey P) EK × FullPK (MLDSA.PublicKey P) EK) (μ : Msg) :
    ProbComp.eval (dilSimComp P ι π μ) =
      (ProbComp.eval (dilSimBranchComp P π.1.sigPK)).bind fun (c_s, z_s, w_s) =>
        (ProbComp.eval (dilSimBranchComp P π.2.sigPK)).map fun (c_v, z_v, w_v) =>
          ⟨⟨c_s, c_v, z_s, z_v⟩, w_s, w_v, ι.symm c_s + ι.symm c_v⟩ := by
  unfold dilSimComp
  simp [ProbComp.eval_bind, PMF.map]

/-- Real fresh-point accepted transcript law of Algorithm 16 (`alg:dil-wsign`) for party `b`:
- `b = false` (signer `s`): simulates verifier branch from `dilSimBranchAttempt` (conditioned on
  acceptance) and runs real signer branch `dilJointRealAttempt P sk` (conditioned on acceptance);
- `b = true` (verifier `v`): swaps roles (`Remark rem:sym`), simulating signer branch and running
  real verifier branch `dilJointRealAttempt P sk` (conditioned on acceptance).
In both cases the induced digest is `g = ι⁻¹(c_s) + ι⁻¹(c_v)`. -/
noncomputable def dilWSignRealFresh (P : MLDSA.Params) [NeZero P.q] [Nonempty (ChallengeSet P)]
    {EK DK : Type} {M : ℕ} (ι : ZMod M ≃ ChallengeSet P)
    (b : Bool) (sk : FullSK (MLDSA.PublicKey P) (MLDSA.SecretKey P) EK DK)
    (π : FullPK (MLDSA.PublicKey P) EK × FullPK (MLDSA.PublicKey P) EK) :
    PMF (CoreTranscript (DilCoreSig P) (DilComm P) (ZMod M)) := by
  classical
  exact if b then
    let branchS : PMF (ChallengeSet P × (Fin P.ℓ → Fin P.n → ZMod P.q) × DilComm P) :=
      if hS : ∃ a, some a ∈ (dilSimBranchAttempt P π.1.sigPK).support then
        condAccept (dilSimBranchAttempt P π.1.sigPK) hS
      else
        ProbComp.eval (dilSimBranchComp P π.1.sigPK)
    let branchV : PMF (ChallengeSet P × (Fin P.ℓ → Fin P.n → ZMod P.q) × DilComm P) :=
      if hV : ∃ a, some a ∈ (dilJointRealAttempt P sk.sigSK).support then
        condAccept (dilJointRealAttempt P sk.sigSK) hV
      else
        ProbComp.eval (dilSimBranchComp P π.2.sigPK)
    branchS.bind fun (c_s, z_s, w_s) =>
      branchV.map fun (c_v, z_v, w_v) =>
        ⟨⟨c_s, c_v, z_s, z_v⟩, w_s, w_v, ι.symm c_s + ι.symm c_v⟩
  else
    let branchV : PMF (ChallengeSet P × (Fin P.ℓ → Fin P.n → ZMod P.q) × DilComm P) :=
      if hV : ∃ a, some a ∈ (dilSimBranchAttempt P π.2.sigPK).support then
        condAccept (dilSimBranchAttempt P π.2.sigPK) hV
      else
        ProbComp.eval (dilSimBranchComp P π.2.sigPK)
    let branchS : PMF (ChallengeSet P × (Fin P.ℓ → Fin P.n → ZMod P.q) × DilComm P) :=
      if hS : ∃ a, some a ∈ (dilJointRealAttempt P sk.sigSK).support then
        condAccept (dilJointRealAttempt P sk.sigSK) hS
      else
        ProbComp.eval (dilSimBranchComp P π.1.sigPK)
    branchV.bind fun (c_v, z_v, w_v) =>
      branchS.map fun (c_s, z_s, w_s) =>
        ⟨⟨c_s, c_v, z_s, z_v⟩, w_s, w_v, ι.symm c_s + ι.symm c_v⟩

/-- **Lemma 2 (`lem:perfectzk`, L650–656)**: For valid no-hint Dilithium parameters and any
honest `η`-short key pair `(sk₀, sk₁)` with `π = (pk₀, pk₁)`, the fresh-point accepted transcript
distribution of `WSign^{pub}(μ, sk_b, π)` is **identically equal** to the witness-free simulator
`Sim(μ, π)` (i.e., `ε_zk = 0`) for both `b = false` (signer) and `b = true` (verifier). -/
theorem dil_perfect_naHVZK (P : MLDSA.Params) [NeZero P.q] [Nonempty (ChallengeSet P)]
    (hP : DilithiumValid P)
    {EK DK Msg : Type} {M : ℕ} (ι : ZMod M ≃ ChallengeSet P)
    {sk₀ sk₁ : FullSK (MLDSA.PublicKey P) (MLDSA.SecretKey P) EK DK}
    (hpk₀ : sk₀.pk.sigPK = sk₀.sigSK.publicKey)
    (hpk₁ : sk₁.pk.sigPK = sk₁.sigSK.publicKey)
    (hshort₀ : IsShortSecret P sk₀.sigSK)
    (hshort₁ : IsShortSecret P sk₁.sigSK)
    (b : Bool) (μ : Msg) :
    dilWSignRealFresh P ι b (if b then sk₁ else sk₀) (sk₀.pk, sk₁.pk) =
      ProbComp.eval (dilSimComp P ι (sk₀.pk, sk₁.pk) μ) := by
  classical
  have hne₀ : (dilAcceptedBranch P sk₀.pk.sigPK).Nonempty := by
    rw [hpk₀]; exact dilAcceptedBranch_nonempty hP hshort₀
  have hne₁ : (dilAcceptedBranch P sk₁.pk.sigPK).Nonempty := by
    rw [hpk₁]; exact dilAcceptedBranch_nonempty hP hshort₁
  have hsim_eq :
      ProbComp.eval (dilSimComp P ι (sk₀.pk, sk₁.pk) μ) =
      ((PMF.uniformOfFinset (dilAcceptedBranch P sk₀.pk.sigPK) hne₀).map fun p =>
        (p.1, p.2, MLDSA.highBitsVec P (MLDSA.verifierCommitment P sk₀.pk.sigPK p.2 p.1.val))).bind
        fun (c_s, z_s, w_s) =>
      ((PMF.uniformOfFinset (dilAcceptedBranch P sk₁.pk.sigPK) hne₁).map fun p =>
        (p.1, p.2, MLDSA.highBitsVec P (MLDSA.verifierCommitment P sk₁.pk.sigPK p.2 p.1.val))).map
        fun (c_v, z_v, w_v) =>
        ⟨⟨c_s, c_v, z_s, z_v⟩, w_s, w_v, ι.symm c_s + ι.symm c_v⟩ := by
    unfold dilSimComp
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, eval_dilSimBranchComp P hne₀,
      eval_dilSimBranchComp P hne₁, PMF.map, Function.comp_def]
  have hreal_eq : ∀ {sk : MLDSA.SecretKey P} (hshort : IsShortSecret P sk)
      (hne : (dilAcceptedBranch P sk.publicKey).Nonempty),
      (if h : ∃ a, some a ∈ (dilJointRealAttempt P sk).support then
        condAccept (dilJointRealAttempt P sk) h
      else
        ProbComp.eval (dilSimBranchComp P sk.publicKey)) =
      (PMF.uniformOfFinset (dilAcceptedBranch P sk.publicKey) hne).map fun p =>
        (p.1, p.2, MLDSA.highBitsVec P (MLDSA.verifierCommitment P sk.publicKey p.2 p.1.val)) := by
    intro sk hshort hne
    have heq := dilJointRealAttempt_eq_sim P hP hshort
    have hhasS := dilJointSimAttempt_has_some P hP hne
    have hhasR : ∃ a, some a ∈ (dilJointRealAttempt P sk).support := heq ▸ hhasS
    simp only [hhasR, ↓reduceDIte]
    rw [condAccept_congr heq hhasR hhasS, condAccept_dilJointSimAttempt P hP hne]
  have hsimB_eq : ∀ {pk : MLDSA.PublicKey P} (hne : (dilAcceptedBranch P pk).Nonempty),
      (if h : ∃ a, some a ∈ (dilSimBranchAttempt P pk).support then
        condAccept (dilSimBranchAttempt P pk) h
      else
        ProbComp.eval (dilSimBranchComp P pk)) =
      (PMF.uniformOfFinset (dilAcceptedBranch P pk) hne).map fun p =>
        (p.1, p.2, MLDSA.highBitsVec P (MLDSA.verifierCommitment P pk p.2 p.1.val)) := by
    intro pk hne
    by_cases hhas : ∃ a, some a ∈ (dilSimBranchAttempt P pk).support
    · simp only [hhas, ↓reduceDIte]
      exact condAccept_dilSimBranchAttempt P hP hne hhas
    · simp only [hhas, ↓reduceDIte, eval_dilSimBranchComp P hne]
  rw [hsim_eq]
  cases b
  · unfold dilWSignRealFresh
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hV := hsimB_eq hne₁
    have hS : (if hS : ∃ a, some a ∈ (dilJointRealAttempt P sk₀.sigSK).support then
        condAccept (dilJointRealAttempt P sk₀.sigSK) hS
      else
        ProbComp.eval (dilSimBranchComp P sk₀.pk.sigPK)) =
      (PMF.uniformOfFinset (dilAcceptedBranch P sk₀.pk.sigPK) hne₀).map fun p =>
        (p.1, p.2, MLDSA.highBitsVec P (MLDSA.verifierCommitment P sk₀.pk.sigPK p.2 p.1.val)) := by
      have hne₀' : (dilAcceptedBranch P sk₀.sigSK.publicKey).Nonempty := hpk₀ ▸ hne₀
      simpa only [hpk₀] using hreal_eq hshort₀ hne₀'
    rw [hV, hS]
    simp only [PMF.map, Function.comp_def]
    rw [PMF.bind_comm]
  · unfold dilWSignRealFresh
    simp only [↓reduceIte]
    have hS := hsimB_eq hne₀
    have hV : (if hV : ∃ a, some a ∈ (dilJointRealAttempt P sk₁.sigSK).support then
        condAccept (dilJointRealAttempt P sk₁.sigSK) hV
      else
        ProbComp.eval (dilSimBranchComp P sk₁.pk.sigPK)) =
      (PMF.uniformOfFinset (dilAcceptedBranch P sk₁.pk.sigPK) hne₁).map fun p =>
        (p.1, p.2, MLDSA.highBitsVec P (MLDSA.verifierCommitment P sk₁.pk.sigPK p.2 p.1.val)) := by
      have hne₁' : (dilAcceptedBranch P sk₁.sigSK.publicKey).Nonempty := hpk₁ ▸ hne₁
      simpa only [hpk₁] using hreal_eq hshort₁ hne₁'
    rw [hS, hV]

/-- **Remark 6 (`rem:sym`, L612–614)**: Signer-produced and verifier-produced fresh-point
transcripts of Algorithm 16 are identically distributed. -/
theorem dil_wSign_symm (P : MLDSA.Params) [NeZero P.q] [Nonempty (ChallengeSet P)]
    (hP : DilithiumValid P)
    {EK DK : Type} {M : ℕ} (ι : ZMod M ≃ ChallengeSet P)
    {sk₀ sk₁ : FullSK (MLDSA.PublicKey P) (MLDSA.SecretKey P) EK DK}
    (hpk₀ : sk₀.pk.sigPK = sk₀.sigSK.publicKey)
    (hpk₁ : sk₁.pk.sigPK = sk₁.sigSK.publicKey)
    (hshort₀ : IsShortSecret P sk₀.sigSK)
    (hshort₁ : IsShortSecret P sk₁.sigSK) :
    dilWSignRealFresh P ι false sk₀ (sk₀.pk, sk₁.pk) =
      dilWSignRealFresh P ι true sk₁ (sk₀.pk, sk₁.pk) := by
  have h0 := dil_perfect_naHVZK P hP ι (Msg := Unit) hpk₀ hpk₁ hshort₀ hshort₁ false ()
  have h1 := dil_perfect_naHVZK P hP ι (Msg := Unit) hpk₀ hpk₁ hshort₀ hshort₁ true ()
  exact h0.trans h1.symm

/-- **Remark 7 (`rem:rr`, L643–645, correctness of `WSVerify^{pub}`)**: every transcript in the
support of `dilWSignRealFresh` (or `dilSimComp`) verifies with probability `1` under
`dilWSVerifyPub` whenever `H_M` maps `(μ, t.comm0, t.comm1, π)` to `t.digest`. -/
theorem dilWSVerifyPub_correct (P : MLDSA.Params) [NeZero P.q] [Nonempty (ChallengeSet P)]
    (hP : DilithiumValid P)
    {EK DK Msg : Type} {M : ℕ} (ι : ZMod M ≃ ChallengeSet P)
    [BEq (CoreHashQuery Msg (DilComm P) (FullPK (MLDSA.PublicKey P) EK))]
    (distHM : PMF (ZMod M))
    {sk₀ sk₁ : FullSK (MLDSA.PublicKey P) (MLDSA.SecretKey P) EK DK}
    (hpk₀ : sk₀.pk.sigPK = sk₀.sigSK.publicKey)
    (hpk₁ : sk₁.pk.sigPK = sk₁.sigSK.publicKey)
    (hshort₀ : IsShortSecret P sk₀.sigSK)
    (hshort₁ : IsShortSecret P sk₁.sigSK)
    (b : Bool) (μ : Msg)
    {t : CoreTranscript (DilCoreSig P) (DilComm P) (ZMod M)}
    (ht : t ∈ (dilWSignRealFresh P ι b (if b then sk₁ else sk₀) (sk₀.pk, sk₁.pk)).support)
    (cache : List (CoreHashQuery Msg (DilComm P) (FullPK (MLDSA.PublicKey P) EK) × ZMod M))
    (hlook : cache.lookup ⟨μ, t.comm0, t.comm1, (sk₀.pk, sk₁.pk)⟩ = some t.digest) :
    ((OracleComp.interpret (memoize fun _ => distHM)
      (dilWSVerifyPub P ι μ (sk₀.pk, sk₁.pk) t.sig)).run cache).map Prod.fst =
      PMF.pure true := by
  rw [dil_perfect_naHVZK P hP ι hpk₀ hpk₁ hshort₀ hshort₁ b μ] at ht
  have hne₀ : (dilAcceptedBranch P sk₀.pk.sigPK).Nonempty := by
    rw [hpk₀]; exact dilAcceptedBranch_nonempty hP hshort₀
  have hne₁ : (dilAcceptedBranch P sk₁.pk.sigPK).Nonempty := by
    rw [hpk₁]; exact dilAcceptedBranch_nonempty hP hshort₁
  unfold dilSimComp at ht
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, eval_dilSimBranchComp P hne₀,
    eval_dilSimBranchComp P hne₁, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    PMF.mem_support_uniformOfFinset_iff, PMF.support_pure, Set.mem_singleton_iff] at ht
  obtain ⟨_, ⟨⟨c_s, z_s⟩, hmemS, rfl⟩, _, ⟨⟨c_v, z_v⟩, hmemV, rfl⟩, rfl⟩ := ht
  rw [mem_dilAcceptedBranch] at hmemS hmemV
  dsimp only at hmemS hmemV hlook ⊢
  unfold dilWSVerifyPub
  rw [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
  change ((memoize (fun _ => distHM)
    ⟨μ, MLDSA.highBitsVec P (MLDSA.verifierCommitment P sk₀.pk.sigPK z_s c_s.val),
      MLDSA.highBitsVec P (MLDSA.verifierCommitment P sk₁.pk.sigPK z_v c_v.val),
      (sk₀.pk, sk₁.pk)⟩ cache).bind fun x => PMF.pure _).map Prod.fst = PMF.pure true
  simp only [memoize, hlook, Pure.pure, PMF.pure_bind, PMF.map, Function.comp_def,
    hmemS.1, hmemV.1, decide_true, Bool.and_true]

/-- Concrete `PublicCoreScheme` instantiation for no-hint Dilithium (Section 3.2,
Algorithms 12–17), built directly on `Cslib.Crypto.MLDSA` carriers. -/
noncomputable def dilithiumPublicCore (P : MLDSA.Params) [NeZero P.q]
    [Nonempty (ChallengeSet P)]
    {EK DK Msg : Type} {M : ℕ} [NeZero M] (ι : ZMod M ≃ ChallengeSet P)
    (setup : PMF (DilPP P)) (encKeyGen : ProbComp (EK × DK)) (K : ℕ)
    (clashFallback : DilClashFallback P EK DK Msg M) :
    PublicCoreScheme (DilPP P) (MLDSA.PublicKey P) (MLDSA.SecretKey P) EK DK Msg
      (DilComm P) (DilCoreSig P)
      (Msg × (FullPK (MLDSA.PublicKey P) EK × FullPK (MLDSA.PublicKey P) EK) × DilCoreSig P)
      (Option (MLDSA.Signature P))
      (DilComm P ×
        (Msg × (FullPK (MLDSA.PublicKey P) EK × FullPK (MLDSA.PublicKey P) EK) × DilCoreSig P))
      (ChallengeSet P) (ZMod M) :=
  { setup := setup
    baseSig := dilBaseSig P
      (Msg × (FullPK (MLDSA.PublicKey P) EK × FullPK (MLDSA.PublicKey P) EK) × DilCoreSig P) K
    encKeyGen := encKeyGen
    distHM := ProbComp.uniform (ZMod M)
    distHDS := PMF.uniformOfFintype (ChallengeSet P)
    realCommit := fun b sk π _μ =>
      (dilWSignRealFresh P ι b sk π).map fun t => (t.comm0, t.comm1)
    realFreshGivenCommit := fun b sk π _μ w =>
      let p := dilWSignRealFresh P ι b sk π
      @dite (PMF (DilCoreSig P × ZMod M))
        (∃ t ∈ p.support, (t.comm0, t.comm1) = w) (Classical.propDecidable _)
        (fun h =>
          (p.filter {t | (t.comm0, t.comm1) = w} ⟨h.choose, h.choose_spec.2, h.choose_spec.1⟩).map
            fun t => (t.sig, t.digest))
        (fun _ => p.map fun t => (t.sig, t.digest))
    realClash := clashFallback
    sim := dilSimComp P ι
    wsVerifyPub := dilWSVerifyPub P ι
    encodeConfirmMsg := fun μ π σ => (μ, π, σ)
    encodeConfirmMsg_injective_msg := fun h => (Prod.mk.inj h).1 }

/-- The fresh-point law `realFresh` of `dilithiumPublicCore` recovers `dilWSignRealFresh`
identically (by `pmf_bind_condFiber`). -/
theorem dilithiumPublicCore_realFresh_eq (P : MLDSA.Params) [NeZero P.q]
    [Nonempty (ChallengeSet P)]
    {EK DK Msg : Type} {M : ℕ} [NeZero M] (ι : ZMod M ≃ ChallengeSet P)
    (setup : PMF (DilPP P)) (encKeyGen : ProbComp (EK × DK)) (K : ℕ)
    (clashFallback : DilClashFallback P EK DK Msg M) (b : Bool)
    (sk : FullSK (MLDSA.PublicKey P) (MLDSA.SecretKey P) EK DK)
    (π : FullPK (MLDSA.PublicKey P) EK × FullPK (MLDSA.PublicKey P) EK) (μ : Msg) :
    (dilithiumPublicCore P ι setup encKeyGen K clashFallback).realFresh b sk π μ =
      dilWSignRealFresh P ι b sk π := by
  classical
  rw [PublicCoreScheme.realFresh_eq_bind]
  dsimp only [dilithiumPublicCore]
  set p := dilWSignRealFresh P ι b sk π
  have hstep :
      (p.map fun t => (t.comm0, t.comm1)).bind (fun w =>
        (if h : ∃ t ∈ p.support, (t.comm0, t.comm1) = w then
          (p.filter {t | (t.comm0, t.comm1) = w} ⟨h.choose, h.choose_spec.2, h.choose_spec.1⟩).map
            fun t => (t.sig, t.digest)
        else
          p.map fun t => (t.sig, t.digest)).map fun (σ, g) => ⟨σ, w.1, w.2, g⟩) =
      (p.map fun t => (t.comm0, t.comm1)).bind (fun w =>
        if h : ∃ t ∈ p.support, (t.comm0, t.comm1) = w then
          p.filter {t | (t.comm0, t.comm1) = w} ⟨h.choose, h.choose_spec.2, h.choose_spec.1⟩
        else
          p) := by
    ext t
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun w => ?_
    by_cases h : ∃ t ∈ p.support, (t.comm0, t.comm1) = w
    · congr 1
      simp only [h, ↓reduceDIte, PMF.map_comp]
      rw [PMF.map_apply]
      by_cases hw : (t.comm0, t.comm1) = w
      · rw [tsum_eq_single t]
        · cases t; cases hw; simp
        · intro t' ht'
          by_cases ht'w : (t'.comm0, t'.comm1) = w
          · have hne : t ≠ ⟨t'.sig, w.1, w.2, t'.digest⟩ := fun hEq => by
              apply ht'
              cases t; cases t'; cases hw; cases ht'w
              simp only [CoreTranscript.mk.injEq] at hEq
              obtain ⟨rfl, _, _, rfl⟩ := hEq
              rfl
            simp [hne]
          · have h0 : p.filter {t | (t.comm0, t.comm1) = w}
                ⟨h.choose, h.choose_spec.2, h.choose_spec.1⟩ t' = 0 := by
              rw [PMF.filter_apply]
              simp [Set.indicator_of_notMem (show t' ∉ {x | (x.comm0, x.comm1) = w} from ht'w)]
            simp [h0]
      · have h0 : p.filter {t | (t.comm0, t.comm1) = w}
            ⟨h.choose, h.choose_spec.2, h.choose_spec.1⟩ t = 0 := by
          rw [PMF.filter_apply]
          simp [Set.indicator_of_notMem (show t ∉ {x | (x.comm0, x.comm1) = w} from hw)]
        rw [h0]
        refine tsum_eq_zero_iff.mpr fun t' => ?_
        have hne : t ≠ ⟨t'.sig, w.1, w.2, t'.digest⟩ := fun hEq =>
          hw (by rw [hEq])
        simp [hne]
    · have hw0 : (p.map fun t => (t.comm0, t.comm1)) w = 0 := by
        by_contra hne
        change (p.map fun t => (t.comm0, t.comm1)) w ≠ 0 at hne
        rw [← PMF.mem_support_iff, PMF.mem_support_map_iff] at hne
        exact h hne
      simp [hw0]
  exact hstep.trans (pmf_bind_condFiber p fun t => (t.comm0, t.comm1))

/-- **Lemma 2 packaged as `PublicCoreScheme.HasWitnessFreeSim 0`**: the no-hint Dilithium
public core satisfies `HasWitnessFreeSim 0` unconditionally for any valid parameters. -/
theorem dilithiumPublicCore_hasWitnessFreeSim (P : MLDSA.Params) [NeZero P.q]
    [Nonempty (ChallengeSet P)] (hP : DilithiumValid P)
    {EK DK Msg : Type} {M : ℕ} [NeZero M] (ι : ZMod M ≃ ChallengeSet P)
    (setup : PMF (DilPP P)) (encKeyGen : ProbComp (EK × DK)) (K : ℕ)
    (clashFallback : DilClashFallback P EK DK Msg M) :
    (dilithiumPublicCore P ι setup encKeyGen K clashFallback).HasWitnessFreeSim 0 := by
  refine ⟨fun pp _ kp₀ hkp₀ kp₁ hkp₁ b μ => ?_⟩
  rw [PublicCoreScheme.keyGen_eq_bind] at hkp₀ hkp₁
  simp only [dilithiumPublicCore, dilBaseSig, PMF.mem_support_bind_iff,
    PMF.mem_support_map_iff] at hkp₀ hkp₁
  obtain ⟨⟨spk₀, ssk₀⟩, hbase₀, ⟨ek₀, dk₀⟩, _, hEq₀⟩ := hkp₀
  obtain ⟨⟨spk₁, ssk₁⟩, hbase₁, ⟨ek₁, dk₁⟩, _, hEq₁⟩ := hkp₁
  obtain ⟨hpk₀, _, hshort₀⟩ := dilKeyGenComp_support pp hbase₀
  obtain ⟨hpk₁, _, hshort₁⟩ := dilKeyGenComp_support pp hbase₁
  subst hEq₀; subst hEq₁
  dsimp only
  rw [dilithiumPublicCore_realFresh_eq P, ← PublicCoreScheme.eval_sim]
  dsimp only [dilithiumPublicCore]
  rw [dil_perfect_naHVZK P hP ι (sk₀ := ⟨⟨spk₀, ek₀⟩, ssk₀, dk₀⟩)
    (sk₁ := ⟨⟨spk₁, ek₁⟩, ssk₁, dk₁⟩) hpk₀ hpk₁ hshort₀ hshort₁ b μ]
  exact CloseTo.refl _

/-- Monotonicity of `HasCommitmentMinEntropy`: if `α₀ ≤ α`, then `α` bits of commitment
min-entropy implies `α₀` bits of commitment min-entropy. -/
theorem PublicCoreScheme.HasCommitmentMinEntropy.mono
    {PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type}
    {S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest}
    {α₀ α : ℕ} (hle : α₀ ≤ α) (h : S.HasCommitmentMinEntropy α) :
    S.HasCommitmentMinEntropy α₀ :=
  ⟨fun pp hpp kp₀ hkp₀ kp₁ hkp₁ b μ w =>
    (h.bound pp hpp kp₀ hkp₀ kp₁ hkp₁ b μ w).trans
      (ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ (by norm_num) hle))⟩

/-! ### Table 1 parameter sets (ML-DSA-44 / 65 / 87) and Corollary 1 (`cor:concrete`) -/

/-- ML-DSA-44 (Dilithium2, Table 1) satisfies `DilithiumValid`. -/
theorem dilithiumValid_mldsa44 : DilithiumValid MLDSA.Params.mldsa44 :=
  ⟨MLDSA.Params.valid_mldsa44, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- ML-DSA-65 (Dilithium3, Table 1) satisfies `DilithiumValid`. -/
theorem dilithiumValid_mldsa65 : DilithiumValid MLDSA.Params.mldsa65 :=
  ⟨MLDSA.Params.valid_mldsa65, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- ML-DSA-87 (Dilithium5, Table 1) satisfies `DilithiumValid`. -/
theorem dilithiumValid_mldsa87 : DilithiumValid MLDSA.Params.mldsa87 :=
  ⟨MLDSA.Params.valid_mldsa87, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- Table 1 (ML-DSA-44): `(q - 1) / (2 γ₂) = 44` and per-polynomial high-bits support satisfies
`2 ^ 1397 ≤ 44 ^ 256` (hence `α ≥ 1397 ≥ 1024`). -/
theorem table1_mldsa44_entropy :
    (MLDSA.Params.mldsa44.q - 1) / (2 * MLDSA.Params.mldsa44.γ₂) = 44 ∧
    2 ^ 1397 ≤ ((MLDSA.Params.mldsa44.q - 1) / (2 * MLDSA.Params.mldsa44.γ₂)) ^
      MLDSA.Params.mldsa44.n ∧
    2 ^ 1024 ≤ ((MLDSA.Params.mldsa44.q - 1) / (2 * MLDSA.Params.mldsa44.γ₂)) ^
      MLDSA.Params.mldsa44.n := by
  have h1 : (MLDSA.Params.mldsa44.q - 1) / (2 * MLDSA.Params.mldsa44.γ₂) = 44 := by decide
  rw [h1]
  have h47 : 3 * 2 ^ 255 ≤ 44 ^ 47 := by norm_num
  have h21 : 3 * 2 ^ 113 ≤ 44 ^ 21 := by norm_num
  have hpow5 : (3 * 2 ^ 255) ^ 5 ≤ (44 ^ 47) ^ 5 := Nat.pow_le_pow_left h47 5
  have h2 : 2 ^ 1397 ≤ 44 ^ 256 := by
    have h1275 : 255 * 5 = 1275 := by norm_num
    calc 2 ^ 1397 = 2 ^ 9 * 2 ^ 1275 * 2 ^ 113 := by rw [← pow_add, ← pow_add]
      _ ≤ (3 ^ 5 * 3) * (2 ^ 1275 * 2 ^ 113) := by
          have h9 : 2 ^ 9 ≤ 3 ^ 5 * 3 := by norm_num
          rw [mul_assoc]
          exact Nat.mul_le_mul h9 (le_refl _)
      _ = (3 * 2 ^ 255) ^ 5 * (3 * 2 ^ 113) := by
          rw [mul_pow, ← pow_mul, h1275, mul_assoc, ← mul_assoc 3 (2 ^ 1275),
            mul_comm 3 (2 ^ 1275), mul_assoc, ← mul_assoc (3 ^ 5)]
      _ ≤ (44 ^ 47) ^ 5 * 44 ^ 21 := Nat.mul_le_mul hpow5 h21
      _ = 44 ^ 256 := by rw [← pow_mul, ← pow_add]
  have h3 : 2 ^ 1024 ≤ 2 ^ 1397 := pow_le_pow_right₀ (by decide) (by decide)
  exact ⟨rfl, h2, h3.trans h2⟩

/-- Table 1 (ML-DSA-65): `(q - 1) / (2 γ₂) = 16` and `16 ^ 256 = 2 ^ 1024` (`α ≥ 1024`). -/
theorem table1_mldsa65_entropy :
    (MLDSA.Params.mldsa65.q - 1) / (2 * MLDSA.Params.mldsa65.γ₂) = 16 ∧
    ((MLDSA.Params.mldsa65.q - 1) / (2 * MLDSA.Params.mldsa65.γ₂)) ^
      MLDSA.Params.mldsa65.n = 2 ^ 1024 := by
  have h1 : (MLDSA.Params.mldsa65.q - 1) / (2 * MLDSA.Params.mldsa65.γ₂) = 16 := by decide
  rw [h1]
  refine ⟨rfl, ?_⟩
  change 16 ^ 256 = 2 ^ 1024
  rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]

/-- Table 1 (ML-DSA-87): `(q - 1) / (2 γ₂) = 16` and `16 ^ 256 = 2 ^ 1024` (`α ≥ 1024`). -/
theorem table1_mldsa87_entropy :
    (MLDSA.Params.mldsa87.q - 1) / (2 * MLDSA.Params.mldsa87.γ₂) = 16 ∧
    ((MLDSA.Params.mldsa87.q - 1) / (2 * MLDSA.Params.mldsa87.γ₂)) ^
      MLDSA.Params.mldsa87.n = 2 ^ 1024 := by
  have h1 : (MLDSA.Params.mldsa87.q - 1) / (2 * MLDSA.Params.mldsa87.γ₂) = 16 := by decide
  rw [h1]
  refine ⟨rfl, ?_⟩
  change 16 ^ 256 = 2 ^ 1024
  rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]

/-- **Corollary 1 (`cor:concrete`, L672–679), Part 1 (Unforgeability)**:
Instantiated with no-hint Dilithium (`ε_zk = 0` by Lemma 2, and commitment min-entropy `α ≥ 1024`
by Assumption 1), for any adversary `A` making `qW` signing queries and `qHM` random-oracle
queries:
`Adv^{EUF-CMA-ic}_{WS}(A) ≤ Adv^{EUF-CMA}_{DS}(B) + qW * (qHM + qW) / 2^1024`. -/
theorem dilithium_concrete_unforge (P : MLDSA.Params) [NeZero P.q]
    [Nonempty (ChallengeSet P)] [DecidableEq (MLDSA.PublicKey P)] {m : ℕ}
    (hP : DilithiumValid P)
    {EK DK Msg : Type} [DecidableEq EK] [DecidableEq Msg]
    {M : ℕ} [NeZero M] (ι : ZMod M ≃ ChallengeSet P)
    (setup : PMF (DilPP P)) (encKeyGen : ProbComp (EK × DK)) (K : ℕ)
    (clashFallback : DilClashFallback P EK DK Msg M)
    (A : EufIcAdversary m (DilPP P) (FullPK (MLDSA.PublicKey P) EK)
      (FullSK (MLDSA.PublicKey P) (MLDSA.SecretKey P) EK DK) Msg (DilComm P) (DilCoreSig P)
      (Option (MLDSA.Signature P)) (ZMod M)
      (DilComm P ×
        (Msg × (FullPK (MLDSA.PublicKey P) EK × FullPK (MLDSA.PublicKey P) EK) × DilCoreSig P))
      (ChallengeSet P))
    (s v : Fin m) (hsv : s ≠ v) {α qW qC qHM : ℕ} (hα : 1024 ≤ α)
    (hEnt : (dilithiumPublicCore P ι setup encKeyGen K clashFallback).HasCommitmentMinEntropy α)
    (hA : A.QueryBounded qW qC qHM) :
    let S := dilithiumPublicCore P ι setup encKeyGen K clashFallback
    (eufCmaIcAdv S A s v : ℝ) ≤
      (baseEufCmaAdv S.setup S.baseSig S.distHDS (unforgeReduction S A s v) : ℝ) +
      ((qW * (qHM + qW) : ℕ) : ℝ) / (2 : ℝ) ^ 1024 := by
  have h1 := publicCore_eufCmaIc_le
    (dilithiumPublicCore P ι setup encKeyGen K clashFallback) A s v hsv
    (hEnt.mono hα) (dilithiumPublicCore_hasWitnessFreeSim P hP ι setup encKeyGen K clashFallback) hA
  simpa only [NNReal.coe_zero, mul_zero, add_zero] using h1

/-- **Corollary 1 (`cor:concrete`, L672–679), Part 2 (Withdrawability)**:
Instantiated with no-hint Dilithium (`ε_zk = 0` by Lemma 2, and commitment min-entropy `α ≥ 1024`
by Assumption 1), for any computationally unbounded adversary `A` making `qW = qW₁ + qW₂`
signing queries and `qHM = qHM₁ + qHM₂` random-oracle queries:
`Adv^{Withdraw}_{WS}(A) ≤ 1/2 + (qW + 1) * (qHM + qW + 1) / 2^1024`. -/
theorem dilithium_concrete_withdraw (P : MLDSA.Params) [NeZero P.q]
    [Nonempty (ChallengeSet P)] [DecidableEq (MLDSA.PublicKey P)]
    (hP : DilithiumValid P)
    {EK DK Aux Msg St : Type} [DecidableEq EK] [DecidableEq Msg]
    {M : ℕ} [NeZero M] (ι : ZMod M ≃ ChallengeSet P)
    (setup : PMF (DilPP P)) (encKeyGen : ProbComp (EK × DK)) (K : ℕ)
    (clashFallback : DilClashFallback P EK DK Msg M)
    (auxOf : (FullPK (MLDSA.PublicKey P) EK ×
        FullSK (MLDSA.PublicKey P) (MLDSA.SecretKey P) EK DK) →
      (FullPK (MLDSA.PublicKey P) EK ×
        FullSK (MLDSA.PublicKey P) (MLDSA.SecretKey P) EK DK) → Aux)
    (A : WithdrawAdversary (DilPP P) (FullPK (MLDSA.PublicKey P) EK) Aux Msg (DilComm P)
      (DilCoreSig P) (ZMod M) St)
    {α qW₁ qW₂ qHM₁ qHM₂ : ℕ} (hα : 1024 ≤ α)
    (hEnt : (dilithiumPublicCore P ι setup encKeyGen K clashFallback).HasCommitmentMinEntropy α)
    (hA : A.QueryBounded qW₁ qW₂ qHM₁ qHM₂) :
    let S := dilithiumPublicCore P ι setup encKeyGen K clashFallback
    let qW := qW₁ + qW₂
    let qHM := qHM₁ + qHM₂
    (withdrawAdv S auxOf A : ℝ) ≤
      1 / 2 + (((qW + 1) * (qHM + qW + 1) : ℕ) : ℝ) / (2 : ℝ) ^ 1024 := by
  have h1 := publicCore_withdraw_le
    (dilithiumPublicCore P ι setup encKeyGen K clashFallback) auxOf A
    (hEnt.mono hα) (dilithiumPublicCore_hasWitnessFreeSim P hP ι setup encKeyGen K clashFallback) hA
  simpa using h1

/-- **Fresh-challenge Corollary 1 (`ε_zk = 0` exact `1/2` bound)**: in the collision-free
fresh-challenge model `withdrawOverwriteAdv`, no-hint Dilithium achieves exact advantage `≤ 1/2`
even against an adversary holding `sk_v`. -/
theorem dilithium_concrete_withdraw_overwrite (P : MLDSA.Params) [NeZero P.q]
    [Nonempty (ChallengeSet P)] [DecidableEq (MLDSA.PublicKey P)]
    (hP : DilithiumValid P)
    {EK DK Aux Msg St : Type} [DecidableEq EK] [DecidableEq Msg]
    {M : ℕ} [NeZero M] (ι : ZMod M ≃ ChallengeSet P)
    (setup : PMF (DilPP P)) (encKeyGen : ProbComp (EK × DK)) (K : ℕ)
    (clashFallback : DilClashFallback P EK DK Msg M)
    (auxOf : (FullPK (MLDSA.PublicKey P) EK ×
        FullSK (MLDSA.PublicKey P) (MLDSA.SecretKey P) EK DK) →
      (FullPK (MLDSA.PublicKey P) EK ×
        FullSK (MLDSA.PublicKey P) (MLDSA.SecretKey P) EK DK) → Aux)
    (A : WithdrawAdversary (DilPP P) (FullPK (MLDSA.PublicKey P) EK) Aux Msg (DilComm P)
      (DilCoreSig P) (ZMod M) St)
    {qW₁ qW₂ qHM₁ qHM₂ : ℕ} (hA : A.QueryBounded qW₁ qW₂ qHM₁ qHM₂) :
    let S := dilithiumPublicCore P ι setup encKeyGen K clashFallback
    (withdrawOverwriteAdv S auxOf A : ℝ) ≤ 1 / 2 := by
  have h1 := publicCore_withdraw_overwrite_le
    (dilithiumPublicCore P ι setup encKeyGen K clashFallback) auxOf A
    (dilithiumPublicCore_hasWitnessFreeSim P hP ι setup encKeyGen K clashFallback) hA
  simpa using h1

end Papers.arxiv_2607_05831
