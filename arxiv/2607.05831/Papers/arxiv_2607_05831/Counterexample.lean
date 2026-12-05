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


public import Papers.arxiv_2607_05831.SDVSEuf

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample to Zero-Collision-Term Designated-Verifier Withdrawability (Proposition 1)

Proposition 1 (`prop:sdvs`, `main.tex` L739 & L764 of `arXiv:2607.05831`) asserts a
designated-verifier withdrawability bound of `1/2 + (qW + 1) * ε_zk = 1/2` with no `2^(-α)` term.
On valid no-hint Dilithium parameters (`ceParams`: `n = 1, q = 19, k = ℓ = 1, η = 1, γ₁ = 3,
γ₂ = 3, τ = 1, β = 1`, satisfying `DilithiumValid` and `ce_perfect_naHVZK` with `ε_zk = 0`):

1. `sdvs_dv_withdraw_zero_collision_counterexample`: literal Algorithm 16 (`alg:dil-wsign`) +
   Algorithm 20 (`sdvsEncryptCore`) yields exact `61/120 > 1/2` with `q_W = 0, q_{H_M} = 0` for
   every fixed RO `H`, every `E.Correct` PKE `E`, every PRG `G`, and every `BitEncoding`.
2. `dilithium_lazy_withdraw_counterexample`: directly on `withdrawAdv`, `cePublicCore`
   (`HasWitnessFreeSim 0`) admits a `QueryBounded 0 0 1 0` adversary winning with `41/80 > 1/2`.

## Main definitions

* `ceParams`, `ceSK₀`, `ceSK₁`, `ceEquiv`, `ceAlg14Sign`, `ceSDVSWithdrawGame`, `cePublicCore`,
  `ceLazyAdversary`.

## Main results

* `ceParams_valid`, `ce_perfect_naHVZK`, `sdvs_dv_withdraw_zero_collision_counterexample`,
  `dilithium_lazy_withdraw_counterexample`.
-/

public section

namespace Papers.arxiv_2607_05831

open Cslib Cslib.Crypto Cslib.Probability Cslib.RandomOracle
open scoped NNReal ENNReal

/-! ### Concrete valid no-hint Dilithium parameters and honest keys -/

/-- Minimal valid no-hint Dilithium parameter set (`n = 1, q = 19, k = 1, ℓ = 1, η = 1,
γ₁ = 3, γ₂ = 3, τ = 1, β = 1`). -/
abbrev ceParams : MLDSA.Params :=
  ⟨1, 19, 1, 1, 1, 3, 3, 1, 1⟩

/-- `ceParams` satisfies both `MLDSA.Params.Valid` and all `DilithiumValid` side conditions. -/
theorem ceParams_valid : DilithiumValid ceParams := by
  refine ⟨⟨by norm_num, by norm_num, ⟨3, by norm_num⟩, by norm_num, by norm_num⟩,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-- Public matrix `A = [5] ∈ R_{19}^{1 × 1}`. -/
@[expose] def ceA : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 19) :=
  fun _ _ _ => (5 : ZMod 19)

/-- Honest `η`-short signer secret key `sk₀` with `s₁ = 0, s₂ = 0` (`t₀ = 0`). -/
@[expose] def ceSK₀ : MLDSA.SecretKey ceParams where
  A := ceA
  s₁ := fun _ _ => 0
  s₂ := fun _ _ => 0

/-- Honest `η`-short verifier secret key `sk₁` with `s₁ = 1, s₂ = 1` (`t₁ = 6`). -/
@[expose] def ceSK₁ : MLDSA.SecretKey ceParams where
  A := ceA
  s₁ := fun _ _ => 1
  s₂ := fun _ _ => 1

/-- Public key `pk₀ = (A, t₀)` with `t₀ = 0`. -/
abbrev cePK₀ : MLDSA.PublicKey ceParams := ceSK₀.publicKey

/-- Public key `pk₁ = (A, t₁)` with `t₁ = 6`. -/
abbrev cePK₁ : MLDSA.PublicKey ceParams := ceSK₁.publicKey

/-- `ceSK₀` is `η`-short (`‖s₁‖_∞ = 0 ≤ 1`, `‖s₂‖_∞ = 0 ≤ 1`). -/
theorem ceSK₀_short : IsShortSecret ceParams ceSK₀ := by
  rw [isShortSecret_iff]
  refine ⟨fun i j => ?_, fun i j => ?_⟩ <;> fin_cases i <;> fin_cases j <;> decide

/-- `ceSK₁` is `η`-short (`‖s₁‖_∞ = 1 ≤ 1`, `‖s₂‖_∞ = 1 ≤ 1`). -/
theorem ceSK₁_short : IsShortSecret ceParams ceSK₁ := by
  rw [isShortSecret_iff]
  refine ⟨fun i j => ?_, fun i j => ?_⟩ <;> fin_cases i <;> fin_cases j <;> decide

/-- Helper: `c = +1` lies in `ChallengeSet ceParams`. -/
@[expose] def ceCPlus : ChallengeSet ceParams :=
  ⟨fun _ => (1 : ZMod 19), by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i; decide
    · decide⟩

/-- Helper: `c = -1` lies in `ChallengeSet ceParams`. -/
@[expose] def ceCMinus : ChallengeSet ceParams :=
  ⟨fun _ => (-1 : ZMod 19), by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i; decide
    · decide⟩

/-- Explicit bijection `ι : ZMod 2 ≃ ChallengeSet ceParams` (`0 ↦ +1`, `1 ↦ -1`). -/
@[expose] def ceEquiv : ZMod 2 ≃ ChallengeSet ceParams where
  toFun z := if z = 0 then ceCPlus else ceCMinus
  invFun c := if c.val 0 = 1 then 0 else 1
  left_inv z := by revert z; decide
  right_inv c := by
    rcases c with ⟨v, hv⟩
    apply ChallengeSet.ext
    funext i
    fin_cases i
    have h1 := hv.1 0
    have h2 := hv.2
    have hne : v 0 ≠ 0 := by
      intro h0
      have : (Finset.univ.filter fun j : Fin 1 => v j ≠ 0) = ∅ := by
        ext j; fin_cases j; simp [h0]
      simp [this] at h2
    have hcases : v 0 = 1 ∨ v 0 = -1 := by
      revert h1 hne
      generalize v 0 = x
      revert x; decide
    rcases hcases with h | h
    · simp only [h, ↓reduceIte, ceCPlus]
      exact h.symm
    · have hne1 : (-1 : ZMod 19) ≠ 1 := by decide
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [h, hne1, h10, ↓reduceIte, ceCMinus]
      exact h.symm

/-- Every challenge in `ChallengeSet ceParams` is either `ceCPlus` (`+1`) or `ceCMinus` (`-1`). -/
private theorem ceChallenge_cases (c : ChallengeSet ceParams) :
    c = ceCPlus ∨ c = ceCMinus := by
  have hinv : ceEquiv (ceEquiv.symm c) = c := ceEquiv.apply_symm_apply c
  have hu : ceEquiv.symm c = 0 ∨ ceEquiv.symm c = 1 := by
    generalize ceEquiv.symm c = u; revert u; decide
  rcases hu with h | h
  · left; rw [← hinv, h]; rfl
  · right; rw [← hinv, h]; rfl

/-- `ChallengeSet ceParams` is nonempty (witnessed by `ceCPlus`). -/
theorem ceChallengeSet_nonempty : Nonempty (ChallengeSet ceParams) := ⟨ceCPlus⟩

/-- **Standing-hypothesis verification (Lemma 2)**: the concrete pair `(ceSK₀, ceSK₁)` satisfies
exact perfect naHVZK (`ε_zk = 0`) under Lemma 2 (`dil_perfect_naHVZK`). -/
theorem ce_perfect_naHVZK {EK DK Msg : Type} (ek₀ ek₁ : EK) (dk₀ dk₁ : DK)
    (b : Bool) (μ : Msg) :
    let _ : Nonempty (ChallengeSet ceParams) := ceChallengeSet_nonempty
    let sk₀ : FullSK (MLDSA.PublicKey ceParams) (MLDSA.SecretKey ceParams) EK DK :=
      ⟨⟨cePK₀, ek₀⟩, ceSK₀, dk₀⟩
    let sk₁ : FullSK (MLDSA.PublicKey ceParams) (MLDSA.SecretKey ceParams) EK DK :=
      ⟨⟨cePK₁, ek₁⟩, ceSK₁, dk₁⟩
    dilWSignRealFresh ceParams ceEquiv b (if b then sk₁ else sk₀) (sk₀.pk, sk₁.pk) =
      ProbComp.eval (dilSimComp ceParams ceEquiv (sk₀.pk, sk₁.pk) μ) :=
  let _ : Nonempty (ChallengeSet ceParams) := ceChallengeSet_nonempty
  dil_perfect_naHVZK ceParams ceParams_valid ceEquiv (sk₀ := ⟨⟨cePK₀, ek₀⟩, ceSK₀, dk₀⟩)
    (sk₁ := ⟨⟨cePK₁, ek₁⟩, ceSK₁, dk₁⟩) rfl rfl ceSK₀_short ceSK₁_short b μ

/-! ### Exact finite enumeration of `maskBox` and `dilAcceptedBranch` for `ceParams` -/

/-- Helper embedding a scalar `a : ZMod 19` into `Fin 1 → Fin 1 → ZMod 19`. -/
@[expose] def ceVec (a : ZMod 19) : Fin 1 → Fin 1 → ZMod 19 := fun _ _ => a

/-- Evaluation of `ceVec`. -/
theorem ceVec_apply (a : ZMod 19) (i j : Fin 1) : ceVec a i j = a := rfl

/-- Helper embedding a scalar `w : ℤ` into `DilComm ceParams`. -/
@[expose] def ceComm (w : ℤ) : DilComm ceParams := fun _ _ => w

/-- Every `v : Fin 1 → Fin 1 → ZMod 19` equals `ceVec (v 0 0)`. -/
private theorem ceVec_eta (v : Fin 1 → Fin 1 → ZMod 19) : v = ceVec (v 0 0) := by
  funext i j; fin_cases i; fin_cases j; rfl

/-- Explicit 5-element list of masks in `maskBox ceParams = {-2, -1, 0, 1, 2}`. -/
private theorem maskBox_ceParams_eq :
    maskBox ceParams =
      {ceVec (-2), ceVec (-1), ceVec 0, ceVec 1, ceVec 2} := by
  ext v
  rw [ceVec_eta v, mem_maskBox_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hiff : (∀ (i j : Fin 1), |(ceVec (v 0 0) i j).valMinAbs| ≤ ((3 - 1 : ℕ) : ℤ)) ↔
      |(v 0 0).valMinAbs| ≤ 2 := by
    constructor
    · intro h; simpa [ceVec] using h 0 0
    · intro h i j; fin_cases i; fin_cases j; simpa [ceVec] using h
  have hvec : ∀ a : ZMod 19, ceVec (v 0 0) = ceVec a ↔ v 0 0 = a := fun a =>
    ⟨fun h => congrFun (congrFun h 0) 0, fun h => by rw [h]⟩
  rw [hiff, hvec, hvec, hvec, hvec, hvec]
  generalize v 0 0 = x
  revert x; decide

/-- Explicit 4-element enumeration of `dilAcceptedBranch ceParams cePK₀`. -/
private theorem dilAcceptedBranch_cePK₀_eq :
    dilAcceptedBranch ceParams cePK₀ =
      {(ceCPlus, ceVec 0), (ceCPlus, ceVec 1), (ceCMinus, ceVec 0), (ceCMinus, ceVec 1)} := by
  ext ⟨c, z⟩
  rw [mem_dilAcceptedBranch, ceVec_eta z]
  have hEq : ∀ (c₀ : ChallengeSet ceParams) (a : ZMod 19),
      (c, ceVec (z 0 0)) = (c₀, ceVec a) ↔ c = c₀ ∧ z 0 0 = a := fun c₀ a => by
    simp only [Prod.mk.injEq]
    exact and_congr_right fun _ =>
      ⟨fun h => congrFun (congrFun h 0) 0, fun h => by rw [h]⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, hEq]
  rcases ceChallenge_cases c with rfl | rfl <;>
    · generalize z 0 0 = x; revert x; decide

/-- Explicit 5-element enumeration of `dilAcceptedBranch ceParams cePK₁`. -/
private theorem dilAcceptedBranch_cePK₁_eq :
    dilAcceptedBranch ceParams cePK₁ =
      {(ceCPlus, ceVec 0), (ceCPlus, ceVec 1),
       (ceCMinus, ceVec (-1)), (ceCMinus, ceVec 0), (ceCMinus, ceVec 1)} := by
  ext ⟨c, z⟩
  rw [mem_dilAcceptedBranch, ceVec_eta z]
  have hEq : ∀ (c₀ : ChallengeSet ceParams) (a : ZMod 19),
      (c, ceVec (z 0 0)) = (c₀, ceVec a) ↔ c = c₀ ∧ z 0 0 = a := fun c₀ a => by
    simp only [Prod.mk.injEq]
    exact and_congr_right fun _ =>
      ⟨fun h => congrFun (congrFun h 0) 0, fun h => by rw [h]⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, hEq]
  rcases ceChallenge_cases c with rfl | rfl <;>
    · generalize z 0 0 = x; revert x; decide

/-- Cardinality of `dilAcceptedBranch ceParams cePK₀` is `4`. -/
private theorem card_dilAcceptedBranch_cePK₀ :
    (dilAcceptedBranch ceParams cePK₀).card = 4 := by
  rw [dilAcceptedBranch_cePK₀_eq]
  decide

/-- Cardinality of `dilAcceptedBranch ceParams cePK₁` is `5`. -/
private theorem card_dilAcceptedBranch_cePK₁ :
    (dilAcceptedBranch ceParams cePK₁).card = 5 := by
  rw [dilAcceptedBranch_cePK₁_eq]
  decide

/-- Explicit 4-term expansion of a sum over `dilAcceptedBranch ceParams cePK₀`. -/
private theorem sum_dilAcceptedBranch_cePK₀
    (f : ChallengeSet ceParams × (Fin 1 → Fin 1 → ZMod 19) → ℝ≥0∞) :
    ∑ p ∈ dilAcceptedBranch ceParams cePK₀, f p =
      f (ceCPlus, ceVec 0) + f (ceCPlus, ceVec 1) +
      f (ceCMinus, ceVec 0) + f (ceCMinus, ceVec 1) := by
  rw [dilAcceptedBranch_cePK₀_eq]
  have h1 : (ceCPlus, ceVec 0) ∉ ({(ceCPlus, ceVec 1), (ceCMinus, ceVec 0),
      (ceCMinus, ceVec 1)} : Finset (ChallengeSet ceParams × (Fin 1 → Fin 1 → ZMod 19))) := by
    decide
  have h2 : (ceCPlus, ceVec 1) ∉ ({(ceCMinus, ceVec 0), (ceCMinus, ceVec 1)} :
      Finset (ChallengeSet ceParams × (Fin 1 → Fin 1 → ZMod 19))) := by decide
  have h3 : (ceCMinus, ceVec 0) ∉ ({(ceCMinus, ceVec 1)} :
      Finset (ChallengeSet ceParams × (Fin 1 → Fin 1 → ZMod 19))) := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
  ac_rfl

/-- Explicit 5-term expansion of a sum over `dilAcceptedBranch ceParams cePK₁`. -/
private theorem sum_dilAcceptedBranch_cePK₁
    (f : ChallengeSet ceParams × (Fin 1 → Fin 1 → ZMod 19) → ℝ≥0∞) :
    ∑ p ∈ dilAcceptedBranch ceParams cePK₁, f p =
      f (ceCPlus, ceVec 0) + f (ceCPlus, ceVec 1) + f (ceCMinus, ceVec (-1)) +
      f (ceCMinus, ceVec 0) + f (ceCMinus, ceVec 1) := by
  rw [dilAcceptedBranch_cePK₁_eq]
  have h1 : (ceCPlus, ceVec 0) ∉ ({(ceCPlus, ceVec 1), (ceCMinus, ceVec (-1)),
      (ceCMinus, ceVec 0), (ceCMinus, ceVec 1)} :
      Finset (ChallengeSet ceParams × (Fin 1 → Fin 1 → ZMod 19))) := by decide
  have h2 : (ceCPlus, ceVec 1) ∉ ({(ceCMinus, ceVec (-1)), (ceCMinus, ceVec 0),
      (ceCMinus, ceVec 1)} : Finset (ChallengeSet ceParams × (Fin 1 → Fin 1 → ZMod 19))) := by
    decide
  have h3 : (ceCMinus, ceVec (-1)) ∉ ({(ceCMinus, ceVec 0), (ceCMinus, ceVec 1)} :
      Finset (ChallengeSet ceParams × (Fin 1 → Fin 1 → ZMod 19))) := by decide
  have h4 : (ceCMinus, ceVec 0) ∉ ({(ceCMinus, ceVec 1)} :
      Finset (ChallengeSet ceParams × (Fin 1 → Fin 1 → ZMod 19))) := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_singleton]
  ac_rfl

/-- Cardinality of `maskBox ceParams` is `5`. -/
private theorem card_maskBox_ceParams : (maskBox ceParams).card = 5 := by
  rw [maskBox_ceParams_eq]
  decide

/-! ### Literal Algorithm 14 (`alg:dil-wsign`) with fixed/honest random oracle `H` -/

/-- Pure deterministic body of one Algorithm 14 real-branch attempt on mask `y` given oracle
digest `g : ZMod 2` and simulated-branch challenge `c_other`. -/
private def ceAlg14Step (sk : MLDSA.SecretKey ceParams)
    (c_other : ChallengeSet ceParams) (y : Fin 1 → Fin 1 → ZMod 19) (g : ZMod 2) :
    Option (ChallengeSet ceParams × (Fin 1 → Fin 1 → ZMod 19) × DilComm ceParams) :=
  let w := moduleSISMap sk.A y
  let w₁ := MLDSA.highBitsVec ceParams w
  let c := ceEquiv (g - ceEquiv.symm c_other)
  let z := y + fun j => negacyclicMul c.val (sk.s₁ j)
  let w' := w - fun i => negacyclicMul c.val (sk.s₂ i)
  if MLDSA.ResponseShort ceParams z ∧ MLDSA.LowBitsShort ceParams w' then
    some (c, z, w₁)
  else
    none

/-- One attempt of Algorithm 14's inner real-branch repeat loop (`alg:dil-wsign`, L5–12) against
a fixed honest random oracle `H : DilComm ceParams × DilComm ceParams → ZMod 2`:
samples `y ← maskBox ceParams`, computes `w = A y`, `w₁ = HighBits(w)`, evaluates
`g = H(w_s, w_v)`, sets `c = ι(g - ι⁻¹(c_other))`, `z = y + c s₁`, and accepts iff
`ResponseShort z ∧ LowBitsShort (w - c s₂)`. -/
noncomputable def ceAlg14RealAttempt (sk : MLDSA.SecretKey ceParams)
    (H : DilComm ceParams × DilComm ceParams → ZMod 2) (b : Bool)
    (c_other : ChallengeSet ceParams) (w_other : DilComm ceParams) :
    PMF (Option (ChallengeSet ceParams × (Fin 1 → Fin 1 → ZMod 19) × DilComm ceParams)) :=
  (PMF.uniformOfFinset (maskBox ceParams) (shortBoxFinset_nonempty ceParams 1 2)).map fun y =>
    let w₁ := MLDSA.highBitsVec ceParams (moduleSISMap sk.A y)
    let g := H (if b then (w_other, w₁) else (w₁, w_other))
    ceAlg14Step sk c_other y g

/-- For `sk ∈ {ceSK₀, ceSK₁}`, any oracle `H`, and any simulated branch `(c_other, w_other)`,
the zero mask `y = 0` always accepts in `ceAlg14RealAttempt`. -/
private theorem ceAlg14RealAttempt_has_some {sk : MLDSA.SecretKey ceParams}
    (hsk : sk = ceSK₀ ∨ sk = ceSK₁)
    (H : DilComm ceParams × DilComm ceParams → ZMod 2) (b : Bool)
    (c_other : ChallengeSet ceParams) (w_other : DilComm ceParams) :
    ∃ a, some a ∈ (ceAlg14RealAttempt sk H b c_other w_other).support := by
  let w₁ := MLDSA.highBitsVec ceParams (moduleSISMap sk.A (ceVec 0))
  let g := H (if b then (w_other, w₁) else (w₁, w_other))
  have hsome : (ceAlg14Step sk c_other (ceVec 0) g).isSome = true := by
    have hstep : ∀ (c₀ : ChallengeSet ceParams), c₀ = ceCPlus ∨ c₀ = ceCMinus →
        ∀ (u : ZMod 2), (ceAlg14Step sk c₀ (ceVec 0) u).isSome = true := by
      intro c₀ hc₀ u
      rcases hsk with rfl | rfl <;> rcases hc₀ with rfl | rfl <;> (revert u; decide)
    exact hstep c_other (ceChallenge_cases c_other) g
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨a, ?_⟩
  rw [ceAlg14RealAttempt, PMF.mem_support_map_iff]
  refine ⟨ceVec 0, ?_, ha⟩
  rw [PMF.mem_support_uniformOfFinset_iff, maskBox_ceParams_eq]; simp

private theorem ceAlg14RealAttempt_has_some_sk₀
    (H : DilComm ceParams × DilComm ceParams → ZMod 2) (b : Bool)
    (c_other : ChallengeSet ceParams) (w_other : DilComm ceParams) :
    ∃ a, some a ∈ (ceAlg14RealAttempt ceSK₀ H b c_other w_other).support :=
  ceAlg14RealAttempt_has_some (Or.inl rfl) H b c_other w_other

private theorem ceAlg14RealAttempt_has_some_sk₁
    (H : DilComm ceParams × DilComm ceParams → ZMod 2) (b : Bool)
    (c_other : ChallengeSet ceParams) (w_other : DilComm ceParams) :
    ∃ a, some a ∈ (ceAlg14RealAttempt ceSK₁ H b c_other w_other).support :=
  ceAlg14RealAttempt_has_some (Or.inr rfl) H b c_other w_other

/-- Literal Algorithm 14 (`alg:dil-wsign`) signing distribution against an honest fixed random
oracle `H : DilComm ceParams × DilComm ceParams → ZMod 2` (equivalent to lazy ROM across
rejection-loop retries on a single signature):
- `b = false` (signer `ceSK₀`): draws simulated verifier branch from `dilAcceptedBranch cePK₁`
  and runs the repeat-until-accept real signer loop `condAccept (ceAlg14RealAttempt ceSK₀ H ...)`;
- `b = true` (verifier `ceSK₁`): symmetric (`Remark rem:sym`). -/
noncomputable def ceAlg14Sign (H : DilComm ceParams × DilComm ceParams → ZMod 2) (b : Bool) :
    PMF (DilCoreSig ceParams) :=
  if b then
    (PMF.uniformOfFinset (dilAcceptedBranch ceParams cePK₀)
      (dilAcceptedBranch_nonempty ceParams_valid ceSK₀_short)).bind fun (c_s, z_s) =>
      let w_s := MLDSA.highBitsVec ceParams (MLDSA.verifierCommitment ceParams cePK₀ z_s c_s.val)
      (condAccept (ceAlg14RealAttempt ceSK₁ H true c_s w_s)
        (ceAlg14RealAttempt_has_some_sk₁ H true c_s w_s)).map fun (c_v, z_v, _) =>
        ⟨c_s, c_v, z_s, z_v⟩
  else
    (PMF.uniformOfFinset (dilAcceptedBranch ceParams cePK₁)
      (dilAcceptedBranch_nonempty ceParams_valid ceSK₁_short)).bind fun (c_v, z_v) =>
      let w_v := MLDSA.highBitsVec ceParams (MLDSA.verifierCommitment ceParams cePK₁ z_v c_v.val)
      (condAccept (ceAlg14RealAttempt ceSK₀ H false c_v w_v)
        (ceAlg14RealAttempt_has_some_sk₀ H false c_v w_v)).map fun (c_s, z_s, _) =>
        ⟨c_s, c_v, z_s, z_v⟩

/-- Publicly computable distinguisher predicate on a core signature `ρ`: recomputes `(w_s, w_v)`
from `(cePK₀, cePK₁, ρ)` and tests `(w_s, w_v) = (1, 1)`. -/
@[expose] def ceIsTargetComm (ρ : DilCoreSig ceParams) : Bool :=
  let w_s := MLDSA.highBitsVec ceParams (MLDSA.verifierCommitment ceParams cePK₀ ρ.z_s ρ.c_s.val)
  let w_v := MLDSA.highBitsVec ceParams (MLDSA.verifierCommitment ceParams cePK₁ ρ.z_v ρ.c_v.val)
  decide (w_s 0 0 = 1 ∧ w_v 0 0 = 1)

/-- Generic finite-set evaluation helper for `condAccept` applied to `PMF.uniformOfFinset`. -/
private theorem condAccept_uniformOfFinset_map_pred {α β : Type}
    (S : Finset α) (hS : S.Nonempty) (f : α → Option β)
    (hhas : ∃ b, some b ∈ ((PMF.uniformOfFinset S hS).map f).support)
    (P : β → Bool) :
    ((condAccept ((PMF.uniformOfFinset S hS).map f) hhas).map P) true =
      ((S.filter fun a => (f a).elim false P = true).card : ℝ≥0∞) /
      ((S.filter fun a => (f a).isSome).card : ℝ≥0∞) := by
  let p := (PMF.uniformOfFinset S hS).map f
  have hS0 : (S.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS)
  have hStop : (S.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hmass : p.toOuterMeasure {o | o.isSome} =
      ((S.filter fun a => (f a).isSome).card : ℝ≥0∞) / (S.card : ℝ≥0∞) := by
    classical
    rw [PMF.toOuterMeasure_apply]
    have hswap :
        ∑' o : Option β, Set.indicator {o | o.isSome} p o =
        ∑' a : α, (PMF.uniformOfFinset S hS) a * if (f a).isSome then 1 else 0 := by
      calc ∑' o : Option β, Set.indicator {o | o.isSome} p o
          = ∑' o : Option β, ∑' a : α,
              if o.isSome ∧ o = f a then (PMF.uniformOfFinset S hS) a else 0 := by
            refine tsum_congr fun o => ?_
            by_cases ho : o.isSome
            · rw [Set.indicator_of_mem ho]
              simp only [p, PMF.map_apply]
              refine tsum_congr fun a => ?_
              by_cases hfa : o = f a
              · subst hfa; simp [ho]
              · simp [hfa]
            · rw [Set.indicator_of_notMem ho]
              symm
              exact tsum_eq_zero_iff.mpr fun a => by simp [ho]
        _ = ∑' a : α, ∑' o : Option β,
              if o.isSome ∧ o = f a then (PMF.uniformOfFinset S hS) a else 0 := tsum_comm
        _ = ∑' a : α, (PMF.uniformOfFinset S hS) a * if (f a).isSome then 1 else 0 := by
            refine tsum_congr fun a => ?_
            rw [tsum_eq_single (f a)]
            · by_cases hfa : (f a).isSome <;> simp [hfa]
            · intro o ho; simp [ho]
    rw [hswap, tsum_eq_sum (s := S) (fun a ha => by simp [PMF.uniformOfFinset_apply, ha])]
    calc ∑ a ∈ S, (PMF.uniformOfFinset S hS) a * (if (f a).isSome then 1 else 0)
        = ∑ a ∈ S.filter (fun a => (f a).isSome), (S.card : ℝ≥0∞)⁻¹ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun a ha => ?_
          simp [PMF.uniformOfFinset_apply, ha]
      _ = ((S.filter fun a => (f a).isSome).card : ℝ≥0∞) / (S.card : ℝ≥0∞) := by
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hnum :
      ((condAccept p hhas).map P) true =
        (((S.filter fun a => (f a).elim false P = true).card : ℝ≥0∞) / (S.card : ℝ≥0∞)) /
        p.toOuterMeasure {o | o.isSome} := by
    classical
    rw [PMF.map_apply]
    simp only [condAccept_apply, div_eq_mul_inv]
    calc (∑' b : β, if true = P b then p (some b) * (p.toOuterMeasure {o | o.isSome})⁻¹ else 0)
        = (∑' b : β, if P b = true then p (some b) else 0) *
            (p.toOuterMeasure {o | o.isSome})⁻¹ := by
          rw [← ENNReal.tsum_mul_right]
          refine tsum_congr fun b => ?_
          cases P b <;> simp
      _ = (((S.filter fun a => (f a).elim false P = true).card : ℝ≥0∞) /
            (S.card : ℝ≥0∞)) * (p.toOuterMeasure {o | o.isSome})⁻¹ := by
          congr 1
          calc (∑' b : β, if P b = true then p (some b) else 0)
              = ∑' b : β, ∑' a : α,
                  if P b = true ∧ some b = f a then (PMF.uniformOfFinset S hS) a else 0 := by
                refine tsum_congr fun b => ?_
                by_cases hPb : P b = true
                · simp only [hPb, ↓reduceIte, p, PMF.map_apply, true_and]
                  refine tsum_congr fun a => ?_
                  by_cases hfa : some b = f a <;> simp [hfa]
                · simp only [hPb]
                  symm; exact tsum_eq_zero_iff.mpr fun _ => by simp
            _ = ∑' a : α, ∑' b : β,
                  if P b = true ∧ some b = f a then (PMF.uniformOfFinset S hS) a else 0 :=
                tsum_comm
            _ = ∑' a : α, if (f a).elim false P = true then
                  (PMF.uniformOfFinset S hS) a else 0 := by
                refine tsum_congr fun a => ?_
                cases hfa : f a with
                | none =>
                  simp only [Option.elim_none, Bool.false_eq_true, ↓reduceIte]
                  exact tsum_eq_zero_iff.mpr fun _ => by simp
                | some b₀ =>
                  rw [tsum_eq_single b₀]
                  · by_cases hP : P b₀ = true <;> simp [hP]
                  · intro b hb; simp [hb]
            _ = ∑ a ∈ S, if (f a).elim false P = true then (PMF.uniformOfFinset S hS) a else 0 := by
                rw [tsum_eq_sum (s := S) (fun a ha => by simp [PMF.uniformOfFinset_apply, ha])]
            _ = ∑ a ∈ S.filter (fun a => (f a).elim false P = true), (S.card : ℝ≥0∞)⁻¹ := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun a ha => ?_
                simp [PMF.uniformOfFinset_apply, ha]
            _ = ((S.filter fun a => (f a).elim false P = true).card : ℝ≥0∞) / (S.card : ℝ≥0∞) := by
                rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hnum, hmass]
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.mpr hS0)) (Or.inl (ENNReal.natCast_ne_top _)),
    inv_inv]
  rw [mul_assoc, ← mul_assoc (S.card : ℝ≥0∞)⁻¹, mul_comm (S.card : ℝ≥0∞)⁻¹ _]
  rw [mul_assoc, ENNReal.inv_mul_cancel hS0 hStop, mul_one]

private theorem uniformOfFinset_cePK₀ {h : (dilAcceptedBranch ceParams cePK₀).Nonempty}
    {p : ChallengeSet ceParams × (Fin 1 → Fin 1 → ZMod 19)}
    (hp : p ∈ dilAcceptedBranch ceParams cePK₀) :
    PMF.uniformOfFinset (dilAcceptedBranch ceParams cePK₀) h p = (4 : ℝ≥0∞)⁻¹ := by
  rw [PMF.uniformOfFinset_apply, card_dilAcceptedBranch_cePK₀]
  simp [hp]

private theorem uniformOfFinset_cePK₁ {h : (dilAcceptedBranch ceParams cePK₁).Nonempty}
    {p : ChallengeSet ceParams × (Fin 1 → Fin 1 → ZMod 19)}
    (hp : p ∈ dilAcceptedBranch ceParams cePK₁) :
    PMF.uniformOfFinset (dilAcceptedBranch ceParams cePK₁) h p = (5 : ℝ≥0∞)⁻¹ := by
  rw [PMF.uniformOfFinset_apply, card_dilAcceptedBranch_cePK₁]
  simp [hp]

/-- For `b = false` (`sk₀`), the probability of `(w_s, w_v) = (1, 1)` under literal Algorithm 14
is **identically `1 / 10`** for EVERY fixed random oracle `H`. -/
theorem ceAlg14Sign_false_target (H : DilComm ceParams × DilComm ceParams → ZMod 2) :
    ((ceAlg14Sign H false).map ceIsTargetComm) true = (1 : ℝ≥0∞) / 10 := by
  unfold ceAlg14Sign
  simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_bind, PMF.bind_apply]
  rw [tsum_eq_sum (s := dilAcceptedBranch ceParams cePK₁)
    (fun x hx => by simp [PMF.uniformOfFinset_apply, hx])]
  rw [Finset.sum_congr rfl fun p hp => by rw [uniformOfFinset_cePK₁ hp]]
  rw [sum_dilAcceptedBranch_cePK₁]
  have hinner_other : ∀ p ∈ ({(ceCPlus, ceVec 0), (ceCPlus, ceVec 1),
      (ceCMinus, ceVec (-1)), (ceCMinus, ceVec 1)} :
      Finset (ChallengeSet ceParams × (Fin 1 → Fin 1 → ZMod 19))),
      (PMF.map ceIsTargetComm
        (PMF.map (fun x => (⟨x.1, p.1, x.2.1, p.2⟩ : DilCoreSig ceParams))
          (condAccept (ceAlg14RealAttempt ceSK₀ H false p.1
              (MLDSA.highBitsVec ceParams (MLDSA.verifierCommitment ceParams cePK₁ p.2 p.1.val)))
            (ceAlg14RealAttempt_has_some_sk₀ H false p.1 _)))) true = 0 := by
    intro p hp
    have hwv : (MLDSA.highBitsVec ceParams
        (MLDSA.verifierCommitment ceParams cePK₁ p.2 p.1.val)) 0 0 ≠ 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> decide
    rw [PMF.map_comp, PMF.map_apply]
    exact tsum_eq_zero_iff.mpr fun x => by simp [ceIsTargetComm, hwv]
  have hinner_hit :
      (PMF.map ceIsTargetComm
        (PMF.map (fun x => (⟨x.1, ceCMinus, x.2.1, ceVec 0⟩ : DilCoreSig ceParams))
          (condAccept (ceAlg14RealAttempt ceSK₀ H false ceCMinus
              (MLDSA.highBitsVec ceParams
                (MLDSA.verifierCommitment ceParams cePK₁ (ceVec 0) ceCMinus.val)))
            (ceAlg14RealAttempt_has_some_sk₀ H false ceCMinus _)))) true = (1 : ℝ≥0∞) / 2 := by
    rw [PMF.map_comp]
    let w_v := MLDSA.highBitsVec ceParams
      (MLDSA.verifierCommitment ceParams cePK₁ (ceVec 0) ceCMinus.val)
    have hcond := condAccept_uniformOfFinset_map_pred (maskBox ceParams)
      (shortBoxFinset_nonempty ceParams 1 2)
      (fun y => ceAlg14Step ceSK₀ ceCMinus y
        (H (MLDSA.highBitsVec ceParams (moduleSISMap ceSK₀.A y), w_v)))
      (ceAlg14RealAttempt_has_some_sk₀ H false ceCMinus w_v)
      (fun x => ceIsTargetComm ⟨x.1, ceCMinus, x.2.1, ceVec 0⟩)
    change ((condAccept ((PMF.uniformOfFinset (maskBox ceParams) _).map fun y =>
        ceAlg14Step ceSK₀ ceCMinus y
          (H (MLDSA.highBitsVec ceParams (moduleSISMap ceSK₀.A y), w_v)))
      (ceAlg14RealAttempt_has_some_sk₀ H false ceCMinus w_v)).map
        fun x => ceIsTargetComm ⟨x.1, ceCMinus, x.2.1, ceVec 0⟩) true = _
    rw [hcond, maskBox_ceParams_eq]
    have hnum_card :
        (({ceVec (-2), ceVec (-1), ceVec 0, ceVec 1, ceVec 2} :
            Finset (Fin ceParams.ℓ → Fin ceParams.n → ZMod ceParams.q)).filter fun a =>
          (ceAlg14Step ceSK₀ ceCMinus a
              (H (MLDSA.highBitsVec ceParams (moduleSISMap ceSK₀.A a), w_v))).elim false
            (fun x => ceIsTargetComm ⟨x.1, ceCMinus, x.2.1, ceVec 0⟩) = true) = {ceVec 1} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, hok⟩
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · revert hok
          generalize H (MLDSA.highBitsVec ceParams (moduleSISMap ceSK₀.A (ceVec (-2))), w_v) = g
          revert g; decide
        · revert hok
          generalize H (MLDSA.highBitsVec ceParams (moduleSISMap ceSK₀.A (ceVec (-1))), w_v) = g
          revert g; decide
        · revert hok
          generalize H (MLDSA.highBitsVec ceParams (moduleSISMap ceSK₀.A (ceVec 0)), w_v) = g
          revert g; decide
        · rfl
        · revert hok
          generalize H (MLDSA.highBitsVec ceParams (moduleSISMap ceSK₀.A (ceVec 2)), w_v) = g
          revert g; decide
      · rintro rfl
        refine ⟨by simp, ?_⟩
        generalize H (MLDSA.highBitsVec ceParams (moduleSISMap ceSK₀.A (ceVec 1)), w_v) = g
        revert g; decide
    have hden_card :
        (({ceVec (-2), ceVec (-1), ceVec 0, ceVec 1, ceVec 2} :
            Finset (Fin ceParams.ℓ → Fin ceParams.n → ZMod ceParams.q)).filter fun a =>
          (ceAlg14Step ceSK₀ ceCMinus a
            (H (MLDSA.highBitsVec ceParams (moduleSISMap ceSK₀.A a), w_v))).isSome = true) =
          {ceVec 0, ceVec 1} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, hok⟩
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · revert hok
          generalize H (MLDSA.highBitsVec ceParams (moduleSISMap ceSK₀.A (ceVec (-2))), w_v) = g
          revert g; decide
        · revert hok
          generalize H (MLDSA.highBitsVec ceParams (moduleSISMap ceSK₀.A (ceVec (-1))), w_v) = g
          revert g; decide
        · left; rfl
        · right; rfl
        · revert hok
          generalize H (MLDSA.highBitsVec ceParams (moduleSISMap ceSK₀.A (ceVec 2)), w_v) = g
          revert g; decide
      · rintro (rfl | rfl)
        · refine ⟨by simp, ?_⟩
          generalize H (MLDSA.highBitsVec ceParams (moduleSISMap ceSK₀.A (ceVec 0)), w_v) = g
          revert g; decide
        · refine ⟨by simp, ?_⟩
          generalize H (MLDSA.highBitsVec ceParams (moduleSISMap ceSK₀.A (ceVec 1)), w_v) = g
          revert g; decide
    rw [hnum_card, hden_card]
    have hc1 : ({ceVec 1} : Finset (Fin 1 → Fin 1 → ZMod 19)).card = 1 := by decide
    have hc2 : ({ceVec 0, ceVec 1} : Finset (Fin 1 → Fin 1 → ZMod 19)).card = 2 := by decide
    rw [hc1, hc2]
    norm_num
  rw [hinner_other (ceCPlus, ceVec 0) (by simp),
    hinner_other (ceCPlus, ceVec 1) (by simp),
    hinner_other (ceCMinus, ceVec (-1)) (by simp),
    hinner_other (ceCMinus, ceVec 1) (by simp),
    hinner_hit]
  simp only [mul_zero, zero_add, add_zero, div_eq_mul_inv, one_mul]
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

/-- For `b = true` (`sk₁`), the probability of `(w_s, w_v) = (1, 1)` under literal Algorithm 14
is **identically `1 / 12`** for EVERY fixed random oracle `H`. -/
theorem ceAlg14Sign_true_target (H : DilComm ceParams × DilComm ceParams → ZMod 2) :
    ((ceAlg14Sign H true).map ceIsTargetComm) true = (1 : ℝ≥0∞) / 12 := by
  unfold ceAlg14Sign
  simp only [↓reduceIte, PMF.map_bind, PMF.bind_apply]
  rw [tsum_eq_sum (s := dilAcceptedBranch ceParams cePK₀)
    (fun x hx => by simp [PMF.uniformOfFinset_apply, hx])]
  rw [Finset.sum_congr rfl fun p hp => by rw [uniformOfFinset_cePK₀ hp]]
  rw [sum_dilAcceptedBranch_cePK₀]
  have hinner_zero : ∀ p ∈ ({(ceCPlus, ceVec 0), (ceCMinus, ceVec 0)} :
      Finset (ChallengeSet ceParams × (Fin 1 → Fin 1 → ZMod 19))),
      (PMF.map ceIsTargetComm
        (PMF.map (fun x => (⟨p.1, x.1, p.2, x.2.1⟩ : DilCoreSig ceParams))
          (condAccept (ceAlg14RealAttempt ceSK₁ H true p.1
              (MLDSA.highBitsVec ceParams (MLDSA.verifierCommitment ceParams cePK₀ p.2 p.1.val)))
            (ceAlg14RealAttempt_has_some_sk₁ H true p.1 _)))) true = 0 := by
    intro p hp
    have hws : (MLDSA.highBitsVec ceParams
        (MLDSA.verifierCommitment ceParams cePK₀ p.2 p.1.val)) 0 0 ≠ 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> decide
    rw [PMF.map_comp, PMF.map_apply]
    exact tsum_eq_zero_iff.mpr fun x => by simp [ceIsTargetComm, hws]
  have hbranch : ∀ (c_s : ChallengeSet ceParams), c_s = ceCPlus ∨ c_s = ceCMinus →
      let w_s := MLDSA.highBitsVec ceParams
        (MLDSA.verifierCommitment ceParams cePK₀ (ceVec 1) c_s.val)
      (PMF.map ceIsTargetComm
        (PMF.map (fun x => (⟨c_s, x.1, ceVec 1, x.2.1⟩ : DilCoreSig ceParams))
          (condAccept (ceAlg14RealAttempt ceSK₁ H true c_s w_s)
            (ceAlg14RealAttempt_has_some_sk₁ H true c_s w_s)))) true =
      if H (w_s, ceComm 1) - ceEquiv.symm c_s = 1 then (1 : ℝ≥0∞) / 3 else 0 := by
    intro c_s hcs w_s
    rw [PMF.map_comp]
    have hcond := condAccept_uniformOfFinset_map_pred (maskBox ceParams)
      (shortBoxFinset_nonempty ceParams 1 2)
      (fun y => ceAlg14Step ceSK₁ c_s y
        (H (w_s, MLDSA.highBitsVec ceParams (moduleSISMap ceSK₁.A y))))
      (ceAlg14RealAttempt_has_some_sk₁ H true c_s w_s)
      (fun x => ceIsTargetComm ⟨c_s, x.1, ceVec 1, x.2.1⟩)
    change ((condAccept ((PMF.uniformOfFinset (maskBox ceParams) _).map fun y =>
        ceAlg14Step ceSK₁ c_s y
          (H (w_s, MLDSA.highBitsVec ceParams (moduleSISMap ceSK₁.A y))))
      (ceAlg14RealAttempt_has_some_sk₁ H true c_s w_s)).map
        fun x => ceIsTargetComm ⟨c_s, x.1, ceVec 1, x.2.1⟩) true = _
    rw [hcond, maskBox_ceParams_eq]
    have hws_eq : w_s = ceComm 1 := by
      funext i j; fin_cases i; fin_cases j
      rcases hcs with rfl | rfl <;> decide
    have h1_eq : MLDSA.highBitsVec ceParams (moduleSISMap ceSK₁.A (ceVec (-2))) = ceComm 1 := by
      funext i j; fin_cases i; fin_cases j; decide
    have h2_eq : MLDSA.highBitsVec ceParams (moduleSISMap ceSK₁.A (ceVec (-1))) = ceComm 2 := by
      funext i j; fin_cases i; fin_cases j; decide
    have h0_eq : MLDSA.highBitsVec ceParams (moduleSISMap ceSK₁.A (ceVec 0)) = ceComm 0 := by
      funext i j; fin_cases i; fin_cases j; decide
    have h1b_eq : MLDSA.highBitsVec ceParams (moduleSISMap ceSK₁.A (ceVec 1)) = ceComm 1 := by
      funext i j; fin_cases i; fin_cases j; decide
    have h2b_eq : MLDSA.highBitsVec ceParams (moduleSISMap ceSK₁.A (ceVec 2)) = ceComm 2 := by
      funext i j; fin_cases i; fin_cases j; decide
    have hcard_fn : ∀ (P : (Fin ceParams.ℓ → Fin ceParams.n → ZMod ceParams.q) → Bool),
        (({ceVec (-2), ceVec (-1), ceVec 0, ceVec 1, ceVec 2} :
            Finset (Fin ceParams.ℓ → Fin ceParams.n → ZMod ceParams.q)).filter fun y =>
          P y = true).card =
          (if P (ceVec (-2)) then 1 else 0) + (if P (ceVec (-1)) then 1 else 0) +
          (if P (ceVec 0) then 1 else 0) + (if P (ceVec 1) then 1 else 0) +
          (if P (ceVec 2) then 1 else 0) := by
      intro P
      rw [Finset.card_filter]
      have h1 : ceVec (-2) ∉ ({ceVec (-1), ceVec 0, ceVec 1, ceVec 2} :
          Finset (Fin 1 → Fin 1 → ZMod 19)) := by decide
      have h2 : ceVec (-1) ∉ ({ceVec 0, ceVec 1, ceVec 2} :
          Finset (Fin 1 → Fin 1 → ZMod 19)) := by decide
      have h3 : ceVec 0 ∉ ({ceVec 1, ceVec 2} : Finset (Fin 1 → Fin 1 → ZMod 19)) := by decide
      have h4 : ceVec 1 ∉ ({ceVec 2} : Finset (Fin 1 → Fin 1 → ZMod 19)) := by decide
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
        Finset.sum_insert h4, Finset.sum_singleton]
      ring
    rw [hcard_fn, hcard_fn]
    simp only [hws_eq, h0_eq, h1_eq, h1b_eq, h2_eq, h2b_eq]
    have hnum_eval : ∀ (cs : ChallengeSet ceParams), cs = ceCPlus ∨ cs = ceCMinus →
        ∀ (a b c : ZMod 2),
          (if (ceAlg14Step ceSK₁ cs (ceVec (-2)) b).elim false
              (fun x => ceIsTargetComm ⟨cs, x.1, ceVec 1, x.2.1⟩) = true then 1 else 0) +
          (if (ceAlg14Step ceSK₁ cs (ceVec (-1)) c).elim false
              (fun x => ceIsTargetComm ⟨cs, x.1, ceVec 1, x.2.1⟩) = true then 1 else 0) +
          (if (ceAlg14Step ceSK₁ cs (ceVec 0) a).elim false
              (fun x => ceIsTargetComm ⟨cs, x.1, ceVec 1, x.2.1⟩) = true then 1 else 0) +
          (if (ceAlg14Step ceSK₁ cs (ceVec 1) b).elim false
              (fun x => ceIsTargetComm ⟨cs, x.1, ceVec 1, x.2.1⟩) = true then 1 else 0) +
          (if (ceAlg14Step ceSK₁ cs (ceVec 2) c).elim false
              (fun x => ceIsTargetComm ⟨cs, x.1, ceVec 1, x.2.1⟩) = true then 1 else 0) =
            if b - ceEquiv.symm cs = 1 then 1 else 0 := by
      intro cs hcs' a b c
      rcases hcs' with rfl | rfl <;> (revert a b c; decide)
    have hden_eval : ∀ (cs : ChallengeSet ceParams), cs = ceCPlus ∨ cs = ceCMinus →
        ∀ (a b c : ZMod 2),
          (if (ceAlg14Step ceSK₁ cs (ceVec (-2)) b).isSome then 1 else 0) +
          (if (ceAlg14Step ceSK₁ cs (ceVec (-1)) c).isSome then 1 else 0) +
          (if (ceAlg14Step ceSK₁ cs (ceVec 0) a).isSome then 1 else 0) +
          (if (ceAlg14Step ceSK₁ cs (ceVec 1) b).isSome then 1 else 0) +
          (if (ceAlg14Step ceSK₁ cs (ceVec 2) c).isSome then 1 else 0) =
            if b - ceEquiv.symm cs = 1 then 3 else 2 := by
      intro cs hcs' a b c
      rcases hcs' with rfl | rfl <;> (revert a b c; decide)
    rw [hnum_eval c_s hcs (H (ceComm 1, ceComm 0)) (H (ceComm 1, ceComm 1))
          (H (ceComm 1, ceComm 2)),
      hden_eval c_s hcs (H (ceComm 1, ceComm 0)) (H (ceComm 1, ceComm 1))
        (H (ceComm 1, ceComm 2))]
    split_ifs <;> simp
  rw [hinner_zero (ceCPlus, ceVec 0) (by simp),
    hinner_zero (ceCMinus, ceVec 0) (by simp),
    hbranch ceCPlus (Or.inl rfl), hbranch ceCMinus (Or.inr rfl)]
  have hwP : MLDSA.highBitsVec ceParams
      (MLDSA.verifierCommitment ceParams cePK₀ (ceVec 1) ceCPlus.val) = ceComm 1 := by
    funext i j; fin_cases i; fin_cases j; decide
  have hwM : MLDSA.highBitsVec ceParams
      (MLDSA.verifierCommitment ceParams cePK₀ (ceVec 1) ceCMinus.val) = ceComm 1 := by
    funext i j; fin_cases i; fin_cases j; decide
  rw [hwP, hwM]
  have hsP : ceEquiv.symm ceCPlus = 0 := by decide
  have hsM : ceEquiv.symm ceCMinus = 1 := by decide
  rw [hsP, hsM]
  generalize H (ceComm 1, ceComm 1) = h11
  have h11_cases : h11 = 0 ∨ h11 = 1 := by revert h11; decide
  have h01 : (0 : ZMod 2) - 1 = 1 := by decide
  rcases h11_cases with rfl | rfl <;>
    · simp only [sub_zero, sub_self, h01, ↓reduceIte, zero_ne_one, mul_zero, zero_add,
        add_zero, div_eq_mul_inv, one_mul]
      rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num

/-! ### Main Disproof 1: Literal Algorithm 14 + Algorithm 19 SDVS Counterexample (`61/120 > 1/2`) -/

/-- Designated-verifier SDVS withdrawability game for literal Algorithm 14 (`ceAlg14Sign H`)
wrapped in Algorithm 19 (`sdvsEncryptCore E G encCore ek₀ ek₁`) where the verifier adversary
holds `dk₁`, makes `q_W = 0, q_{H_M} = 0` queries, decrypts `σ` to recover `ρ`, and outputs
`b' = !(ceIsTargetComm ρ)`. -/
noncomputable def ceSDVSWithdrawGame {EK DK CT : Type} {κ L : ℕ}
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding (DilCoreSig ceParams) L)
    (ek₀ ek₁ : EK) (dk₁ : DK)
    (H : DilComm ceParams × DilComm ceParams → ZMod 2) : Game :=
  (PMF.uniformOfFintype Bool).bind fun b =>
    (ceAlg14Sign H b).bind fun ρ =>
      (ProbComp.eval (sdvsEncryptCore E G encCore ek₀ ek₁ ρ)).map fun (σ : SDVSSig CT L) =>
        let b' : Bool :=
          match E.decrypt dk₁ σ.ct_v with
          | none => true
          | some K => (encCore.decode (xorBits σ.pad (G K))).elim true (Bool.not ∘ ceIsTargetComm)
        decide (b' = b)

/-- **Disproof of Proposition 1 (`prop:sdvs`), Bullet 2 (`main.tex` L739 & L764) zero-collision
claim**: for valid no-hint Dilithium parameters `ceParams` (`DilithiumValid ceParams`, with
Lemma 2 perfect naHVZK `ε_zk = 0` proved in `ce_perfect_naHVZK`), ANY perfectly correct PKE `E`,
ANY PRG `G`, ANY core-signature encoding `encCore`, ANY honest encryption keys `(ek₀, dk₀)` and
`(ek₁, dk₁)`, and EVERY fixed/honest random oracle `H`, the `q_W = 0, q_{H_M} = 0`
designated-verifier adversary holding `dk₁` wins with **exact probability `61 / 120 > 1 / 2`**,
strictly refuting the zero-collision-term bound `≤ 1/2 + (q_W + 1) * ε_zk = 1/2`. -/
theorem sdvs_dv_withdraw_zero_collision_counterexample {EK DK CT : Type} {κ L : ℕ}
    (E : PKE EK DK (Fin κ → Bool) CT) (hCorr : E.Correct)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding (DilCoreSig ceParams) L)
    {ek₀ ek₁ : EK} {dk₁ : DK}
    (hkv : (ek₁, dk₁) ∈ (ProbComp.eval E.keyGen).support)
    (H : DilComm ceParams × DilComm ceParams → ZMod 2) :
    (Game.succProbability (ceSDVSWithdrawGame E G encCore ek₀ ek₁ dk₁ H) : ℝ) = 61 / 120 ∧
      (1 / 2 : ℝ) < (Game.succProbability (ceSDVSWithdrawGame E G encCore ek₀ ek₁ dk₁ H) : ℝ) := by
  have hdecStep : ∀ (b : Bool) (ρ : DilCoreSig ceParams),
      ((ProbComp.eval (sdvsEncryptCore E G encCore ek₀ ek₁ ρ)).map fun (σ : SDVSSig CT L) =>
        let b' : Bool :=
          match E.decrypt dk₁ σ.ct_v with
          | none => true
          | some K => (encCore.decode (xorBits σ.pad (G K))).elim true (Bool.not ∘ ceIsTargetComm)
        decide (b' = b)) = PMF.pure (decide ((!ceIsTargetComm ρ) = b)) := by
    intro b ρ
    rw [eval_sdvsEncryptCore]
    simp only [PMF.map_bind]
    have hconst : ∀ K : Fin κ → Bool,
        ((ProbComp.eval (E.encrypt ek₀ K)).bind fun ct_s =>
          ((ProbComp.eval (E.encrypt ek₁ K)).map fun ct_v =>
            let σ : SDVSSig CT L := ⟨ct_s, ct_v, xorBits (encCore.encode ρ) (G K)⟩
            let b' : Bool :=
              match E.decrypt dk₁ σ.ct_v with
              | none => true
              | some K' =>
                  (encCore.decode (xorBits σ.pad (G K'))).elim true (Bool.not ∘ ceIsTargetComm)
            decide (b' = b))) = PMF.pure (decide ((!ceIsTargetComm ρ) = b)) := by
      intro K
      have hinner : ∀ ct_s : CT,
          ((ProbComp.eval (E.encrypt ek₁ K)).map fun ct_v =>
            let σ : SDVSSig CT L := ⟨ct_s, ct_v, xorBits (encCore.encode ρ) (G K)⟩
            let b' : Bool :=
              match E.decrypt dk₁ σ.ct_v with
              | none => true
              | some K' =>
                  (encCore.decode (xorBits σ.pad (G K'))).elim true (Bool.not ∘ ceIsTargetComm)
            decide (b' = b)) = PMF.pure (decide ((!ceIsTargetComm ρ) = b)) := by
        intro ct_s
        ext r
        rw [PMF.map_apply]
        trans ∑' ct_v, if r = decide ((!ceIsTargetComm ρ) = b) then
            (ProbComp.eval (E.encrypt ek₁ K)) ct_v else 0
        · refine tsum_congr fun ct_v => ?_
          by_cases hct : ct_v ∈ (ProbComp.eval (E.encrypt ek₁ K)).support
          · have hdec : E.decrypt dk₁ ct_v = some K := hCorr _ hkv K ct_v hct
            simp only [hdec, xorBits_involutive, encCore.decode_encode, Option.elim_some,
              Function.comp_apply]
          · have h0 : (ProbComp.eval (E.encrypt ek₁ K)) ct_v = 0 := by
              simpa [PMF.mem_support_iff] using hct
            simp [h0]
        · by_cases hr : r = decide ((!ceIsTargetComm ρ) = b) <;> simp_all [PMF.tsum_coe]
      calc ((ProbComp.eval (E.encrypt ek₀ K)).bind fun ct_s =>
              (ProbComp.eval (E.encrypt ek₁ K)).map fun ct_v => _)
          = (ProbComp.eval (E.encrypt ek₀ K)).bind fun _ =>
              PMF.pure (decide ((!ceIsTargetComm ρ) = b)) :=
            congrArg (PMF.bind _) (funext hinner)
        _ = PMF.pure (decide ((!ceIsTargetComm ρ) = b)) := PMF.bind_const _ _
    simp only [PMF.map_comp, Function.comp_def] at hconst ⊢
    calc (PMF.uniformOfFintype (Fin κ → Bool)).bind (fun K => _)
        = (PMF.uniformOfFintype (Fin κ → Bool)).bind fun _ =>
            PMF.pure (decide ((!ceIsTargetComm ρ) = b)) :=
          congrArg (PMF.bind _) (funext hconst)
      _ = PMF.pure (decide ((!ceIsTargetComm ρ) = b)) := PMF.bind_const _ _
  have hgame : ceSDVSWithdrawGame E G encCore ek₀ ek₁ dk₁ H true = (61 : ℝ≥0∞) / 120 := by
    unfold ceSDVSWithdrawGame
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
    have hF : ((ceAlg14Sign H false).bind fun ρ =>
        (ProbComp.eval (sdvsEncryptCore E G encCore ek₀ ek₁ ρ)).map fun (σ : SDVSSig CT L) =>
          let b' : Bool :=
            match E.decrypt dk₁ σ.ct_v with
            | none => true
            | some K => (encCore.decode (xorBits σ.pad (G K))).elim true (Bool.not ∘ ceIsTargetComm)
          decide (b' = false)) true = (1 : ℝ≥0∞) / 10 := by
      rw [congrArg (PMF.bind _) (funext (hdecStep false))]
      have hsimp :
          (ceAlg14Sign H false).bind (fun ρ => PMF.pure (decide ((!ceIsTargetComm ρ) = false))) =
          (ceAlg14Sign H false).map ceIsTargetComm := by
        simp only [PMF.map, Function.comp_def]
        refine congrArg (PMF.bind _) (funext fun ρ => ?_)
        cases ceIsTargetComm ρ <;> rfl
      rw [hsimp]
      exact ceAlg14Sign_false_target H
    have hT : ((ceAlg14Sign H true).bind fun ρ =>
        (ProbComp.eval (sdvsEncryptCore E G encCore ek₀ ek₁ ρ)).map fun (σ : SDVSSig CT L) =>
          let b' : Bool :=
            match E.decrypt dk₁ σ.ct_v with
            | none => true
            | some K => (encCore.decode (xorBits σ.pad (G K))).elim true (Bool.not ∘ ceIsTargetComm)
          decide (b' = true)) true = (11 : ℝ≥0∞) / 12 := by
      rw [congrArg (PMF.bind _) (funext (hdecStep true))]
      have hsimp :
          (ceAlg14Sign H true).bind (fun ρ => PMF.pure (decide ((!ceIsTargetComm ρ) = true))) =
          ((ceAlg14Sign H true).map ceIsTargetComm).map Bool.not := by
        rw [PMF.map_comp]
        simp only [PMF.map, Function.comp_def]
        refine congrArg (PMF.bind _) (funext fun ρ => ?_)
        cases ceIsTargetComm ρ <;> rfl
      rw [hsimp]
      have hsum : ((ceAlg14Sign H true).map ceIsTargetComm) true +
          ((ceAlg14Sign H true).map ceIsTargetComm) false = 1 := by
        have h := PMF.tsum_coe ((ceAlg14Sign H true).map ceIsTargetComm)
        rw [tsum_fintype, Fintype.sum_bool] at h
        exact h
      have hnot : (((ceAlg14Sign H true).map ceIsTargetComm).map Bool.not) true =
          ((ceAlg14Sign H true).map ceIsTargetComm) false := by
        rw [PMF.map_apply, tsum_eq_single false] <;> simp
      rw [hnot]
      rw [ceAlg14Sign_true_target H] at hsum
      have h12 : (1 : ℝ≥0∞) / 12 + (11 : ℝ≥0∞) / 12 = 1 := by
        rw [← ENNReal.add_div]
        norm_num
        exact ENNReal.div_self (by norm_num) (by norm_num)
      exact (ENNReal.add_right_inj (by simp : (1 : ℝ≥0∞) / 12 ≠ ⊤)).mp (hsum.trans h12.symm)
    rw [hF, hT]
    have hcalc : (2 : ℝ≥0∞)⁻¹ * ((11 : ℝ≥0∞) / 12) + (2 : ℝ≥0∞)⁻¹ * ((1 : ℝ≥0∞) / 10) =
        (61 : ℝ≥0∞) / 120 := by
      rw [← mul_add]
      have hsum : (11 : ℝ≥0∞) / 12 + (1 : ℝ≥0∞) / 10 = (61 : ℝ≥0∞) / 60 := by
        have h1 : (11 : ℝ≥0∞) / 12 = (55 : ℝ≥0∞) / 60 := by
          rw [show (55 : ℝ≥0∞) = 11 * 5 by norm_num, show (60 : ℝ≥0∞) = 12 * 5 by norm_num,
            ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)]
        have h2 : (1 : ℝ≥0∞) / 10 = (6 : ℝ≥0∞) / 60 := by
          rw [show (6 : ℝ≥0∞) = 1 * 6 by norm_num, show (60 : ℝ≥0∞) = 10 * 6 by norm_num,
            ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)]
        rw [h1, h2, ← ENNReal.add_div]
        norm_num
      rw [hsum, div_eq_mul_inv, div_eq_mul_inv, mul_left_comm,
        ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    exact hcalc
  have hreal : (Game.succProbability (ceSDVSWithdrawGame E G encCore ek₀ ek₁ dk₁ H) : ℝ) =
      61 / 120 := by
    rw [Game.coe_succProbability, hgame, ENNReal.toReal_div]
    norm_num
  exact ⟨hreal, by linarith⟩

/-! ### Main Disproof 2: Direct Counterexample on `withdrawAdv` & `sdvsCoreWithdrawGame` -/

/-- Two-key base signature scheme over `ceParams` sampling `ceSK₀` and `ceSK₁` with equal
probability `1/2`, used to instantiate `PublicCoreScheme` directly with `HasWitnessFreeSim 0`. -/
noncomputable def ceTwoKeyBaseSig :
    BaseROMSigScheme Unit (MLDSA.PublicKey ceParams) (MLDSA.SecretKey ceParams)
      Unit Unit Unit Unit where
  keyGen _ := do
    let b ← ProbComp.uniform Bool
    return if b then (cePK₁, ceSK₁) else (cePK₀, ceSK₀)
  sign _ _ := pure ()
  verify _ _ _ := pure true

/-- Concrete `PublicCoreScheme` on `ceParams` using `dilWSignRealFresh` (`ε_zk = 0`), `dilSimComp`,
and `dilWSVerifyPub`, with an honest cache-clash fallback modeling Algorithm 14's fixed-`g₀`
rejection when `(w_s, w_v) = (1, 1)` is pre-queried: for `b = false`, `y = 1` always accepts with
`(w_s, w_v) = (1, 1)`, whereas for `b = true`, half of the simulated `c_s ∈ {±1}` reject `y = 1`
and resample `(w_s, w_v) = (0, 0)`. -/
noncomputable def cePublicCore {EK DK : Type} (encKeyGen : ProbComp (EK × DK)) :
    PublicCoreScheme Unit (MLDSA.PublicKey ceParams) (MLDSA.SecretKey ceParams) EK DK Unit
      (DilComm ceParams) (DilCoreSig ceParams) Unit Unit Unit Unit (ZMod 2) :=
  let _ : Nonempty (ChallengeSet ceParams) := ceChallengeSet_nonempty
  { setup := PMF.pure ()
    baseSig := ceTwoKeyBaseSig
    encKeyGen := encKeyGen
    distHM := ProbComp.uniform (ZMod 2)
    distHDS := PMF.pure ()
    realCommit := fun b sk π _ =>
      (dilWSignRealFresh ceParams ceEquiv b sk π).map fun t => (t.comm0, t.comm1)
    realFreshGivenCommit := fun b sk π _ w =>
      let p := dilWSignRealFresh ceParams ceEquiv b sk π
      @dite (PMF (DilCoreSig ceParams × ZMod 2))
        (∃ t ∈ p.support, (t.comm0, t.comm1) = w) (Classical.propDecidable _)
        (fun h =>
          (p.filter {t | (t.comm0, t.comm1) = w} ⟨h.choose, h.choose_spec.2, h.choose_spec.1⟩).map
            fun t => (t.sig, t.digest))
        (fun _ => p.map fun t => (t.sig, t.digest))
    realClash := fun b _ _ _ _ g₀ =>
      if b then
        PMF.pure ⟨ceCPlus, ceCPlus, ceVec 0, ceVec 1⟩
      else
        PMF.pure ⟨ceEquiv (g₀ - 1), ceCMinus, ceVec 1, ceVec 0⟩
    sim := dilSimComp ceParams ceEquiv
    wsVerifyPub := dilWSVerifyPub ceParams ceEquiv
    encodeConfirmMsg := fun _ _ _ => ()
    encodeConfirmMsg_injective_msg := fun _ => rfl }

/-- `cePublicCore` satisfies exact perfect witness-free simulatability (`HasWitnessFreeSim 0`),
directly via Lemma 2 (`dil_perfect_naHVZK`). -/
theorem cePublicCore_hasWitnessFreeSim {EK DK : Type} (encKeyGen : ProbComp (EK × DK)) :
    (cePublicCore encKeyGen).HasWitnessFreeSim 0 := by
  let _ : Nonempty (ChallengeSet ceParams) := ceChallengeSet_nonempty
  refine ⟨fun pp _ kp₀ hkp₀ kp₁ hkp₁ b μ => ?_⟩
  have hkey : ∀ kp ∈ ((cePublicCore encKeyGen).keyGen pp).support,
      kp.1.sigPK = kp.2.sigSK.publicKey ∧ IsShortSecret ceParams kp.2.sigSK := by
    intro kp hkp
    rw [PublicCoreScheme.keyGen_eq_bind] at hkp
    simp only [cePublicCore, ceTwoKeyBaseSig, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
      PMF.support_pure, Set.mem_singleton_iff] at hkp
    obtain ⟨_, ⟨bit, _, rfl⟩, ⟨ek, dk⟩, _, rfl⟩ := hkp
    cases bit
    · exact ⟨rfl, ceSK₀_short⟩
    · exact ⟨rfl, ceSK₁_short⟩
  have hk₀ := hkey kp₀ hkp₀
  have hk₁ := hkey kp₁ hkp₁
  have hpk₀ : kp₀.2.pk = kp₀.1 := by
    rw [PublicCoreScheme.keyGen_eq_bind] at hkp₀
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hkp₀
    obtain ⟨_, _, _, _, hEq⟩ := hkp₀
    cases hEq; rfl
  have hpk₁ : kp₁.2.pk = kp₁.1 := by
    rw [PublicCoreScheme.keyGen_eq_bind] at hkp₁
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hkp₁
    obtain ⟨_, _, _, _, hEq⟩ := hkp₁
    cases hEq; rfl
  -- Reduce `realFresh` to `dilWSignRealFresh` by `pmf_bind_condFiber`
  have hRF : (cePublicCore encKeyGen).realFresh b (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1) μ =
      dilWSignRealFresh ceParams ceEquiv b (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1) := by
    classical
    rw [PublicCoreScheme.realFresh_eq_bind]
    dsimp only [cePublicCore]
    set p := dilWSignRealFresh ceParams ceEquiv b (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1)
    have hstep :
        (p.map fun t => (t.comm0, t.comm1)).bind (fun w =>
          (if h : ∃ t ∈ p.support, (t.comm0, t.comm1) = w then
            (p.filter {t | (t.comm0, t.comm1) = w}
              ⟨h.choose, h.choose_spec.2, h.choose_spec.1⟩).map fun t => (t.sig, t.digest)
          else p.map fun t => (t.sig, t.digest)).map fun (σ, g) => ⟨σ, w.1, w.2, g⟩) =
        (p.map fun t => (t.comm0, t.comm1)).bind (fun w =>
          if h : ∃ t ∈ p.support, (t.comm0, t.comm1) = w then
            p.filter {t | (t.comm0, t.comm1) = w} ⟨h.choose, h.choose_spec.2, h.choose_spec.1⟩
          else p) := by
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
                apply ht'; cases t; cases t'; cases hw; cases ht'w
                simp only [CoreTranscript.mk.injEq] at hEq
                obtain ⟨rfl, _, _, rfl⟩ := hEq; rfl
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
          have hne : t ≠ ⟨t'.sig, w.1, w.2, t'.digest⟩ := fun hEq => hw (by rw [hEq])
          simp [hne]
      · have hw0 : (p.map fun t => (t.comm0, t.comm1)) w = 0 := by
          by_contra hne
          change (p.map fun t => (t.comm0, t.comm1)) w ≠ 0 at hne
          rw [← PMF.mem_support_iff, PMF.mem_support_map_iff] at hne
          exact h hne
        simp [hw0]
    exact hstep.trans (pmf_bind_condFiber p fun t => (t.comm0, t.comm1))
  dsimp only
  rw [hRF, ← PublicCoreScheme.eval_sim]
  dsimp only [cePublicCore]
  have hzk := dil_perfect_naHVZK ceParams ceParams_valid ceEquiv (sk₀ := kp₀.2) (sk₁ := kp₁.2)
    (hpk₀ ▸ hk₀.1) (hpk₁ ▸ hk₁.1) hk₀.2 hk₁.2 b μ
  rw [hpk₀, hpk₁] at hzk
  rw [hzk]
  exact CloseTo.refl _

/-- 1-RO-query (`q_W = 0, q_{H_M} = 1`) withdrawability adversary against `cePublicCore`:
pre-queries `H_M((), 1, 1, π)` in Stage 1, and in Stage 2 tests whether the challenge signature
`ρ` has `(w_s, w_v) = (1, 1)` when `pk₀ = cePK₀ ∧ pk₁ = cePK₁` (guessing `false` iff hit;
defaulting to `false` on other key pairs). -/
def ceLazyAdversary {EK : Type} :
    WithdrawAdversary Unit (FullPK (MLDSA.PublicKey ceParams) EK) Unit Unit
      (DilComm ceParams) (DilCoreSig ceParams) (ZMod 2) Bool where
  stage1 _ π _ := do
    let _ ← ProbOracleComp.query
      (spec := WithdrawSpec Unit (DilComm ceParams) (FullPK (MLDSA.PublicKey ceParams) EK)
        (DilCoreSig ceParams) (ZMod 2))
      (Sum.inr ⟨(), ceComm 1, ceComm 1, π⟩)
    let isDistinct : Bool :=
      let _ := decidableEqMLDSAPublicKey ceParams
      decide (π.1.sigPK = cePK₀ ∧ π.2.sigPK = cePK₁)
    return ((), isDistinct)
  stage2 isDistinct ρ :=
    pure (if isDistinct then !(ceIsTargetComm ρ) else false)

/-- `ceLazyAdversary` makes `0` signing queries and `1` random-oracle `H_M` query. -/
theorem ceLazyAdversary_queryBounded {EK : Type} :
    (ceLazyAdversary (EK := EK)).QueryBounded 0 0 1 0 := by
  let S := WithdrawSpec Unit (DilComm ceParams) (FullPK (MLDSA.PublicKey ceParams) EK)
    (DilCoreSig ceParams) (ZMod 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ π _
    exact ((ProbOracleComp.isCostBounded_query (spec := S)
      (Sum.elim (fun _ => 1) (fun _ => 0)) (Sum.inr ⟨(), ceComm 1, ceComm 1, π⟩)).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by simp)
  · intro _ π _
    exact ((ProbOracleComp.isCostBounded_query (spec := S)
      (Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.inr ⟨(), ceComm 1, ceComm 1, π⟩)).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by simp)
  · intro _ _; exact OracleComp.IsCostBounded.pure _ 0
  · intro _ _; exact OracleComp.IsCostBounded.pure _ 0

/-- **Direct `withdrawAdv` counterexample on `cePublicCore`**: even with `HasWitnessFreeSim 0`
(`ε_zk = 0`) and `0` signing queries, a `1`-`H_M`-query adversary achieves exact lazy-ROM
withdrawability advantage `41 / 80 > 1 / 2` (confirming the necessity of the `2^(-α)` term in
Theorem 3 and `sdvs_withdraw_designated_verifier_repaired`). -/
theorem dilithium_lazy_withdraw_counterexample :
    let _ : DecidableEq (MLDSA.PublicKey ceParams) := decidableEqMLDSAPublicKey ceParams
    let S := cePublicCore (pure ((), ()) : ProbComp (Unit × Unit))
    S.HasWitnessFreeSim 0 ∧
    (ceLazyAdversary (EK := Unit)).QueryBounded 0 0 1 0 ∧
    (withdrawAdv S (fun _ _ => ()) ceLazyAdversary : ℝ) = 41 / 80 ∧
    (1 / 2 : ℝ) < (withdrawAdv S (fun _ _ => ()) ceLazyAdversary : ℝ) := by
  let _ : DecidableEq (MLDSA.PublicKey ceParams) := decidableEqMLDSAPublicKey ceParams
  let S := cePublicCore (pure ((), ()) : ProbComp (Unit × Unit))
  have hgame : withdrawGame S (fun _ _ => ()) ceLazyAdversary true = (41 : ℝ≥0∞) / 80 := by
      let _ : Nonempty (ChallengeSet ceParams) := ceChallengeSet_nonempty
      rw [withdrawGame_eq]
      have hkg : S.keyGen () =
          (PMF.uniformOfFintype Bool).map fun bit =>
            let kp := if bit then (cePK₁, ceSK₁) else (cePK₀, ceSK₀)
            (⟨kp.1, ()⟩, ⟨⟨kp.1, ()⟩, kp.2, ()⟩) := by
        rw [PublicCoreScheme.keyGen_eq_bind]
        simp [S, cePublicCore, ceTwoKeyBaseSig, ProbComp.eval_uniform,
          ProbComp.eval_pure, PMF.map, Function.comp_def]
      have hsetup : S.setup = PMF.pure () := rfl
      rw [hsetup, PMF.pure_bind, hkg, PMF.bind_map]
      simp only [Function.comp_def, PMF.bind_map]
      -- Helper evaluating the conditional game for each of the 4 key pairs `(b₀, b₁)`
      have hother : ∀ (b₀ b₁ : Bool), ¬(b₀ = false ∧ b₁ = true) →
          let kp₀ :=
            let kp := if b₀ then (cePK₁, ceSK₁) else (cePK₀, ceSK₀)
            (FullPK.mk kp.1 (), FullSK.mk ⟨kp.1, ()⟩ kp.2 ())
          let kp₁ :=
            let kp := if b₁ then (cePK₁, ceSK₁) else (cePK₀, ceSK₀)
            (FullPK.mk kp.1 (), FullSK.mk ⟨kp.1, ()⟩ kp.2 ())
          ((PMF.uniformOfFintype Bool).bind fun b =>
            (withdrawRunConditional S.distHMLaw
              ceLazyAdversary () (kp₀.1, kp₁.1) ()
              (S.wSignLazy b (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1))).map
              fun (b', fresh) => decide (b' = b) && fresh) true = (1 : ℝ≥0∞) / 2 := by
        intro b₀ b₁ hnot kp₀ kp₁
        have hdist : (let _ := decidableEqMLDSAPublicKey ceParams
            decide (kp₀.1.sigPK = cePK₀ ∧ kp₁.1.sigPK = cePK₁)) = false := by
          have hne : cePK₀ ≠ cePK₁ := by
            intro h
            have ht : cePK₀.t 0 0 = cePK₁.t 0 0 := by rw [h]
            exact absurd ht (by decide)
          cases b₀ <;> cases b₁ <;> simp_all [kp₀, kp₁, hne.symm]
        have hrun : ∀ b : Bool,
            ((withdrawRunConditional S.distHMLaw
              ceLazyAdversary () (kp₀.1, kp₁.1) ()
              (S.wSignLazy b (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1))).map
              fun (b', fresh) => decide (b' = b) && fresh) = PMF.pure (decide (false = b)) := by
          intro b
          rw [withdrawRunConditional_eq]
          unfold ceLazyAdversary
          simp only [hdist, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, withdrawHandler_inr,
            PMF.bind_bind, PMF.bind_map, PMF.pure_bind, PMF.pure_map,
            List.not_mem_nil, not_false_eq_true, decide_true, Bool.and_true, Function.comp_def,
            PMF.bind_const]
        simp only [hrun, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
          PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
        simp [div_eq_mul_inv]
      -- Main case `(b₀, b₁) = (false, true)` (`kp₀ = sk₀, kp₁ = sk₁`): win prob `11 / 20`
      have hhit :
          let kp₀ := (FullPK.mk cePK₀ (), FullSK.mk ⟨cePK₀, ()⟩ ceSK₀ ())
          let kp₁ := (FullPK.mk cePK₁ (), FullSK.mk ⟨cePK₁, ()⟩ ceSK₁ ())
          ((PMF.uniformOfFintype Bool).bind fun b =>
            (withdrawRunConditional S.distHMLaw
              ceLazyAdversary () (kp₀.1, kp₁.1) ()
              (S.wSignLazy b (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1))).map
              fun (b', fresh) => decide (b' = b) && fresh) true = (11 : ℝ≥0∞) / 20 := by
        intro kp₀ kp₁
        have hdist : (let _ := decidableEqMLDSAPublicKey ceParams
            decide (kp₀.1.sigPK = cePK₀ ∧ kp₁.1.sigPK = cePK₁)) = true := by
          simp [kp₀, kp₁]
        have hcommProb : ∀ b : Bool,
            (S.realCommit b (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1) ())
              (ceComm 1, ceComm 1) = (1 : ℝ≥0∞) / 10 := by
          intro b
          dsimp only [S, cePublicCore]
          rw [dil_perfect_naHVZK ceParams ceParams_valid ceEquiv (sk₀ := kp₀.2) (sk₁ := kp₁.2)
            rfl rfl ceSK₀_short ceSK₁_short b ()]
          rw [eval_dilSimComp]
          have hne₀ := dilAcceptedBranch_nonempty ceParams_valid ceSK₀_short
          have hne₁ := dilAcceptedBranch_nonempty ceParams_valid ceSK₁_short
          dsimp only [kp₀, kp₁]
          rw [eval_dilSimBranchComp ceParams hne₀, eval_dilSimBranchComp ceParams hne₁]
          simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
          rw [PMF.bind_apply, tsum_eq_sum (s := dilAcceptedBranch ceParams cePK₀)
            (fun x hx => by simp [PMF.uniformOfFinset_apply, hx])]
          have hrow : ∀ p ∈ dilAcceptedBranch ceParams cePK₀,
              ((PMF.uniformOfFinset (dilAcceptedBranch ceParams cePK₁) hne₁).map fun q =>
                (MLDSA.highBitsVec ceParams (MLDSA.verifierCommitment ceParams cePK₀ p.2 p.1.val),
                 MLDSA.highBitsVec ceParams (MLDSA.verifierCommitment ceParams cePK₁ q.2 q.1.val)))
                (ceComm 1, ceComm 1) =
              if MLDSA.highBitsVec ceParams (MLDSA.verifierCommitment ceParams cePK₀ p.2 p.1.val) =
                  ceComm 1 then (1 : ℝ≥0∞) / 5 else 0 := by
            intro p _
            rw [PMF.map_apply, tsum_eq_sum (s := dilAcceptedBranch ceParams cePK₁)
              (fun x hx => by simp [PMF.uniformOfFinset_apply, hx])]
            by_cases hp1 : MLDSA.highBitsVec ceParams
                (MLDSA.verifierCommitment ceParams cePK₀ p.2 p.1.val) = ceComm 1
            · simp only [hp1, ↓reduceIte]
              rw [Finset.sum_congr rfl fun q hq => by rw [uniformOfFinset_cePK₁ hq]]
              rw [sum_dilAcceptedBranch_cePK₁]
              simp only [Prod.mk.injEq, true_and]
              have hw1 : MLDSA.highBitsVec ceParams
                  (MLDSA.verifierCommitment ceParams cePK₁ (ceVec 0) ceCMinus.val) = ceComm 1 := by
                funext i j; fin_cases i; fin_cases j; decide
              have hw_ne : ∀ q ∈ ({(ceCPlus, ceVec 0), (ceCPlus, ceVec 1),
                  (ceCMinus, ceVec (-1)), (ceCMinus, ceVec 1)} :
                  Finset (ChallengeSet ceParams × (Fin 1 → Fin 1 → ZMod 19))),
                  ceComm 1 ≠ MLDSA.highBitsVec ceParams
                    (MLDSA.verifierCommitment ceParams cePK₁ q.2 q.1.val) := by
                intro q hq hEq
                have h00 := congrFun (congrFun hEq 0) 0
                simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl | rfl <;> exact absurd h00 (by decide)
              simp only [hw_ne (ceCPlus, ceVec 0) (by simp), hw_ne (ceCPlus, ceVec 1) (by simp),
                hw_ne (ceCMinus, ceVec (-1)) (by simp), hw_ne (ceCMinus, ceVec 1) (by simp),
                ↓reduceIte, zero_add, add_zero]
              rw [hw1]
              simp [div_eq_mul_inv]
            · simp only [hp1, ↓reduceIte]
              refine Finset.sum_eq_zero fun q _ => ?_
              simp [Ne.symm hp1]
          rw [Finset.sum_congr rfl fun p hp => by rw [hrow p hp, uniformOfFinset_cePK₀ hp]]
          rw [sum_dilAcceptedBranch_cePK₀]
          have hP0 : MLDSA.highBitsVec ceParams
              (MLDSA.verifierCommitment ceParams cePK₀ (ceVec 0) ceCPlus.val) ≠ ceComm 1 := by
            intro h; exact absurd (congrFun (congrFun h 0) 0) (by decide)
          have hM0 : MLDSA.highBitsVec ceParams
              (MLDSA.verifierCommitment ceParams cePK₀ (ceVec 0) ceCMinus.val) ≠ ceComm 1 := by
            intro h; exact absurd (congrFun (congrFun h 0) 0) (by decide)
          have hP1 : MLDSA.highBitsVec ceParams
              (MLDSA.verifierCommitment ceParams cePK₀ (ceVec 1) ceCPlus.val) = ceComm 1 := by
            funext i j; fin_cases i; fin_cases j; decide
          have hM1 : MLDSA.highBitsVec ceParams
              (MLDSA.verifierCommitment ceParams cePK₀ (ceVec 1) ceCMinus.val) = ceComm 1 := by
            funext i j; fin_cases i; fin_cases j; decide
          simp only [hP0, hM0, hP1, hM1, ↓reduceIte, mul_zero, zero_add, add_zero,
            div_eq_mul_inv, one_mul]
          rw [← two_mul,
            show (4 : ℝ≥0∞)⁻¹ * (5 : ℝ≥0∞)⁻¹ = (20 : ℝ≥0∞)⁻¹ by
              rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num,
            ← div_eq_mul_inv, show (2 : ℝ≥0∞) = 1 * 2 by norm_num,
            show (20 : ℝ≥0∞) = 10 * 2 by norm_num,
            ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)]
          norm_num
        -- Single-bit success probabilities for `b = false` (`1/10`) and `b = true` (`1`)
        have hstep : ∀ (b : Bool) (g₀ : ZMod 2),
            ((S.wSignLazy b (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1) ()
              [(⟨(), ceComm 1, ceComm 1, (kp₀.1, kp₁.1)⟩, g₀)]).map fun (ρ, _) =>
                decide ((!ceIsTargetComm ρ) = b)) true =
              if b then 1 else (1 : ℝ≥0∞) / 10 := by
          intro b g₀
          rw [PublicCoreScheme.wSignLazy_eq, PMF.map_bind, PMF.bind_apply]
          have hfresh_not_target : ∀ w : DilComm ceParams × DilComm ceParams,
              w ∈ (S.realCommit b (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1) ()).support →
              w ≠ (ceComm 1, ceComm 1) →
              ((S.realFreshGivenCommit b (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1) () w).map
                fun (ρ, _) => decide ((!ceIsTargetComm ρ) = b)) true =
              if b then 1 else 0 := by
            intro w hwSup hw
            have hsup : ∃ t ∈ (dilWSignRealFresh ceParams ceEquiv b
                (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1)).support,
                (t.comm0, t.comm1) = w := by
              simpa [S, cePublicCore, PMF.mem_support_map_iff] using hwSup
            dsimp only [S, cePublicCore]
            simp only [hsup, ↓reduceDIte, PMF.map_comp, PMF.map_apply]
            have hne_all : ∀ t ∈ (dilWSignRealFresh ceParams ceEquiv b
                (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1)).support,
                (t.comm0, t.comm1) = w → ceIsTargetComm t.sig = false := by
              intro t ht htw
              rw [dil_perfect_naHVZK ceParams ceParams_valid ceEquiv (sk₀ := kp₀.2) (sk₁ := kp₁.2)
                rfl rfl ceSK₀_short ceSK₁_short b ()] at ht
              rw [eval_dilSimComp] at ht
              have hne₀ := dilAcceptedBranch_nonempty ceParams_valid ceSK₀_short
              have hne₁ := dilAcceptedBranch_nonempty ceParams_valid ceSK₁_short
              dsimp only [kp₀, kp₁] at ht
              rw [eval_dilSimBranchComp ceParams hne₀, eval_dilSimBranchComp ceParams hne₁] at ht
              simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ht
              obtain ⟨_, ⟨p, _, rfl⟩, _, ⟨q, _, rfl⟩, rfl⟩ := ht
              dsimp only [ceIsTargetComm] at htw ⊢
              cases htw
              have hnot : ¬((MLDSA.highBitsVec ceParams
                  (MLDSA.verifierCommitment ceParams cePK₀ p.2 p.1.val)) 0 0 = 1 ∧
                (MLDSA.highBitsVec ceParams
                  (MLDSA.verifierCommitment ceParams cePK₁ q.2 q.1.val)) 0 0 = 1) := by
                intro ⟨h1, h2⟩
                apply hw
                ext i j <;> (fin_cases i; fin_cases j; assumption)
              simp [hnot]
            set q := (dilWSignRealFresh ceParams ceEquiv b
              (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1)).filter
              {t | (t.comm0, t.comm1) = w} ⟨hsup.choose, hsup.choose_spec.2, hsup.choose_spec.1⟩
            have hq_all : ∀ t ∈ q.support, ceIsTargetComm t.sig = false := by
              intro t ht
              have ht' : (t.comm0, t.comm1) = w ∧
                  t ∈ (dilWSignRealFresh ceParams ceEquiv b
                    (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1)).support := by
                simpa [q, PMF.mem_support_filter_iff] using ht
              exact hne_all t ht'.2 ht'.1
            trans ∑' t, if true = decide (!false = b) then q t else 0
            · refine tsum_congr fun t => ?_
              by_cases ht : t ∈ q.support
              · simp [hq_all t ht]
              · have h0 : q t = 0 := by simpa [PMF.mem_support_iff] using ht
                simp [h0]
            · cases b <;> simp [PMF.tsum_coe]
          have hclash_hit :
              ((S.realClash b (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1) ()
                (ceComm 1, ceComm 1) g₀).map
                  fun ρ => decide ((!ceIsTargetComm ρ) = b)) true = 1 := by
            dsimp only [S, cePublicCore]
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_map, PMF.pure_apply]
              have htgt : ceIsTargetComm ⟨ceEquiv (g₀ - 1), ceCMinus, ceVec 1, ceVec 0⟩ = true := by
                revert g₀; decide
              simp [htgt]
            · simp only [↓reduceIte, PMF.pure_map, PMF.pure_apply]
              have htgt : ceIsTargetComm ⟨ceCPlus, ceCPlus, ceVec 0, ceVec 1⟩ = false := by decide
              simp [htgt]
          let q1 : CoreHashQuery Unit (DilComm ceParams) (FullPK (MLDSA.PublicKey ceParams) Unit) :=
            ⟨(), ceComm 1, ceComm 1, (kp₀.1, kp₁.1)⟩
          have hterm : ∀ w : DilComm ceParams × DilComm ceParams,
              S.realCommit b (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1) () w *
              ((match List.lookup (⟨(), w.1, w.2, (kp₀.1, kp₁.1)⟩ :
                  CoreHashQuery Unit (DilComm ceParams) (FullPK (MLDSA.PublicKey ceParams) Unit))
                  [(q1, g₀)] with
                | some g =>
                    (S.realClash b (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1) () w g).map
                      fun ρ => (ρ, [(q1, g₀)])
                | none =>
                    (S.realFreshGivenCommit b (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1) () w).map
                      fun (p : DilCoreSig ceParams × ZMod 2) =>
                        (p.1, (⟨(), w.1, w.2, (kp₀.1, kp₁.1)⟩, p.2) :: [(q1, g₀)])).map
                fun (x : DilCoreSig ceParams ×
                    List (CoreHashQuery Unit (DilComm ceParams)
                      (FullPK (MLDSA.PublicKey ceParams) Unit) × ZMod 2)) =>
                  decide ((!ceIsTargetComm x.1) = b)) true =
              if b then S.realCommit b (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1) () w
              else if w = (ceComm 1, ceComm 1) then
                S.realCommit b (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1) () w
              else 0 := by
            intro w
            by_cases hw : w = (ceComm 1, ceComm 1)
            · subst hw
              have hlk : List.lookup (⟨(), ceComm 1, ceComm 1, (kp₀.1, kp₁.1)⟩ :
                  CoreHashQuery Unit (DilComm ceParams) (FullPK (MLDSA.PublicKey ceParams) Unit))
                  [(q1, g₀)] = some g₀ := by simp [List.lookup, q1]
              rw [hlk, PMF.map_comp]
              have h1 : (PMF.map ((fun (x : DilCoreSig ceParams × _) =>
                  decide ((!ceIsTargetComm x.1) = b)) ∘ fun ρ => (ρ, [(q1, g₀)]))
                  (S.realClash b (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1) ()
                    (ceComm 1, ceComm 1) g₀)) true = 1 := hclash_hit
              rw [h1, mul_one]
              cases b <;> simp
            · have hlk : List.lookup (⟨(), w.1, w.2, (kp₀.1, kp₁.1)⟩ :
                  CoreHashQuery Unit (DilComm ceParams) (FullPK (MLDSA.PublicKey ceParams) Unit))
                  [(q1, g₀)] = none := by
                have hne : (⟨(), w.1, w.2, (kp₀.1, kp₁.1)⟩ :
                    CoreHashQuery Unit (DilComm ceParams)
                      (FullPK (MLDSA.PublicKey ceParams) Unit)) ≠ q1 := by
                  intro hEq; apply hw; cases w; dsimp only [q1] at hEq; cases hEq; rfl
                simp [List.lookup, beq_false_of_ne hne]
              by_cases hwSup :
                  w ∈ (S.realCommit b (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1) ()).support
              · rw [hlk, PMF.map_comp]
                have h2 := hfresh_not_target w hwSup hw
                change _ * (PMF.map _ _ true) = _
                rw [show (PMF.map ((fun (x : DilCoreSig ceParams × _) =>
                    decide ((!ceIsTargetComm x.1) = b)) ∘
                    fun p =>
                      (p.1, (⟨(), w.1, w.2, (kp₀.1, kp₁.1)⟩, p.2) :: [(q1, g₀)]))
                    (S.realFreshGivenCommit b (if b then kp₁.2 else kp₀.2)
                      (kp₀.1, kp₁.1) () w)) true =
                  if b then 1 else 0 from h2]
                cases b <;> simp [hw]
              · have h0 : S.realCommit b (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1) () w = 0 := by
                  simpa [PMF.mem_support_iff] using hwSup
                rw [h0]; cases b <;> simp [hw]
          trans ∑' w : DilComm ceParams × DilComm ceParams,
            if b then S.realCommit b (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1) () w
            else if w = (ceComm 1, ceComm 1) then
              S.realCommit b (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1) () w
            else 0
          · refine tsum_congr fun a => ?_
            have ha := hterm a
            dsimp only [q1] at ha ⊢
            cases hlk : List.lookup (⟨(), a.1, a.2, (kp₀.1, kp₁.1)⟩ :
                CoreHashQuery Unit (DilComm ceParams) (FullPK (MLDSA.PublicKey ceParams) Unit))
                [(⟨(), ceComm 1, ceComm 1, (kp₀.1, kp₁.1)⟩, g₀)] <;>
              simpa only [hlk] using ha
          · cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [tsum_ite_eq]
              simpa only [Bool.false_eq_true, ↓reduceIte] using hcommProb false
            · simp only [↓reduceIte]
              exact PMF.tsum_coe _
        -- Evaluate `withdrawRunConditional` for each `b : Bool`
        have hcondB : ∀ b : Bool,
            ((withdrawRunConditional S.distHMLaw
              ceLazyAdversary () (kp₀.1, kp₁.1) ()
              (S.wSignLazy b (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1))).map
              fun (b', fresh) => decide (b' = b) && fresh) true =
            if b then 1 else (1 : ℝ≥0∞) / 10 := by
          intro b
          rw [withdrawRunConditional_eq]
          unfold ceLazyAdversary
          simp only [hdist, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
            ProbOracleComp.runWith_pure, withdrawHandler_inr, memoize, List.lookup_nil,
            PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, PMF.pure_map,
            List.not_mem_nil, not_false_eq_true, decide_true, Bool.and_true, Function.comp_def]
          simp only [Bind.bind, Pure.pure, PMF.bind_bind, PMF.pure_bind]
          rw [PMF.bind_apply]
          have hinner : ∀ g₀ : ZMod 2,
              ((S.wSignLazy b (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1) ()
                [(⟨(), ceComm 1, ceComm 1, (kp₀.1, kp₁.1)⟩, g₀)]).bind fun x =>
                  PMF.pure (decide ((!ceIsTargetComm x.1) = b))) true =
              if b then 1 else (1 : ℝ≥0∞) / 10 := fun g₀ => by
            simpa [PMF.map, Function.comp_def] using hstep b g₀
          rw [tsum_congr fun g₀ => by rw [hinner g₀], ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
        have hT := hcondB true
        have hF := hcondB false
        simp only [↓reduceIte, Bool.false_eq_true] at hT hF
        simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ↓reduceIte,
          Bool.false_eq_true]
        rw [hT, hF, ← mul_add, show (1 : ℝ≥0∞) + (1 : ℝ≥0∞) / 10 = (11 : ℝ≥0∞) / 10 by
          calc (1 : ℝ≥0∞) + (1 : ℝ≥0∞) / 10 = (10 : ℝ≥0∞) / 10 + (1 : ℝ≥0∞) / 10 := by
                rw [ENNReal.div_self (by norm_num) (by norm_num)]
            _ = (11 : ℝ≥0∞) / 10 := by rw [← ENNReal.add_div]; norm_num,
          div_eq_mul_inv, div_eq_mul_inv, mul_left_comm,
          ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        norm_num
      -- Combine the 4 equally likely key pairs `(b₀, b₁) ∈ Bool × Bool`
      rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
      simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
        Bool.false_eq_true, ↓reduceIte]
      have hrowB : ∀ b₀ : Bool,
          let kp₀ :=
            let kp := if b₀ then (cePK₁, ceSK₁) else (cePK₀, ceSK₀)
            (FullPK.mk kp.1 (), FullSK.mk ⟨kp.1, ()⟩ kp.2 ())
          ((PMF.uniformOfFintype Bool).bind fun b₁ =>
            let kp₁ :=
              let kp := if b₁ then (cePK₁, ceSK₁) else (cePK₀, ceSK₀)
              (FullPK.mk kp.1 (), FullSK.mk ⟨kp.1, ()⟩ kp.2 ())
            (PMF.uniformOfFintype Bool).bind fun b =>
              (withdrawRunConditional S.distHMLaw ceLazyAdversary () (kp₀.1, kp₁.1) ()
                (S.wSignLazy b (if b then kp₁.2 else kp₀.2) (kp₀.1, kp₁.1))).map
                fun (b', fresh) => decide (b' = b) && fresh) true =
          if b₀ then (1 : ℝ≥0∞) / 2 else (21 : ℝ≥0∞) / 40 := by
        intro b₀ kp₀
        rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
        simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
        cases b₀
        · have hFF := hother false false (by decide)
          simp only [kp₀, Bool.false_eq_true, ↓reduceIte] at hFF ⊢
          dsimp only at hFF hhit
          rw [hFF, hhit, ← mul_add, show (1 : ℝ≥0∞) / 2 = (10 : ℝ≥0∞) / 20 by
            rw [show (10 : ℝ≥0∞) = 1 * 10 by norm_num, show (20 : ℝ≥0∞) = 2 * 10 by norm_num,
              ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)],
            ← ENNReal.add_div, show (11 : ℝ≥0∞) + 10 = 21 by norm_num,
            div_eq_mul_inv, div_eq_mul_inv, mul_left_comm,
            ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
          norm_num
        · have hTT := hother true true (by decide)
          have hTF := hother true false (by decide)
          simp only [kp₀, Bool.false_eq_true, ↓reduceIte] at hTT hTF ⊢
          rw [hTT, hTF, ← mul_add, ← ENNReal.add_div, show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
            ENNReal.div_self (by norm_num) (by norm_num), mul_one, div_eq_mul_inv, one_mul]
      have hT0 := hrowB true
      have hF0 := hrowB false
      simp only [Bool.false_eq_true, ↓reduceIte] at hT0 hF0
      rw [hT0, hF0, ← mul_add, show (1 : ℝ≥0∞) / 2 = (20 : ℝ≥0∞) / 40 by
        rw [show (20 : ℝ≥0∞) = 1 * 20 by norm_num, show (40 : ℝ≥0∞) = 2 * 20 by norm_num,
          ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)],
        ← ENNReal.add_div, show (20 : ℝ≥0∞) + 21 = 41 by norm_num,
        div_eq_mul_inv, div_eq_mul_inv, mul_left_comm,
        ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
  have hreal : (withdrawAdv S (fun _ _ => ()) ceLazyAdversary : ℝ) = 41 / 80 := by
    rw [withdrawAdv_eq, Game.coe_succProbability, hgame, ENNReal.toReal_div]
    norm_num
  exact ⟨cePublicCore_hasWitnessFreeSim _, ceLazyAdversary_queryBounded, hreal, by linarith⟩

end Papers.arxiv_2607_05831
