module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Duarte Melo, "Symfrog-512:
   High-Capacity Sponge-Based AEAD Cipher (1024-bit State)", arXiv:2602.17900,
   https://arxiv.org/abs/2602.17900, DOI: https://doi.org/10.5281/zenodo.18705686. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2602_17900.Coupling
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1: IND-CPA Confidentiality Bound for SymFrog-512

This module proves Theorem 1 of `arXiv:2602.17900` (`main.tex:308–317`) in the ideal-permutation
model, in both the real-vs-ideal (`IND$-CPA`) formulation and the left-or-right (`LR`) guessing
and distinguishing formulations, together with a concrete Section 8.5 nonce-reuse distinguisher
and a joint non-vacuity witness.

## Main definitions

* `Papers.arxiv_2602_17900.LRQuery`, `LRSpec`, `lrPermCost`, `lrProject`, `lrRealGame`,
  `lrGuessGame`: left-or-right IND-CPA oracle interface and games for equal-length plaintext pairs.
* `Papers.arxiv_2602_17900.rawNonceReuseRealGame`, `rawNonceReuseIdealGame`: Section 8.5
  nonce-reuse distinguishing experiment.
* `Papers.arxiv_2602_17900.witnessAdvINDCPA`: concrete non-degenerate adversary making both a
  direct permutation query and a non-empty AEAD encryption query (`q = 5`).

## Main results

* `Papers.arxiv_2602_17900.indCpa_realIdeal_bound`: for any randomized adversary making at most
  `q` total permutation calls, `Adv^{ind$-cpa}(A) ≤ q(q - 1) / 2^(c + 1)`.
* `Papers.arxiv_2602_17900.indCpa_lr_guessing_bound`: exact LR guessing advantage
  `|Pr[guess = b] - 1/2| ≤ q(q - 1) / 2^(c + 1)`.
* `Papers.arxiv_2602_17900.indCpa_lr_distinguishing_bound`: unhalved LR distinguishing
  advantage `≤ 2 * q(q - 1) / 2^(c + 1)`.
* `Papers.arxiv_2602_17900.nonceReuse_distinguisher_advantage`: exact `255 / 256` distinguishing
  advantage under repeated-nonce encryption (Section 8.5, `main.tex:337–339`).
* `Papers.arxiv_2602_17900.nonvacuity_indCpa`: unconditional joint non-vacuity witness for
  Theorem 1.
-/

public section

namespace Papers.arxiv_2602_17900

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.RandomPermutation
open scoped ENNReal

/-! ### Theorem 1: Real-vs-Ideal (`IND$-CPA`) confidentiality bound -/

/-- Non-negativity of the birthday bound `q(q - 1) / 2^(c + 1)` for every natural `q`. -/
theorem birthday_bound_nonneg (q : ℕ) :
    (0 : ℝ) ≤ (q : ℝ) * ((q : ℝ) - 1) / (2 : ℝ) ^ (capacityBits + 1) := by
  cases q with
  | zero => simp
  | succ m =>
    have h1 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    have h2 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    exact div_nonneg (mul_nonneg h2 h1) (by positivity)

private theorem toOuterMeasure_fst_eq_map_true {α : Type*} (μ : PMF (Bool × α)) :
    μ.toOuterMeasure {y | y.1 = true} = (μ.map Prod.fst) true := by
  have hset : {y : Bool × α | y.1 = true} = Prod.fst ⁻¹' ({true} : Set Bool) := rfl
  rw [hset, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton]

/-- Deterministic-adversary IND$-CPA bound: for every deterministic adversary `D` with total
permutation-call budget at most `q`,
`|Pr[realDetRun(D) = true] - Pr[idealDetRun(D) = true]| ≤ q(q - 1) / 2^(c + 1)`. -/
theorem indCpa_realIdeal_det_bound (iv : IV) {D : OracleComp IdealAEADSpec Bool} {q : ℕ}
    (hcost : OracleComp.IsCostBounded aeadPermCost D q) :
    (Game.advantage ((realDetRun iv D).map Prod.fst) ((idealDetRun D).map Prod.fst) : ℝ) ≤
      (q : ℝ) * ((q : ℝ) - 1) / (2 : ℝ) ^ (capacityBits + 1) := by
  by_cases hlt4 : q < 4
  · rw [realDetRun_eq_idealDetRun_of_lt_four iv hlt4 hcost, Game.advantage_self]
    simpa using birthday_bound_nonneg q
  · by_cases hge : 2 ^ 257 ≤ q
    · have hle1 :
          (Game.advantage ((realDetRun iv D).map Prod.fst)
            ((idealDetRun D).map Prod.fst) : ℝ) ≤ 1 := by
        exact_mod_cast Game.advantage_le_one _ _
      exact hle1.trans (by simpa [capacityBits_eq] using one_le_birthday_bound_of_ge hge)
    · have hq4 : 4 ≤ q := by omega
      have hqlt : q < 2 ^ 257 := by omega
      have hreal := abs_sub_realDet_realForgetful_le iv hcost Prod.fst
      have hideal := abs_sub_idealDet_idealForgetful_le hcost Prod.fst
      have hcoup := abs_sub_toOuterMeasure_le_of_good_coupling
        (realForgetfulDetRun iv D) (idealForgetfulDetRun D) (shadowRun D)
        (fun r ↦ r.2.1)
        (fun r ↦ HasRawCollision iv r.1 r.2.2.1.directs r.2.2.1.rawCalls r.2.2.2)
        (shadowRun_map_ideal D)
        (shadowRun_good_le_realForgetful iv D)
        (fun y ↦ y.1 = true)
      rw [toOuterMeasure_fst_eq_map_true, toOuterMeasure_fst_eq_map_true] at hcoup
      have hbad_enn := shadowRun_bad_le_budget iv hcost
      have hfin1 : ((q - 1).choose 2 : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr (by positivity))
      have hfin2 : (q.choose 2 : ℝ≥0∞) * (2 ^ 1024 : ℝ≥0∞)⁻¹ ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr (by positivity))
      have hbad_real :
          ((shadowRun D).toOuterMeasure
            {r | HasRawCollision iv r.1 r.2.2.1.directs r.2.2.1.rawCalls r.2.2.2}).toReal ≤
          ((q - 1).choose 2 : ℝ) / (2 : ℝ) ^ 512 + (q.choose 2 : ℝ) / (2 : ℝ) ^ 1024 := by
        have hmono := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hbad_enn
        rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_inv,
          ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hmono
        simpa only [div_eq_mul_inv] using hmono
      have hcoup' := hcoup.trans hbad_real
      have htri :
          |(((realDetRun iv D).map Prod.fst) true).toReal -
            (((idealDetRun D).map Prod.fst) true).toReal| ≤
          ((q - 1).choose 2 : ℝ) / (2 : ℝ) ^ 512 + 3 * (q.choose 2 : ℝ) / (2 : ℝ) ^ 1024 := by
        have h1 := abs_sub_le
          (((realDetRun iv D).map Prod.fst) true).toReal
          (((realForgetfulDetRun iv D).map Prod.fst) true).toReal
          (((idealDetRun D).map Prod.fst) true).toReal
        have h2 := abs_sub_le
          (((realForgetfulDetRun iv D).map Prod.fst) true).toReal
          (((idealForgetfulDetRun D).map Prod.fst) true).toReal
          (((idealDetRun D).map Prod.fst) true).toReal
        rw [abs_sub_comm (((idealForgetfulDetRun D).map Prod.fst) true).toReal] at h2
        have h3 : ∀ x D : ℝ, 3 * x / D = x / D + x / D + x / D := fun _ _ ↦ by ring
        rw [h3]
        revert hreal hideal hcoup' h1 h2
        generalize (2 : ℝ) ^ 1024 = D
        generalize (2 : ℝ) ^ 512 = B
        intro hreal hideal hcoup' h1 h2
        linarith
      rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
      have hmarg := birthday_margin_small hq4 hqlt
      simpa only [capacityBits_eq] using htri.trans hmarg

/-- **Theorem 1 (`arXiv:2602.17900`, `main.tex:308–317`, IND$-CPA form)**:
For SymFrog-512 instantiated with an ideal 1024-bit permutation and any randomized nonce-respecting
adversary `A` making at most `q` total permutation calls (direct plus internal encryption calls),
`Adv^{ind$-cpa}(A) ≤ q(q - 1) / 2^(c + 1)` with `c = 512`. -/
theorem indCpa_realIdeal_bound (iv : IV) {A : ProbOracleComp IdealAEADSpec Bool} {q : ℕ}
    (hcost : OracleComp.IsCostBounded (Sum.elim (fun _ ↦ 0) aeadPermCost) A q) :
    (Game.advantage (realGame iv A) (idealGame A) : ℝ) ≤
      (q : ℝ) * ((q : ℝ) - 1) / (2 : ℝ) ^ (capacityBits + 1) := by
  simp only [realGame_eq_map, idealGame_eq_map, realRun_eq_coinLaw_bind, idealRun_eq_coinLaw_bind,
    PMF.map_bind]
  exact Game.advantage_bind_le _ _ _ fun ω ↦
    indCpa_realIdeal_det_bound iv (ProbOracleComp.isCostBounded_fixCoins hcost ω)

/-! ### Left-or-Right (LR) IND-CPA bounds -/

/-- Query alphabet for the left-or-right (LR) IND-CPA security game in the ideal-permutation
model: direct bidirectional queries to `π / π⁻¹` and equal-length plaintext pairs `(pt₀, pt₁)`. -/
inductive LRQuery where
  | perm (pq : PermQuery State)
  | lrEnc (n : Nonce) (ad : List Byte) (pt₀ pt₁ : List Byte) (hlen : pt₀.length = pt₁.length)

/-- Oracle response types for `LRQuery`. -/
abbrev LRSpec : OracleSpec LRQuery
  | .perm _ => State
  | .lrEnc _ _ pt₀ _ _ => Option (FixedBytes pt₀.length × Tag)

/-- Exact permutation-call cost of an LR query. -/
@[expose] def lrPermCost : LRQuery → ℕ
  | .perm _ => 1
  | .lrEnc _ ad pt₀ _ _ => symfrogPermCalls ad pt₀

/-- Length-cast equivalence `FixedBytes m ≃ FixedBytes n` preserving `toList`. -/
@[expose] def castFixedBytesEquiv {m n : ℕ} (h : m = n) : FixedBytes m ≃ FixedBytes n where
  toFun x i := x ⟨i.val, h ▸ i.isLt⟩
  invFun y i := y ⟨i.val, h.symm ▸ i.isLt⟩
  left_inv x := by
    funext i
    rfl
  right_inv y := by
    funext i
    rfl

private theorem toList_castFixedBytesEquiv {m n : ℕ} (h : m = n) (x : FixedBytes m) :
    (castFixedBytesEquiv h x).toList = x.toList := by
  apply List.ext_getElem
  · simp [FixedBytes.length_toList, h]
  · intro i hi₁ hi₂
    simp [FixedBytes.toList, castFixedBytesEquiv]

/-- Compile an LR adversary into an `IdealAEADSpec` adversary encrypting `pt₀` when `b = false`
and `pt₁` when `b = true`. -/
@[expose] def lrProject (b : Bool) {α : Type} :
    ProbOracleComp LRSpec α → ProbOracleComp IdealAEADSpec α
  | .pure a => .pure a
  | .liftBind (.inl k) cont => .liftBind (.inl k) fun c ↦ lrProject b (cont c)
  | .liftBind (.inr (.perm pq)) cont =>
      .liftBind (.inr (.perm pq)) fun y ↦ lrProject b (cont y)
  | .liftBind (.inr (.lrEnc n ad pt₀ pt₁ hlen)) cont =>
      if b then
        .liftBind (.inr (.enc n ad pt₁)) fun res ↦
          lrProject b (cont (res.map fun p ↦ (castFixedBytesEquiv hlen.symm p.1, p.2)))
      else
        .liftBind (.inr (.enc n ad pt₀)) fun res ↦
          lrProject b (cont res)

/-- `lrProject b` preserves the exact permutation-call budget `q` because `pt₀.length = pt₁.length`
implies `symfrogPermCalls ad pt₀ = symfrogPermCalls ad pt₁`. -/
theorem lrProject_isCostBounded (b : Bool) {α : Type} {A : ProbOracleComp LRSpec α} {q : ℕ}
    (hcost : OracleComp.IsCostBounded (Sum.elim (fun _ ↦ 0) lrPermCost) A q) :
    OracleComp.IsCostBounded (Sum.elim (fun _ ↦ 0) aeadPermCost) (lrProject b A) q := by
  induction A generalizing q with
  | pure a =>
    exact OracleComp.IsCostBounded.pure a q
  | liftBind qu cont ih =>
    rw [OracleComp.IsCostBounded.liftBind_iff] at hcost
    rcases hcost with ⟨hle, hcont⟩
    cases qu with
    | inl k =>
      simp only [lrProject, OracleComp.IsCostBounded.liftBind_iff]
      exact ⟨hle, fun c ↦ ih c (hcont c)⟩
    | inr lq =>
      cases lq with
      | perm pq =>
        simp only [lrProject, OracleComp.IsCostBounded.liftBind_iff]
        exact ⟨hle, fun y ↦ ih y (hcont y)⟩
      | lrEnc n ad pt₀ pt₁ hlen =>
        have hcalls : symfrogPermCalls ad pt₁ = symfrogPermCalls ad pt₀ := by
          simp only [symfrogPermCalls_eq, hlen]
        cases b with
        | false =>
          simp only [lrProject, Bool.false_eq_true, ↓reduceIte,
            OracleComp.IsCostBounded.liftBind_iff]
          exact ⟨hle, fun res ↦ ih res (hcont res)⟩
        | true =>
          simp only [lrProject, ↓reduceIte, OracleComp.IsCostBounded.liftBind_iff]
          refine ⟨by simpa [aeadPermCost_enc, lrPermCost, hcalls] using hle, fun res ↦ ?_⟩
          have hsub :
              q - Sum.elim (fun _ : ℕ ↦ 0) aeadPermCost (Sum.inr (.enc n ad pt₁)) =
                q - Sum.elim (fun _ : ℕ ↦ 0) lrPermCost (Sum.inr (.lrEnc n ad pt₀ pt₁ hlen)) := by
            simp [aeadPermCost_enc, lrPermCost, hcalls]
          rw [hsub]
          exact ih _ (hcont _)

private theorem idealRun_lrProject_aux {α : Type} (π : Equiv.Perm State)
    (A : ProbOracleComp LRSpec α) (log : List EncLogEntry) :
    ProbOracleComp.runWith (idealAEADOracle π) (lrProject true A) log =
      ProbOracleComp.runWith (idealAEADOracle π) (lrProject false A) log := by
  induction A generalizing log with
  | pure a =>
    simp [lrProject, ProbOracleComp.runWith]
  | liftBind qu cont ih =>
    cases qu with
    | inl k =>
      have hstep : ∀ (f : Fin (k + 1) → ProbOracleComp IdealAEADSpec α),
          ProbOracleComp.runWith (idealAEADOracle π) (.liftBind (Sum.inl k) f) log =
            (ProbComp.unifOracle k).bind fun c ↦
              ProbOracleComp.runWith (idealAEADOracle π) (f c) log := fun f ↦ by
        change OracleComp.runWith _
          (OracleComp.query (spec := probOracleSpec IdealAEADSpec) (Sum.inl k) >>= f) log = _
        rw [OracleComp.runWith_bind, OracleComp.runWith_query]
        simp only [OracleComp.sumHandler, PMF.bind_map, Function.comp_def]
        rfl
      simp only [lrProject, hstep]
      exact congrArg (PMF.bind _) (funext fun c ↦ ih c log)
    | inr lq =>
      cases lq with
      | perm pq =>
        have hstep : ∀ (f : State → ProbOracleComp IdealAEADSpec α),
            ProbOracleComp.runWith (idealAEADOracle π) (.liftBind (Sum.inr (.perm pq)) f) log =
              ProbOracleComp.runWith (idealAEADOracle π) (f (evalPerm π pq)) log := fun f ↦ by
          change OracleComp.runWith _
            (OracleComp.query (spec := probOracleSpec IdealAEADSpec)
              (Sum.inr (IdealAEADQuery.perm pq)) >>= f) log = _
          rw [OracleComp.runWith_bind, OracleComp.runWith_query]
          simp only [OracleComp.sumHandler, idealAEADOracle_perm, PMF.pure_bind]
          rfl
        simp only [lrProject, hstep]
        exact ih (evalPerm π pq) log
      | lrEnc n ad pt₀ pt₁ hlen =>
        have hstep : ∀ (pt : List Byte)
            (f : Option (FixedBytes pt.length × Tag) → ProbOracleComp IdealAEADSpec α),
            ProbOracleComp.runWith (idealAEADOracle π) (.liftBind (Sum.inr (.enc n ad pt)) f) log =
              if n ∈ log.map Prod.fst then
                ProbOracleComp.runWith (idealAEADOracle π) (f none) log
              else
                (PMF.uniformOfFintype (FixedBytes pt.length × Tag)).bind fun res ↦
                  ProbOracleComp.runWith (idealAEADOracle π) (f (some res))
                    ((n, ad, res.1.toList, res.2) :: log) := fun pt f ↦ by
          change OracleComp.runWith _
            (OracleComp.query (spec := probOracleSpec IdealAEADSpec)
              (Sum.inr (IdealAEADQuery.enc n ad pt)) >>= f) log = _
          rw [OracleComp.runWith_bind, OracleComp.runWith_query]
          by_cases hseen : n ∈ log.map Prod.fst
          · simp only [OracleComp.sumHandler, idealAEADOracle_enc_of_mem _ _ _ _ hseen, hseen,
              ↓reduceIte, PMF.pure_bind]
            rfl
          · simp only [OracleComp.sumHandler, idealAEADOracle_enc_of_not_mem _ _ _ _ hseen, hseen,
              ↓reduceIte, PMF.bind_map, Function.comp_def]
            rfl
        simp only [lrProject, ↓reduceIte, Bool.false_eq_true, hstep]
        by_cases hseen : n ∈ log.map Prod.fst
        · simp only [hseen, ↓reduceIte, Option.map_none]
          exact ih none log
        · simp only [hseen, ↓reduceIte, Option.map_some]
          let e : FixedBytes pt₁.length × Tag ≃ FixedBytes pt₀.length × Tag :=
            Equiv.prodCongr (castFixedBytesEquiv hlen.symm) (Equiv.refl Tag)
          have hlhs_eq :
              ((PMF.uniformOfFintype (FixedBytes pt₁.length × Tag)).bind fun res ↦
                ProbOracleComp.runWith (idealAEADOracle π)
                  (lrProject true (cont (some (castFixedBytesEquiv hlen.symm res.1, res.2))))
                  ((n, ad, res.1.toList, res.2) :: log)) =
              (((PMF.uniformOfFintype (FixedBytes pt₁.length × Tag)).map e).bind fun res₀ ↦
                ProbOracleComp.runWith (idealAEADOracle π)
                  (lrProject true (cont (some res₀)))
                  ((n, ad, res₀.1.toList, res₀.2) :: log)) := by
            rw [PMF.bind_map]
            refine congrArg (PMF.bind _) (funext fun res ↦ ?_)
            simp only [Function.comp_apply, e, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
              toList_castFixedBytesEquiv]
          rw [hlhs_eq, uniformOfFintype_map_equiv]
          refine congrArg (PMF.bind _) (funext fun res₀ ↦ ?_)
          exact ih (some res₀) ((n, ad, res₀.1.toList, res₀.2) :: log)

/-- In the ideal world, `lrProject true A` and `lrProject false A` have identical game
distributions because equal-length plaintexts yield identical uniform ciphertext lengths. -/
theorem idealGame_lrProject_eq (A : ProbOracleComp LRSpec Bool) :
    idealGame (lrProject true A) = idealGame (lrProject false A) := by
  simp only [idealGame_eq_map, idealRun_eq_bind]
  refine congrArg (fun p : PMF (Bool × List EncLogEntry) ↦ p.map Prod.fst) ?_
  exact congrArg (PMF.bind _) (funext fun π ↦ idealRun_lrProject_aux π A [])

/-- Real-world LR game with challenge bit `b`. -/
@[expose] noncomputable def lrRealGame (iv : IV) (b : Bool) (A : ProbOracleComp LRSpec Bool) :
    Game :=
  realGame iv (lrProject b A)

/-- Standard LR bit-guessing game: draw `b ← Unif(Bool)`, run `A` against `lrRealGame iv b A`,
and output `true` iff the adversary's bit guess equals `b`. -/
@[expose] noncomputable def lrGuessGame (iv : IV) (A : ProbOracleComp LRSpec Bool) : Game :=
  (PMF.uniformOfFintype Bool).bind fun b ↦ (lrRealGame iv b A).map fun guess ↦ (guess == b)

/-- **Theorem 1 (unhalved LR distinguishing advantage)**:
`|Pr[LR_0(A) = true] - Pr[LR_1(A) = true]| ≤ 2 * q(q - 1) / 2^(c + 1)`. -/
theorem indCpa_lr_distinguishing_bound (iv : IV) {A : ProbOracleComp LRSpec Bool} {q : ℕ}
    (hcost : OracleComp.IsCostBounded (Sum.elim (fun _ ↦ 0) lrPermCost) A q) :
    (Game.advantage (lrRealGame iv false A) (lrRealGame iv true A) : ℝ) ≤
      2 * ((q : ℝ) * ((q : ℝ) - 1) / (2 : ℝ) ^ (capacityBits + 1)) := by
  have h0 := indCpa_realIdeal_bound iv (lrProject_isCostBounded false hcost)
  have h1 := indCpa_realIdeal_bound iv (lrProject_isCostBounded true hcost)
  rw [idealGame_lrProject_eq A] at h1
  have htri :
      (Game.advantage (lrRealGame iv false A) (lrRealGame iv true A) : ℝ) ≤
        (Game.advantage (lrRealGame iv false A) (idealGame (lrProject false A)) : ℝ) +
          (Game.advantage (idealGame (lrProject false A)) (lrRealGame iv true A) : ℝ) := by
    exact_mod_cast Game.advantage_triangle (lrRealGame iv false A)
      (idealGame (lrProject false A)) (lrRealGame iv true A)
  rw [Game.advantage_comm (idealGame (lrProject false A))] at htri
  unfold lrRealGame at htri ⊢
  linarith

/-- **Theorem 1 (`arXiv:2602.17900`, `main.tex:308–317`, LR guessing advantage)**:
`|Pr[guess = b] - 1/2| ≤ q(q - 1) / 2^(c + 1)`. -/
theorem indCpa_lr_guessing_bound (iv : IV) {A : ProbOracleComp LRSpec Bool} {q : ℕ}
    (hcost : OracleComp.IsCostBounded (Sum.elim (fun _ ↦ 0) lrPermCost) A q) :
    (Game.guessingAdvantage (lrGuessGame iv A) : ℝ) ≤
      (q : ℝ) * ((q : ℝ) - 1) / (2 : ℝ) ^ (capacityBits + 1) := by
  let xorGame : Game :=
    (PMF.uniformOfFintype Bool).bind fun b ↦ (lrRealGame iv b A).map fun g ↦ (g ^^ b)
  have hnot : lrGuessGame iv A = xorGame.map Bool.not := by
    simp only [lrGuessGame, xorGame, PMF.map_bind, PMF.map_comp]
    refine congrArg (PMF.bind _) (funext fun b ↦ ?_)
    refine congrArg (fun f ↦ (lrRealGame iv b A).map f) (funext fun g ↦ ?_)
    cases g <;> cases b <;> rfl
  have hsucc_not :
      (Game.succProbability (lrGuessGame iv A) : ℝ) =
        1 - (Game.succProbability xorGame : ℝ) := by
    rw [hnot, Game.succProbability_not, Game.failProbability_eq]
    have hle : Game.succProbability xorGame ≤ 1 := Game.succProbability_le_one _
    exact_mod_cast NNReal.coe_sub hle
  have hxor := Game.succProbability_uniform_bool_xor (fun b ↦ lrRealGame iv b A)
  have hguess_eq :
      (Game.guessingAdvantage (lrGuessGame iv A) : ℝ) =
        (Game.advantage (lrRealGame iv false A) (lrRealGame iv true A) : ℝ) / 2 := by
    rw [Game.coe_guessingAdvantage, hsucc_not, hxor, Game.coe_advantage]
    have halg :
        1 - (1 + (Game.succProbability (lrRealGame iv false A) : ℝ) -
          (Game.succProbability (lrRealGame iv true A) : ℝ)) / 2 - 1 / 2 =
        -((Game.succProbability (lrRealGame iv false A) : ℝ) -
          (Game.succProbability (lrRealGame iv true A) : ℝ)) / 2 := by ring
    rw [halg, neg_div, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hguess_eq]
  have hdist := indCpa_lr_distinguishing_bound iv hcost
  linarith

/-! ### Section 8.5: Nonce-reuse distinguisher -/

/-- Real-world 2-query nonce-reuse distinguishing experiment (`main.tex:337–339`): encrypts `[0]`
and `[1]` under the same `(iv, k, n, ad)` and outputs `true` iff `ct₁[0] ⊕ ct₂[0] = 1`. -/
@[expose] noncomputable def rawNonceReuseRealGame (iv : IV) (n : Nonce) (ad : List Byte) : Game :=
  (PMF.uniformOfFintype Key).bind fun k ↦
    (PMF.uniformOfFintype (Equiv.Perm State)).map fun (π : Equiv.Perm State) ↦
      let c₁ := symfrogEncryptFixed π iv k n ad [0]
      let c₂ := symfrogEncryptFixed π iv k n ad [1]
      decide (byteXor (c₁.1 ⟨0, by decide⟩) (c₂.1 ⟨0, by decide⟩) = 1)

/-- Ideal-world 2-query distinguishing experiment: draws two independent uniform 1-byte
ciphertexts and outputs `true` iff `ct₁[0] ⊕ ct₂[0] = 1`. -/
@[expose] noncomputable def rawNonceReuseIdealGame : Game :=
  (PMF.uniformOfFintype (FixedBytes 1)).bind fun c₁ ↦
    (PMF.uniformOfFintype (FixedBytes 1)).map fun c₂ ↦
      decide (byteXor (c₁ ⟨0, by decide⟩) (c₂ ⟨0, by decide⟩) = 1)

/-- Under real SymFrog-512 with a reused nonce, the 2-query XOR distinguisher outputs `true` with
probability `1` (Section 8.5, `main.tex:337–339`). -/
theorem rawNonceReuseRealGame_eq_pure_true (iv : IV) (n : Nonce) (ad : List Byte) :
    rawNonceReuseRealGame iv n ad = PMF.pure true := by
  have hinner : ∀ (k : Key) (π : Equiv.Perm State),
      decide (byteXor
        ((symfrogEncryptFixed π iv k n ad [0]).1 ⟨0, by decide⟩)
        ((symfrogEncryptFixed π iv k n ad [1]).1 ⟨0, by decide⟩) = 1) = true := fun k π ↦ by
    have h0 : (symfrogEncryptFixed π iv k n ad [0]).1 ⟨0, by decide⟩ =
        (symfrogEncrypt π iv k n ad [0]).1[0]'(by rw [length_symfrogEncrypt_ct]; decide) := by
      simp [symfrogEncryptFixed_fst, ofListExact_apply]
    have h1 : (symfrogEncryptFixed π iv k n ad [1]).1 ⟨0, by decide⟩ =
        (symfrogEncrypt π iv k n ad [1]).1[0]'(by rw [length_symfrogEncrypt_ct]; decide) := by
      simp [symfrogEncryptFixed_fst, ofListExact_apply]
    rw [h0, h1, nonceReuse_first_block_xor π iv k n ad [0] [1] 0 (by decide) (by decide)
      (by decide)]
    decide
  unfold rawNonceReuseRealGame
  have hinner_pmf : ∀ k : Key,
      ((PMF.uniformOfFintype (Equiv.Perm State)).map fun (π : Equiv.Perm State) ↦
        let c₁ := symfrogEncryptFixed π iv k n ad [0]
        let c₂ := symfrogEncryptFixed π iv k n ad [1]
        decide (byteXor (c₁.1 ⟨0, by decide⟩) (c₂.1 ⟨0, by decide⟩) = 1)) = PMF.pure true := by
    intro k
    have hfun : (fun π : Equiv.Perm State ↦
        let c₁ := symfrogEncryptFixed π iv k n ad [0]
        let c₂ := symfrogEncryptFixed π iv k n ad [1]
        decide (byteXor (c₁.1 ⟨0, by decide⟩) (c₂.1 ⟨0, by decide⟩) = 1)) = fun _ ↦ true :=
      funext fun π ↦ hinner k π
    rw [hfun, ← PMF.bind_pure_comp]
    exact PMF.bind_const _ _
  exact (congrArg (PMF.bind _) (funext hinner_pmf)).trans (PMF.bind_const _ _)

/-- Against independent uniform 1-byte ciphertexts, the 2-query XOR distinguisher outputs `true`
with probability `1 / 256`. -/
theorem rawNonceReuseIdealGame_succProbability :
    (Game.succProbability rawNonceReuseIdealGame : ℝ) = (256 : ℝ)⁻¹ := by
  have hev : ∀ c₁ : FixedBytes 1,
      ((PMF.uniformOfFintype (FixedBytes 1)).map fun c₂ ↦
        decide (byteXor (c₁ ⟨0, by decide⟩) (c₂ ⟨0, by decide⟩) = 1)) true = (256 : ℝ≥0∞)⁻¹ := by
    intro c₁
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    have hset :
        (fun c₂ : FixedBytes 1 ↦
          decide (byteXor (c₁ ⟨0, by decide⟩) (c₂ ⟨0, by decide⟩) = 1)) ⁻¹' {true} =
        {c₂ : FixedBytes 1 |
          c₂ = fun _ ↦ byteXor (c₁ ⟨0, by decide⟩) 1} := by
      ext c₂
      simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, Set.mem_ofPred_eq]
      constructor
      · intro h
        funext i
        have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
        subst hi
        calc
          c₂ ⟨0, by decide⟩ = byteXor (c₁ ⟨0, by decide⟩)
              (byteXor (c₁ ⟨0, by decide⟩) (c₂ ⟨0, by decide⟩)) := by
            rw [← byteXor_assoc, byteXor_self, byteXor_comm, byteXor_zero]
          _ = byteXor (c₁ ⟨0, by decide⟩) 1 := by rw [h]
      · intro h
        rw [h, ← byteXor_assoc, byteXor_self, byteXor_comm, byteXor_zero]
    rw [hset, toOuterMeasure_uniform_eq_singleton]
    have hcard : Fintype.card (FixedBytes 1) = 256 := by
      simp [FixedBytes, Byte]
    rw [hcard]
    norm_num
  rw [Game.coe_succProbability]
  simp only [rawNonceReuseIdealGame, PMF.bind_apply, hev, ENNReal.tsum_mul_right, PMF.tsum_coe,
    one_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]

/-- **Section 8.5 nonce-reuse distinguishing advantage (`main.tex:337–339`)**:
Reusing a single nonce across two 1-byte plaintexts breaks IND-CPA with exact advantage
`255 / 256` (showing that the nonce-respecting hypothesis in Theorem 1 is essential). -/
theorem nonceReuse_distinguisher_advantage (iv : IV) (n : Nonce) (ad : List Byte) :
    (Game.advantage (rawNonceReuseRealGame iv n ad) rawNonceReuseIdealGame : ℝ) = 255 / 256 := by
  rw [Game.coe_advantage, rawNonceReuseRealGame_eq_pure_true,
    rawNonceReuseIdealGame_succProbability, Game.coe_succProbability, PMF.pure_apply_self,
    ENNReal.toReal_one]
  norm_num

/-! ### Joint non-vacuity witness for Theorem 1 -/

/-- Non-degenerate randomized IND-CPA adversary making one direct permutation query (cost `1`)
followed by one encryption query on non-empty AD `[1]` and non-empty plaintext `[42]` (cost `4`),
for exact total permutation-call budget `q = 5`. -/
@[expose] def witnessAdvINDCPA : ProbOracleComp IdealAEADSpec Bool :=
  .liftBind (Sum.inr (.perm (.forward (zeroBytes 64, zeroBytes 64)))) fun s ↦
    .liftBind (Sum.inr (.enc (zeroBytes 32) [1] [42])) fun res ↦
      match res with
      | none => .pure false
      | some (_, tag) => .pure (decide (byteXor (s.1 ⟨0, by decide⟩) (tag ⟨0, by decide⟩) ≠ 0))

/-- Exact permutation-call cost bound `q = 5` for `witnessAdvINDCPA`. -/
theorem isCostBounded_witnessAdvINDCPA :
    OracleComp.IsCostBounded (Sum.elim (fun _ ↦ 0) aeadPermCost) witnessAdvINDCPA 5 := by
  unfold witnessAdvINDCPA
  rw [OracleComp.IsCostBounded.liftBind_iff]
  refine ⟨by decide, fun _ ↦ ?_⟩
  rw [OracleComp.IsCostBounded.liftBind_iff]
  refine ⟨by simp [aeadPermCost_enc, symfrogPermCalls_eq], fun res ↦ ?_⟩
  cases res with
  | none => exact OracleComp.IsCostBounded.pure false _
  | some _ => exact OracleComp.IsCostBounded.pure _ _

/-- Unconditional joint non-vacuity witness for Theorem 1 (`indCpa_realIdeal_bound`) at `q = 5`
with explicit positive upper bound `20 / 2^513`. -/
theorem nonvacuity_indCpa (iv : IV) :
    OracleComp.IsCostBounded (Sum.elim (fun _ ↦ 0) aeadPermCost) witnessAdvINDCPA 5 ∧
      (Game.advantage (realGame iv witnessAdvINDCPA) (idealGame witnessAdvINDCPA) : ℝ) ≤
        (5 : ℝ) * ((5 : ℝ) - 1) / (2 : ℝ) ^ (capacityBits + 1) :=
  ⟨isCostBounded_witnessAdvINDCPA, indCpa_realIdeal_bound iv isCostBounded_witnessAdvINDCPA⟩

end Papers.arxiv_2602_17900
