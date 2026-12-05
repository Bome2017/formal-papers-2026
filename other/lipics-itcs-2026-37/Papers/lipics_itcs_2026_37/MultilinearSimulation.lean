module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijie Chen, Yang Hu, and Hanlin Ren, "New
   Algebrization Barriers to Circuit Lower Bounds via Communication Complexity of Missing-String",
   lipics-itcs-2026-37, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.37. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Operations
public import Papers.lipics_itcs_2026_37.Defs

import CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient
import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multilinear Extension Splitting, Query Locality, and Theorem 15 Simulation

This module establishes the algebraic and communication-theoretic foundations of Section 2.2:

- **Uniqueness of multilinear extensions** (`multilinearExtension_unique`): over any commutative
  ring `R`, `Cslib.BitString.multilinearExtension g` is the unique polynomial in
  `MvPolynomial.restrictDegree ι R 1` agreeing with `g` on the Boolean cube `{0, 1}^ι`
  (Definition 14).
- **First-bit linear splitting** (`eval_multilinearExtension_split_first`, `mleEval_split_first`):
  for any oracle `A`,
  `Ã_{m, 𝔽}(z) = (1 - z 0) * Ã₀_{m-1, 𝔽}(tail z) + z 0 * Ã₁_{m-1, 𝔽}(tail z)`.
- **Query-length locality** (`runWithCoins_mleOracle_congr`, `machineProb_mleOracle_congr`): a
  `fuel`-step run of any `MultiTapePTM` against `mleOracle A` depends only on `A` on strings of
  length at most `fuel`.
- **Theorem 15** (`theorem15_det_simulation`, `theorem15_coins_simulation`,
  `theorem15_postBPP_simulation`): any `T`-time machine querying `mleOracle A` is simulated by a
  communication protocol where Alice holds `oracleHalf A false` and Bob holds `oracleHalf A true`,
  using at most `2 * T ^ 2` bits of communication (hence `O(T ^ 3)`).
-/

public section

namespace Papers.lipics_itcs_2026_37

open Cslib Cslib.Communication Cslib.BitString MvPolynomial Turing Turing.MultiTapePTM

/-! ### Uniqueness and First-Bit Splitting of Multilinear Extensions (Def 14) -/

/-- **Uniqueness of the multilinear extension** (Definition 14): over any commutative ring `R`,
`Cslib.BitString.multilinearExtension g` is the unique polynomial of individual degree at most `1`
that agrees with `g` on the Boolean cube `{0, 1}^ι`. -/
theorem multilinearExtension_unique {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (g : (ι → Bool) → R) (P : MvPolynomial ι R)
    (hdeg : P ∈ MvPolynomial.restrictDegree ι R 1)
    (heval : ∀ x : ι → Bool, MvPolynomial.eval (BitString.bitPoint x) P = g x) :
    P = BitString.multilinearExtension g := by
  rw [BitString.eq_multilinearExtension_of_mem_restrictDegree hdeg]
  congr 1
  exact funext heval

/-- **First-bit linear splitting identity** for multilinear extensions over any commutative ring
`R`: `eval z (multilinearExtension g) = (1 - z 0) * eval (tail z) (multilinearExtension g₀) +
  z 0 * eval (tail z) (multilinearExtension g₁)`. -/
theorem eval_multilinearExtension_split_first {R : Type*} [CommRing R] {m : ℕ}
    (g : BitString (m + 1) → R) (z : Fin (m + 1) → R) :
    MvPolynomial.eval z (BitString.multilinearExtension g) =
      (1 - z 0) * MvPolynomial.eval (Fin.tail z)
          (BitString.multilinearExtension (fun x' => g (Fin.cons false x'))) +
        z 0 * MvPolynomial.eval (Fin.tail z)
          (BitString.multilinearExtension (fun x' => g (Fin.cons true x'))) := by
  rw [BitString.eval_multilinearExtension_eq_sum, BitString.eval_multilinearExtension_eq_sum,
    BitString.eval_multilinearExtension_eq_sum]
  rw [Finset.mul_sum, Finset.mul_sum]
  let equiv : Bool × BitString m ≃ BitString (m + 1) :=
    Fin.consEquiv (fun _ : Fin (m + 1) => Bool)
  rw [← Fintype.sum_equiv equiv
    (fun p : Bool × BitString m =>
      g (Fin.cons p.1 p.2) * MvPolynomial.eval z (BitString.indicatorPoly (Fin.cons p.1 p.2)))
    (fun a : BitString (m + 1) => g a * MvPolynomial.eval z (BitString.indicatorPoly a))
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun x' _ => ?_
    rw [BitString.eval_indicatorPoly_apply, BitString.eval_indicatorPoly_apply, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Bool.false_eq_true, ite_false, Fin.cons_succ, Fin.tail]
    ring
  · refine Finset.sum_congr rfl fun x' _ => ?_
    rw [BitString.eval_indicatorPoly_apply, BitString.eval_indicatorPoly_apply, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, ite_true, Fin.cons_succ, Fin.tail]
    ring

/-- Evaluate one half-oracle `H` on the tail of an `MleQuery` `q` (arity `q.arity - 1`). -/
@[expose]
noncomputable def mleHalfEval (H : Language Bool) (q : MleQuery) : q.field.Carrier :=
  let m' := q.arity - 1
  let zTail : Fin m' → q.field.Carrier :=
    fun i => q.point ⟨i.val + 1, by omega⟩
  MvPolynomial.eval zTail
    (BitString.multilinearExtension
      (fun x' : BitString m' => if H.slice m' x' then (1 : q.field.Carrier) else 0))

/-- **First-bit splitting for `mleEval`**: `mleEval A q` is an affine combination of
`mleHalfEval (oracleHalf A false) q` (known to Alice) and `mleHalfEval (oracleHalf A true) q`
(known to Bob) with coefficients `1 - q.point 0` and `q.point 0`. -/
theorem mleEval_split_first (A : Language Bool) (q : MleQuery) :
    mleEval A q =
      (1 - q.point ⟨0, q.harity⟩) * mleHalfEval (oracleHalf A false) q +
      q.point ⟨0, q.harity⟩ * mleHalfEval (oracleHalf A true) q := by
  classical
  cases q with
  | mk F m hm pt =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
    rw [mleEval_eq_eval]
    unfold mleHalfEval
    dsimp only [Nat.add_sub_cancel]
    have hsplit := eval_multilinearExtension_split_first
      (g := fun x : BitString (m' + 1) => if A.slice (m' + 1) x then (1 : F.Carrier) else 0)
      (z := pt)
    rw [hsplit]
    have hslice0 : (fun x' : BitString m' =>
        if A.slice (m' + 1) (Fin.cons false x') then (1 : F.Carrier) else 0) =
        (fun x' : BitString m' =>
          if (oracleHalf A false).slice m' x' then (1 : F.Carrier) else 0) := by
      funext x'
      have hiff : A.slice (m' + 1) (Fin.cons false x') = (oracleHalf A false).slice m' x' := by
        rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, Language.slice_eq_true_iff, List.ofFn_succ]
        exact Iff.rfl
      rw [hiff]
    have hslice1 : (fun x' : BitString m' =>
        if A.slice (m' + 1) (Fin.cons true x') then (1 : F.Carrier) else 0) =
        (fun x' : BitString m' =>
          if (oracleHalf A true).slice m' x' then (1 : F.Carrier) else 0) := by
      funext x'
      have hiff : A.slice (m' + 1) (Fin.cons true x') = (oracleHalf A true).slice m' x' := by
        rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, Language.slice_eq_true_iff, List.ofFn_succ]
        exact Iff.rfl
      rw [hiff]
    rw [hslice0, hslice1]
    rfl

/-! ### Query-Length Locality of `mleOracle` Runs -/

/-- If two oracles `A, B` agree on all words of length at most `L`, then `mleOracle A` and
`mleOracle B` agree on every query word of length at most `L`. -/
theorem mleOracle_eq_of_agree_le {A B : Language Bool} {L : ℕ}
    (hAB : ∀ w : List Bool, w.length ≤ L → (w ∈ A ↔ w ∈ B))
    {w : List Bool} (hw : w.length ≤ L) :
    mleOracle A w = mleOracle B w := by
  cases hdec : decodeMleQuery w with
  | none =>
    rw [mleOracle_eq_nil_of_decode_none A hdec, mleOracle_eq_nil_of_decode_none B hdec]
  | some q =>
    rw [mleOracle_eq_of_decode_some A hdec, mleOracle_eq_of_decode_some B hdec]
    have hq_len : q.arity ≤ L := by
      have henc := encodeMleQuery_eq_of_decodeMleQuery_eq_some hdec
      exact (arity_le_length_encodeMleQuery q).trans (henc.symm ▸ hw)
    have hslice : A.slice q.arity = B.slice q.arity := by
      funext x
      rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, Language.slice_eq_true_iff]
      exact hAB (List.ofFn x) (by simpa using hq_len)
    have heval : mleEval A q = mleEval B q := by
      rw [mleEval_eq_eval, mleEval_eq_eval, hslice]
    rw [heval]

private theorem runConfigWithCoins_mleOracle_congr {k : ℕ} {Control : Type}
    (M : MultiTapePTM k Bool Control Unit) {A B : Language Bool} {L : ℕ}
    (hAB : ∀ w : List Bool, w.length ≤ L → (w ∈ A ↔ w ∈ B))
    {input : List Bool} :
    ∀ (fuel : ℕ) (cfg : MultiTapeMachine.Config k Bool Control Unit input),
      (cfg.channels ()).queryBuffer.length + fuel ≤ L →
      ∀ (coins : BitString fuel),
        runConfigWithCoins M (mleOracle A) fuel cfg coins =
          runConfigWithCoins M (mleOracle B) fuel cfg coins
  | 0, _, _, _ => rfl
  | fuel + 1, cfg, hlen, coins => by
    unfold runConfigWithCoins
    cases hs : cfg.tapes.state with
    | none => rfl
    | some st =>
      dsimp only
      cases htr : M.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols
          (coins 0) with
      | step action symbol move =>
        dsimp only
        apply runConfigWithCoins_mleOracle_congr M hAB fuel (cfg.step action symbol move)
        · have hstep : ((cfg.step action symbol move).channels ()).queryBuffer.length ≤
              (cfg.channels ()).queryBuffer.length + 1 := by
            simpa only [MultiTapeMachine.Config.step, List.length_append] using
              Nat.add_le_add_left (symbol ()).length_toList_le _
          omega
      | query op next =>
        dsimp only
        cases op
        have hw : (cfg.channels ()).queryBuffer.length ≤ L := by omega
        rw [mleOracle_eq_of_agree_le hAB hw]
        apply runConfigWithCoins_mleOracle_congr M hAB fuel
          (cfg.receive () next (mleOracle B (cfg.channels ()).queryBuffer))
        · simp [MultiTapeMachine.Config.receive]
          omega

/-- **Query-length locality**: a `fuel`-step run of `M` against `mleOracle A` depends only on `A`
on words of length at most `fuel`. -/
theorem runWithCoins_mleOracle_congr {k : ℕ} {Control : Type}
    (M : MultiTapePTM k Bool Control Unit) {A B : Language Bool} {fuel : ℕ}
    (hAB : ∀ w : List Bool, w.length ≤ fuel → (w ∈ A ↔ w ∈ B))
    (input : List Bool) (coins : BitString fuel) :
    runWithCoins M (mleOracle A) fuel input coins =
      runWithCoins M (mleOracle B) fuel input coins := by
  apply runConfigWithCoins_mleOracle_congr M hAB fuel (M.initialConfig input)
  simp [MultiTapeMachine.initialConfig]

/-- **Probabilistic query-length locality**: `machineProb` of `M` run for `fuel` steps against
`mleOracle A` depends only on `A` on words of length at most `fuel`. -/
theorem machineProb_mleOracle_congr {k : ℕ} {Control : Type}
    (M : MultiTapePTM k Bool Control Unit) {A B : Language Bool} {fuel : ℕ}
    (hAB : ∀ w : List Bool, w.length ≤ fuel → (w ∈ A ↔ w ∈ B))
    (input : List Bool) (P : List Bool → Prop) :
    machineProb M (mleOracle A) fuel input P = machineProb M (mleOracle B) fuel input P := by
  classical
  rw [machineProb_eq_card_div, machineProb_eq_card_div]
  have hset : (Finset.univ.filter fun coins : BitString fuel =>
      P (runWithCoins M (mleOracle A) fuel input coins)) =
      (Finset.univ.filter fun coins : BitString fuel =>
        P (runWithCoins M (mleOracle B) fuel input coins)) := by
    ext coins
    simp [runWithCoins_mleOracle_congr M hAB input coins]
  rw [hset]

/-! ### Theorem 15: Communication Simulation of `mleOracle` Machines -/

/-- Left inverse of `F.encElem : F.Carrier ↪ BitString F.elemBits`. -/
private noncomputable def decFieldElem (F : FiniteFieldSpec) :
    BitString F.elemBits → F.Carrier :=
  Function.invFun F.encElem

private theorem decFieldElem_encElem (F : FiniteFieldSpec) (a : F.Carrier) :
    decFieldElem F (F.encElem a) = a :=
  Function.leftInverse_invFun F.encElem.injective a

/-- Recursive deterministic communication protocol simulating `runConfigWithCoins M (mleOracle A)`
where Alice holds `A₀ = oracleHalf A false` and Bob holds `A₁ = oracleHalf A true`. -/
private noncomputable def simConfigProtocol {k : ℕ} {Control : Type}
    (M : MultiTapePTM k Bool Control Unit) {input : List Bool} :
    (fuel : ℕ) → MultiTapeMachine.Config k Bool Control Unit input → BitString fuel →
      Protocol (Language Bool) (Language Bool) (List Bool)
  | 0, cfg, _ => Protocol.output cfg.tapes.output
  | fuel + 1, cfg, coins =>
    match cfg.tapes.state with
    | none => Protocol.output cfg.tapes.output
    | some st =>
      match M.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols (coins 0) with
      | .step action symbol move =>
        simConfigProtocol M fuel (cfg.step action symbol move) (Fin.tail coins)
      | .query op next =>
        let w := (cfg.channels op).queryBuffer
        match decodeMleQuery w with
        | none =>
          simConfigProtocol M fuel (cfg.receive op next []) (Fin.tail coins)
        | some q =>
          Protocol.aliceSend q.field.elemBits (fun A₀ => q.field.encElem (mleHalfEval A₀ q))
            fun m₀ =>
              Protocol.bobSend q.field.elemBits (fun A₁ => q.field.encElem (mleHalfEval A₁ q))
                fun m₁ =>
                  let v₀ := decFieldElem q.field m₀
                  let v₁ := decFieldElem q.field m₁
                  let val := (1 - q.point ⟨0, q.harity⟩) * v₀ + q.point ⟨0, q.harity⟩ * v₁
                  let ans := List.ofFn (q.field.encElem val)
                  simConfigProtocol M fuel (cfg.receive op next ans) (Fin.tail coins)

private theorem run_simConfigProtocol {k : ℕ} {Control : Type}
    (M : MultiTapePTM k Bool Control Unit) (A : Language Bool) {input : List Bool} :
    ∀ (fuel : ℕ) (cfg : MultiTapeMachine.Config k Bool Control Unit input) (coins : BitString fuel),
      (simConfigProtocol M fuel cfg coins).run (oracleHalf A false) (oracleHalf A true) =
        runConfigWithCoins M (mleOracle A) fuel cfg coins
  | 0, _, _ => rfl
  | fuel + 1, cfg, coins => by
    unfold simConfigProtocol runConfigWithCoins
    cases hs : cfg.tapes.state with
    | none => rfl
    | some st =>
      dsimp only
      cases htr : M.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols
          (coins 0) with
      | step action symbol move =>
        exact run_simConfigProtocol M A fuel (cfg.step action symbol move) (Fin.tail coins)
      | query op next =>
        dsimp only
        cases hdec : decodeMleQuery (cfg.channels op).queryBuffer with
        | none =>
          have hans : mleOracle A (cfg.channels op).queryBuffer = [] :=
            mleOracle_eq_nil_of_decode_none A hdec
          rw [hans]
          exact run_simConfigProtocol M A fuel (cfg.receive op next []) (Fin.tail coins)
        | some q =>
          rw [Protocol.run_aliceSend, Protocol.run_bobSend, decFieldElem_encElem,
            decFieldElem_encElem]
          have hval : (1 - q.point ⟨0, q.harity⟩) * mleHalfEval (oracleHalf A false) q +
              q.point ⟨0, q.harity⟩ * mleHalfEval (oracleHalf A true) q = mleEval A q :=
            (mleEval_split_first A q).symm
          have hans : mleOracle A (cfg.channels op).queryBuffer =
              List.ofFn (q.field.encElem (mleEval A q)) :=
            mleOracle_eq_of_decode_some A hdec
          rw [hval, ← hans]
          exact run_simConfigProtocol M A fuel
            (cfg.receive op next (mleOracle A (cfg.channels op).queryBuffer)) (Fin.tail coins)

private theorem depth_simConfigProtocol_le {k : ℕ} {Control : Type}
    (M : MultiTapePTM k Bool Control Unit) {input : List Bool} (L : ℕ) :
    ∀ (fuel : ℕ) (cfg : MultiTapeMachine.Config k Bool Control Unit input),
      (cfg.channels ()).queryBuffer.length + fuel ≤ L →
      ∀ (coins : BitString fuel),
        (simConfigProtocol M fuel cfg coins).depth ≤ 2 * fuel * L
  | 0, _, _, _ => by simp [simConfigProtocol]
  | fuel + 1, cfg, hlen, coins => by
    unfold simConfigProtocol
    cases hs : cfg.tapes.state with
    | none => simp
    | some st =>
      dsimp only
      cases htr : M.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols
          (coins 0) with
      | step action symbol move =>
        have hstep : ((cfg.step action symbol move).channels ()).queryBuffer.length + fuel ≤ L := by
          have h1 : ((cfg.step action symbol move).channels ()).queryBuffer.length ≤
              (cfg.channels ()).queryBuffer.length + 1 := by
            simpa only [MultiTapeMachine.Config.step, List.length_append] using
              Nat.add_le_add_left (symbol ()).length_toList_le _
          omega
        exact (depth_simConfigProtocol_le M L fuel _ hstep _).trans (by nlinarith)
      | query op next =>
        cases op
        dsimp only
        cases hdec : decodeMleQuery (cfg.channels ()).queryBuffer with
        | none =>
          have hrec : ((cfg.receive () next []).channels ()).queryBuffer.length + fuel ≤ L := by
            simp [MultiTapeMachine.Config.receive]
            omega
          exact (depth_simConfigProtocol_le M L fuel _ hrec _).trans (by nlinarith)
        | some q =>
          have hb_le : q.field.elemBits ≤ L := by
            have henc := encodeMleQuery_eq_of_decodeMleQuery_eq_some hdec
            have h1 := elemBits_le_length_encodeMleQuery q
            rw [henc] at h1
            omega
          have hrec : ∀ ans : List Bool,
              ((cfg.receive () next ans).channels ()).queryBuffer.length + fuel ≤ L := by
            intro ans
            simp [MultiTapeMachine.Config.receive]
            omega
          refine (Protocol.depth_aliceSend_le fun m₀ =>
            Protocol.depth_bobSend_le fun m₁ =>
              depth_simConfigProtocol_le M L fuel _ (hrec _) (Fin.tail coins)).trans ?_
          nlinarith

/-- Deterministic communication protocol simulating `runWithCoins M (mleOracle A) fuel input coins`
where Alice receives `oracleHalf A false` and Bob receives `oracleHalf A true`. -/
noncomputable def simMleProtocol {k : ℕ} {Control : Type}
    (M : MultiTapePTM k Bool Control Unit) (fuel : ℕ) (input : List Bool) (coins : BitString fuel) :
    Protocol (Language Bool) (Language Bool) (List Bool) :=
  simConfigProtocol M fuel (M.initialConfig input) coins

/-- Correctness of `simMleProtocol`: for every oracle `A`, Alice holding `A₀` and Bob holding `A₁`
compute the exact output of `M` against `mleOracle A`. -/
theorem run_simMleProtocol {k : ℕ} {Control : Type}
    (M : MultiTapePTM k Bool Control Unit) (A : Language Bool)
    (fuel : ℕ) (input : List Bool) (coins : BitString fuel) :
    (simMleProtocol M fuel input coins).run (oracleHalf A false) (oracleHalf A true) =
      runWithCoins M (mleOracle A) fuel input coins :=
  run_simConfigProtocol M A fuel (M.initialConfig input) coins

/-- Depth bound for `simMleProtocol`: at most `2 * fuel ^ 2` bits of communication. -/
theorem depth_simMleProtocol_le {k : ℕ} {Control : Type}
    (M : MultiTapePTM k Bool Control Unit) (fuel : ℕ) (input : List Bool) (coins : BitString fuel) :
    (simMleProtocol M fuel input coins).depth ≤ 2 * fuel ^ 2 := by
  have h := depth_simConfigProtocol_le M fuel fuel (M.initialConfig input)
    (by simp [MultiTapeMachine.initialConfig]) coins
  simpa [simMleProtocol, sq, mul_assoc] using h

/-- **Theorem 15** (Section 2.2, deterministic version): any deterministic algorithm `M` with oracle
access to `mleOracle A` running in time `T` on input `x` is simulated by a deterministic
communication protocol `P` where Alice receives `oracleHalf A false`, Bob receives
`oracleHalf A true`, and `P` uses at most `2 * T ^ 2` (hence `O(T ^ 3)`) bits of communication. -/
theorem theorem15_det_simulation {k : ℕ} {Control : Type}
    (M : MultiTapePTM k Bool Control Unit) (T : ℕ) (x : List Bool) :
    ∃ P : Protocol (Language Bool) (Language Bool) (List Bool),
      P.depth ≤ 2 * T ^ 2 ∧
      (1 ≤ T → P.depth ≤ 2 * T ^ 3) ∧
      ∀ A : Language Bool,
        P.run (oracleHalf A false) (oracleHalf A true) =
          runWithCoins M (mleOracle A) T x (fun _ => false) := by
  refine ⟨simMleProtocol M T x (fun _ => false), depth_simMleProtocol_le M T x _, ?_, fun A =>
    run_simMleProtocol M A T x _⟩
  intro hT
  have hsq : T ^ 2 ≤ T ^ 3 := Nat.pow_le_pow_right hT (by decide)
  exact (depth_simMleProtocol_le M T x _).trans (Nat.mul_le_mul_left 2 hsq)

/-- **Theorem 15 (PostBPP version)** (Section 2.2 & Section 3.2): any `T`-time PostBPP machine `M`
with oracle access to `mleOracle A` is simulated by a PostBPP communication protocol `Π` with
`randBits = T`, `commBits = 2 * T ^ 2` (total complexity `T + 2 * T ^ 2`), agreeing pointwise on
every coin string `r` with `decodePostOut (runWithCoins M (mleOracle A) T x r)`. -/
@[expose]
noncomputable def theorem15_postBPP_simulation {k : ℕ} {Control : Type}
    (M : MultiTapePTM k Bool Control Unit) (T : ℕ) (x : List Bool) :
    PostBPPProtocol (Language Bool) (Language Bool) Bool where
  randBits := T
  commBits := 2 * T ^ 2
  proto r := (simMleProtocol M T x r).map decodePostOut
  depth_le r := by simpa using depth_simMleProtocol_le M T x r

theorem run_theorem15_postBPP_simulation {k : ℕ} {Control : Type}
    (M : MultiTapePTM k Bool Control Unit) (T : ℕ) (x : List Bool)
    (A : Language Bool) (r : BitString T) :
    ((theorem15_postBPP_simulation M T x).proto r).run (oracleHalf A false) (oracleHalf A true) =
      decodePostOut (runWithCoins M (mleOracle A) T x r) := by
  simp [theorem15_postBPP_simulation, run_simMleProtocol]

end Papers.lipics_itcs_2026_37
