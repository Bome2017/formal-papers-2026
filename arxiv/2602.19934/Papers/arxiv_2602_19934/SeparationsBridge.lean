module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Ježil, Dimitrios Tsintsilidas,
   "Parallelism and Adaptivity in Student-Teacher Witnessing", arXiv:2602.19934,
   https://arxiv.org/abs/2602.19934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19934.SeparationsPrep
public import Papers.arxiv_2602_19934.WitnessingBBProtocol
public import Papers.arxiv_2602_19934.WitnessingLINDProtocol
public import Papers.arxiv_2602_19934.StudentTeacher
public import Papers.arxiv_2602_19934.StudentTeacherPar
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Student--Teacher Bridges for Separation Sentences `Φ_b` and `Ψ_b`

This module formalizes Section 4 (`separations.tex`) and the conditional solutions to the open
problems of Buss--Ressayre and Pollett (`introduction.tex:273-360`):

* `thm_bbsep`: `T^i_2 + BB(sΣ^b_{i+1}, b₂) ⊬ BB(sΣ^b_{i+1}, b₁)` when `b₁` super-polynomially
  dominates `b₂`.
* `thm_t2_not_proves_bb`: `T^i_2 ⊬ BB(sΣ^b_{i+1}, b)` for any unbounded valid `b`.
* `thm_lindsep`: `T^i_2 + LIND(sΣ^b_{i+1}, b₂) ⊬ LIND(sΣ^b_{i+1}, b₁)`.
* `thm_bblindsep` and `thm_bblindsep_full`: `T^i_2 + BB(Σ^b_{i+1}) ⊬ LIND(sΣ^b_{i+1}, b)` and
  `T^i_2 + BB(sΣ^b_{i+1}) ⊬ LIND(sΣ^b_{i+1}, b)` for any unbounded valid `b`.
* `thm_lindbbsep`: `T^i_2 + LIND(sΣ^b_{i+1}, b₂) ⊬ BB(sΣ^b_{i+1}, b₁)`.
* `buss_ressayre_separation` (`introduction.tex:306-314`): for `i ≥ 1`, under
  `Σ^p_{i+1} ⊈ Δ^p_{i+1}/poly`, both inclusions in `S^i_2 ⊊ S^1_2 + BB(Σ^b_{i+1}) ⊊ S^{i+1}_2`
  are strict.
* `pollett_separation` (`introduction.tex:316-318`): under `Σ^p_{i+1} ⊈ Δ^p_{i+1}/poly`,
  `T^i_2 + LLIND(sΣ^b_{i+1}) ⊬ LLIND(Σ^b_{i+1})` (and over `PV_1`).
* `five_theory_chain` (Abstract (a) & Fig. 2, `introduction.tex:297, 327-360`): the full 5-theory
  strict inclusion poset and middle-layer incomparability between `T^i_2`,
  `T^i_2 + BB(sΣ^b_{i+1}, log)`, `{T^i_2 + BB(Σ^b_{i+1}), T^i_2 + LLIND(sΣ^b_{i+1})}`, and
  `S^{i+1}_2` (plus specialization `five_theory_chain_pv1` for `i = 0`).
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Complexity Turing.MultiTapeTM FirstOrder FirstOrder.Language

/-! ### Unary polynomial-time bound extraction and exact tagged chunk scheme -/

/-- Any valid `PV_1` bound `b` (`b(n) ≤ n`) is computable in polynomial time in unary. -/
theorem computableInPolyTime_validBound_unary {b : PVFunc 0 1} (hb : IsValidBound b) :
    ComputableInPolyTime (fun n : ℕ => b.fn ![n]) encUnary encUnary := by
  have hbPlain : ComputableInPolyTime b.fn (encFinVec encNat 1) encNat :=
    ComputableInPolyTimeWithOracle.computableInPolyTime
      (by have h := canonicalSigmaPOracle_mem_SigmaP 0; rwa [SigmaP_zero] at h) b.computable
  have hvec : ComputableInPolyTime (fun n : ℕ => (![n] : Fin 1 → ℕ))
      encUnary (encFinVec encNat 1) :=
    ((ComputableInPolyTime.cons encNat).comp
      (ComputableInPolyTime.unary_to_binary.prod (.const []))).of_enc_eq fun _ => by
        rw [encFinVec_apply]; rfl
  have hmin := ComputableInPolyTime.binary_min_unary' ComputableInPolyTime.id' (hbPlain.comp hvec)
  convert hmin using 1
  funext n
  exact (Nat.min_eq_right (hb.le_id n)).symm

/-- Tagged chunk scheme with `numChunks x = b (chunkLen x)` unconditionally on every `x`. -/
def validTaggedScheme (b : PVFunc 0 1) (hb : IsValidBound b) : ChunkScheme where
  numChunks x := b.fn ![min ((Decoder.pair Decoder.unary Decoder.bits).decode x).1 x.length]
  chunkLen x := min ((Decoder.pair Decoder.unary Decoder.bits).decode x).1 x.length
  getChunk x j :=
    let d := (Decoder.pair Decoder.unary Decoder.bits).decode x
    chunkAt d.2 (min d.1 x.length) j
  hnumChunks := (computableInPolyTime_validBound_unary hb).comp
    (ComputableInPolyTime.unary_min.comp
      (((Decoder.pair Decoder.unary Decoder.bits).computableInPolyTime.fst').prod
        ComputableInPolyTime.length_bits))
  hchunkLen := ComputableInPolyTime.unary_min.comp
    (((Decoder.pair Decoder.unary Decoder.bits).computableInPolyTime.fst').prod
      ComputableInPolyTime.length_bits)
  hgetChunk := by
    have hx := ComputableInPolyTime.fst encBits encUnary
    have hj := ComputableInPolyTime.snd encBits encUnary
    have hd := (Decoder.pair Decoder.unary Decoder.bits).computableInPolyTime.comp hx
    have hcl := ComputableInPolyTime.unary_min.comp
      (hd.fst'.prod (ComputableInPolyTime.length_bits.comp hx))
    have hoff := ComputableInPolyTime.unary_mul.comp (hj.prod hcl)
    exact (ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hd.snd' hoff) hcl).of_enc_eq fun p =>
        congrArg encBits (chunkAt_eq _ _ _)
  hchunk_le x j := by rw [chunkAt_eq]; simp
  hchunkLen_le x := Nat.min_le_right _ _

theorem validTaggedScheme_numChunks_eq (b : PVFunc 0 1) (hb : IsValidBound b)
    (x : List Bool) :
    (validTaggedScheme b hb).numChunks x = b.fn ![(validTaggedScheme b hb).chunkLen x] := by
  unfold validTaggedScheme; rfl

theorem validTaggedScheme_pack_spec (b : PVFunc 0 1) (hb : IsValidBound b)
    {n : ℕ} {xs : List (List Bool)}
    (hlen : xs.length = b.fn ![n]) (hw : ∀ u ∈ xs, u.length = n) :
    let X := encPair encUnary encBits (n, xs.flatten)
    X.length = 2 * n + 1 + n * b.fn ![n] ∧
    (validTaggedScheme b hb).numChunks X = b.fn ![n] ∧
    (validTaggedScheme b hb).chunkLen X = n ∧
    ∀ j < b.fn ![n], (validTaggedScheme b hb).getChunk X j = xs.getD j [] := by
  intro X
  have hflat : xs.flatten.length = n * b.fn ![n] := by
    rw [List.length_flatten, List.map_congr_left hw, List.map_const', hlen,
      List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  have hXlen : X.length = 2 * n + 1 + n * b.fn ![n] := by
    simp only [X, length_encPair, encUnary_apply, List.length_replicate, encBits_apply, hflat]
  have hdec : (Decoder.pair Decoder.unary Decoder.bits).decode X = (n, xs.flatten) :=
    (Decoder.pair Decoder.unary Decoder.bits).decode_enc (n, xs.flatten)
  have hmin : min n X.length = n := Nat.min_eq_left (by omega)
  refine ⟨hXlen, ?_, ?_, fun j hj => ?_⟩
  · simp [validTaggedScheme, hdec, hmin]
  · simp [validTaggedScheme, hdec, hmin]
  · simp only [validTaggedScheme, hdec, hmin]
    exact chunkAt_flatten hw (by omega)

theorem computableInPolyTime_packTagged :
    ComputableInPolyTime (fun q : ℕ × List (List Bool) => encPair encUnary encBits (q.1,
      q.2.flatten))
      (encPair encUnary (encList encBits)) encBits :=
  (ComputableInPolyTime.of_eq (encIn := encPair encUnary encBits) (encOut := encBits)
    fun _ => rfl).comp
    ((ComputableInPolyTime.fst encUnary (encList encBits)).prod
      (computableInPolyTime_flattenBits.comp (ComputableInPolyTime.snd encUnary (encList encBits))))

/-! ### Growth domination helper for tagged-pack input lengths -/

private theorem two_pow_pred_size (n : ℕ) : (2 ^ n - 1).size = n := by
  induction n with
  | zero => simp
  | succ n _ =>
    apply le_antisymm
    · rw [Nat.size_le]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
    · by_contra hlt
      have hle : (2 ^ (n + 1) - 1).size ≤ n := by omega
      have h1 : 2 ^ (n + 1) - 1 < 2 ^ n := Nat.size_le.mp hle
      have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ'] at h1; omega

/-- Under `HasSquarePolyDoubling b₁`, `SuperPolyDominates b₁ b₂`, and `IsUnbounded b₁`, any
polynomial `C * (b₂(m) + 1) ^ E + C` evaluated at `m = 2 * n + 1 + n * b₁(n)` is strictly below
`b₁(n)` for all sufficiently large `n`. -/
theorem poly_b2_lt_b1_tagged {b₁ b₂ : ℕ → ℕ}
    (hmono₁ : Monotone b₁) (hle₁ : ∀ x, b₁ x ≤ x) (hunbdd₁ : IsUnbounded b₁)
    (hsq₁ : HasSquarePolyDoubling b₁) (_hmono₂ : Monotone b₂)
    (hdom : SuperPolyDominates b₁ b₂) (C E : ℕ) :
    ∃ N₀, ∀ n ≥ N₀, 2 ≤ b₁ n ∧ C * (b₂ (2 * n + 1 + n * b₁ n) + 1) ^ E + C < b₁ n := by
  obtain ⟨k₀, hk₀, n₀, hn₀⟩ := hsq₁
  obtain ⟨m₂, hm₂⟩ := hunbdd₁ (max 2 (C * 2 ^ E + C + 1))
  let K := (2 * C + 2 * E + 2) * (k₀ * k₀)
  obtain ⟨x₀, hx₀⟩ := hdom K
  refine ⟨max (max (max n₀ m₂) x₀) 3, fun n hn => ?_⟩
  have hn_n0 : n₀ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans
    (le_max_left _ _) hn))
  have hn_m2 : m₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans
    (le_max_left _ _) hn))
  have hn_x0 : x₀ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hb1_big : max 2 (C * 2 ^ E + C + 1) ≤ b₁ n := hm₂.trans (hmono₁ hn_m2)
  refine ⟨(le_max_left _ _).trans hb1_big, ?_⟩
  set m := 2 * n + 1 + n * b₁ n
  by_cases hsmall : b₂ m ≤ 1
  · have hpow : (b₂ m + 1) ^ E ≤ 2 ^ E := Nat.pow_le_pow_left (by omega) E
    have hmul : C * (b₂ m + 1) ^ E ≤ C * 2 ^ E := Nat.mul_le_mul_left C hpow
    have hbig2 : C * 2 ^ E + C + 1 ≤ b₁ n := (le_max_right _ _).trans hb1_big
    omega
  · have hb2_ge2 : 2 ≤ b₂ m := by omega
    have hm_ge_n : n ≤ m := by omega
    have hm_le_n4 : m ≤ (n ^ 2) ^ 2 := by
      have h1 : b₁ n ≤ n := hle₁ n
      have h2 : n * b₁ n ≤ n * n := Nat.mul_le_mul_left n h1
      have h3 : (n ^ 2) ^ 2 = n * n * (n * n) := by ring
      have h4 : 2 * n + 1 ≤ n * n := by nlinarith
      have h5 : 2 * (n * n) ≤ n * n * (n * n) := by nlinarith
      omega
    have hnsq_ge : n₀ ≤ n ^ 2 := hn_n0.trans (by nlinarith)
    have hb1_m : b₁ m ≤ b₁ n ^ (k₀ * k₀) := by
      calc b₁ m ≤ b₁ ((n ^ 2) ^ 2) := hmono₁ hm_le_n4
        _ ≤ b₁ (n ^ 2) ^ k₀ := hn₀ (n ^ 2) hnsq_ge
        _ ≤ (b₁ n ^ k₀) ^ k₀ := Nat.pow_le_pow_left (hn₀ n hn_n0) k₀
        _ = b₁ n ^ (k₀ * k₀) := (pow_mul _ _ _).symm
    have hdom_m : b₂ m ^ K < b₁ m := hx₀ m (hn_x0.trans hm_ge_n)
    have hpow_lt : (b₂ m ^ (2 * C + 2 * E + 2)) ^ (k₀ * k₀) < b₁ n ^ (k₀ * k₀) := by
      rw [← pow_mul]
      exact lt_of_lt_of_le hdom_m hb1_m
    have hb2_lt : b₂ m ^ (2 * C + 2 * E + 2) < b₁ n := by
      by_contra hge
      push Not at hge
      exact Nat.not_lt_of_ge (Nat.pow_le_pow_left hge (k₀ * k₀)) hpow_lt
    have hstep1 : b₂ m + 1 ≤ b₂ m ^ 2 := by nlinarith
    have hstep2 : (b₂ m + 1) ^ E ≤ b₂ m ^ (2 * E) := by
      calc (b₂ m + 1) ^ E ≤ (b₂ m ^ 2) ^ E := Nat.pow_le_pow_left hstep1 E
        _ = b₂ m ^ (2 * E) := (pow_mul _ _ _).symm
    have h2C : 2 * C + 1 ≤ b₂ m ^ (2 * C + 1) :=
      (Nat.lt_two_pow_self (n := 2 * C + 1)).le.trans (Nat.pow_le_pow_left hb2_ge2 _)
    have hposE : 1 ≤ b₂ m ^ (2 * E) := Nat.one_le_pow _ _ (by omega)
    have hcomb : C * (b₂ m + 1) ^ E + C ≤ b₂ m ^ (2 * C + 2 * E + 2) := by
      calc C * (b₂ m + 1) ^ E + C
          ≤ C * b₂ m ^ (2 * E) + C * b₂ m ^ (2 * E) :=
            Nat.add_le_add (Nat.mul_le_mul_left C hstep2) (Nat.le_mul_of_pos_right C hposE)
        _ = (2 * C) * b₂ m ^ (2 * E) := by ring
        _ ≤ b₂ m ^ (2 * C + 1) * b₂ m ^ (2 * E) := Nat.mul_le_mul_right _ (by omega)
        _ = b₂ m ^ (2 * C + 2 * E + 1) := by rw [← pow_add]; congr 1; ring
        _ ≤ b₂ m ^ (2 * C + 2 * E + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact lt_of_le_of_lt hcomb hb2_lt

theorem computableInPolyTime_polyB_unary {b : PVFunc 0 1} (hb : IsValidBound b) (M E : ℕ) :
    ComputableInPolyTime (fun m : ℕ => M * (b.fn ![m] + 1) ^ E) encUnary encUnary := by
  have hbU := computableInPolyTime_validBound_unary hb
  have h1 := ComputableInPolyTime.unary_add.comp (hbU.prod (.const 1))
  have hpow : ∀ e : ℕ, ComputableInPolyTime (fun m : ℕ => (b.fn ![m] +
    1) ^ e) encUnary encUnary := by
    intro e
    induction e with
    | zero => exact .const 1
    | succ e ih =>
      exact (ComputableInPolyTime.unary_mul.comp (ih.prod h1)).of_enc_eq fun m =>
        congrArg encUnary (by simp [pow_succ, Function.comp_apply])
  exact ComputableInPolyTime.unary_mul.comp
    ((ComputableInPolyTime.const (encIn := encUnary) (encOut := encUnary) M).prod (hpow E))

theorem mk_wBnd (pL : Polynomial ℕ) :
    ∃ wBnd : PVFunc 0 1, ∀ N : ℕ, wBnd.fn ![N] = 2 ^ (pL.eval N.size + 1) := by
  let fn : ℕ → ℕ := fun N => 2 ^ (pL.eval N.size + 1)
  have hcomp : ComputableInPolyTime fn encNat encNat :=
    ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.unary_add.comp
        (((ComputableInPolyTime.unary_eval pL).comp ComputableInPolyTime.binary_size).prod
          (.const 1)))
  exact ⟨pvUnary fn hcomp, fun N => by simp [pvUnary_fn, fn]⟩

theorem mk_strictSigma_of_strictPi {i : ℕ} (φ : (PVLang 0).BoundedFormula (Fin 0) 2)
    (hφ : IsStrictPiB i φ) :
    ∃ φS : (PVLang 0).BoundedFormula (Fin 0) 2, IsStrictSigmaB (i + 1) φS ∧
      ∀ {M : Type*} [(PVLang 0).Structure M] [M ⊨ TPV 0] (a b : M),
        φS.Realize Fin.elim0 ![a, b] ↔ φ.Realize Fin.elim0 ![a, b] := by
  let φ' : (PVLang 0).BoundedFormula (Fin 0) 3 :=
    substVar (Sum.elim Fin.elim0 ![Term.var (Sum.inr 0), Term.var (Sum.inr 1)]) φ
  have hφ' : IsStrictPiB i φ' := isStrictBArith_substVar hφ _
  let φS : (PVLang 0).BoundedFormula (Fin 0) 2 := bdEx pvId (pvZeroT pvId) φ'
  refine ⟨φS, .bdEx (pvZeroT pvId) hφ', fun {M} _ _ a b => ?_⟩
  dsimp only [φS]
  rw [realize_bdEx]
  have hsub : ∀ w : M, φ'.Realize Fin.elim0 (Fin.snoc ![a, b] w) ↔ φ.Realize Fin.elim0 ![a, b] := by
    intro w
    dsimp only [φ']
    rw [realize_substVar]
    refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (by ext x; exact Fin.elim0 x) ?_)
    ext r; fin_cases r <;> simp
  constructor
  · rintro ⟨w, _, hw⟩; exact (hsub w).mp hw
  · intro h
    refine ⟨Structure.funMap (pvId.onFunction (pvZero 0)) ![], ?_, (hsub _).mpr h⟩
    rw [realize_pvZeroT]; exact pv0_le_refl _

/-! ### Bridges from `Φ_b` / `Ψ_b` provability to Student--Teacher witnessing -/

private theorem pv0_nat_fun0 {k : ℕ} (f : PVFunc 0 k) (v : Fin k → ℕ) :
    @Structure.funMap (PVLang 0) ℕ (pvNatStructure 0) k (pvId.onFunction f) v = f.fn v :=
  pvNatStructure_funMap f v

private theorem tpv_fact_id {i m : ℕ} {M : Type*} [(PVLang i).Structure M] [hM : M ⊨ TPV i]
    (φ : (PVLang i).Formula (Fin m)) (hqf : φ.IsQF)
    (hnat : ∀ v : Fin m → ℕ, @Formula.Realize (PVLang i) ℕ (pvNatStructure i) (Fin m) φ v)
    (v : Fin m → M) : φ.Realize v := by
  have h := tpv_fact (LHom.id (PVLang i)) ((LHom.onTheory_model _ _).mpr hM) φ hqf hnat v
  exact (LHom.realize_onFormula (LHom.id (PVLang i)) φ).mp h

private theorem reduct_funMap_eq {i k : ℕ} {M : Type*} [(PVLang i).Structure M]
    (f : PVFunc 0 k) (v : Fin k → M) :
    @Structure.funMap (PVLang 0) M ((pvLangHom (Nat.zero_le i)).reduct M) k
        (pvId.onFunction f) v =
      Structure.funMap ((pvLangHom (Nat.zero_le i)).onFunction f) v := rfl

/-- From `M ⊨ phiSentence b₁ wBnd φ` in models of `TPV i`, extract a `∀ x ∃ y ∀ z ≤ tBound, ψ`
statement soundly verifying `adaptSearchProblem i (validTaggedScheme b₁ hb₁) pL V hV`. -/
theorem phi_prov_implies_adapt_prov {i : ℕ} {b₁ : PVFunc 0 1} (hb₁ : IsValidBound b₁)
    {pL : Polynomial ℕ} {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) V
      (encPair encBits encBits) encBool)
    {φ : (PVLang 0).BoundedFormula (Fin 0) 2} (hφ : IsStrictPiB i φ)
    (hφSpec : ∀ a b : ℕ,
      @BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin 0) 2 φ Fin.elim0 ![a, b] ↔
        (codeToBits0 b).length = pL.eval (codeToBits0 a).length ∧
          V (codeToBits0 a, codeToBits0 b) = true)
    (wBnd : PVFunc 0 1) (hwBnd : ∀ N : ℕ, wBnd.fn ![N] = 2 ^ (pL.eval N.size + 1)) :
    let scheme := validTaggedScheme b₁ hb₁
    let P := adaptSearchProblem i scheme pL V hV
    ∃ (tBound : PVFunc i 2) (ψ : (PVLang i).BoundedFormula (Fin 2) 1),
      ψ.IsQF ∧
      (∀ X Y Z : List Bool, Z.length = P.pZ.eval X.length →
        bitsToCode0 Z ≤ tBound.fn ![bitsToCode0 X, bitsToCode0 Y]) ∧
      (∀ X Y Z : List Bool, Z.length = P.pZ.eval X.length →
        @BoundedFormula.Realize (PVLang i) ℕ (pvNatStructure i) (Fin 2) 1 ψ
          ![bitsToCode0 X, bitsToCode0 Y] ![bitsToCode0 Z] → P.φ (X, Y, Z) = true) ∧
      ∀ (M : Type) [(PVLang i).Structure M] [M ⊨ TPV i] [Nonempty M],
        let _ : (PVLang 0).Structure M := (pvLangHom (Nat.zero_le i)).reduct M
        (M ⊨ phiSentence b₁ wBnd φ) →
        ∀ x : M, ∃ y : M, ∀ z : M,
          Structure.RelMap (L := PVLang i) PVRel.le
            ![z, Structure.funMap (L := PVLang i) tBound ![x, y] ] →
          ψ.Realize ![x, y] ![z] := by
  let scheme := validTaggedScheme b₁ hb₁
  let P := adaptSearchProblem i scheme pL V hV
  let Pk : Polynomial ℕ := scheme.hnumChunks.polyBounded.exists_polynomial.choose
  let e0i := pvLangHom (Nat.zero_le i)
  obtain ⟨φQF, hφQF, hφQFEq⟩ := pv_elim_sigmaB_piB (i := i) φ hφ.isBArith
  let nOfXFn : ℕ → ℕ := fun x => 2 ^ (scheme.chunkLen (codeToBits0 x)) - 1
  have hnOfXComp : ComputableInPolyTime nOfXFn encNat encNat :=
    ComputableInPolyTime.binary_sub.comp
      ((ComputableInPolyTime.binary_two_pow.comp
        (scheme.hchunkLen.comp computableInPolyTime_codeToBits0)).prod (.const 1))
  let nOfXSym : PVFunc 0 1 := pvUnary nOfXFn hnOfXComp
  let xOfXFn : ℕ → ℕ := fun x =>
    let xb := codeToBits0 x
    pvSeqEncode ((List.range (scheme.numChunks xb)).map fun j => bitsToCode0 (scheme.getChunk xb j))
  have hxOfXComp : ComputableInPolyTime xOfXFn encNat encNat := by
    have hxb := computableInPolyTime_codeToBits0
    have hrng := ComputableInPolyTime.range.comp (scheme.hnumChunks.comp hxb)
    have hmap : ComputableInPolyTime
        (fun x : ℕ => (List.range (scheme.numChunks (codeToBits0 x))).map fun j =>
          bitsToCode0 (scheme.getChunk (codeToBits0 x) j)) encNat (encList encNat) := by
      refine ComputableInPolyTime.mapWithInput hrng ?_
      have hx := ComputableInPolyTime.fst encNat encUnary
      have hj := ComputableInPolyTime.snd encNat encUnary
      exact computableInPolyTime_bitsToCode0.comp (scheme.hgetChunk.comp ((hxb.comp hx).prod hj))
    exact computableInPolyTime_pvSeqEncode.comp hmap
  let xOfXSym : PVFunc 0 1 := pvUnary xOfXFn hxOfXComp
  let packWitFn : ℕ → ℕ → ℕ := fun x Y =>
    let xb := codeToBits0 x
    let k := scheme.numChunks xb
    let wLen := pL.eval (scheme.chunkLen xb)
    bitsToCode0 (((List.range k).map fun j =>
      padBits (codeToBits0 (pvSeqGetFn Y j)) wLen).flatten)
  have hpackWitComp : ComputableInPolyTime (fun q : ℕ × ℕ => packWitFn q.1 q.2)
      (encPair encNat encNat) encNat := by
    have hx := ComputableInPolyTime.fst encNat encNat
    have hY := ComputableInPolyTime.snd encNat encNat
    have hxb := computableInPolyTime_codeToBits0.comp hx
    have hrng := ComputableInPolyTime.range.comp (scheme.hnumChunks.comp hxb)
    have hwLen := (ComputableInPolyTime.unary_eval pL).comp (scheme.hchunkLen.comp hxb)
    have hmap : ComputableInPolyTime
        (fun q : ℕ × ℕ => (List.range (scheme.numChunks (codeToBits0 q.1))).map fun j =>
          padBits (codeToBits0 (pvSeqGetFn q.2 j)) (pL.eval (scheme.chunkLen (codeToBits0 q.1))))
        (encPair encNat encNat) (encList encBits) := by
      refine ComputableInPolyTime.mapWithInput hrng ?_
      have hq := ComputableInPolyTime.fst (encPair encNat encNat) encUnary
      have hj := ComputableInPolyTime.snd (encPair encNat encNat) encUnary
      have hYj := computableInPolyTime_pvSeqGetFn.comp
        ((hY.comp hq).prod (ComputableInPolyTime.unary_to_binary.comp hj))
      exact computableInPolyTime_padBits (computableInPolyTime_codeToBits0.comp hYj) (hwLen.comp hq)
    exact computableInPolyTime_bitsToCode0.comp (computableInPolyTime_flattenBits.comp hmap)
  let packWitSym : PVFunc 0 2 := pvBinary packWitFn hpackWitComp
  let ceIdxFn : ℕ → ℕ → ℕ := fun x z =>
    ((codeToBits0 z).take (Pk.eval (codeToBits0 x).length)).count true
  have hceIdxComp : ComputableInPolyTime (fun q : ℕ × ℕ => ceIdxFn q.1 q.2)
      (encPair encNat encNat) encNat := by
    have hxb := computableInPolyTime_codeToBits0.comp (ComputableInPolyTime.fst encNat encNat)
    have hzb := computableInPolyTime_codeToBits0.comp (ComputableInPolyTime.snd encNat encNat)
    have hPkx := (ComputableInPolyTime.unary_eval Pk).comp
      (ComputableInPolyTime.length_bits.comp hxb)
    have htk := ComputableInPolyTime.bitsTakeWithInput hzb hPkx
    exact ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.countWithInput ((bits_encList_polyTime encBool).1.comp htk)
        (.const true))
  let ceIdxSym : PVFunc 0 2 := pvBinary ceIdxFn hceIdxComp
  let ceWitFn : ℕ → ℕ → ℕ := fun x z =>
    let xb := codeToBits0 x
    let j := ceIdxFn x z
    let xj := scheme.getChunk xb j
    bitsToCode0 (((codeToBits0 z).drop (Pk.eval xb.length)).take (pL.eval xj.length))
  have hceWitComp : ComputableInPolyTime (fun q : ℕ × ℕ => ceWitFn q.1 q.2)
      (encPair encNat encNat) encNat := by
    have hx := ComputableInPolyTime.fst encNat encNat
    have hz := ComputableInPolyTime.snd encNat encNat
    have hxb := computableInPolyTime_codeToBits0.comp hx
    have hzb := computableInPolyTime_codeToBits0.comp hz
    have hPkx := (ComputableInPolyTime.unary_eval Pk).comp
      (ComputableInPolyTime.length_bits.comp hxb)
    have htk := ComputableInPolyTime.bitsTakeWithInput hzb hPkx
    have hj := ComputableInPolyTime.countWithInput ((bits_encList_polyTime encBool).1.comp htk)
      (.const true)
    have hxj := scheme.hgetChunk.comp (hxb.prod hj)
    have hxjW := (ComputableInPolyTime.unary_eval pL).comp
      (ComputableInPolyTime.length_bits.comp hxj)
    exact computableInPolyTime_bitsToCode0.comp
      (ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hzb hPkx) hxjW)
  let ceWitSym : PVFunc 0 2 := pvBinary ceWitFn hceWitComp
  let zLenOkFn : ℕ → ℕ → ℕ := fun x z =>
    if (codeToBits0 z).length = P.pZ.eval (codeToBits0 x).length then 1 else 0
  have hzLenOkComp : ComputableInPolyTime (fun q : ℕ × ℕ => zLenOkFn q.1 q.2)
      (encPair encNat encNat) encNat := by
    have hxb := computableInPolyTime_codeToBits0.comp (ComputableInPolyTime.fst encNat encNat)
    have hzb := computableInPolyTime_codeToBits0.comp (ComputableInPolyTime.snd encNat encNat)
    have hcond := ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.length_bits.comp hzb)
      ((ComputableInPolyTime.unary_eval P.pZ).comp (ComputableInPolyTime.length_bits.comp hxb))
    exact (ComputableInPolyTime.ite' hcond (.const (encOut := encNat) 1)
      (.const (encOut := encNat) 0)).of_enc_eq fun q => congrArg encNat (by
        simp only [zLenOkFn, decide_eq_true_eq, Function.comp_apply])
  let zLenOkSym : PVFunc 0 2 := pvBinary zLenOkFn hzLenOkComp
  let tBoundFn : (Fin 2 → ℕ) → ℕ := fun v => 2 ^ (P.pZ.eval (codeToBits0 (v 0)).length + 1)
  have htBoundComp : ComputableInPolyTime tBoundFn (encFinVec encNat 2) encNat :=
    ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.unary_add.comp
        (((ComputableInPolyTime.unary_eval P.pZ).comp
          (ComputableInPolyTime.length_bits.comp
            (computableInPolyTime_codeToBits0.comp
              (computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 0)))).prod (.const 1)))
  let tBound : PVFunc i 2 := pvFuncLift (Nat.zero_le i) (pvFuncOfPlain tBoundFn htBoundComp)
  let chkFn : (Fin 3 → ℕ) → ℕ := fun v =>
    if P.φ (codeToBits0 (v 0), codeToBits0 (v 1), codeToBits0 (v 2)) then 1 else 0
  have hchkComp : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) chkFn
      (encFinVec encNat 3) encNat := by
    have h0 := computableInPolyTime_codeToBits0.comp
      (computableInPolyTime_finVec_apply (enc := encNat) (k := 3) 0 0)
    have h1 := computableInPolyTime_codeToBits0.comp
      (computableInPolyTime_finVec_apply (enc := encNat) (k := 3) 0 1)
    have h2 := computableInPolyTime_codeToBits0.comp
      (computableInPolyTime_finVec_apply (enc := encNat) (k := 3) 0 2)
    have hφc := P.hφ.preprocess (h0.prod (h1.prod h2))
    exact hφc.map (ComputableInPolyTime.ite' ComputableInPolyTime.id'
      (.const (encOut := encNat) 1) (.const (encOut := encNat) 0))
  let chkSym : PVFunc i 3 := ⟨chkFn, hchkComp⟩
  let ψ : (PVLang i).BoundedFormula (Fin 2) 1 :=
    (pvFuncT e0i zLenOkSym ![Term.var (Sum.inl 0), Term.var (Sum.inr 0)] =' pvOneT e0i) ⟹
      (Term.func chkSym ![Term.var (Sum.inl 0), Term.var (Sum.inl 1), Term.var (Sum.inr 0)] ='
        pvOneT e0i)
  refine ⟨tBound, ψ, (BoundedFormula.IsAtomic.equal _ _).isQF.imp
      (BoundedFormula.IsAtomic.equal _ _).isQF, ?_, ?_, ?_⟩
  · intro X Y Z hZ
    simp only [tBound, pvFuncLift_fn, pvFuncOfPlain_fn, tBoundFn, Matrix.cons_val_zero,
      codeToBits0_bitsToCode0]
    rw [← hZ]; exact Nat.le_of_lt (bitsToCode0_lt_two_pow Z)
  · intro X Y Z hZ hReal
    let _ : (PVLang i).Structure ℕ := pvNatStructure i
    simp only [ψ, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_pvFuncT2,
      realize_pvOneT, Term.realize, Sum.elim_inl, Sum.elim_inr, pvNatStructure_funMap, e0i,
      pvLangHom_onFunction, pvFuncLift_fn, pvOne_fn, zLenOkSym, pvBinary_fn, chkSym,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hReal
    have hzOk : zLenOkFn (bitsToCode0 X) (bitsToCode0 Z) = 1 := by
      simp [zLenOkFn, codeToBits0_bitsToCode0, hZ, P, scheme]
    have h1 := hReal hzOk
    have hv : (fun r : Fin 3 =>
        (![Term.var (Sum.inl 0), Term.var (Sum.inl 1),
          (Term.var (Sum.inr 0) : (PVLang i).Term (Fin 2 ⊕ Fin 1))] r).realize
          (Sum.elim ![bitsToCode0 X, bitsToCode0 Y] ![bitsToCode0 Z])) =
        ![bitsToCode0 X, bitsToCode0 Y, bitsToCode0 Z] := by ext r; fin_cases r <;> rfl
    rw [hv] at h1
    simp only [chkFn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      codeToBits0_bitsToCode0] at h1
    change P.φ (X, Y, Z) = true
    cases hP : P.φ (X, Y, Z)
    · simp [codeToBits0_bitsToCode0, hP] at h1
    · rfl
  · intro M _ hMT _
    dsimp only
    intro hPhi x
    let _ : (PVLang 0).Structure M := e0i.reduct M
    have hM0 : M ⊨ TPV 0 := (LHom.onTheory_model e0i (TPV 0)).mp
      (Theory.Model.mono hMT (pvLangHom_onTheory_TPV_subset (Nat.zero_le i)))
    let N := Structure.funMap (pvId.onFunction nOfXSym) ![x]
    let X := Structure.funMap (pvId.onFunction xOfXSym) ![x]
    have hNX : Structure.funMap (pvId.onFunction (pvSeqIs 0)) ![X] =
          Structure.funMap (pvId.onFunction (pvOne 0)) ![] ∧
        Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![X] =
          Structure.funMap (pvId.onFunction b₁)
            ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![N] ] := by
      have h := pv0_fact (M := M)
        ((pvFuncT pvId (pvSeqIs 0) ![pvFuncT pvId xOfXSym ![Term.var (Sum.inl 0)] ] ='
            pvOneT pvId) ⊓
          (pvFuncT pvId (pvSeqLen 0) ![pvFuncT pvId xOfXSym ![Term.var (Sum.inl 0)] ] ='
            pvFuncT pvId b₁ ![pvBitLenT pvId (pvFuncT pvId nOfXSym ![Term.var (Sum.inl 0)])]))
        ((BoundedFormula.IsAtomic.equal _ _).isQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF)
        (fun v => by
          let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
          simp only [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
            realize_pvBitLenT, realize_pvFuncT1, realize_pvOneT, Term.realize, Sum.elim_inl,
            pv0_nat_fun0, pvSeqIs_fn, pvSeqLen_fn, pvOne_fn, pvBitLen_fn, xOfXSym,
            nOfXSym, pvUnary_fn, Matrix.cons_val_fin_one]
          refine ⟨pvSeqIsFn_encode _, ?_⟩
          simp only [xOfXFn, nOfXFn, pvSeqLenFn_encode, List.length_map, List.length_range,
            two_pow_pred_size, scheme, validTaggedScheme_numChunks_eq]) ![x]
      simpa only [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
        realize_pvBitLenT, realize_pvFuncT1, realize_pvOneT, Term.realize, Sum.elim_inl,
        Matrix.cons_val_fin_one, N, X] using h
    obtain ⟨Y, _, ⟨hYis, hYlen, hYmax⟩, hYall⟩ := (realize_phiSentence b₁ wBnd φ).mp hPhi N X hNX
    let y : M := Structure.funMap (e0i.onFunction packWitSym) ![x, Y]
    refine ⟨y, fun z _ => ?_⟩
    let fv3 : Fin 3 → (PVLang i).Term (Fin 3 ⊕ Fin 0) := fun r => Term.var (Sum.inl r)
    let nT := pvFuncT e0i nOfXSym ![fv3 0]
    let xT := pvFuncT e0i xOfXSym ![fv3 0]
    let bnT := pvFuncT e0i b₁ ![pvBitLenT e0i nT]
    let wBT := pvFuncT e0i wBnd ![nT]
    let yT := pvFuncT e0i packWitSym ![fv3 0, fv3 1]
    let jT := pvFuncT e0i ceIdxSym ![fv3 0, fv3 2]
    let wT := pvFuncT e0i ceWitSym ![fv3 0, fv3 2]
    let xjT := pvSeqGetT e0i xT jT
    let YjT := pvSeqGetT e0i (fv3 1) jT
    let φQFW : (PVLang i).Formula (Fin 3) := substVar (Sum.elim Fin.elim0 ![xjT, wT]) φQF
    let φQFY : (PVLang i).Formula (Fin 3) := substVar (Sum.elim Fin.elim0 ![xjT, YjT]) φQF
    let zOkT : (PVLang i).Formula (Fin 3) :=
      pvFuncT e0i zLenOkSym ![fv3 0, fv3 2] =' pvOneT e0i
    let chkT : (PVLang i).Formula (Fin 3) := Term.func chkSym ![fv3 0, yT, fv3 2] =' pvOneT e0i
    let bridge : (PVLang i).Formula (Fin 3) :=
      (zOkT ⊓ ∼chkT) ⟹ (pvLt e0i jT bnT ⊓ pvLe e0i wT wBT ⊓ φQFW ⊓ ∼φQFY)
    have hbridgeQF : bridge.IsQF :=
      ((BoundedFormula.IsAtomic.equal _ _).isQF.inf
        (BoundedFormula.IsAtomic.equal _ _).isQF.not).imp
      ((((((BoundedFormula.IsAtomic.rel _ _).isQF.inf
        (BoundedFormula.IsAtomic.equal _ _).isQF.not).inf
        (BoundedFormula.IsAtomic.rel _ _).isQF).inf
        (isQF_substVar _ hφQF)).inf (isQF_substVar _ hφQF).not))
    have hbridgeNat : ∀ v : Fin 3 → ℕ,
        @Formula.Realize (PVLang i) ℕ (pvNatStructure i) _ bridge v := by
      intro v
      let _ : (PVLang i).Structure ℕ := pvNatStructure i
      have hNatI : ℕ ⊨ TPV i := nat_models_TPV i
      have hφQFNat : ∀ a b : ℕ, φQF.Realize Fin.elim0 ![a, b] ↔
          (codeToBits0 b).length = pL.eval (codeToBits0 a).length ∧
            V (codeToBits0 a, codeToBits0 b) = true := fun a b => by
        have h1 := (hφQFEq ℕ Fin.elim0 ![a, b]).symm
        rw [pvLangHom_realize_boundedFormula (Nat.zero_le i)] at h1
        exact h1.trans (hφSpec a b)
      simp only [bridge, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvLt,
        zOkT, chkT, φQFW, φQFY, realize_substVar, realize_pvBitLenT,
          realize_pvFuncT1,
        realize_pvFuncT2, realize_pvOneT, nT, xT, bnT, wBT, yT, jT, wT, xjT, YjT, fv3,
        Term.realize, Sum.elim_inl, e0i, pvNatStructure_relMap_le, pvNatStructure_funMap,
        pvLangHom_onRelation, pvLangHom_onFunction, pvFuncLift_fn, pvBitLen_fn,
        pvOne_fn, nOfXSym, xOfXSym, packWitSym, ceIdxSym, ceWitSym, zLenOkSym, pvUnary_fn,
        pvBinary_fn, chkSym, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rintro ⟨hzOk, hchk⟩
      have hzLen : (codeToBits0 (v 2)).length = P.pZ.eval (codeToBits0 (v 0)).length := by
        dsimp only [zLenOkFn] at hzOk; split_ifs at hzOk with h
        exact h
      have hchk_eq (d : Fin 0 → ℕ) : (fun i_1 : Fin 3 =>
          (![(Term.var (Sum.inl 0) : (PVLang i).Term (Fin 3 ⊕ Fin 0)),
            pvFuncT (pvLangHom (Nat.zero_le i)) (pvBinary packWitFn hpackWitComp)
              ![Term.var (Sum.inl 0), Term.var (Sum.inl 1)],
            Term.var (Sum.inl 2)] i_1).realize (Sum.elim v d)) =
          ![v 0, packWitFn (v 0) (v 1), v 2] := by
        ext r; fin_cases r <;>
          simp [realize_pvFuncT2, pvNatStructure_funMap, pvLangHom_onFunction, pvFuncLift_fn,
            pvBinary_fn]
      replace hchk : ¬chkFn ![v 0, packWitFn (v 0) (v 1), v 2] = 1 :=
        fun heq => hchk ((congrArg chkFn (hchk_eq _)).trans heq)
      simp only [chkFn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hchk
      have hPfalse : P.φ (codeToBits0 (v 0), codeToBits0 (packWitFn (v 0) (v 1)),
          codeToBits0 (v 2)) = false := by
        cases h : P.φ (codeToBits0 (v 0), codeToBits0 (packWitFn (v 0) (v 1)),
            codeToBits0 (v 2))
        · rfl
        · simp [h] at hchk
      set xb := codeToBits0 (v 0)
      set k := scheme.numChunks xb
      set wLen := pL.eval (scheme.chunkLen xb)
      set j := ceIdxFn (v 0) (v 2)
      set yBits := codeToBits0 (packWitFn (v 0) (v 1))
      have hyBits_eq : yBits = ((List.range k).map fun l =>
          padBits (codeToBits0 (pvSeqGetFn (v 1) l)) wLen).flatten := by
        simp [yBits, packWitFn, xb, k, wLen, codeToBits0_bitsToCode0]
      have hyLen : yBits.length = k * wLen := by
        rw [hyBits_eq, List.length_flatten, List.map_map]
        rw [show (List.map (List.length ∘ fun l => padBits (codeToBits0 (pvSeqGetFn (v 1) l)) wLen)
            (List.range k)) = List.replicate k wLen by
          apply List.ext_getElem (by simp); intro r hr _; simp [length_padBits] ]
        simp
      dsimp only [P] at hPfalse hzLen
      rw [adaptSearchProblem_pZ] at hzLen
      change (decide (yBits.length = k * wLen) &&
        (if j < k then
          let xj := scheme.getChunk xb j
          let wj := ((codeToBits0 (v 2)).drop (Pk.eval xb.length)).take (pL.eval xj.length)
          let yj := (yBits.drop (j * wLen)).take (pL.eval xj.length)
          if V (xj, wj) then V (xj, yj) else true
        else true)) = false at hPfalse
      simp only [hyLen, decide_true, Bool.true_and] at hPfalse
      have hjk : j < k := by
        by_contra hnot; simp only [show ¬j < k from hnot, ↓reduceIte] at hPfalse; cases hPfalse
      simp only [hjk, ↓reduceIte] at hPfalse
      have hVw : V (scheme.getChunk xb j,
          ((codeToBits0 (v 2)).drop (Pk.eval xb.length)).take
            (pL.eval (scheme.getChunk xb j).length)) = true := by
        cases h : V (scheme.getChunk xb j, ((codeToBits0 (v 2)).drop (Pk.eval xb.length)).take
            (pL.eval (scheme.getChunk xb j).length))
        · simp [h] at hPfalse
        · rfl
      simp only [hVw, ↓reduceIte] at hPfalse
      have hVyFalse : V (scheme.getChunk xb j,
          (yBits.drop (j * wLen)).take (pL.eval (scheme.getChunk xb j).length)) = false := hPfalse
      have hbn : b₁.fn ![(nOfXFn (v 0)).size] = k := by
        simp [nOfXFn, two_pow_pred_size, k, xb, scheme, validTaggedScheme_numChunks_eq]
      have hx_j : pvSeqGetFn (xOfXFn (v 0)) j = bitsToCode0 (scheme.getChunk xb j) := by
        dsimp only [xOfXFn]
        rw [pvSeqGetFn_encode, List.getD_eq_getElem _ _ (by simpa [k, xb] using hjk),
          List.getElem_map, List.getElem_range]
      have hxjLenLe : pL.eval (scheme.getChunk xb j).length ≤ pL.eval xb.length :=
        poly_eval_mono pL ((scheme.hchunk_le xb j).trans (scheme.hchunkLen_le xb))
      have hceW_len : (codeToBits0 (ceWitFn (v 0) (v 2))).length =
          pL.eval (scheme.getChunk xb j).length := by
        simp only [ceWitFn, xb, j, codeToBits0_bitsToCode0, List.length_take, List.length_drop]
        have hPz : (Pk + pL).eval xb.length = Pk.eval xb.length + pL.eval xb.length := by
          simp [Polynomial.eval_add]
        dsimp only [Pk, xb, j] at hPz hxjLenLe ⊢
        rw [hPz] at hzLen
        omega
      have hceW_le : ceWitFn (v 0) (v 2) ≤ wBnd.fn ![nOfXFn (v 0)] := by
        rw [hwBnd, show (nOfXFn (v 0)).size = scheme.chunkLen xb by
          simp [nOfXFn, two_pow_pred_size, xb] ]
        have hlt1 : ceWitFn (v 0) (v 2) < 2 ^ ((codeToBits0 (ceWitFn (v 0) (v 2))).length + 1) := by
          simpa [bitsToCode0_codeToBits0] using
            bitsToCode0_lt_two_pow (codeToBits0 (ceWitFn (v 0) (v 2)))
        have hlenLe : pL.eval (scheme.getChunk xb j).length ≤ pL.eval (scheme.chunkLen xb) :=
          poly_eval_mono pL (scheme.hchunk_le xb j)
        exact (Nat.le_of_lt hlt1).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hφQFW (d : Fin 0 → ℕ) :
          φQF.Realize (fun a : Fin 0 => Term.realize (L := PVLang i) (Sum.elim v d) a.elim0)
          (fun r : Fin 2 => Term.realize (L := PVLang i) (Sum.elim v d)
            (![pvFuncT e0i (pvSeqGet 0) ![pvFuncT e0i xOfXSym ![Term.var (Sum.inl 0)],
                pvFuncT e0i ceIdxSym ![Term.var (Sum.inl 0), Term.var (Sum.inl 2)] ],
              pvFuncT e0i ceWitSym ![Term.var (Sum.inl 0), Term.var (Sum.inl 2)] ] r)) := by
        refine (iff_of_eq (congrArg₂ (BoundedFormula.Realize φQF) (by ext a; exact Fin.elim0 a)
          (by
            ext r; fin_cases r <;>
              simp [realize_pvFuncT1, realize_pvFuncT2, e0i, pvNatStructure_funMap,
                pvLangHom_onFunction, pvFuncLift_fn, pvSeqGet_fn, xOfXSym, ceIdxSym, ceWitSym,
                pvUnary_fn, pvBinary_fn, j, hx_j]))).mpr
          ((hφQFNat (bitsToCode0 (scheme.getChunk xb j)) (ceWitFn (v 0) (v 2))).mpr ?_)
        rw [codeToBits0_bitsToCode0 (scheme.getChunk xb j)]
        refine ⟨hceW_len, ?_⟩
        simpa [ceWitFn, xb, j, codeToBits0_bitsToCode0] using hVw
      have hφQFY_not (d : Fin 0 → ℕ) :
          ¬φQF.Realize (fun a : Fin 0 => Term.realize (L := PVLang i) (Sum.elim v d) a.elim0)
          (fun r : Fin 2 => Term.realize (L := PVLang i) (Sum.elim v d)
            (![pvFuncT e0i (pvSeqGet 0) ![pvFuncT e0i xOfXSym ![Term.var (Sum.inl 0)],
                pvFuncT e0i ceIdxSym ![Term.var (Sum.inl 0), Term.var (Sum.inl 2)] ],
              pvFuncT e0i (pvSeqGet 0) ![Term.var (Sum.inl 1),
                pvFuncT e0i ceIdxSym ![Term.var (Sum.inl 0), Term.var (Sum.inl 2)] ] ] r)) := by
        intro hYtrue
        have hYtrue' : φQF.Realize Fin.elim0
            ![bitsToCode0 (scheme.getChunk xb j), pvSeqGetFn (v 1) j] :=
          (iff_of_eq (congrArg₂ (BoundedFormula.Realize φQF) (by ext a; exact Fin.elim0 a)
            (by
              ext r; fin_cases r <;>
                simp [realize_pvFuncT1, realize_pvFuncT2, e0i, pvNatStructure_funMap,
                  pvLangHom_onFunction, pvFuncLift_fn, pvSeqGet_fn, xOfXSym, ceIdxSym, pvUnary_fn,
                  pvBinary_fn, j, hx_j]))).mp hYtrue
        obtain ⟨hYjLen, hYjV⟩ := (hφQFNat _ _).mp hYtrue'
        rw [codeToBits0_bitsToCode0] at hYjLen hYjV
        have hchunk : (yBits.drop (j * wLen)).take wLen =
            padBits (codeToBits0 (pvSeqGetFn (v 1) j)) wLen := by
          rw [hyBits_eq]
          have h1 := chunkAt_flatten (xs := (List.range k).map fun l =>
              padBits (codeToBits0 (pvSeqGetFn (v 1) l)) wLen) (n := wLen) (j := j)
            (fun u hu => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu; exact length_padBits _ _)
            (by simp [hjk])
          rw [chunkAt_eq] at h1
          rw [h1, List.getD_eq_getElem _ _ (by simp [hjk]), List.getElem_map, List.getElem_range]
        have hxjWle : pL.eval (scheme.getChunk xb j).length ≤ wLen :=
          poly_eval_mono pL (scheme.hchunk_le xb j)
        have htake : (yBits.drop (j * wLen)).take (pL.eval (scheme.getChunk xb j).length) =
            codeToBits0 (pvSeqGetFn (v 1) j) := by
          have hmin : min (pL.eval (scheme.getChunk xb j).length) wLen =
              pL.eval (scheme.getChunk xb j).length := Nat.min_eq_left hxjWle
          rw [← hmin, ← List.take_take, hchunk, take_padBits_of_le hYjLen hxjWle]
        rw [htake, hYjV] at hVyFalse
        cases hVyFalse
      exact ⟨⟨⟨⟨Nat.le_of_lt (hbn ▸ hjk), Nat.ne_of_lt (hbn ▸ hjk)⟩, hceW_le⟩,
        hφQFW _⟩, hφQFY_not _⟩
    have hbr := tpv_fact_id (i := i) (M := M) bridge hbridgeQF hbridgeNat ![x, Y, z]
    simp only [ψ, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_pvFuncT2,
      realize_pvOneT, Term.realize, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_fin_one]
    intro hzOk
    by_contra hchkNot
    simp only [bridge, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvLt, zOkT,
      chkT, φQFW, φQFY, realize_substVar, realize_pvBitLenT, realize_pvFuncT1,
        realize_pvFuncT2,
      realize_pvOneT, nT, xT, bnT, wBT, yT, jT, wT, xjT, YjT, fv3, Term.realize, Sum.elim_inl,
      Matrix.cons_val_zero, Matrix.cons_val_two] at hbr
    have hchkNot' : Structure.funMap (L := PVLang i) chkSym
        (fun r : Fin 3 => (![Term.var (Sum.inl 0),
          pvFuncT e0i packWitSym ![Term.var (Sum.inl 0), Term.var (Sum.inl 1)],
          (Term.var (Sum.inl 2) : (PVLang i).Term (Fin 3 ⊕ Fin 0))] r).realize
          (Sum.elim ![x, Y, z] default)) ≠
        Structure.funMap (e0i.onFunction (pvOne 0)) ![] := by
      convert hchkNot using 2
      ext r; fin_cases r <;> simp [y, realize_pvFuncT2]
    obtain ⟨⟨⟨hjLt, hwLe⟩, hφW⟩, hφY⟩ := hbr ⟨hzOk, hchkNot'⟩
    have hφW' : φ.Realize (L := PVLang 0) Fin.elim0
        ![Structure.funMap (pvId.onFunction (pvSeqGet 0))
            ![X, Structure.funMap (e0i.onFunction ceIdxSym) ![x, z] ],
          Structure.funMap (e0i.onFunction ceWitSym) ![x, z] ] := by
      have h1 := (hφQFEq M Fin.elim0
        ![Structure.funMap (pvId.onFunction (pvSeqGet 0))
            ![X, Structure.funMap (e0i.onFunction ceIdxSym) ![x, z] ],
          Structure.funMap (e0i.onFunction ceWitSym) ![x, z] ]).mpr
      rw [e0i.realize_onBoundedFormula] at h1
      refine h1 ((iff_of_eq (congrArg₂ (BoundedFormula.Realize φQF)
        (by ext a; exact Fin.elim0 a)
        (by ext r; fin_cases r <;>
          simp [X, e0i, reduct_funMap_eq, realize_pvSeqGetT, realize_pvFuncT1,
            realize_pvFuncT2]))).mp hφW)
    have hφY' := hYall _ hjLt _ hwLe hφW'
    have hφY_qf : φQF.Realize Fin.elim0
        ![Structure.funMap (pvId.onFunction (pvSeqGet 0))
            ![X, Structure.funMap (e0i.onFunction ceIdxSym) ![x, z] ],
          Structure.funMap (pvId.onFunction (pvSeqGet 0))
            ![Y, Structure.funMap (e0i.onFunction ceIdxSym) ![x, z] ] ] := by
      have h1 := (hφQFEq M Fin.elim0
        ![Structure.funMap (pvId.onFunction (pvSeqGet 0))
            ![X, Structure.funMap (e0i.onFunction ceIdxSym) ![x, z] ],
          Structure.funMap (pvId.onFunction (pvSeqGet 0))
            ![Y, Structure.funMap (e0i.onFunction ceIdxSym) ![x, z] ] ]).mp
      rw [e0i.realize_onBoundedFormula] at h1
      exact h1 hφY'
    exact hφY ((iff_of_eq (congrArg₂ (BoundedFormula.Realize φQF)
      (by ext a; exact Fin.elim0 a)
      (by ext r; fin_cases r <;>
        simp [X, e0i, reduct_funMap_eq, realize_pvSeqGetT, realize_pvFuncT1,
          realize_pvFuncT2]))).mpr hφY_qf)

/-- From `M ⊨ psiSentence b₁ wBnd φ` in models of `TPV i`, extract a `∀ x ∃ y ∀ z ≤ tBound, ψ`
statement soundly verifying `parSearchProblem i (validTaggedScheme b₁ hb₁) pL V hV`. -/
theorem psi_prov_implies_par_prov {i : ℕ} {b₁ : PVFunc 0 1} (hb₁ : IsValidBound b₁)
    {pL : Polynomial ℕ} {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) V
      (encPair encBits encBits) encBool)
    {φ : (PVLang 0).BoundedFormula (Fin 0) 2} (hφ : IsStrictPiB i φ)
    (hφSpec : ∀ a b : ℕ,
      @BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin 0) 2 φ Fin.elim0 ![a, b] ↔
        (codeToBits0 b).length = pL.eval (codeToBits0 a).length ∧
          V (codeToBits0 a, codeToBits0 b) = true)
    (wBnd : PVFunc 0 1) (hwBnd : ∀ N : ℕ, wBnd.fn ![N] = 2 ^ (pL.eval N.size + 1)) :
    let scheme := validTaggedScheme b₁ hb₁
    let P := parSearchProblem i scheme pL V hV
    ∃ (tBound : PVFunc i 2) (ψ : (PVLang i).BoundedFormula (Fin 2) 1),
      ψ.IsQF ∧
      (∀ X Y Z : List Bool, Z.length = P.pZ.eval X.length →
        bitsToCode0 Z ≤ tBound.fn ![bitsToCode0 X, bitsToCode0 Y]) ∧
      (∀ X Y Z : List Bool, Z.length = P.pZ.eval X.length →
        @BoundedFormula.Realize (PVLang i) ℕ (pvNatStructure i) (Fin 2) 1 ψ
          ![bitsToCode0 X, bitsToCode0 Y] ![bitsToCode0 Z] → P.φ (X, Y, Z) = true) ∧
      ∀ (M : Type) [(PVLang i).Structure M] [M ⊨ TPV i] [Nonempty M],
        let _ : (PVLang 0).Structure M := (pvLangHom (Nat.zero_le i)).reduct M
        (M ⊨ psiSentence b₁ wBnd φ) →
        ∀ x : M, ∃ y : M, ∀ z : M,
          Structure.RelMap (L := PVLang i) PVRel.le
            ![z, Structure.funMap (L := PVLang i) tBound ![x, y] ] →
          ψ.Realize ![x, y] ![z] := by
  let scheme := validTaggedScheme b₁ hb₁
  let P := parSearchProblem i scheme pL V hV
  let Pk : Polynomial ℕ := scheme.hnumChunks.polyBounded.exists_polynomial.choose
  have hPk : ∀ x, scheme.numChunks x ≤ Pk.eval x.length :=
    scheme.hnumChunks.polyBounded.exists_polynomial.choose_spec
  let e0i := pvLangHom (Nat.zero_le i)
  obtain ⟨φQF, hφQF, hφQFEq⟩ := pv_elim_sigmaB_piB (i := i) φ hφ.isBArith
  let nOfXFn : ℕ → ℕ := fun x => 2 ^ (scheme.chunkLen (codeToBits0 x)) - 1
  have hnOfXComp : ComputableInPolyTime nOfXFn encNat encNat :=
    ComputableInPolyTime.binary_sub.comp
      ((ComputableInPolyTime.binary_two_pow.comp
        (scheme.hchunkLen.comp computableInPolyTime_codeToBits0)).prod (.const 1))
  let nOfXSym : PVFunc 0 1 := pvUnary nOfXFn hnOfXComp
  let xOfXFn : ℕ → ℕ := fun x =>
    let xb := codeToBits0 x
    pvSeqEncode ((List.range (scheme.numChunks xb)).map fun j => bitsToCode0 (scheme.getChunk xb j))
  have hxOfXComp : ComputableInPolyTime xOfXFn encNat encNat := by
    have hxb := computableInPolyTime_codeToBits0
    have hrng := ComputableInPolyTime.range.comp (scheme.hnumChunks.comp hxb)
    have hmap : ComputableInPolyTime
        (fun x : ℕ => (List.range (scheme.numChunks (codeToBits0 x))).map fun j =>
          bitsToCode0 (scheme.getChunk (codeToBits0 x) j)) encNat (encList encNat) := by
      refine ComputableInPolyTime.mapWithInput hrng ?_
      have hx := ComputableInPolyTime.fst encNat encUnary
      have hj := ComputableInPolyTime.snd encNat encUnary
      exact computableInPolyTime_bitsToCode0.comp (scheme.hgetChunk.comp ((hxb.comp hx).prod hj))
    exact computableInPolyTime_pvSeqEncode.comp hmap
  let xOfXSym : PVFunc 0 1 := pvUnary xOfXFn hxOfXComp
  -- Option A packing: tag `false` followed by `min j (Pk |x|)` `true`s padded to `Pk |x|`.
  let packAFn : ℕ → ℕ → ℕ := fun x j =>
    let xb := codeToBits0 x
    let B := Pk.eval xb.length
    let j' := min j B
    bitsToCode0 (false :: (List.replicate j' true ++ List.replicate (B - j') false))
  have hpackAComp : ComputableInPolyTime (fun q : ℕ × ℕ => packAFn q.1 q.2)
      (encPair encNat encNat) encNat := by
    have hxb := computableInPolyTime_codeToBits0.comp (ComputableInPolyTime.fst encNat encNat)
    have hj := ComputableInPolyTime.snd encNat encNat
    have hB := (ComputableInPolyTime.unary_eval Pk).comp (ComputableInPolyTime.length_bits.comp hxb)
    have hj' : ComputableInPolyTime
        (fun q : ℕ × ℕ => min q.2 (Pk.eval (codeToBits0 q.1).length))
        (encPair encNat encNat) encUnary :=
      (ComputableInPolyTime.binary_min_unary' hB hj).of_enc_eq fun q =>
        congrArg encUnary (Nat.min_comm _ _)
    have htr := (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.replicate hj' (.const true))
    have hfl := (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.replicate (ComputableInPolyTime.unary_sub.comp (hB.prod hj'))
        (.const false))
    have hbody := ComputableInPolyTime.bitsAppend htr hfl
    have hfull := ComputableInPolyTime.bitsAppend (.const [false]) hbody
    exact computableInPolyTime_bitsToCode0.comp hfull
  let packASym : PVFunc 0 2 := pvBinary packAFn hpackAComp
  let ceWitAFn : ℕ → ℕ → ℕ → ℕ := fun x j z =>
    let xb := codeToBits0 x
    let xj := scheme.getChunk xb (min j (Pk.eval xb.length))
    bitsToCode0 ((codeToBits0 z).take (pL.eval xj.length))
  have hceWitAComp : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ => ceWitAFn q.1 q.2.1 q.2.2)
      (encPair encNat (encPair encNat encNat)) encNat := by
    let enc3 := encPair encNat (encPair encNat encNat)
    have hxb := computableInPolyTime_codeToBits0.comp
      (ComputableInPolyTime.fst encNat (encPair encNat encNat))
    have hj := (ComputableInPolyTime.snd encNat (encPair encNat encNat)).fst'
    have hzb := computableInPolyTime_codeToBits0.comp
      ((ComputableInPolyTime.snd encNat (encPair encNat encNat)).snd')
    have hB := (ComputableInPolyTime.unary_eval Pk).comp (ComputableInPolyTime.length_bits.comp hxb)
    have hj' : ComputableInPolyTime
        (fun q : ℕ × ℕ × ℕ => min q.2.1 (Pk.eval (codeToBits0 q.1).length)) enc3 encUnary :=
      (ComputableInPolyTime.binary_min_unary' hB hj).of_enc_eq fun q =>
        congrArg encUnary (Nat.min_comm _ _)
    have hxj := scheme.hgetChunk.comp (hxb.prod hj')
    have hlen := (ComputableInPolyTime.unary_eval pL).comp
      (ComputableInPolyTime.length_bits.comp hxj)
    exact computableInPolyTime_bitsToCode0.comp (ComputableInPolyTime.bitsTakeWithInput hzb hlen)
  let ceWitASym : PVFunc 0 3 := pvTernary ceWitAFn hceWitAComp
  -- Option B packing: tag `true` followed by flattened `k * wLen` padded witnesses.
  let packBFn : ℕ → ℕ → ℕ := fun x Y =>
    let xb := codeToBits0 x
    let k := scheme.numChunks xb
    let wLen := pL.eval (scheme.chunkLen xb)
    bitsToCode0 (true :: ((List.range k).map fun l =>
      padBits (codeToBits0 (pvSeqGetFn Y l)) wLen).flatten)
  have hpackBComp : ComputableInPolyTime (fun q : ℕ × ℕ => packBFn q.1 q.2)
      (encPair encNat encNat) encNat := by
    have hx := ComputableInPolyTime.fst encNat encNat
    have hY := ComputableInPolyTime.snd encNat encNat
    have hxb := computableInPolyTime_codeToBits0.comp hx
    have hrng := ComputableInPolyTime.range.comp (scheme.hnumChunks.comp hxb)
    have hwLen := (ComputableInPolyTime.unary_eval pL).comp (scheme.hchunkLen.comp hxb)
    have hmap : ComputableInPolyTime
        (fun q : ℕ × ℕ => (List.range (scheme.numChunks (codeToBits0 q.1))).map fun l =>
          padBits (codeToBits0 (pvSeqGetFn q.2 l)) (pL.eval (scheme.chunkLen (codeToBits0 q.1))))
        (encPair encNat encNat) (encList encBits) := by
      refine ComputableInPolyTime.mapWithInput hrng ?_
      have hq := ComputableInPolyTime.fst (encPair encNat encNat) encUnary
      have hl := ComputableInPolyTime.snd (encPair encNat encNat) encUnary
      have hYl := computableInPolyTime_pvSeqGetFn.comp
        ((hY.comp hq).prod (ComputableInPolyTime.unary_to_binary.comp hl))
      exact computableInPolyTime_padBits (computableInPolyTime_codeToBits0.comp hYl) (hwLen.comp hq)
    exact computableInPolyTime_bitsToCode0.comp
      (ComputableInPolyTime.bitsAppend (.const [true]) (computableInPolyTime_flattenBits.comp hmap))
  let packBSym : PVFunc 0 2 := pvBinary packBFn hpackBComp
  -- Option B failing-chunk witness `badChunkFn(x, Y)` (in `PVFunc i 2` using `hV`).
  let badChunkFn : (Fin 2 → ℕ) → ℕ := fun v =>
    let xb := codeToBits0 (v 0)
    let k := scheme.numChunks xb
    let wLen := pL.eval (scheme.chunkLen xb)
    let body := ((List.range k).map fun l =>
      padBits (codeToBits0 (pvSeqGetFn (v 1) l)) wLen).flatten
    findFirstNat k fun l =>
      let xl := scheme.getChunk xb l
      !(V (xl, (body.drop (l * wLen)).take (pL.eval xl.length)))
  have hbadChunkComp : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) badChunkFn
      (encFinVec encNat 2) encNat := by
    have hv0 := computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 0
    have hv1 := computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 1
    have hxb := computableInPolyTime_codeToBits0.comp hv0
    have hk := scheme.hnumChunks.comp hxb
    have hwLen := (ComputableInPolyTime.unary_eval pL).comp (scheme.hchunkLen.comp hxb)
    have hbody : ComputableInPolyTime
        (fun v : Fin 2 → ℕ =>
          ((List.range (scheme.numChunks (codeToBits0 (v 0)))).map fun l =>
            padBits (codeToBits0 (pvSeqGetFn (v 1) l))
              (pL.eval (scheme.chunkLen (codeToBits0 (v 0))))).flatten)
        (encFinVec encNat 2) encBits := by
      have hmap : ComputableInPolyTime
          (fun v : Fin 2 → ℕ =>
            (List.range (scheme.numChunks (codeToBits0 (v 0)))).map fun l =>
              padBits (codeToBits0 (pvSeqGetFn (v 1) l))
                (pL.eval (scheme.chunkLen (codeToBits0 (v 0)))))
          (encFinVec encNat 2) (encList encBits) := by
        refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hk) ?_
        have hv := ComputableInPolyTime.fst (encFinVec encNat 2) encUnary
        have hl := ComputableInPolyTime.snd (encFinVec encNat 2) encUnary
        have hYl := computableInPolyTime_pvSeqGetFn.comp
          ((hv1.comp hv).prod (ComputableInPolyTime.unary_to_binary.comp hl))
        exact computableInPolyTime_padBits (computableInPolyTime_codeToBits0.comp hYl)
          (hwLen.comp hv)
      exact computableInPolyTime_flattenBits.comp hmap
    have hfind := oracle_findFirstRange (encA := encFinVec encNat 2) hk (pred := fun v l =>
        let xb := codeToBits0 (v 0)
        let k := scheme.numChunks xb
        let wLen := pL.eval (scheme.chunkLen xb)
        let body := ((List.range k).map fun r =>
          padBits (codeToBits0 (pvSeqGetFn (v 1) r)) wLen).flatten
        let xl := scheme.getChunk xb l
        !(V (xl, (body.drop (l * wLen)).take (pL.eval xl.length)))) (by
      have hv := ComputableInPolyTime.fst (encFinVec encNat 2) encUnary
      have hl := ComputableInPolyTime.snd (encFinVec encNat 2) encUnary
      have hxl := scheme.hgetChunk.comp ((hxb.comp hv).prod hl)
      have hoff := ComputableInPolyTime.unary_mul.comp (hl.prod (hwLen.comp hv))
      have hyl := ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput (hbody.comp hv) hoff)
        ((ComputableInPolyTime.unary_eval pL).comp (ComputableInPolyTime.length_bits.comp hxl))
      exact (hV.preprocess (hxl.prod hyl)).map ComputableInPolyTime.bool_not)
    exact hfind.map ComputableInPolyTime.unary_to_binary
  let badChunkSym : PVFunc i 2 := ⟨badChunkFn, hbadChunkComp⟩
  let zLenOkFn : ℕ → ℕ → ℕ := fun x z =>
    if (codeToBits0 z).length = P.pZ.eval (codeToBits0 x).length then 1 else 0
  have hzLenOkComp : ComputableInPolyTime (fun q : ℕ × ℕ => zLenOkFn q.1 q.2)
      (encPair encNat encNat) encNat := by
    have hxb := computableInPolyTime_codeToBits0.comp (ComputableInPolyTime.fst encNat encNat)
    have hzb := computableInPolyTime_codeToBits0.comp (ComputableInPolyTime.snd encNat encNat)
    have hcond := ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.length_bits.comp hzb)
      ((ComputableInPolyTime.unary_eval P.pZ).comp (ComputableInPolyTime.length_bits.comp hxb))
    exact (ComputableInPolyTime.ite' hcond (.const (encOut := encNat) 1)
      (.const (encOut := encNat) 0)).of_enc_eq fun q => congrArg encNat (by
        simp only [zLenOkFn, decide_eq_true_eq, Function.comp_apply])
  let zLenOkSym : PVFunc 0 2 := pvBinary zLenOkFn hzLenOkComp
  let tBoundFn : (Fin 2 → ℕ) → ℕ := fun v => 2 ^ (P.pZ.eval (codeToBits0 (v 0)).length + 1)
  have htBoundComp : ComputableInPolyTime tBoundFn (encFinVec encNat 2) encNat :=
    ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.unary_add.comp
        (((ComputableInPolyTime.unary_eval P.pZ).comp
          (ComputableInPolyTime.length_bits.comp
            (computableInPolyTime_codeToBits0.comp
              (computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 0)))).prod (.const 1)))
  let tBound : PVFunc i 2 := pvFuncLift (Nat.zero_le i) (pvFuncOfPlain tBoundFn htBoundComp)
  let chkFn : (Fin 3 → ℕ) → ℕ := fun v =>
    if P.φ (codeToBits0 (v 0), codeToBits0 (v 1), codeToBits0 (v 2)) then 1 else 0
  have hchkComp : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) chkFn
      (encFinVec encNat 3) encNat := by
    have h0 := computableInPolyTime_codeToBits0.comp
      (computableInPolyTime_finVec_apply (enc := encNat) (k := 3) 0 0)
    have h1 := computableInPolyTime_codeToBits0.comp
      (computableInPolyTime_finVec_apply (enc := encNat) (k := 3) 0 1)
    have h2 := computableInPolyTime_codeToBits0.comp
      (computableInPolyTime_finVec_apply (enc := encNat) (k := 3) 0 2)
    have hφc := P.hφ.preprocess (h0.prod (h1.prod h2))
    exact hφc.map (ComputableInPolyTime.ite' ComputableInPolyTime.id'
      (.const (encOut := encNat) 1) (.const (encOut := encNat) 0))
  let chkSym : PVFunc i 3 := ⟨chkFn, hchkComp⟩
  let ψ : (PVLang i).BoundedFormula (Fin 2) 1 :=
    (pvFuncT e0i zLenOkSym ![Term.var (Sum.inl 0), Term.var (Sum.inr 0)] =' pvOneT e0i) ⟹
      (Term.func chkSym ![Term.var (Sum.inl 0), Term.var (Sum.inl 1), Term.var (Sum.inr 0)] ='
        pvOneT e0i)
  refine ⟨tBound, ψ, (BoundedFormula.IsAtomic.equal _ _).isQF.imp
      (BoundedFormula.IsAtomic.equal _ _).isQF, ?_, ?_, ?_⟩
  · intro X Y Z hZ
    simp only [tBound, pvFuncLift_fn, pvFuncOfPlain_fn, tBoundFn, Matrix.cons_val_zero,
      codeToBits0_bitsToCode0]
    rw [← hZ]; exact Nat.le_of_lt (bitsToCode0_lt_two_pow Z)
  · intro X Y Z hZ hReal
    let _ : (PVLang i).Structure ℕ := pvNatStructure i
    simp only [ψ, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_pvFuncT2,
      realize_pvOneT, Term.realize, Sum.elim_inl, Sum.elim_inr, pvNatStructure_funMap, e0i,
      pvLangHom_onFunction, pvFuncLift_fn, pvOne_fn, zLenOkSym, pvBinary_fn, chkSym,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hReal
    have hzOk : zLenOkFn (bitsToCode0 X) (bitsToCode0 Z) = 1 := by
      simp [zLenOkFn, codeToBits0_bitsToCode0, hZ, P, scheme]
    have h1 := hReal hzOk
    have hv : (fun r : Fin 3 =>
        (![Term.var (Sum.inl 0), Term.var (Sum.inl 1),
          (Term.var (Sum.inr 0) : (PVLang i).Term (Fin 2 ⊕ Fin 1))] r).realize
          (Sum.elim ![bitsToCode0 X, bitsToCode0 Y] ![bitsToCode0 Z])) =
        ![bitsToCode0 X, bitsToCode0 Y, bitsToCode0 Z] := by ext r; fin_cases r <;> rfl
    rw [hv] at h1
    simp only [chkFn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      codeToBits0_bitsToCode0] at h1
    change P.φ (X, Y, Z) = true
    cases hP : P.φ (X, Y, Z)
    · simp [codeToBits0_bitsToCode0, hP] at h1
    · rfl
  · intro M _ hMT _
    dsimp only
    intro hPsi x
    let _ : (PVLang 0).Structure M := e0i.reduct M
    have hM0 : M ⊨ TPV 0 := (LHom.onTheory_model e0i (TPV 0)).mp
      (Theory.Model.mono hMT (pvLangHom_onTheory_TPV_subset (Nat.zero_le i)))
    let N := Structure.funMap (pvId.onFunction nOfXSym) ![x]
    let X := Structure.funMap (pvId.onFunction xOfXSym) ![x]
    have hNX : Structure.funMap (pvId.onFunction (pvSeqIs 0)) ![X] =
          Structure.funMap (pvId.onFunction (pvOne 0)) ![] ∧
        Structure.funMap (pvId.onFunction (pvSeqLen 0)) ![X] =
          Structure.funMap (pvId.onFunction b₁)
            ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![N] ] := by
      have h := pv0_fact (M := M)
        ((pvFuncT pvId (pvSeqIs 0) ![pvFuncT pvId xOfXSym ![Term.var (Sum.inl 0)] ] ='
            pvOneT pvId) ⊓
          (pvFuncT pvId (pvSeqLen 0) ![pvFuncT pvId xOfXSym ![Term.var (Sum.inl 0)] ] ='
            pvFuncT pvId b₁ ![pvBitLenT pvId (pvFuncT pvId nOfXSym ![Term.var (Sum.inl 0)])]))
        ((BoundedFormula.IsAtomic.equal _ _).isQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF)
        (fun v => by
          let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
          simp only [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
            realize_pvBitLenT, realize_pvFuncT1, realize_pvOneT, Term.realize, Sum.elim_inl,
            pv0_nat_fun0, pvSeqIs_fn, pvSeqLen_fn, pvOne_fn, pvBitLen_fn, xOfXSym,
            nOfXSym, pvUnary_fn, Matrix.cons_val_fin_one]
          refine ⟨pvSeqIsFn_encode _, ?_⟩
          simp only [xOfXFn, nOfXFn, pvSeqLenFn_encode, List.length_map, List.length_range,
            two_pow_pred_size, scheme, validTaggedScheme_numChunks_eq]) ![x]
      simpa only [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
        realize_pvBitLenT, realize_pvFuncT1, realize_pvOneT, Term.realize, Sum.elim_inl,
        Matrix.cons_val_fin_one, N, X] using h
    have hφQFNat : ∀ a b : ℕ,
        @BoundedFormula.Realize (PVLang i) ℕ (pvNatStructure i) (Fin 0) 2 φQF Fin.elim0 ![a, b] ↔
          (codeToBits0 b).length = pL.eval (codeToBits0 a).length ∧
            V (codeToBits0 a, codeToBits0 b) = true := fun a b => by
      let _ : (PVLang i).Structure ℕ := pvNatStructure i
      have hNatI : ℕ ⊨ TPV i := nat_models_TPV i
      have h1 := (hφQFEq ℕ Fin.elim0 ![a, b]).symm
      rw [pvLangHom_realize_boundedFormula (Nat.zero_le i)] at h1
      exact h1.trans (hφSpec a b)
    rcases (realize_psiSentence b₁ wBnd φ).mp hPsi N X hNX with ⟨j, hjLt, hNoW⟩ | ⟨Y, _, _, hAllY⟩
    · -- Option A: `y := packASym(x, j)`.
      let y : M := Structure.funMap (e0i.onFunction packASym) ![x, j]
      refine ⟨y, fun z _ => ?_⟩
      let fv3 : Fin 3 → (PVLang i).Term (Fin 3 ⊕ Fin 0) := fun r => Term.var (Sum.inl r)
      let nT := pvFuncT e0i nOfXSym ![fv3 0]
      let xT := pvFuncT e0i xOfXSym ![fv3 0]
      let bnT := pvFuncT e0i b₁ ![pvBitLenT e0i nT]
      let wBT := pvFuncT e0i wBnd ![nT]
      let yAT := pvFuncT e0i packASym ![fv3 0, fv3 1]
      let wAT := pvFuncT e0i ceWitASym ![fv3 0, fv3 1, fv3 2]
      let xjT := pvSeqGetT e0i xT (fv3 1)
      let φQFA : (PVLang i).Formula (Fin 3) := substVar (Sum.elim Fin.elim0 ![xjT, wAT]) φQF
      let zOkT : (PVLang i).Formula (Fin 3) := pvFuncT e0i zLenOkSym ![fv3 0, fv3 2] =' pvOneT e0i
      let chkAT : (PVLang i).Formula (Fin 3) := Term.func chkSym ![fv3 0, yAT, fv3 2] =' pvOneT e0i
      let bridgeA : (PVLang i).Formula (Fin 3) :=
        (pvLt e0i (fv3 1) bnT ⊓ zOkT ⊓ ∼chkAT) ⟹ (pvLe e0i wAT wBT ⊓ φQFA)
      have hbrAQF : bridgeA.IsQF :=
        ((((BoundedFormula.IsAtomic.rel _ _).isQF.inf
          (BoundedFormula.IsAtomic.equal _ _).isQF.not).inf
          (BoundedFormula.IsAtomic.equal _ _).isQF).inf
          (BoundedFormula.IsAtomic.equal _ _).isQF.not).imp
        ((BoundedFormula.IsAtomic.rel _ _).isQF.inf (isQF_substVar _ hφQF))
      have hbrANat : ∀ v : Fin 3 → ℕ,
          @Formula.Realize (PVLang i) ℕ (pvNatStructure i) _ bridgeA v := by
        intro v
        let _ : (PVLang i).Structure ℕ := pvNatStructure i
        simp only [bridgeA, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
          BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvLt,
          zOkT, chkAT, φQFA, realize_substVar, realize_pvBitLenT,
            realize_pvFuncT1,
          realize_pvFuncT2, realize_pvFuncT3, realize_pvOneT, nT, xT, bnT, wBT, yAT, wAT, xjT, fv3,
          Term.realize, Sum.elim_inl, e0i, pvNatStructure_relMap_le, pvNatStructure_funMap,
          pvLangHom_onRelation, pvLangHom_onFunction, pvFuncLift_fn, pvBitLen_fn,
          pvOne_fn, nOfXSym, xOfXSym, packASym, ceWitASym, zLenOkSym, pvUnary_fn, pvBinary_fn,
          pvTernary_fn, chkSym, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_fin_one]
        rintro ⟨⟨⟨hj1, hj2⟩, hzOk⟩, hchk⟩
        set xb := codeToBits0 (v 0)
        set k := scheme.numChunks xb
        have hbn : b₁.fn ![(nOfXFn (v 0)).size] = k := by
          simp [nOfXFn, two_pow_pred_size, k, xb, scheme, validTaggedScheme_numChunks_eq]
        have hjk : v 1 < k := hbn ▸ Nat.lt_of_le_of_ne hj1 hj2
        have hjB : v 1 ≤ Pk.eval xb.length := Nat.le_of_lt (lt_of_lt_of_le hjk (hPk xb))
        have hzLen : (codeToBits0 (v 2)).length = pL.eval xb.length := by
          dsimp only [zLenOkFn] at hzOk; split_ifs at hzOk with h
          dsimp only [P] at h; rw [parSearchProblem_pZ] at h; exact h
        have hchk_eq (d : Fin 0 → ℕ) : (fun i_1 : Fin 3 =>
            (![(Term.var (Sum.inl 0) : (PVLang i).Term (Fin 3 ⊕ Fin 0)),
              pvFuncT (pvLangHom (Nat.zero_le i)) (pvBinary packAFn hpackAComp)
                ![Term.var (Sum.inl 0), Term.var (Sum.inl 1)],
              Term.var (Sum.inl 2)] i_1).realize (Sum.elim v d)) =
            ![v 0, packAFn (v 0) (v 1), v 2] := by
          ext r; fin_cases r <;>
            simp [realize_pvFuncT2, pvNatStructure_funMap, pvLangHom_onFunction, pvFuncLift_fn,
              pvBinary_fn]
        replace hchk : ¬chkFn ![v 0, packAFn (v 0) (v 1), v 2] = 1 :=
          fun heq => hchk ((congrArg chkFn (hchk_eq _)).trans heq)
        simp only [chkFn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at hchk
        have hPfalse : P.φ (xb, codeToBits0 (packAFn (v 0) (v 1)), codeToBits0 (v 2)) = false := by
          cases h : P.φ (xb, codeToBits0 (packAFn (v 0) (v 1)), codeToBits0 (v 2))
          · rfl
          · simp [xb, h] at hchk
        have hyBits : codeToBits0 (packAFn (v 0) (v 1)) =
            false :: (List.replicate (v 1) true ++ List.replicate (Pk.eval xb.length -
              v 1) false) := by
          simp [packAFn, xb, codeToBits0_bitsToCode0, Nat.min_eq_left hjB]
        have hyLen : (codeToBits0 (packAFn (v 0) (v 1))).length ≤ P.pY.eval xb.length := by
          rw [hyBits]; dsimp only [P]; rw [parSearchProblem_pY]; dsimp only [Pk]
          simp only [List.length_cons, List.length_append, List.length_replicate,
            Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul]
          have hjB' : v 1 ≤
              scheme.hnumChunks.polyBounded.exists_polynomial.choose.eval xb.length := hjB
          omega
        dsimp only [P] at hPfalse hyLen
        rw [parSearchProblem_φ] at hPfalse
        rw [parSearchProblem_pY] at hyLen
        simp only [hyLen, decide_true, Bool.true_and] at hPfalse
        rw [hyBits] at hPfalse
        have hcnt : ((List.replicate (v 1) true ++
            List.replicate (Pk.eval xb.length - v 1) false).take (Pk.eval xb.length)).count true =
            v 1 := by
          rw [List.take_of_length_le (by simp; omega), List.count_append, List.count_replicate,
            List.count_replicate]
          simp
        dsimp only [Pk] at hcnt hPfalse
        dsimp only [k] at hjk
        simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, hcnt, hjk,
          decide_true, Bool.true_and, Bool.not_eq_false'] at hPfalse
        have hwLen : (codeToBits0 (ceWitAFn (v 0) (v 1) (v 2))).length =
            pL.eval (scheme.getChunk xb (v 1)).length := by
          simp only [ceWitAFn, xb, Nat.min_eq_left hjB, codeToBits0_bitsToCode0, List.length_take]
          exact Nat.min_eq_left (hzLen ▸ poly_eval_mono pL ((scheme.hchunk_le xb (v 1)).trans
            (scheme.hchunkLen_le xb)))
        have hwLe : ceWitAFn (v 0) (v 1) (v 2) ≤ wBnd.fn ![nOfXFn (v 0)] := by
          rw [hwBnd, show (nOfXFn (v 0)).size = scheme.chunkLen xb by
            simp [nOfXFn, two_pow_pred_size, xb] ]
          have hlt1 : ceWitAFn (v 0) (v 1) (v 2) <
              2 ^ ((codeToBits0 (ceWitAFn (v 0) (v 1) (v 2))).length + 1) := by
            simpa [bitsToCode0_codeToBits0] using
              bitsToCode0_lt_two_pow (codeToBits0 (ceWitAFn (v 0) (v 1) (v 2)))
          have hlenLe := poly_eval_mono pL (scheme.hchunk_le xb (v 1))
          exact (Nat.le_of_lt hlt1).trans (Nat.pow_le_pow_right (by omega) (by omega))
        have hx_j : pvSeqGetFn (xOfXFn (v 0)) (v 1) = bitsToCode0 (scheme.getChunk xb (v 1)) := by
          dsimp only [xOfXFn]
          rw [pvSeqGetFn_encode, List.getD_eq_getElem _ _ (by simpa [xb] using hjk),
            List.getElem_map, List.getElem_range]
        refine ⟨hwLe, ?_⟩
        refine (iff_of_eq (congrArg₂ (BoundedFormula.Realize φQF)
          (by ext a; exact Fin.elim0 a)
          (by
            ext r; fin_cases r <;>
              simp [realize_pvSeqGetT, realize_pvFuncT1, realize_pvFuncT3,
                pvNatStructure_funMap, pvLangHom_onFunction, pvFuncLift_fn, pvSeqGet_fn,
                pvUnary_fn, pvTernary_fn, hx_j]))).mpr
          ((hφQFNat (bitsToCode0 (scheme.getChunk xb (v 1))) (ceWitAFn (v 0) (v 1) (v 2))).mpr ?_)
        rw [codeToBits0_bitsToCode0 (scheme.getChunk xb (v 1))]
        refine ⟨hwLen, ?_⟩
        simpa [ceWitAFn, xb, Nat.min_eq_left hjB, codeToBits0_bitsToCode0] using hPfalse
      have hbr := tpv_fact_id (i := i) (M := M) bridgeA hbrAQF hbrANat ![x, j, z]
      simp only [ψ, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_pvFuncT2,
        realize_pvOneT, Term.realize, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_fin_one]
      intro hzOk
      by_contra hchkNot
      simp only [bridgeA, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvLt,
        zOkT, chkAT, φQFA, realize_substVar, realize_pvBitLenT, realize_pvFuncT1,
        realize_pvFuncT2, realize_pvFuncT3, realize_pvOneT, nT, xT, bnT, wBT, yAT, wAT, xjT, fv3,
        Term.realize, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two] at hbr
      have hchkNot' : Structure.funMap (L := PVLang i) chkSym
          (fun r : Fin 3 => (![Term.var (Sum.inl 0),
            pvFuncT e0i packASym ![Term.var (Sum.inl 0), Term.var (Sum.inl 1)],
            (Term.var (Sum.inl 2) : (PVLang i).Term (Fin 3 ⊕ Fin 0))] r).realize
            (Sum.elim ![x, j, z] default)) ≠
          Structure.funMap (e0i.onFunction (pvOne 0)) ![] := by
        convert hchkNot using 2
        ext r; fin_cases r <;> simp [y, realize_pvFuncT2]
      obtain ⟨hwLe, hφW⟩ := hbr ⟨⟨hjLt, hzOk⟩, hchkNot'⟩
      have hφW' : φ.Realize (L := PVLang 0) Fin.elim0
          ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![X, j],
            Structure.funMap (e0i.onFunction ceWitASym) ![x, j, z] ] := by
        have h1 := (hφQFEq M Fin.elim0
          ![Structure.funMap (pvId.onFunction (pvSeqGet 0)) ![X, j],
            Structure.funMap (e0i.onFunction ceWitASym) ![x, j, z] ]).mpr
        rw [e0i.realize_onBoundedFormula] at h1
        refine h1 ((iff_of_eq (congrArg₂ (BoundedFormula.Realize φQF)
          (by ext a; exact Fin.elim0 a)
          (by ext r; fin_cases r <;> simp [X, e0i, reduct_funMap_eq, realize_pvSeqGetT,
            realize_pvFuncT1, realize_pvFuncT3]))).mp hφW)
      exact hNoW _ hwLe hφW'
    · -- Option B: `y := packBSym(x, Y)`.
      let y : M := Structure.funMap (e0i.onFunction packBSym) ![x, Y]
      refine ⟨y, fun z _ => ?_⟩
      let fv3 : Fin 3 → (PVLang i).Term (Fin 3 ⊕ Fin 0) := fun r => Term.var (Sum.inl r)
      let nT := pvFuncT e0i nOfXSym ![fv3 0]
      let xT := pvFuncT e0i xOfXSym ![fv3 0]
      let bnT := pvFuncT e0i b₁ ![pvBitLenT e0i nT]
      let yBT := pvFuncT e0i packBSym ![fv3 0, fv3 1]
      let lT : (PVLang i).Term (Fin 3 ⊕ Fin 0) := Term.func badChunkSym ![fv3 0, fv3 1]
      let xlT := pvSeqGetT e0i xT lT
      let YlT := pvSeqGetT e0i (fv3 1) lT
      let φQFB : (PVLang i).Formula (Fin 3) := substVar (Sum.elim Fin.elim0 ![xlT, YlT]) φQF
      let chkBT : (PVLang i).Formula (Fin 3) := Term.func chkSym ![fv3 0, yBT, fv3 2] =' pvOneT e0i
      let bridgeB : (PVLang i).Formula (Fin 3) := (∼chkBT) ⟹ (pvLt e0i lT bnT ⊓ ∼φQFB)
      have hbrBQF : bridgeB.IsQF :=
        (BoundedFormula.IsAtomic.equal _ _).isQF.not.imp
          (((BoundedFormula.IsAtomic.rel _ _).isQF.inf
            (BoundedFormula.IsAtomic.equal _ _).isQF.not).inf (isQF_substVar _ hφQF).not)
      have hbrBNat : ∀ v : Fin 3 → ℕ,
          @Formula.Realize (PVLang i) ℕ (pvNatStructure i) _ bridgeB v := by
        intro v
        let _ : (PVLang i).Structure ℕ := pvNatStructure i
        simp only [bridgeB, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
          BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_pvLt, chkBT, φQFB,
          realize_substVar, realize_pvBitLenT, realize_pvFuncT1,
          realize_pvOneT, nT, xT, bnT, yBT, lT, xlT, YlT, fv3, Term.realize, Sum.elim_inl, e0i,
          pvNatStructure_relMap_le, pvNatStructure_funMap, pvLangHom_onRelation,
          pvLangHom_onFunction, pvFuncLift_fn, pvBitLen_fn, pvOne_fn, nOfXSym,
          xOfXSym, packBSym, pvUnary_fn, badChunkSym, chkSym, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        intro hchk
        have hchk_eq (d : Fin 0 → ℕ) : (fun i_1 : Fin 3 =>
            (![(Term.var (Sum.inl 0) : (PVLang i).Term (Fin 3 ⊕ Fin 0)),
              pvFuncT (pvLangHom (Nat.zero_le i)) (pvBinary packBFn hpackBComp)
                ![Term.var (Sum.inl 0), Term.var (Sum.inl 1)],
              Term.var (Sum.inl 2)] i_1).realize (Sum.elim v d)) =
            ![v 0, packBFn (v 0) (v 1), v 2] := by
          ext r; fin_cases r <;>
            simp [realize_pvFuncT2, pvNatStructure_funMap, pvLangHom_onFunction, pvFuncLift_fn,
              pvBinary_fn]
        replace hchk : ¬chkFn ![v 0, packBFn (v 0) (v 1), v 2] = 1 :=
          fun heq => hchk ((congrArg chkFn (hchk_eq _)).trans heq)
        simp only [chkFn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at hchk
        set xb := codeToBits0 (v 0)
        set k := scheme.numChunks xb
        set wLen := pL.eval (scheme.chunkLen xb)
        set body := ((List.range k).map fun r =>
          padBits (codeToBits0 (pvSeqGetFn (v 1) r)) wLen).flatten
        have hPfalse : P.φ (xb, true :: body, codeToBits0 (v 2)) = false := by
          have hEq : codeToBits0 (packBFn (v 0) (v 1)) = true :: body := by
            simp [packBFn, xb, k, wLen, body, codeToBits0_bitsToCode0]
          rw [hEq] at hchk
          cases h : P.φ (xb, true :: body, codeToBits0 (v 2))
          · rfl
          · simp [h] at hchk
        have hbodyLen : body.length = k * wLen := by
          rw [show body = ((List.range k).map fun r =>
              padBits (codeToBits0 (pvSeqGetFn (v 1) r)) wLen).flatten from rfl,
            List.length_flatten, List.map_map]
          rw [show (List.map
              (List.length ∘ fun r => padBits (codeToBits0 (pvSeqGetFn (v 1) r)) wLen)
              (List.range k)) = List.replicate k wLen by
            apply List.ext_getElem (by simp); intro r hr _; simp [length_padBits] ]
          simp
        have hyLen : (true :: body).length ≤ P.pY.eval xb.length := by
          dsimp only [P]; rw [parSearchProblem_pY]
          simp only [List.length_cons, hbodyLen, Polynomial.eval_add, Polynomial.eval_one,
            Polynomial.eval_mul]
          have h1 := hPk xb
          have h2 : wLen ≤ pL.eval xb.length := poly_eval_mono pL (scheme.hchunkLen_le xb)
          have h3 : k * wLen ≤ Pk.eval xb.length * pL.eval xb.length := Nat.mul_le_mul h1 h2
          dsimp only [Pk] at h3
          omega
        dsimp only [P] at hPfalse hyLen
        rw [parSearchProblem_φ] at hPfalse
        rw [parSearchProblem_pY] at hyLen
        have hbodyLen' : body.length = scheme.numChunks xb * pL.eval (scheme.chunkLen xb) :=
          hbodyLen
        simp only [hyLen, hbodyLen', decide_true, Bool.true_and, List.headD_cons, ↓reduceIte,
          List.tail_cons] at hPfalse
        have hexFail : ∃ l < k,
            !(V (scheme.getChunk xb l,
              (body.drop (l * wLen)).take (pL.eval (scheme.getChunk xb l).length))) = true := by
          by_contra hall
          push Not at hall
          have hallTrue : (List.range k).all (fun l =>
              V (scheme.getChunk xb l,
                (body.drop (l * wLen)).take (pL.eval (scheme.getChunk xb l).length))) = true := by
            rw [List.all_eq_true]
            intro l hl
            have h1 := hall l (List.mem_range.mp hl)
            cases h : V (scheme.getChunk xb l,
                (body.drop (l * wLen)).take (pL.eval (scheme.getChunk xb l).length))
            · simp [h] at h1
            · rfl
          rw [hallTrue] at hPfalse; cases hPfalse
        have hvec2 : (fun r : Fin 2 => (![(Term.var (Sum.inl 0) : (PVLang i).Term (Fin 3 ⊕ Fin 0)),
            Term.var (Sum.inl 1)] r).realize (Sum.elim v default)) = ![v 0, v 1] := by
          ext r; fin_cases r <;> rfl
        set l := badChunkFn ![v 0, v 1]
        have hlEq : badChunkFn (fun i_1 : Fin 2 =>
            (![(Term.var (Sum.inl 0) : (PVLang i).Term (Fin 3 ⊕ Fin 0)),
              Term.var (Sum.inl 1)] i_1).realize (Sum.elim v default)) = l :=
          congrArg badChunkFn hvec2
        have hlLt : l < k := by
          obtain ⟨l0, hl0k, hl0p⟩ := hexFail
          exact findFirstNat_lt_iff.mpr ⟨l0, hl0k, hl0p⟩
        have hlBad : V (scheme.getChunk xb l,
            (body.drop (l * wLen)).take (pL.eval (scheme.getChunk xb l).length)) = false := by
          have hsp := findFirstNat_spec (n := k) (p := fun r =>
            !(V (scheme.getChunk xb r,
              (body.drop (r * wLen)).take (pL.eval (scheme.getChunk xb r).length)))) hlLt
          simpa [l, badChunkFn, xb, k, wLen, body] using hsp
        have hbn : b₁.fn ![(nOfXFn (v 0)).size] = k := by
          simp [nOfXFn, two_pow_pred_size, k, xb, scheme, validTaggedScheme_numChunks_eq]
        have hx_l : pvSeqGetFn (xOfXFn (v 0)) l = bitsToCode0 (scheme.getChunk xb l) := by
          dsimp only [xOfXFn]
          rw [pvSeqGetFn_encode, List.getD_eq_getElem _ _ (by simpa [k, xb] using hlLt),
            List.getElem_map, List.getElem_range]
        refine ⟨⟨hlEq.symm ▸ Nat.le_of_lt (hbn ▸ hlLt), hlEq.symm ▸ Nat.ne_of_lt (hbn ▸ hlLt)⟩,
          fun hφL => ?_⟩
        have hφL' : φQF.Realize Fin.elim0 ![bitsToCode0 (scheme.getChunk xb l),
            pvSeqGetFn (v 1) l] :=
          (iff_of_eq (congrArg₂ (BoundedFormula.Realize φQF) (by ext a; exact Fin.elim0 a)
            (by
              ext r; fin_cases r
              · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, realize_pvSeqGetT,
                  realize_pvFuncT1, pvNatStructure_funMap, pvLangHom_onFunction,
                  pvFuncLift_fn, pvSeqGet_fn, pvUnary_fn, Term.realize, Sum.elim_inl, Sum.elim_inr,
                  Matrix.cons_val_one, Matrix.cons_val_fin_one]
                exact (congrArg (pvSeqGetFn (xOfXFn (v 0))) hlEq).trans hx_l
              · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, realize_pvSeqGetT,
                  pvNatStructure_funMap, pvLangHom_onFunction, pvFuncLift_fn,
                  pvSeqGet_fn, Term.realize, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
                exact congrArg (pvSeqGetFn (v 1)) hlEq))).mp hφL
        obtain ⟨hYlLen, hYlV⟩ := (hφQFNat _ _).mp hφL'
        rw [codeToBits0_bitsToCode0] at hYlLen hYlV
        have hchunk : (body.drop (l * wLen)).take wLen =
            padBits (codeToBits0 (pvSeqGetFn (v 1) l)) wLen := by
          have h1 := chunkAt_flatten (xs := (List.range k).map fun r =>
              padBits (codeToBits0 (pvSeqGetFn (v 1) r)) wLen) (n := wLen) (j := l)
            (fun u hu => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu; exact length_padBits _ _)
            (by simp [hlLt])
          rw [chunkAt_eq] at h1
          rw [h1, List.getD_eq_getElem _ _ (by simp [hlLt]), List.getElem_map, List.getElem_range]
        have hxlWle : pL.eval (scheme.getChunk xb l).length ≤ wLen :=
          poly_eval_mono pL (scheme.hchunk_le xb l)
        have htake : (body.drop (l * wLen)).take (pL.eval (scheme.getChunk xb l).length) =
            codeToBits0 (pvSeqGetFn (v 1) l) := by
          have hmin : min (pL.eval (scheme.getChunk xb l).length) wLen =
              pL.eval (scheme.getChunk xb l).length := Nat.min_eq_left hxlWle
          rw [← hmin, ← List.take_take, hchunk, take_padBits_of_le hYlLen hxlWle]
        rw [htake, hYlV] at hlBad
        cases hlBad
      have hbr := tpv_fact_id (i := i) (M := M) bridgeB hbrBQF hbrBNat ![x, Y, z]
      simp only [ψ, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_pvFuncT2,
        realize_pvOneT, Term.realize, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_fin_one]
      intro _
      by_contra hchkNot
      simp only [bridgeB, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_pvLt, chkBT, φQFB,
        realize_substVar, realize_pvBitLenT, realize_pvFuncT1, realize_pvOneT,
        nT, xT, bnT, yBT, lT, xlT, YlT, fv3, Term.realize, Sum.elim_inl,
        Matrix.cons_val_zero] at hbr
      have hchkNot' : Structure.funMap (L := PVLang i) chkSym
          (fun r : Fin 3 => (![Term.var (Sum.inl 0),
            pvFuncT e0i packBSym ![Term.var (Sum.inl 0), Term.var (Sum.inl 1)],
            (Term.var (Sum.inl 2) : (PVLang i).Term (Fin 3 ⊕ Fin 0))] r).realize
            (Sum.elim ![x, Y, z] default)) ≠
          Structure.funMap (e0i.onFunction (pvOne 0)) ![] := by
        convert hchkNot using 2
        ext r; fin_cases r <;> simp [y, realize_pvFuncT2]
      obtain ⟨hlLt, hφNot⟩ := hbr hchkNot'
      have hvec2 : (fun r : Fin 2 => (![(Term.var (Sum.inl 0) : (PVLang i).Term (Fin 3 ⊕ Fin 0)),
          Term.var (Sum.inl 1)] r).realize (Sum.elim ![x, Y, z] default)) = ![x, Y] := by
        ext r; fin_cases r <;> rfl
      rw [hvec2] at hlLt
      have hφL := hAllY _ hlLt
      have hφL_qf : φQF.Realize Fin.elim0
          ![Structure.funMap (pvId.onFunction (pvSeqGet 0))
              ![X, Structure.funMap (L := PVLang i) badChunkSym ![x, Y] ],
            Structure.funMap (pvId.onFunction (pvSeqGet 0))
              ![Y, Structure.funMap (L := PVLang i) badChunkSym ![x, Y] ] ] := by
        have h1 := (hφQFEq M Fin.elim0
          ![Structure.funMap (pvId.onFunction (pvSeqGet 0))
              ![X, Structure.funMap (L := PVLang i) badChunkSym ![x, Y] ],
            Structure.funMap (pvId.onFunction (pvSeqGet 0))
              ![Y, Structure.funMap (L := PVLang i) badChunkSym ![x, Y] ] ]).mp
        rw [e0i.realize_onBoundedFormula] at h1
        exact h1 hφL
      exact hφNot ((iff_of_eq (congrArg₂ (BoundedFormula.Realize φQF)
        (by ext a; exact Fin.elim0 a)
        (by ext r; fin_cases r <;>
          simp [X, e0i, reduct_funMap_eq, realize_pvSeqGetT, realize_pvFuncT1,
            Term.realize, hvec2]))).mpr hφL_qf)


end Papers.arxiv_2602_19934
