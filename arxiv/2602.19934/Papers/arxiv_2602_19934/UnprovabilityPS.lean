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

public import Papers.arxiv_2602_19934.UnprovabilityPSHelper
public import Papers.arxiv_2602_19934.UnprovabilityKO
public import Papers.arxiv_2602_19934.Separations
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.PPoly
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unprovability of Average-Case Circuit Lower Bounds and Combined Unprovability (Sections 5.2--5.3)

This module completes Section 5 of `arXiv:2602.19934` (`unprovability.tex:107-199`):

* `theorem_psllind` (`Theorem \ref{theorempsllind}`, `unprovability.tex:107-178`): for every
  sub-exponential time bound `t` (`IsSubExpBound t`), language `A` with polynomial-time verifier
  `V` at witness length `O(t(|x|))`, rational `p / q ∈ (0, 1)`, and `n₀ ∈ ℕ`,
  `PV_1 + LLIND(sΣ^b_1) ⊬ LB(M, 2^{n^{p/q}}, 2^n/2 - 2^n/2^{n^{p/q}}, n₀)`.
* `theorem_psllind_of_NTIME`: corollary for any `A ∈ NTIME encBits t` via
  `Cslib.Complexity.exists_verifier_of_mem_NTIME`.
* `pv1BBTheory_models_pv1BBSigmaLogTheory` and `pv1LLINDTheory_models_pv1BBSigmaLogTheory`:
  theory containments placing `PV_1 + BB(sΣ^b_1, log)` inside both `PV_1 + BB(Σ^b_1)` and
  `PV_1 + LLIND(sΣ^b_1)`.
* `corollary_both_unprovabilities` (`Corollary \ref{corollarybothunprovabilities}`,
  `unprovability.tex:184-199`): all three parts for `PV_1 + BB(sΣ^b_1, log)`.
* `theorem_psllind_nonvacuity_witness`: unconditional non-degenerate joint non-vacuity witness for
  `theorem_psllind` and `corollary_both_unprovabilities` Part 2.
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Cslib.Crypto.PRG.NisanWigderson
open Turing Turing.MultiTapeTM
open FirstOrder FirstOrder.Language

/-! ### Main Unprovability Theorem (`Theorem \ref{theorempsllind}`, `unprovability.tex:107-178`) -/

private theorem exists_ps_param_m (n₁ N_sub cV M_r C_V C_chk E_r d q k : ℕ) :
    ∃ m : ℕ, 16 ≤ m ∧ n₁ ≤ m ∧ N_sub ≤ m ∧ cV + 4 ≤ m ∧ M_r + 4 ≤ m ∧
      C_V + C_chk + 8 ≤ m ∧
      (4 * C_V + 10) * (cV + 10) + 100 ≤ m ∧
      4 * C_chk + 120 ≤ m ∧
      2 ^ E_r ≤ m ∧
      m ^ (4 * d * q) ≤ 2 ^ m ∧
      (2100 * 8) ^ 2 * (16 * m ^ (8 * d * q)) ^ 8 ≤ 2 ^ m ∧
      m ^ (4 * q * k) ≤ 2 ^ m := by
  let t1 := (4 * d * q + 1) * (1 * (4 * d * q + 1) ^ (4 * d * q) + 2)
  let K := (2100 * 8) ^ 2 * 16 ^ 8
  let t2 := (64 * d * q + 1) * (K * (64 * d * q + 1) ^ (64 * d * q) + 2)
  let t3 := (4 * q * k + 1) * (1 * (4 * q * k + 1) ^ (4 * q * k) + 2)
  let bA := max (max 16 n₁) (max N_sub (cV + 4))
  let bB := max (max (M_r + 4) (C_V + C_chk + 8))
    (max ((4 * C_V + 10) * (cV + 10) + 100) (4 * C_chk + 120))
  let bC := max (max (2 ^ E_r) t1) (max t2 t3)
  let m := max (max bA bB) bC
  have hbA : bA ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hbB : bB ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hbC : bC ≤ m := le_max_right _ _
  have ht1 : t1 ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hbC)
  have ht2 : t2 ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hbC)
  have ht3 : t3 ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hbC)
  refine ⟨m,
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hbA),
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hbA),
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hbA),
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hbA),
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hbB),
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hbB),
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hbB),
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hbB),
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hbC), ?_, ?_, ?_⟩
  · have h := poly_le_two_pow_of_ge 1 (4 * d * q) m ht1
    exact (Nat.pow_le_pow_left (Nat.le_succ m) _).trans (by simpa using h)
  · have h := poly_le_two_pow_of_ge K (64 * d * q) m ht2
    calc (2100 * 8) ^ 2 * (16 * m ^ (8 * d * q)) ^ 8
        = (2100 * 8) ^ 2 * (16 ^ 8 * (m ^ (8 * d * q)) ^ 8) := by congr 1; exact mul_pow 16 _ 8
      _ = K * m ^ (64 * d * q) := by dsimp only [K]; rw [← pow_mul]; ring
      _ ≤ K * (m + 1) ^ (64 * d * q) :=
          Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.le_succ m) _)
      _ ≤ 2 ^ m := h
  · have h := poly_le_two_pow_of_ge 1 (4 * q * k) m ht3
    exact (Nat.pow_le_pow_left (Nat.le_succ m) _).trans (by simpa using h)

/-- Pure-`ℕ` size domination for Stage 10 of `theorem_psllind`:
`(2 * r) * (B_chk + 1) + 2 ≤ 2 ^ (n ^ (p * (k + 3)))`. -/
private theorem ps_approx_size_le {m n M_X P_Z r S_ans C_chk p q k : ℕ}
    (hn_ge_16 : 16 ≤ n) (hm_le_n : m ≤ n) (hn_eq : n = m ^ (4 * q))
    (hp : 1 ≤ p) (hC2 : 2 ≤ C_chk) (hm_M4 : 4 * C_chk + 120 ≤ m)
    (hMX_bound : M_X ≤ 2 ^ (n + 2)) (hPZ_eq : P_Z = 12 + 4 * M_X)
    (hr_le : r ≤ n ^ k) (hm_rk_2m : m ^ (4 * q * k) ≤ 2 ^ m)
    (hSans_eq : S_ans = 2 ^ n * (2 * n + 1) + P_Z * (2 ^ n + 1) + 2) :
    let M_in_max := 2 * ((2 * M_X + 1) + (2 * r + 1) + r * (4 * P_Z + 3)) + 1 + max n P_Z
    let B_chk := C_chk * (M_in_max + 1) ^ C_chk + r * (S_ans + 4) + S_ans + 16
    (2 * r) * (B_chk + 1) + 2 ≤ 2 ^ (n ^ (p * (k + 3))) := by
  intro M_in_max B_chk
  have hPZ_le : P_Z ≤ 2 ^ (n + 5) := by
    have h4 : 4 * 2 ^ (n + 2) = 2 ^ (n + 4) := by rw [pow_add, pow_add]; ring
    have h32 : 2 ^ (n + 5) = 2 * 2 ^ (n + 4) := by rw [pow_succ']
    have : 12 ≤ 2 ^ (n + 4) :=
      (by norm_num : 12 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  have hr_n2 : r ≤ 2 ^ n := by
    refine hr_le.trans ?_
    calc n ^ k = m ^ (4 * q * k) := by rw [hn_eq, ← pow_mul]
      _ ≤ 2 ^ m := hm_rk_2m
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hm_le_n
  have hM_in_le : M_in_max + 1 ≤ 2 ^ (3 * n) := by
    have hmax : max n P_Z ≤ 2 ^ (n + 5) :=
      max_le (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))) hPZ_le
    have hprod : r * (4 * P_Z + 3) ≤ 2 ^ (2 * n + 8) := by
      have h1 : 4 * P_Z + 3 ≤ 2 ^ (n + 8) := by
        have : 2 ^ (n + 8) = 8 * 2 ^ (n + 5) := by rw [pow_add, pow_add]; ring
        have : 3 ≤ 2 ^ (n + 5) :=
          (by norm_num : 3 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        omega
      calc r * (4 * P_Z + 3) ≤ 2 ^ n * 2 ^ (n + 8) := Nat.mul_le_mul hr_n2 h1
        _ = 2 ^ (2 * n + 8) := by rw [← pow_add]; congr 1; omega
    have h16 : 2 ^ (3 * n) = 2 ^ (n - 8) * 2 ^ (2 * n + 8) := by rw [← pow_add]; congr 1; omega
    have h8 : 256 ≤ 2 ^ (n - 8) :=
      (by norm_num : 256 ≤ 2 ^ 8).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2n2 : 2 ^ (n + 2) ≤ 2 ^ (2 * n + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2n5 : 2 ^ (n + 5) ≤ 2 ^ (2 * n + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2n : 2 ^ n ≤ 2 ^ (2 * n + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpos : 1 ≤ 2 ^ (2 * n + 8) := Nat.one_le_two_pow
    dsimp only [M_in_max]
    nlinarith only [hMX_bound, hr_n2, hmax, hprod, h16, h8, h2n2, h2n5, h2n, hpos]
  have hSans_le : S_ans ≤ 2 ^ (3 * n) := by
    have h1 : 2 ^ n * (2 * n + 1) ≤ 2 ^ (2 * n + 2) := by
      have h2n1 : 2 * n + 1 ≤ 2 ^ (n + 2) := by
        have := Nat.lt_two_pow_self (n := n)
        have : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add]; ring
        omega
      calc 2 ^ n * (2 * n + 1) ≤ 2 ^ n * 2 ^ (n + 2) := Nat.mul_le_mul_left _ h2n1
        _ = 2 ^ (2 * n + 2) := by rw [← pow_add]; congr 1; omega
    have h2 : P_Z * (2 ^ n + 1) ≤ 2 ^ (2 * n + 6) := by
      have : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by
        rw [pow_succ']; have := Nat.one_le_two_pow (n := n); omega
      calc P_Z * (2 ^ n + 1) ≤ 2 ^ (n + 5) * 2 ^ (n + 1) := Nat.mul_le_mul hPZ_le this
        _ = 2 ^ (2 * n + 6) := by rw [← pow_add]; congr 1; omega
    have h3 : 2 ^ (3 * n) = 2 ^ (n - 6) * 2 ^ (2 * n + 6) := by rw [← pow_add]; congr 1; omega
    have h4 : 1024 ≤ 2 ^ (n - 6) :=
      (by norm_num : 1024 ≤ 2 ^ 10).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h5 : 2 ^ (2 * n + 2) ≤ 2 ^ (2 * n + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpos : 1 ≤ 2 ^ (2 * n + 6) := Nat.one_le_two_pow
    rw [hSans_eq]; nlinarith only [h1, h2, h3, h4, h5, hpos]
  have hBchk_le : B_chk + 1 ≤ 2 ^ ((3 * C_chk + 5) * n) := by
    have hC_2n : C_chk ≤ 2 ^ n :=
      ((by omega : C_chk ≤ m).trans hm_le_n).trans Nat.lt_two_pow_self.le
    have ht1 : C_chk * (M_in_max + 1) ^ C_chk ≤ 2 ^ ((3 * C_chk + 1) * n) := by
      calc C_chk * (M_in_max + 1) ^ C_chk
          ≤ 2 ^ n * (2 ^ (3 * n)) ^ C_chk :=
            Nat.mul_le_mul hC_2n (Nat.pow_le_pow_left hM_in_le C_chk)
        _ = 2 ^ (n + 3 * n * C_chk) := by rw [← pow_mul, ← pow_add]
        _ = 2 ^ ((3 * C_chk + 1) * n) := by congr 1; ring
    have ht2 : r * (S_ans + 4) ≤ 2 ^ (4 * n + 1) := by
      have h4 : S_ans + 4 ≤ 2 ^ (3 * n + 1) := by
        rw [pow_succ']
        have : 4 ≤ 2 ^ (3 * n) :=
          (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        omega
      calc r * (S_ans + 4) ≤ 2 ^ n * 2 ^ (3 * n + 1) := Nat.mul_le_mul hr_n2 h4
        _ = 2 ^ (4 * n + 1) := by rw [← pow_add]; congr 1; omega
    have h1a : C_chk * (M_in_max + 1) ^ C_chk ≤ 2 ^ ((3 * C_chk + 4) * n) :=
      ht1.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right n (by omega)))
    have h2a : r * (S_ans + 4) ≤ 2 ^ ((3 * C_chk + 4) * n) :=
      ht2.trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith only [hC2, hn_ge_16]))
    have h3a : S_ans ≤ 2 ^ ((3 * C_chk + 4) * n) :=
      hSans_le.trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith only [hC2, hn_ge_16]))
    have h17 : 17 ≤ 2 ^ ((3 * C_chk + 4) * n) :=
      (by norm_num : 17 ≤ 2 ^ 5).trans
        (Nat.pow_le_pow_right (by norm_num) (by nlinarith only [hC2, hn_ge_16]))
    have hstep : 4 * 2 ^ ((3 * C_chk + 4) * n) ≤ 2 ^ ((3 * C_chk + 5) * n) := by
      calc 4 * 2 ^ ((3 * C_chk + 4) * n) = 2 ^ ((3 * C_chk + 4) * n + 2) := by rw [pow_add]; ring
        _ ≤ 2 ^ ((3 * C_chk + 5) * n) :=
            Nat.pow_le_pow_right (by norm_num) (by nlinarith only [hn_ge_16])
    dsimp only [B_chk]; omega
  have h𝒟_exp : (2 * r) * (B_chk + 1) + 2 ≤ 2 ^ ((3 * C_chk + 8) * n) := by
    have h2r : 2 * r ≤ 2 ^ (n + 1) := by rw [pow_succ']; omega
    have hmul : (2 * r) * (B_chk + 1) ≤ 2 ^ ((3 * C_chk + 6) * n + 1) := by
      calc (2 * r) * (B_chk + 1)
          ≤ 2 ^ (n + 1) * 2 ^ ((3 * C_chk + 5) * n) := Nat.mul_le_mul h2r hBchk_le
        _ = 2 ^ ((3 * C_chk + 6) * n + 1) := by rw [← pow_add]; congr 1; ring
    have h2 : 2 ≤ 2 ^ ((3 * C_chk + 6) * n + 1) :=
      (by norm_num : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hstep : 2 * 2 ^ ((3 * C_chk + 6) * n + 1) ≤ 2 ^ ((3 * C_chk + 8) * n) := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith only [hn_ge_16])
    omega
  have hexp_N : (3 * C_chk + 8) * n ≤ n ^ (p * (k + 3)) := by
    have h1 : 3 * C_chk + 8 ≤ n := (by omega : 3 * C_chk + 8 ≤ m).trans hm_le_n
    have h2 : n ^ 2 ≤ n ^ (p * (k + 3)) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith only [hp])
    calc (3 * C_chk + 8) * n ≤ n * n := Nat.mul_le_mul_right n h1
      _ = n ^ 2 := (sq n).symm
      _ ≤ n ^ (p * (k + 3)) := h2
  exact h𝒟_exp.trans (Nat.pow_le_pow_right (by norm_num) hexp_N)

/-- **Theorem (`theorempsllind`, `unprovability.tex:107-178`)**:
For every sub-exponential time bound `t` (`IsSubExpBound t`), language `A` with polynomial-time
verifier `V` accepting `A` at every witness length `L ≥ cV * t(|x|) + cV`, rational
`δ = p / q ∈ (0, 1)`, and threshold `n₀ ∈ ℕ`,
`PV_1 + LLIND(sΣ^b_1) ⊬ LB(M, 2^{n^{p/q}}, 2^n/2 - 2^n/2^{n^{p/q}}, n₀)`. -/
theorem theorem_psllind {A : Set (List Bool)} {t : ℕ → ℕ} (ht : IsSubExpBound t)
    {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encPair encBits encBits) encBool)
    {cV : ℕ}
    (hVspec : ∀ (x : List Bool) (L : ℕ), cV * t x.length + cV ≤ L →
      (x ∈ A ↔ ∃ y : List Bool, y.length = L ∧ V (x, y) = true))
    {p q : ℕ} (hp : 1 ≤ p) (hpq : p < q) (n₀ : ℕ) :
    ¬ (pv1LLINDTheory ⊨ᵇ lbSentence V hV p q (by omega) n₀) := by
  classical
  intro hProv
  have hq : 1 ≤ q := by omega
  have hq2 : 2 ≤ q := by omega
  set n₁ := max n₀ (max 2 (2 ^ q))
  -- 1. Extract the standard-model `lbSentence` and the `ST[poly(|m|), 1]` Student from `hProv`.
  have hNatLB : @Sentence.Realize (PVLang 0) ℕ (pvNatStructure 0)
      (lbSentence V hV p q hq n₀) := by
    let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
    have : ℕ ⊨ pv1LLINDTheory := pvNatStructure_models_pv1LLINDTheory
    exact Theory.models_sentence_iff.mp hProv (Theory.ModelType.of pv1LLINDTheory ℕ)
  have hNatOne : @Sentence.Realize (PVLang 0) ℕ (pvNatStructure 0)
      (lbSentenceOne V hV p q hq n₁) := by
    let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
    have : ℕ ⊨ TPV 0 := nat_models_TPV 0
    exact lbSentence_implies_one hV hp hpq n₀ hNatLB
  obtain ⟨M_r, E_r, hST⟩ := lbSearchProblem_mem_ST hV hp hpq n₀ hProv
  let P := lbSearchProblem hV hp hpq n₀ hNatOne
  obtain ⟨f_S, hf_S_or, hwin_S⟩ := mem_StudentTeacherClass_iff.mp hST
  have hO0_P : canonicalSigmaPOracle 0 ∈ Cslib.Complexity.P encBits :=
    SigmaP_zero ▸ canonicalSigmaPOracle_mem_SigmaP 0
  have hf_S_or' : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle 0) f_S
      studentInputEnc (encList encBits) := hf_S_or
  have hf_S : ComputableInPolyTime f_S studentInputEnc (encList encBits) :=
    hf_S_or'.computableInPolyTime hO0_P
  -- 2. Normalize the Student via `fixCand` and extract uniform `PPoly` bounds for `¬V`,
  -- `checkXPred'`, and `checkNWPred'` BEFORE fixing `m`!
  let fixCand (X cand : List Bool) : List Bool :=
    let nU := nOfU (bitsToCode0 (unframe X))
    if cand.length ≤ 5 * X.length + 12 && (unpair3_1 cand).length == nU then cand
    else pair3Bits (List.replicate nU true) [] []
  have hfixCand_pt : ComputableInPolyTime (fun q : List Bool × List Bool => fixCand q.1 q.2)
      (encPair encBits encBits) encBits := by
    have hX := ComputableInPolyTime.fst encBits encBits
    have hC := ComputableInPolyTime.snd encBits encBits
    have husz := ComputableInPolyTime.binary_size.comp
      (computableInPolyTime_bitsToCode0.comp (ComputableInPolyTime.unframe.comp hX))
    have hnU := ComputableInPolyTime.unary_sub.comp
      ((ComputableInPolyTime.binary_size.comp
        (ComputableInPolyTime.unary_to_binary.comp husz)).prod
        (ComputableInPolyTime.const (encOut := encUnary) 1))
    have hc1 := ComputableInPolyTime.unary_le.comp
      ((ComputableInPolyTime.length_bits.comp hC).prod
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_mul.comp
            ((ComputableInPolyTime.const (encOut := encUnary) 5).prod
              (ComputableInPolyTime.length_bits.comp hX))).prod
            (ComputableInPolyTime.const (encOut := encUnary) 12))))
    have hc2 := ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.unframe.comp hC)) hnU
    have hcond := ComputableInPolyTime.bool_and.comp (hc1.prod hc2)
    have hrep : ComputableInPolyTime
        (fun q : List Bool × List Bool => List.replicate (nOfU (bitsToCode0 (unframe q.1))) true)
        (encPair encBits encBits) encBits :=
      ((ComputableInPolyTime.id' (encIn := encUnary)).of_enc_eq (encD := encBits)
        (g := fun k : ℕ => List.replicate k true) fun _ => rfl).comp hnU
    have hdef : ComputableInPolyTime
        (fun q : List Bool × List Bool =>
          pair3Bits (List.replicate (nOfU (bitsToCode0 (unframe q.1))) true) [] [])
        (encPair encBits encBits) encBits :=
      (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp hrep)
        (ComputableInPolyTime.const (frame [] ++ []))).of_enc_eq fun _ => rfl
    exact (ComputableInPolyTime.ite' hcond hC hdef).of_enc_eq fun q => by
      simp only [Function.comp_apply, fixCand]
      congr 1
  let f_S' (q : List Bool × ℕ × List (List (List Bool))) : List (List Bool) :=
    [fixCand q.1 ((f_S q).getD 0 [])]
  have hf_S'_pt : ComputableInPolyTime f_S' studentInputEnc (encList encBits) := by
    have hX := ComputableInPolyTime.fst encBits (encPair encUnary (encList (encList encBits)))
    have hc := ComputableInPolyTime.listGetDWithInput hf_S
      (ComputableInPolyTime.const (encOut := encUnary) 0) []
    exact ((ComputableInPolyTime.cons encBits).comp
      ((hfixCand_pt.comp (hX.prod hc)).prod (ComputableInPolyTime.const []))).of_enc_eq fun _ => rfl
  have hnegV_pt : ComputableInPolyTime (fun p : List Bool × List Bool => !V p)
      (encPair encBits encBits) encBool := ComputableInPolyTime.bool_not.comp hV
  obtain ⟨L_negV, hL_negV_pp, hL_negV_iff⟩ := PPoly.exists_of_polyTime hnegV_pt
  obtain ⟨C_V, hC_V⟩ := mem_PPoly_iff_exists_mem_SIZE.mp hL_negV_pp
  let checkXPred' : (List Bool × ℕ × List (List (List Bool))) × List Bool → Bool := fun q =>
    decide (unpair3_1 ((f_S' q.1).getD 0 []) = q.2)
  have hcheckX'_pt :
      ComputableInPolyTime checkXPred' (encPair studentInputEnc encBits) encBool := by
    have h1 := hf_S'_pt.comp (ComputableInPolyTime.fst studentInputEnc encBits)
    have h0 := ComputableInPolyTime.listGetDWithInput h1
      (ComputableInPolyTime.const (encOut := encUnary) 0) []
    have hx := ComputableInPolyTime.unframe.comp h0
    exact ComputableInPolyTime.decide_eq' hx (ComputableInPolyTime.snd studentInputEnc encBits)
  obtain ⟨L_X', hL_X'_pp, hL_X'_iff⟩ := PPoly.exists_of_polyTime hcheckX'_pt
  obtain ⟨C_X', hC_X'⟩ := mem_PPoly_iff_exists_mem_SIZE.mp hL_X'_pp
  let checkNWPred' : (List Bool × ℕ × List (List (List Bool))) × List Bool → Bool := fun r =>
    !lbSearchMatrixBool V p q n₁ (r.1.1, (f_S' r.1).getD 0 [], r.2)
  have hcheckNW'_pt :
      ComputableInPolyTime checkNWPred' (encPair studentInputEnc encBits) encBool := by
    have h1 := ComputableInPolyTime.fst studentInputEnc encBits
    have hX := (ComputableInPolyTime.fst encBits _).comp h1
    have hcand := ComputableInPolyTime.listGetDWithInput (hf_S'_pt.comp h1)
      (ComputableInPolyTime.const (encOut := encUnary) 0) []
    have hZ := ComputableInPolyTime.snd studentInputEnc encBits
    have hmat_or : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle 0) P.φ
        (encPair encBits (encPair encBits encBits)) encBool := P.hφ
    have hmat := hmat_or.computableInPolyTime hO0_P
    exact (ComputableInPolyTime.bool_not.comp
      (hmat.comp (hX.prod (hcand.prod hZ)))).of_enc_eq fun r => by
      simp only [Function.comp_apply, checkNWPred', P, lbSearchProblem_φ, n₁]
  obtain ⟨L_NW', hL_NW'_pp, hL_NW'_iff⟩ := PPoly.exists_of_polyTime hcheckNW'_pt
  obtain ⟨C_NW', hC_NW'⟩ := mem_PPoly_iff_exists_mem_SIZE.mp hL_NW'_pp
  -- 3. Pick parameters: `k = E_r + 2`, `d = q * (k + 3)`, `n = m^(4*q)`, `N = n^d = m^(4*d*q)`.
  set k := E_r + 2
  set d := q * (k + 3)
  have hk2 : 2 ≤ k := by omega
  have hd_ge : 10 ≤ d := by
    have : 2 * 5 ≤ q * (k + 3) := Nat.mul_le_mul hq2 (by omega)
    omega
  set C_chk := max (max C_X' C_NW') 2
  have h4dq_pos : 1 ≤ 4 * d * q :=
    Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  obtain ⟨N_sub, hN_sub⟩ := ht (4 * d * q) h4dq_pos
  obtain ⟨m, hm16, hm_n1, hm_Nsub, hm_cV, hm_Mr, hm_CV, hm_M3, hm_M4, hm_2E,
      hm_N_2m, hm_nw_2m, hm_rk_2m⟩ :=
    exists_ps_param_m n₁ N_sub cV M_r C_V C_chk E_r d q k
  set n := m ^ (4 * q)
  set N := n ^ d
  have hm_pos : 1 ≤ m := by omega
  have hm_le_n : m ≤ n := Nat.le_self_pow (by omega) m
  have hn_ge_n1 : n₁ ≤ n := hm_n1.trans hm_le_n
  have hn_ge_16 : 16 ≤ n := hm16.trans hm_le_n
  have hN_eq : N = m ^ (4 * d * q) := by
    simp only [N, n, ← pow_mul]; congr 1; ring
  have hN_ge_Nsub : N_sub ≤ N :=
    hm_Nsub.trans (by rw [hN_eq]; exact Nat.le_self_pow (by omega) m)
  have hN_ge_n0 : n₀ ≤ N :=
    (le_max_left n₀ _).trans (hn_ge_n1.trans (Nat.le_self_pow (by omega) n))
  have hN_pos : 1 ≤ N := Nat.one_le_pow _ _ (by omega)
  have hds_n : deltaSizeBound p q n = 2 ^ (m ^ (4 * p)) := by
    have hpow : n ^ p = (m ^ (4 * p)) ^ q := by simp only [n, ← pow_mul]; congr 1; ring
    exact deltaSizeBound_of_pow_eq hq hpow
  have hds_N : deltaSizeBound p q N = 2 ^ (n ^ (p * (k + 3))) := by
    have hpow : N ^ p = (n ^ (p * (k + 3))) ^ q := by simp only [N, d, ← pow_mul]; congr 1; ring
    exact deltaSizeBound_of_pow_eq hq hpow
  have hm4_le_ds : 2 ^ (m ^ 4) ≤ deltaSizeBound p q n := by
    rw [hds_n]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right hm_pos (by omega))
  -- Reusable sub-exponential witness length bounds at `n` and `N`.
  have hLn_le_ds : cV * t n + cV ≤ deltaSizeBound p q n := by
    have hsub := hN_sub n (hm_Nsub.trans hm_le_n)
    have hfr : floorRoot (4 * d * q) n ≤ m ^ 2 := by
      apply floorRoot_le_of_lt_pow
      change m ^ (4 * q) < (m ^ 2 + 1) ^ (4 * d * q)
      calc m ^ (4 * q) < m ^ (8 * d * q) :=
            Nat.pow_lt_pow_right (by omega : 1 < m) (by nlinarith only [hd_ge, hq2])
        _ = (m ^ 2) ^ (4 * d * q) := by rw [← pow_mul]; congr 1; ring
        _ ≤ (m ^ 2 + 1) ^ (4 * d * q) := Nat.pow_le_pow_left (Nat.le_succ _) _
    have htn : t n ≤ 2 ^ (m ^ 3) :=
      (hsub.trans (Nat.pow_le_pow_right (by norm_num) hfr)).trans
        (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right hm_pos (by decide)))
    have h2cV : 2 * cV ≤ m := by
      have : 2 * cV ≤ (4 * C_V + 10) * (cV + 10) + 100 := by
        calc 2 * cV ≤ 10 * (cV + 10) := by omega
          _ ≤ (4 * C_V + 10) * (cV + 10) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ _ := Nat.le_add_right _ _
      exact this.trans hm_M3
    have h1 : 2 * cV ≤ 2 ^ m := h2cV.trans Nat.lt_two_pow_self.le
    have h2 : m + m ^ 3 ≤ m ^ 4 := by
      have : m ^ 3 * 2 ≤ m ^ 4 := by
        calc m ^ 3 * 2 ≤ m ^ 3 * m := Nat.mul_le_mul_left _ (by omega)
          _ = m ^ 4 := by ring
      have : m ≤ m ^ 3 := Nat.le_self_pow (by decide) m
      omega
    have h3 : cV * t n + cV ≤ 2 ^ (m ^ 4) := by
      calc cV * t n + cV ≤ cV * 2 ^ (m ^ 3) + cV * 2 ^ (m ^ 3) :=
            Nat.add_le_add (Nat.mul_le_mul_left cV htn)
              (Nat.le_mul_of_pos_right cV Nat.one_le_two_pow)
        _ = (2 * cV) * 2 ^ (m ^ 3) := by ring
        _ ≤ 2 ^ m * 2 ^ (m ^ 3) := Nat.mul_le_mul_right _ h1
        _ = 2 ^ (m + m ^ 3) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (m ^ 4) := Nat.pow_le_pow_right (by norm_num) h2
    exact h3.trans hm4_le_ds
  set L_N := cV * t N + cV
  have htN_le : t N ≤ 2 ^ m := by
    have h1 := hN_sub N hN_ge_Nsub
    have hfr : floorRoot (4 * d * q) N = m := by
      rw [hN_eq]; exact floorRoot_pow_self h4dq_pos
    rwa [hfr] at h1
  have hLN_le : L_N ≤ 2 ^ (2 * m) := by
    calc L_N = cV * t N + cV := rfl
      _ ≤ cV * 2 ^ m + cV * 2 ^ m := by
          have := Nat.one_le_two_pow (n := m)
          exact Nat.add_le_add (Nat.mul_le_mul_left cV htN_le) (Nat.le_mul_of_pos_right cV this)
      _ = (2 * cV) * 2 ^ m := by ring
      _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ (by
          have : 2 * cV ≤ (4 * C_V + 10) * (cV + 10) + 100 := by
            calc 2 * cV ≤ 10 * (cV + 10) := by omega
              _ ≤ (4 * C_V + 10) * (cV + 10) := Nat.mul_le_mul_right _ (by omega)
              _ ≤ _ := Nat.le_add_right _ _
          exact (this.trans hm_M3).trans Nat.lt_two_pow_self.le)
      _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
  have hLN_le_ds : L_N ≤ deltaSizeBound p q n := by
    have : 2 * m ≤ m ^ 4 := by
      have hm2 : 2 * m ≤ m ^ 2 := by nlinarith only [hm16]
      exact hm2.trans (Nat.pow_le_pow_right hm_pos (by decide))
    exact hLN_le.trans ((Nat.pow_le_pow_right (by norm_num) this).trans hm4_le_ds)
  -- 4. Build De Morgan circuit `C_negV` on `N + L_N` inputs for `¬V(a, z)`.
  let negVFun : BooleanFunction (N + L_N) := fun az =>
    !V (List.ofFn (fun i : Fin N => az (Fin.castAdd L_N i)),
        List.ofFn (fun j : Fin L_N => az (Fin.natAdd N j)))
  have hC_negV_cx : complexity interpretation (single negVFun) ≤
      C_V * (2 * N + 1 + L_N + 1) ^ C_V + 2 := by
    let ρV : Fin (2 * N + 1 + L_N) → Fin (N + L_N) ⊕ Bool := fun j =>
      if h1 : j.1 < 2 * N then
        if j.1 % 2 = 0 then .inr true else .inl (Fin.castAdd L_N ⟨j.1 / 2, by omega⟩)
      else if h2 : j.1 = 2 * N then .inr false
      else .inl (Fin.natAdd N ⟨j.1 - (2 * N + 1), by omega⟩)
    have hof : ∀ az : Fin (N + L_N) → Bool,
        List.ofFn (substitute ρV az) =
          encPair encBits encBits
            (List.ofFn (fun i : Fin N => az (Fin.castAdd L_N i)),
             List.ofFn (fun j : Fin L_N => az (Fin.natAdd N j))) := by
      intro az
      have hraw : encPair encBits encBits
          (List.ofFn (fun i : Fin N => az (Fin.castAdd L_N i)),
           List.ofFn (fun j : Fin L_N => az (Fin.natAdd N j))) =
          frame (List.ofFn (fun i : Fin N => az (Fin.castAdd L_N i))) ++
            List.ofFn (fun j : Fin L_N => az (Fin.natAdd N j)) := by
        rw [encPair_apply, encBits_apply, encBits_apply]
      rw [hraw]
      apply List.ext_getElem (by simp [length_frame])
      intro j h1 _
      rw [List.length_ofFn] at h1
      rw [List.getElem_ofFn]
      simp only [substitute, ρV]
      by_cases hj1 : j < 2 * N + 1
      · rw [List.getElem_append_left (by simp [length_frame]; omega), getElem_frame]
        simp only [List.length_ofFn, List.getElem_ofFn]
        by_cases hj0 : j < 2 * N
        · simp only [hj0, ↓reduceDIte]; split_ifs <;> simp
        · have hjeq : j = 2 * N := by omega
          simp [hjeq]
      · have hnot0 : ¬ j < 2 * N := by omega
        have hnot1 : ¬ j = 2 * N := by omega
        simp only [hnot0, hnot1, ↓reduceDIte]
        rw [List.getElem_append_right (by simp [length_frame]; omega)]
        simp only [length_frame, List.length_ofFn, List.getElem_ofFn]; rfl
    have hfun : negVFun = fun az => L_negV.slice (2 * N + 1 + L_N) (substitute ρV az) := by
      funext az
      rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, hof az]
      exact hL_negV_iff _
    rw [hfun]
    exact (complexity_substitute_le ρV _).trans (Nat.add_le_add_right (hC_V _) 2)
  obtain ⟨C_negV, hC_negV_comp, hC_negV_sz⟩ :=
    exists_computes_size_eq_complexity (I := interpretation) (f := single negVFun)
  have hC_negV_eval : ∀ (a : Fin N → Bool) (z : Fin L_N → Bool),
      C_negV.eval interpretation (Fin.append a z) 0 = !V (List.ofFn a, List.ofFn z) := by
    intro a z
    have h1 := congrFun (hC_negV_comp (Fin.append a z)) 0
    simpa only [single, negVFun, Fin.append_left, Fin.append_right] using h1
  -- 5. Build NW co-nondeterministic circuits `nwCirc w` and verify `size ≤ 2^(m^4)`.
  let m' := N * 2 ^ binaryFieldDegree N
  let D_des := Design.binaryPolynomial N n
  have hm'_le : m' ≤ 2 * N ^ 2 := Design.seedLength_binaryPolynomial_le N
  obtain ⟨nwCirc, hnw_eval, hnw_sz, hnw_sub⟩ := exists_nwCoNondetCircuit (n := n) C_negV
  have hN_le_2m : N ≤ 2 ^ m := by rw [hN_eq]; exact hm_N_2m
  have hC_negV_le : C_negV.size ≤ 2 ^ (m ^ 3) := by
    have hbase : 2 * N + 1 + L_N + 1 ≤ 2 ^ (2 * m + 2) := by
      have : 2 * N ≤ 2 ^ (2 * m) := by
        have h2 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : m + 1 ≤ 2 * m)
        rw [pow_succ'] at h2; omega
      have : 2 ^ (2 * m + 2) = 4 * 2 ^ (2 * m) := by rw [pow_add]; ring
      have : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
      omega
    have hC1 : C_V + 2 ≤ 2 ^ m := (by omega : C_V + 2 ≤ m).trans Nat.lt_two_pow_self.le
    have hpow : (2 * N + 1 + L_N + 1) ^ C_V ≤ 2 ^ ((2 * m + 2) * C_V) :=
      (Nat.pow_le_pow_left hbase C_V).trans (by rw [← pow_mul])
    have hexp : m + (2 * m + 2) * C_V + 1 ≤ m ^ 3 := by
      have hm2 : m * m ≤ m ^ 3 := by
        have : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hm_pos (by decide)
        rwa [sq] at this
      have hlin : 4 * C_V + 10 ≤ m := by
        have : 4 * C_V + 10 ≤ (4 * C_V + 10) * (cV + 10) + 100 :=
          (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_add_right _ _)
        exact this.trans hm_M3
      nlinarith only [hm16, hm2, hlin]
    have hsz : C_negV.size ≤ C_V * (2 * N + 1 + L_N + 1) ^ C_V + 2 := hC_negV_sz ▸ hC_negV_cx
    calc C_negV.size
        ≤ C_V * 2 ^ ((2 * m + 2) * C_V) + 2 :=
            hsz.trans (Nat.add_le_add_right (Nat.mul_le_mul_left C_V hpow) 2)
      _ ≤ (C_V + 2) * 2 ^ ((2 * m + 2) * C_V) := by
            have h1 := Nat.one_le_two_pow (n := (2 * m + 2) * C_V); nlinarith only [h1]
      _ ≤ 2 ^ m * 2 ^ ((2 * m + 2) * C_V) := Nat.mul_le_mul_right _ hC1
      _ = 2 ^ (m + (2 * m + 2) * C_V) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (m ^ 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hnw_sz_le : ∀ w, (nwCirc w).size ≤ 2 ^ (m ^ 4) := by
    intro w
    have h1 : (nwCirc w).size ≤
        (2100 * 8) ^ 2 * (n + m' + 5 * N ^ 2 + 1) ^ 8 + C_negV.size + m' + 4 := hnw_sz w
    have hbase_le : n + m' + 5 * N ^ 2 + 1 ≤ 16 * m ^ (8 * d * q) := by
      have hn_le_N : n ≤ N := Nat.le_self_pow (by omega) n
      have hNsq : N ^ 2 = m ^ (8 * d * q) := by rw [hN_eq, ← pow_mul]; congr 1; ring
      have hN_le_sq : N ≤ N ^ 2 := Nat.le_self_pow (by decide) N
      have h1_le_sq : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN_pos
      omega
    have hterm1 : (2100 * 8) ^ 2 * (n + m' + 5 * N ^ 2 + 1) ^ 8 ≤ 2 ^ m :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase_le 8)).trans hm_nw_2m
    have hm'_2m : m' + 4 ≤ 2 ^ (2 * m + 2) := by
      have hsq : N ^ 2 ≤ 2 ^ (2 * m) :=
        (Nat.pow_le_pow_left hN_le_2m 2).trans (by rw [← pow_mul, mul_comm])
      have h4 : 2 ^ (2 * m + 2) = 4 * 2 ^ (2 * m) := by rw [pow_add]; ring
      have : 2 ≤ 2 ^ (2 * m) :=
        (by norm_num : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    have hm3_4 : m ^ 3 + 2 ≤ m ^ 4 := by
      have : m ^ 3 * 2 ≤ m ^ 4 :=
        (Nat.mul_le_mul_left _ (by omega : 2 ≤ m)).trans (by ring_nf; exact le_rfl)
      have : 2 ≤ m ^ 3 := by
        have : 16 ≤ m ^ 3 := hm16.trans (Nat.le_self_pow (by decide) m); omega
      omega
    have h2m_3 : 2 * m + 2 ≤ m ^ 3 := by
      have hm2 : m * m ≤ m ^ 3 := by
        have : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hm_pos (by decide); rwa [sq] at this
      nlinarith only [hm16, hm2]
    have h1a : 2 ^ m ≤ 2 ^ (m ^ 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1b : 2 ^ (2 * m + 2) ≤ 2 ^ (m ^ 3) := Nat.pow_le_pow_right (by norm_num) h2m_3
    have h4pow : 4 * 2 ^ (m ^ 3) ≤ 2 ^ (m ^ 4) := by
      calc 4 * 2 ^ (m ^ 3) = 2 ^ (m ^ 3 + 2) := by rw [pow_add]; ring
        _ ≤ 2 ^ (m ^ 4) := Nat.pow_le_pow_right (by norm_num) hm3_4
    omega
  clear hm_nw_2m
  -- 6. Student input `X_in w` and its exact constant length `2^n ≤ M_X ≤ 2^(n+2)`.
  let u_n := unaryCode (2 ^ n)
  let X_in (w : Fin m' → Bool) : List Bool :=
    frame (codeToBits0 u_n) ++ encCircuit 1 ⟨n + L_N, nwCirc w⟩
  have hX_in_sub : IsSubstitutionBits X_in :=
    isSubstitutionBits_append (isSubstitutionBits_const _) hnw_sub
  obtain ⟨M_X, hMX_len, _⟩ :=
    complexity_subst_design_extend D_des (0 : Fin (2 ^ n)) (fun _ => false) hX_in_sub
  obtain ⟨hu_lo, hu_hi⟩ := length_codeToBits0_unaryCode_bounds (2 ^ n)
  have h2n_le_MX : 2 ^ n ≤ M_X := by
    have := hMX_len (fun _ => false); rw [← this]
    simp only [X_in, u_n, List.length_append, length_frame]; omega
  have hMX_bound : M_X ≤ 2 ^ (n + 2) := by
    let w0 : Fin m' → Bool := fun _ => false
    have h0 := hMX_len w0
    rw [← h0]
    simp only [X_in, u_n, List.length_append, length_frame]
    have hcirc_len : (encCircuit 1 ⟨n + L_N, nwCirc w0⟩).length ≤ 2 ^ n := by
      have h1 := length_encCircuit_le (nwCirc w0)
      have hm_m4 : 2 * m ≤ m ^ 4 := by
        have hm2 : 2 * m ≤ m ^ 2 := by nlinarith only [hm16]
        exact hm2.trans (Nat.pow_le_pow_right hm_pos (by decide))
      have hn_le_m4 : n ≤ 2 ^ (m ^ 4) :=
        ((Nat.le_self_pow (by omega) n).trans hN_le_2m).trans
          (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hLN_m4 : L_N ≤ 2 ^ (m ^ 4) :=
        hLN_le.trans (Nat.pow_le_pow_right (by norm_num) hm_m4)
      have hsum : n + L_N + (nwCirc w0).size + 1 ≤ 4 * 2 ^ (m ^ 4) := by
        have := hnw_sz_le w0; have : 1 ≤ 2 ^ (m ^ 4) := Nat.one_le_two_pow; omega
      have hsz_le : (n + L_N + (nwCirc w0).size).size + 2 ≤ m ^ 4 + 5 := by
        have hlt : n + L_N + (nwCirc w0).size < 2 ^ (m ^ 4 + 2) := by
          rw [pow_add]; norm_num; omega
        have := Nat.size_le.mpr hlt; omega
      have h2m4 : 2 * m ^ 4 ≤ n := by
        have hm8 : m ^ 8 ≤ n := Nat.pow_le_pow_right hm_pos (by omega)
        have : 2 ≤ m ^ 4 := by
          have : 16 ≤ m ^ 4 := hm16.trans (Nat.le_self_pow (by decide) m); omega
        exact ((Nat.mul_le_mul_right _ this).trans (by ring_nf; exact le_rfl)).trans hm8
      have h64 : 64 * 4 * (m ^ 4 + 5) ≤ 2 ^ (m ^ 4) := by
        set u := m ^ 4
        have hu16 : 65536 ≤ u := by
          have : 16 ^ 4 ≤ u := Nat.pow_le_pow_left hm16 4; omega
        have h2u : 2 ^ 10 * u ≤ 2 ^ u := by
          have h := poly_le_two_pow_of_ge (2 ^ 10) 1 u (by norm_num; omega)
          calc 2 ^ 10 * u ≤ 2 ^ 10 * (u + 1) ^ 1 := by simp
            _ ≤ 2 ^ u := h
        omega
      calc (encCircuit 1 ⟨n + L_N, nwCirc w0⟩).length
          ≤ 64 * (4 * 2 ^ (m ^ 4)) * (m ^ 4 + 5) :=
            h1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 64 hsum) hsz_le)
        _ = (64 * 4 * (m ^ 4 + 5)) * 2 ^ (m ^ 4) := by ring
        _ ≤ 2 ^ (m ^ 4) * 2 ^ (m ^ 4) := Nat.mul_le_mul_right _ h64
        _ = 2 ^ (2 * m ^ 4) := by rw [← pow_add, two_mul]
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h2m4
    have h4 : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add]; ring
    have : 4 ≤ 2 ^ n :=
      (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  -- Round count `r = M_r * (M_X.size + 1) ^ E_r + 1 ≤ n ^ k`.
  set r := M_r * (M_X.size + 1) ^ E_r + 1
  have hr_pos : 1 ≤ r := by omega
  have hr_le : r ≤ n ^ k := by
    have hMX_sz : M_X.size ≤ n + 3 := Nat.size_le.mpr
      (lt_of_le_of_lt hMX_bound (Nat.pow_lt_pow_right (by norm_num) (by omega)))
    have h1 : M_X.size + 1 ≤ 2 * n := by omega
    have h2 : M_r * (2 * n) ^ E_r + 1 ≤ (M_r * 2 ^ E_r + 1) * n ^ E_r := by
      have hpos : 1 ≤ n ^ E_r := Nat.one_le_pow _ _ (by omega)
      rw [mul_pow]; nlinarith only [hpos]
    have h3 : M_r * 2 ^ E_r + 1 ≤ n ^ 2 := by
      have h2E : 2 ^ E_r ≤ n := hm_2E.trans hm_le_n
      have hMr_le : M_r + 1 ≤ n := (by omega : M_r + 1 ≤ m).trans hm_le_n
      have hn1 : 1 ≤ n := by omega
      nlinarith only [h2E, hMr_le, hn1]
    calc r ≤ M_r * (2 * n) ^ E_r + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left M_r (Nat.pow_le_pow_left h1 E_r)) 1
      _ ≤ (M_r * 2 ^ E_r + 1) * n ^ E_r := h2
      _ ≤ n ^ 2 * n ^ E_r := Nat.mul_le_mul_right _ h3
      _ = n ^ k := by rw [← pow_add]; congr 1; omega
  -- 7. Canonical Teacher `teacherAns`, soundness, and normalized Student run `runRow'`/`tr'`.
  set P_Z := P.pZ.eval M_X
  have hPZ_eq : P_Z = 12 + 4 * M_X := by
    simp [P_Z, P, lbSearchProblem_pZ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  let teacherAnsOfRestrict (xb : List Bool) (rv : Fin N → Bool) : List Bool :=
    if hxA : xb.length = n ∧ xb ∈ A then
      let y' :=
        ((hVspec xb (deltaSizeBound p q n) (by rw [hxA.1]; exact hLn_le_ds)).mp hxA.2).choose
      padBits (frame y' ++ frame []) P_Z
    else if xb.length = n then
      if hz : ∃ z' : Fin L_N → Bool, V (List.ofFn rv, List.ofFn z') = true then
        padBits (frame [] ++ frame (List.ofFn hz.choose)) P_Z
      else List.replicate P_Z false
    else List.replicate P_Z false
  let teacherAns (w : Fin m' → Bool) (xb : List Bool) : List Bool :=
    if xb.length = n then
      teacherAnsOfRestrict xb (D_des.restrict (BitString.equivFin n (BitString.ofList n xb)) w)
    else List.replicate P_Z false
  have hteacherAns_len : ∀ w xb, (teacherAns w xb).length = P_Z := by
    intro w xb; dsimp only [teacherAns]; split_ifs
    · dsimp only [teacherAnsOfRestrict]; split_ifs <;> simp [length_padBits]
    · simp
  have hprem_in : ∀ w,
      isPowTwoLen (bitsToCode0 (unframe (X_in w))) = true ∧
      n₁ ≤ nOfU (bitsToCode0 (unframe (X_in w))) ∧
      isCoNondetCode (nOfU (bitsToCode0 (unframe (X_in w))))
        (deltaSizeCap p q (bitsToCode0 (unframe (X_in w)))) (dropFrame (X_in w)) = true := by
    intro w
    have hu_eq : bitsToCode0 (unframe (X_in w)) = u_n := by
      simp [X_in, unframe_frame_append, bitsToCode0_codeToBits0]
    have hd_eq : dropFrame (X_in w) = encCircuit 1 ⟨n + L_N, nwCirc w⟩ := by
      simp [X_in, dropFrame_frame_append]
    rw [hu_eq, hd_eq, nOfU_unaryCode_two_pow, isPowTwoLen_unaryCode_two_pow,
      deltaSizeCap_unaryCode_two_pow hp (by omega) hq]
    refine ⟨rfl, hn_ge_n1, ?_⟩
    rw [isCoNondetCode_eq_true_iff]
    exact ⟨L_N, hLN_le_ds, nwCirc w, (hnw_sz_le w).trans hm4_le_ds, rfl⟩
  have heval_nw : ∀ (w : Fin m' → Bool) (xb zb : List Bool) (hx : xb.length = n)
      (hz : zb.length = L_N),
      evalCoNondetCode (encCircuit 1 ⟨n + L_N, nwCirc w⟩) xb zb =
        !V (List.ofFn (D_des.restrict (BitString.equivFin n (BitString.ofList n xb)) w), zb) := by
    intro w xb zb hx hz
    rw [evalCoNondetCode_encCircuit (nwCirc w) xb zb hx hz, hnw_eval, hC_negV_eval]
    have hxf : (fun i : Fin n => xb[i.1]'(by omega)) = BitString.ofList n xb := by
      funext i
      simp only [BitString.ofList, List.getD_eq_getElem _ _ (by rw [hx]; exact i.2)]
    have hzf : List.ofFn (fun j : Fin L_N => zb[j.1]'(by omega)) = zb := by
      apply List.ext_getElem (by simp [hz]); intro j _ _; simp
    rw [hxf, hzf]
  have hwin_iff : ∀ (w : Fin m' → Bool) (cand : List Bool),
      P.φ (X_in w, cand, teacherAns w (unpair3_1 cand)) = true →
      let xb := unpair3_1 cand
      xb.length = n ∧
      (decide (xb ∈ A) =
        decide (List.ofFn (D_des.restrict (BitString.equivFin n (BitString.ofList n xb)) w) ∈ A)) :=
    by
    intro w cand hok
    have hu_eq : bitsToCode0 (unframe (X_in w)) = u_n := by
      simp [X_in, unframe_frame_append, bitsToCode0_codeToBits0]
    have hd_eq : dropFrame (X_in w) = encCircuit 1 ⟨n + L_N, nwCirc w⟩ := by
      simp [X_in, dropFrame_frame_append]
    obtain ⟨hpow, hge, hco⟩ := hprem_in w
    rw [show P.φ = lbSearchMatrixBool V p q n₁ from lbSearchProblem_φ hV hp hpq n₀ hNatOne,
      lbSearchMatrixBool_of_valid hpow hge hco] at hok
    simp only [hu_eq, hd_eq, u_n, nOfU_unaryCode_two_pow,
      deltaSizeCap_unaryCode_two_pow hp (by omega) hq, coNondetWitLen_encCircuit,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not] at hok
    obtain ⟨_, hx_len, hdisj⟩ := hok
    set xb := unpair3_1 cand
    set rv := D_des.restrict (BitString.equivFin n (BitString.ofList n xb)) w
    refine ⟨hx_len, ?_⟩
    rcases hdisj with ⟨⟨⟨hy_len, hz_len⟩, hVy⟩, hDz⟩ | ⟨hVy', hDz'⟩
    · have hxA : xb ∈ A :=
        (hVspec xb (deltaSizeBound p q n) (by rw [hx_len]; exact hLn_le_ds)).mpr
          ⟨unpair3_2 cand, hy_len, hVy⟩
      rw [heval_nw w xb (unpair3_3 cand) hx_len hz_len, Bool.not_eq_false'] at hDz
      have hrvA : List.ofFn rv ∈ A :=
        (hVspec (List.ofFn rv) L_N (by rw [List.length_ofFn])).mpr ⟨unpair3_3 cand, hz_len, hDz⟩
      change decide (xb ∈ A) = decide (List.ofFn rv ∈ A)
      simp [hxA, hrvA]
    · have hxNotA : xb ∉ A := by
        intro hxA
        set yw := ((hVspec xb (deltaSizeBound p q n)
          (by rw [hx_len]; exact hLn_le_ds)).mp hxA).choose
        have ht_eq : teacherAns w xb = padBits (frame yw ++ frame []) P_Z := by
          simp only [teacherAns, teacherAnsOfRestrict, hx_len, hxA, and_self, ↓reduceIte,
            ↓reduceDIte, yw]
        have hyw_spec : yw.length = deltaSizeBound p q n ∧ V (xb, yw) = true :=
          ((hVspec xb (deltaSizeBound p q n) (by rw [hx_len]; exact hLn_le_ds)).mp hxA).choose_spec
        have hlen_fr : (frame yw ++ frame []).length ≤ P_Z := by
          have h1 : deltaSizeBound p q n ≤ 2 ^ n := deltaSizeBound_le_two_pow hp (by omega) hq
          simp only [List.length_append, length_frame, List.length_nil]; omega
        have huf : unframe (trimC2Bits u_n (teacherAns w xb)) = yw := by
          rw [ht_eq, unframe_trimC2Bits]
          have hpad_eq : padBits (frame yw ++ frame []) P_Z =
              frame yw ++ (frame [] ++
                (padBits (frame yw ++ frame []) P_Z).drop (frame yw ++ frame []).length) := by
            rw [← List.append_assoc]
            conv_lhs =>
              rw [← List.take_append_drop (frame yw ++ frame []).length
                (padBits (frame yw ++ frame []) P_Z)]
            rw [take_padBits_of_le rfl hlen_fr]
          rw [hpad_eq, unframe_frame_append]
          apply List.take_of_length_le
          rw [hyw_spec.1, unaryCode_size]
          exact (deltaSizeBound_le_two_pow hp (by omega) hq).trans (Nat.le_succ _)
        rw [huf] at hVy'
        rcases hVy' with hne | hfalse
        · exact hne hyw_spec.1
        · rw [hyw_spec.2] at hfalse; cases hfalse
      have hrvNotA : List.ofFn rv ∉ A := by
        intro hrvA
        obtain ⟨zw, hzw_len, hVzw⟩ := (hVspec (List.ofFn rv) L_N (by rw [List.length_ofFn])).mp hrvA
        have hexz : ∃ z' : Fin L_N → Bool, V (List.ofFn rv, List.ofFn z') = true :=
          ⟨fun j => zw[j.1]'(by omega), by
            have : List.ofFn (fun j : Fin L_N => zw[j.1]'(by omega)) = zw := by
              apply List.ext_getElem (by simp [hzw_len]); intro j _ _; simp
            rwa [this]⟩
        have ht_eq : teacherAns w xb =
            padBits (frame [] ++ frame (List.ofFn hexz.choose)) P_Z := by
          have hexz' : ∃ z' : Fin L_N → Bool,
              V (List.ofFn (D_des.restrict (BitString.equivFin n (BitString.ofList n xb)) w),
                List.ofFn z') = true := hexz
          simp only [teacherAns, teacherAnsOfRestrict, hx_len, hxNotA, and_false, hexz',
            ↓reduceIte, ↓reduceDIte]
        have hlen_fr : (frame [] ++ frame (List.ofFn hexz.choose)).length ≤ P_Z := by
          have h1 : L_N ≤ 2 ^ n := hLN_le_ds.trans (deltaSizeBound_le_two_pow hp (by omega) hq)
          simp only [List.length_append, length_frame, List.length_nil, List.length_ofFn]; omega
        have huf : unframe (dropFrame (trimC2Bits u_n (teacherAns w xb))) =
            List.ofFn hexz.choose := by
          rw [ht_eq, unframe_dropFrame_trimC2Bits]
          have hpad_eq : padBits (frame [] ++ frame (List.ofFn hexz.choose)) P_Z =
              frame [] ++ (frame (List.ofFn hexz.choose) ++
                (padBits (frame [] ++ frame (List.ofFn hexz.choose)) P_Z).drop
                  (frame [] ++ frame (List.ofFn hexz.choose)).length) := by
            rw [← List.append_assoc]
            conv_lhs =>
              rw [← List.take_append_drop
                (frame [] ++ frame (List.ofFn hexz.choose)).length
                (padBits (frame [] ++ frame (List.ofFn hexz.choose)) P_Z)]
            rw [take_padBits_of_le rfl hlen_fr]
          rw [hpad_eq, dropFrame_frame_append, unframe_frame_append]
          apply List.take_of_length_le
          rw [List.length_ofFn, unaryCode_size]
          exact (hLN_le_ds.trans (deltaSizeBound_le_two_pow hp (by omega) hq)).trans (Nat.le_succ _)
        rw [huf] at hDz'
        rcases hDz' with hne | htrue
        · exact hne (by simp)
        · rw [heval_nw w xb (List.ofFn hexz.choose) hx_len (by simp), hexz.choose_spec] at htrue
          cases htrue
      change decide (xb ∈ A) = decide (List.ofFn rv ∈ A)
      simp [hxNotA, hrvNotA]
  have hfixCand_ok : ∀ (w : Fin m' → Bool) (cand : List Bool),
      (fixCand (X_in w) cand).length ≤ 5 * M_X + 12 ∧
      (unpair3_1 (fixCand (X_in w) cand)).length = n := by
    intro w cand
    have hnU : nOfU (bitsToCode0 (unframe (X_in w))) = n := by
      simp [X_in, u_n, unframe_frame_append, bitsToCode0_codeToBits0, nOfU_unaryCode_two_pow]
    dsimp only [fixCand]
    rw [hnU, hMX_len w]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h; exact h
    · refine ⟨?_, by simp [unpair3_1_pair3]⟩
      simp only [length_pair3Bits, List.length_replicate, List.length_nil]
      have : n ≤ M_X := Nat.lt_two_pow_self.le.trans h2n_le_MX
      omega
  have hfixCand_of_win : ∀ (w : Fin m' → Bool) (cand Z : List Bool),
      P.φ (X_in w, cand, Z) = true → fixCand (X_in w) cand = cand := by
    intro w cand Z hok
    obtain ⟨hpow, hge, hco⟩ := hprem_in w
    rw [show P.φ = lbSearchMatrixBool V p q n₁ from lbSearchProblem_φ hV hp hpq n₀ hNatOne,
      lbSearchMatrixBool_of_valid hpow hge hco] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    dsimp only [fixCand]
    simp [hok.1, hok.2.1]
  have hwin_S' : ∀ (w : Fin m' → Bool) (zs : ℕ → List (List Bool)),
      (∀ i < r, (zs i).length = 1 ∧ ∀ z ∈ zs i, z.length = P_Z) →
      ∃ i < r, P.φ (X_in w, (f_S' (X_in w, i, (List.range i).map zs)).getD 0 [],
        (zs i).getD 0 []) = true := by
    intro w zs hzs
    obtain ⟨i, hi, j, hj, hok⟩ := hwin_S (X_in w) zs (by
      intro i hi; rw [hMX_len w] at hi ⊢; exact hzs i hi)
    have hj0 : j = 0 := by omega
    subst hj0
    rw [hMX_len w] at hi
    refine ⟨i, hi, ?_⟩
    simp only [f_S', List.getD_cons_zero]
    rw [hfixCand_of_win w _ _ hok]; exact hok
  let runHist' (w : Fin m' → Bool) : ℕ → List (List (List Bool)) :=
    Nat.rec [] fun i hist =>
      let cand := (f_S' (X_in w, i, hist)).getD 0 []
      hist ++ [ [teacherAns w (unpair3_1 cand)] ]
  let runRow' (w : Fin m' → Bool) (i : ℕ) : List (List Bool) :=
    let cand := (f_S' (X_in w, i, runHist' w i)).getD 0 []
    [teacherAns w (unpair3_1 cand)]
  have hrunHist'_succ : ∀ w i, runHist' w (i + 1) = runHist' w i ++ [runRow' w i] := fun _ _ => rfl
  have hrunHist'_eq : ∀ w i, runHist' w i = (List.range i).map (runRow' w) := by
    intro w i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [hrunHist'_succ, ih, List.range_succ, List.map_append, List.map_singleton]
  let winRound' (w : Fin m' → Bool) (i : ℕ) : Bool :=
    let hist := (List.range i).map (runRow' w)
    let cand := (f_S' (X_in w, i, hist)).getD 0 []
    P.φ (X_in w, cand, (runRow' w i).getD 0 [])
  have hex_win' : ∀ w : Fin m' → Bool, ∃ i < r, winRound' w i = true := fun w =>
    hwin_S' w (runRow' w) (fun i _ => by
      dsimp only [runRow']
      exact ⟨rfl, fun z hz => by
        simp only [List.mem_singleton] at hz; subst hz; exact hteacherAns_len w _⟩)
  let stopIdx' (w : Fin m' → Bool) : ℕ := Nat.find (hex_win' w)
  have hstop'_lt : ∀ w, stopIdx' w < r := fun w => (Nat.find_spec (hex_win' w)).1
  have hstop'_win : ∀ w, winRound' w (stopIdx' w) = true := fun w => (Nat.find_spec (hex_win' w)).2
  have hstop'_min : ∀ w i, i < stopIdx' w → winRound' w i = false := by
    intro w i hi
    have h := Nat.find_min (hex_win' w) hi
    cases hval : winRound' w i
    · rfl
    · exact absurd ⟨lt_trans hi (hstop'_lt w), hval⟩ h
  let roundX' (w : Fin m' → Bool) (i : ℕ) : Fin (2 ^ n) :=
    let hist := (List.range i).map (runRow' w)
    let cand := (f_S' (X_in w, i, hist)).getD 0 []
    BitString.equivFin n (BitString.ofList n (unpair3_1 cand))
  let tr' (w : Fin m' → Bool) : List (Fin (2 ^ n)) :=
    (List.range (stopIdx' w + 1)).map (roundX' w)
  have htr'_ne : ∀ w, 1 ≤ (tr' w).length := fun w => by simp [tr']
  have htr'_le : ∀ w, (tr' w).length ≤ r := fun w => by
    simp only [tr', List.length_map, List.length_range]; have := hstop'_lt w; omega
  -- 8. Apply `lemma_trace` and establish non-repetition on `i < T'.length - 1`.
  obtain ⟨T', hT'ne, a', hT'r, hP'_lb, hE'_lb⟩ :=
    lemma_trace (by omega : 2 ≤ n) hr_pos D_des tr' htr'_ne htr'_le
  set xL := T'.getLast hT'ne
  set P_c := Finset.card (Finset.univ.filter fun y : Fin N → Bool =>
    T' <+: tr' (D_des.extend xL y a'))
  set E_c := Finset.card (Finset.univ.filter fun y : Fin N → Bool =>
    tr' (D_des.extend xL y a') = T')
  have hP'_pos : 1 ≤ P_c := by
    by_contra h0; have hP0 : P_c = 0 := by omega
    rw [hP0, zero_mul] at hP'_lb; have := Nat.two_pow_pos N; omega
  have hE'_pos : 1 ≤ E_c := by
    by_contra h0; have hE0 : E_c = 0 := by omega
    rw [hE0, mul_zero] at hE'_lb
    have : 1 ≤ (2 * n - 3) * P_c := Nat.mul_pos (by omega) hP'_pos; omega
  let xBits (x : Fin (2 ^ n)) : List Bool := List.ofFn ((BitString.equivFin n).symm x)
  have hxBits_len : ∀ x, (xBits x).length = n := fun _ => List.length_ofFn
  have hxBits_ofList : ∀ x, BitString.equivFin n (BitString.ofList n (xBits x)) = x := by
    intro x
    have h1 : BitString.ofList n (xBits x) = (BitString.equivFin n).symm x := by
      funext j
      dsimp only [BitString.ofList]
      rw [List.getD_eq_getElem _ _ (by rw [hxBits_len x]; exact j.2)]
      simp only [xBits, List.getElem_ofFn]
    rw [h1, Equiv.apply_symm_apply]
  have hxBits_eq : ∀ (xb : List Bool), xb.length = n →
      xBits (BitString.equivFin n (BitString.ofList n xb)) = xb := by
    intro xb hxb
    simp only [xBits, Equiv.symm_apply_apply]
    apply List.ext_getElem (by simp [hxb])
    intro j _ h2
    simp only [List.getElem_ofFn, BitString.ofList, List.getD_eq_getElem _ _ h2]
  have hnonrep : ∀ i (hi : i < T'.length - 1),
      xBits (T'[i]'(by omega)) ∈ A ∨ T'[i]'(by omega) ≠ xL := by
    intro i hi
    by_contra hbad
    push Not at hbad
    obtain ⟨hnotA, heqL⟩ := hbad
    obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp hE'_pos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁
    set w₁ := D_des.extend xL y₁ a'
    have hlen_tr : (tr' w₁).length = T'.length := congrArg List.length hy₁
    have hstop_eq : stopIdx' w₁ = T'.length - 1 := by
      simp only [tr', List.length_map, List.length_range] at hlen_tr; omega
    have hlast_eq : roundX' w₁ (stopIdx' w₁) = xL := by
      have h1 : (tr' w₁).getLast (by rw [hy₁]; exact hT'ne) = xL := by simp only [xL, hy₁]
      rw [← h1, List.getLast_eq_getElem]
      simp only [tr', List.length_map, List.length_range, Nat.add_sub_cancel,
        List.getElem_map, List.getElem_range]
    have hwin_last := hwin_iff w₁
      ((f_S' (X_in w₁, stopIdx' w₁, (List.range (stopIdx' w₁)).map (runRow' w₁))).getD 0 []) (by
        have hw0 := hstop'_win w₁
        dsimp only [winRound'] at hw0
        have hrow_stop : (runRow' w₁ (stopIdx' w₁)).getD 0 [] =
            teacherAns w₁ (unpair3_1 ((f_S' (X_in w₁, stopIdx' w₁,
              (List.range (stopIdx' w₁)).map (runRow' w₁))).getD 0 [])) := by
          dsimp only [runRow']
          rw [hrunHist'_eq, List.getD_cons_zero]
        rwa [hrow_stop] at hw0)
    have hlast_xb : unpair3_1 ((f_S' (X_in w₁, stopIdx' w₁,
        (List.range (stopIdx' w₁)).map (runRow' w₁))).getD 0 []) = xBits xL := by
      rw [← hlast_eq]; exact (hxBits_eq _ hwin_last.1).symm
    have hy₁_notA : List.ofFn y₁ ∉ A := by
      have h2 := hwin_last.2
      rw [hlast_xb, hxBits_ofList, Design.restrict_extend] at h2
      have hxL_notA : xBits xL ∉ A := by rwa [← heqL]
      simpa [hxL_notA] using h2
    have hi_eq : roundX' w₁ i = xL := by
      have hget : (tr' w₁)[i]'(by rw [hlen_tr]; omega) = T'[i]'(by omega) := by simp only [hy₁]
      rw [← heqL, ← hget]; simp [tr']
    set cand_i := (f_S' (X_in w₁, i, (List.range i).map (runRow' w₁))).getD 0 []
    have hcand_ok : cand_i.length ≤ 5 * M_X + 12 ∧ (unpair3_1 cand_i).length = n := by
      simpa only [cand_i, f_S', List.getD_cons_zero] using hfixCand_ok w₁ _
    obtain ⟨hcand_len, hcand_xlen⟩ := hcand_ok
    have hcand_xb : unpair3_1 cand_i = xBits xL := by
      rw [← hi_eq]; exact (hxBits_eq _ hcand_xlen).symm
    have hwin_i : winRound' w₁ i = true := by
      have hu_eq : bitsToCode0 (unframe (X_in w₁)) = u_n := by
        simp [X_in, unframe_frame_append, bitsToCode0_codeToBits0]
      have hd_eq : dropFrame (X_in w₁) = encCircuit 1 ⟨n + L_N, nwCirc w₁⟩ := by
        simp [X_in, dropFrame_frame_append]
      obtain ⟨hpow, hge, hco⟩ := hprem_in w₁
      dsimp only [winRound']
      rw [show P.φ = lbSearchMatrixBool V p q n₁ from lbSearchProblem_φ hV hp hpq n₀ hNatOne]
      change lbSearchMatrixBool V p q n₁ (X_in w₁, cand_i, (runRow' w₁ i).getD 0 []) = true
      rw [lbSearchMatrixBool_of_valid hpow hge hco]
      simp only [hu_eq, hd_eq, u_n, nOfU_unaryCode_two_pow,
        deltaSizeCap_unaryCode_two_pow hp (by omega) hq, coNondetWitLen_encCircuit,
        hMX_len w₁, hcand_len, decide_true, Bool.true_and, hcand_xlen, Bool.or_eq_true,
        Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
      right
      refine ⟨?_, ?_⟩
      · by_cases hyl : (unframe (trimC2Bits u_n ((runRow' w₁ i).getD 0 []))).length =
            deltaSizeBound p q n
        · right
          cases hV_val : V (unpair3_1 cand_i, unframe (trimC2Bits u_n ((runRow' w₁ i).getD 0 [])))
          · rfl
          · exfalso
            have hxA : xBits xL ∈ A := by
              rw [← hcand_xb]
              exact (hVspec _ (deltaSizeBound p q n) (by rw [hcand_xlen]; exact hLn_le_ds)).mpr
                ⟨_, hyl, hV_val⟩
            exact hnotA (by rwa [heqL])
        · exact Or.inl hyl
      · by_cases hzl :
            (unframe (dropFrame (trimC2Bits u_n ((runRow' w₁ i).getD 0 [])))).length = L_N
        · right
          rw [heval_nw w₁ (unpair3_1 cand_i) _ hcand_xlen hzl, hcand_xb, hxBits_ofList,
            Design.restrict_extend]
          cases hV_val : V (List.ofFn y₁,
              unframe (dropFrame (trimC2Bits u_n ((runRow' w₁ i).getD 0 []))))
          · rfl
          · exfalso
            exact hy₁_notA ((hVspec (List.ofFn y₁) L_N (by rw [List.length_ofFn])).mpr
              ⟨_, hzl, hV_val⟩)
        · exact Or.inl hzl
    have hmin := hstop'_min w₁ i (by omega)
    rw [hwin_i] at hmin; cases hmin
  -- 9. Complexity of `ansFn j` and `X_in (D_des.extend xL y a')`, plus prefix equivalence.
  set S_ans := 2 ^ n * (2 * n + 1) + P_Z * (2 ^ n + 1) + 2
  let ansFn (j : Fin (T'.length - 1)) (y : Fin N → Bool) (b : Fin P_Z) : Bool :=
    (teacherAns (D_des.extend xL y a') (xBits (T'[j.1]'(by omega)))).getD b.1 false
  have hansFn_cx : ∀ j : Fin (T'.length - 1), complexity interpretation (ansFn j) ≤ S_ans := by
    intro j
    rcases hnonrep j.1 j.2 with hA_mem | hneL
    · set xb := xBits (T'[j.1]'(by omega))
      set c_bs := teacherAns (D_des.extend xL (fun _ => false) a') xb
      have hlen_c : c_bs.length = P_Z := hteacherAns_len _ _
      have hconst : ansFn j = fun _ b => c_bs.getD (Fin.cast hlen_c.symm b).1 false := by
        funext y b
        simp only [ansFn, c_bs, xb, teacherAns, teacherAnsOfRestrict, hxBits_len, hA_mem,
          and_self, ↓reduceIte, ↓reduceDIte, Fin.val_cast]
      rw [hconst]
      exact ((complexity_cast_out hlen_c
        (fun (_ : Fin N → Bool) (b : Fin c_bs.length) => c_bs.getD b.1 false)).trans
        (complexity_const_bits_le N c_bs)).trans (by dsimp only [S_ans]; omega)
    · let G : (Fin N → Bool) → Fin P_Z → Bool := fun rv b =>
        (teacherAnsOfRestrict (xBits (T'[j.1]'(by omega))) rv).getD b.1 false
      have heq : ansFn j =
          fun y => G (D_des.restrict (T'[j.1]'(by omega)) (D_des.extend xL y a')) := by
        funext y b
        simp only [ansFn, G, teacherAns, hxBits_len, ↓reduceIte, hxBits_ofList]
      rw [heq]
      exact complexity_design_overlap_le D_des hneL a' G
  obtain ⟨M_X', hMX'_len, hMX'_cx⟩ := complexity_subst_design_extend D_des xL a' hX_in_sub
  have hMX'_eq : M_X' = M_X := by rw [← hMX'_len (fun _ => false), hMX_len (fun _ => false)]
  have hxInBits_cx : complexity interpretation
      (fun (y : Fin N → Bool) (j : Fin M_X) =>
        (X_in (D_des.extend xL y a')).getD j.1 false) ≤ 2 := by
    have hrew : (fun (y : Fin N → Bool) (j : Fin M_X) =>
          (X_in (D_des.extend xL y a')).getD j.1 false) =
        fun y j => (X_in (D_des.extend xL y a')).getD (Fin.cast hMX'_eq.symm j).1 false := by
      funext y j; simp
    rw [hrew]
    exact (complexity_cast_out hMX'_eq _).trans hMX'_cx
  -- Assemble `𝒟` via `ps_build_approximator_circuit`.
  let b₁ : Bool := decide (xBits xL ∈ A)
  let nonPref := Finset.univ.filter fun y : Fin N → Bool => ¬ (T' <+: tr' (D_des.extend xL y a'))
  let b₀ : Bool := decide (nonPref.card ≤ 2 * (nonPref.filter fun y => List.ofFn y ∈ A).card)
  obtain ⟨𝒟, h𝒟_eval0, h𝒟_sz0⟩ := ps_build_approximator_circuit (C_chk := C_chk) T' hT'r
    (le_trans (le_max_left C_X' C_NW') (le_max_left _ 2))
    (le_trans (le_max_right C_X' C_NW') (le_max_left _ 2))
    (fun y => X_in (D_des.extend xL y a')) (fun y => hMX_len _) hxInBits_cx
    ansFn hansFn_cx xBits hxBits_len checkXPred' checkNWPred'
    L_X' L_NW' hC_X' hC_NW' (fun r => (hL_X'_iff r).symm) (fun r => (hL_NW'_iff r).symm) b₁ b₀
  -- Verify semantic equivalence of `prefOk` with `T' <+: tr' (D_des.extend xL y a')`.
  let simHist (i : ℕ) (hi : i ≤ T'.length - 1) (y : Fin N → Bool) : List (List (List Bool)) :=
    (List.finRange i).map fun j => [List.ofFn (ansFn ⟨j.1, by omega⟩ y)]
  let roundCheckX (i : Fin T'.length) (y : Fin N → Bool) : Bool :=
    checkXPred' ((X_in (D_des.extend xL y a'), i.1, simHist i.1 (by omega) y), xBits (T'[i.1]'i.2))
  let roundCheckNW (i : Fin (T'.length - 1)) (y : Fin N → Bool) : Bool :=
    checkNWPred'
      ((X_in (D_des.extend xL y a'), i.1, simHist i.1 (by omega) y), List.ofFn (ansFn i y))
  let allChecks : List (BooleanFunction N) :=
    (List.finRange T'.length).map roundCheckX ++ (List.finRange (T'.length - 1)).map roundCheckNW
  let prefOk : BooleanFunction N := fun y => allChecks.all fun f => f y
  have hprefOk_iff : ∀ y : Fin N → Bool, prefOk y = true ↔ T' <+: tr' (D_des.extend xL y a') := by
    intro y
    set w := D_des.extend xL y a'
    have hsim_eq : ∀ (k0 : ℕ) (hk0 : k0 ≤ T'.length - 1),
        (∀ j (hj : j < k0),
          roundCheckX ⟨j, by omega⟩ y = true ∧ roundCheckNW ⟨j, by omega⟩ y = true) →
        simHist k0 hk0 y = (List.range k0).map (runRow' w) ∧
        (∀ j (hj : j < k0), roundX' w j = T'[j]'(by omega) ∧ winRound' w j = false) := by
      intro k0
      induction k0 with
      | zero => intro _ _; simp [simHist]
      | succ k0 ih =>
        intro hk0 hall
        obtain ⟨hhist_prev, hprev⟩ := ih (by omega) fun j hj => hall j (by omega)
        have hX_k0 := (hall k0 (Nat.lt_succ_self k0)).1
        have hNW_k0 := (hall k0 (Nat.lt_succ_self k0)).2
        simp only [roundCheckX, checkXPred', decide_eq_true_eq] at hX_k0
        rw [hhist_prev] at hX_k0
        have hX_k0' : unpair3_1 ((f_S' (X_in w, k0, (List.range k0).map (runRow' w))).getD 0 []) =
            xBits (T'[k0]'(by omega)) := hX_k0
        have hrow_k0 : [List.ofFn (ansFn ⟨k0, by omega⟩ y)] = runRow' w k0 := by
          dsimp only [runRow']
          rw [hrunHist'_eq, hX_k0']
          congr 1
          apply List.ext_getElem (by rw [List.length_ofFn, hteacherAns_len w])
          intro b _ h2; rw [List.getElem_ofFn]; exact List.getD_eq_getElem _ _ h2
        have hrx_k0 : roundX' w k0 = T'[k0]'(by omega) := by
          simp only [roundX', hX_k0', hxBits_ofList]
        have hnw_k0 : winRound' w k0 = false := by
          simp only [roundCheckNW, checkNWPred', Bool.not_eq_true'] at hNW_k0
          rw [hhist_prev] at hNW_k0
          have hans_eq : List.ofFn (ansFn ⟨k0, by omega⟩ y) = (runRow' w k0).getD 0 [] := by
            rw [← hrow_k0]; rfl
          have hNW_k0' : P.φ (X_in w,
              (f_S' (X_in w, k0, (List.range k0).map (runRow' w))).getD 0 [],
              (runRow' w k0).getD 0 []) = false := by
            dsimp only [P]
            rw [← hans_eq, lbSearchProblem_φ]; exact hNW_k0
          exact hNW_k0'
        refine ⟨?_, fun j hj => ?_⟩
        · rw [List.range_succ, List.map_append, List.map_singleton, ← hrow_k0, ← hhist_prev]
          simp only [simHist, List.finRange_succ_last, List.map_append, List.map_singleton,
            List.map_map, Function.comp_def, Fin.val_castSucc, Fin.val_last]
        · by_cases hjk : j < k0
          · exact hprev j hjk
          · have hjeq : j = k0 := by omega
            subst hjeq; exact ⟨hrx_k0, hnw_k0⟩
    constructor
    · intro hok
      simp only [prefOk, allChecks, List.all_append, Bool.and_eq_true, List.all_eq_true,
        List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff]
        at hok
      obtain ⟨hXall, hNWall⟩ := hok
      obtain ⟨hhist, hlt⟩ := hsim_eq (T'.length - 1) le_rfl fun j hj =>
        ⟨hXall ⟨j, by omega⟩, hNWall ⟨j, hj⟩⟩
      have hstop_ge : T'.length - 1 ≤ stopIdx' w := by
        by_contra hlt_s
        have h1 := (hlt (stopIdx' w) (by omega)).2
        rw [hstop'_win w] at h1; cases h1
      have hlast_X := hXall ⟨T'.length - 1, by have := List.length_pos_of_ne_nil hT'ne; omega⟩
      simp only [roundCheckX, checkXPred', decide_eq_true_eq] at hlast_X
      rw [hhist] at hlast_X
      have hlast_X' : unpair3_1 ((f_S' (X_in w, T'.length - 1,
          (List.range (T'.length - 1)).map (runRow' w))).getD 0 []) =
          xBits (T'[T'.length - 1]'(by have := List.length_pos_of_ne_nil hT'ne; omega)) := hlast_X
      have hrx_last : roundX' w (T'.length - 1) = T'[T'.length - 1]'(by
          have := List.length_pos_of_ne_nil hT'ne; omega) := by
        simp only [roundX', hlast_X', hxBits_ofList]
      rw [List.prefix_iff_eq_take]
      have hlen_le : T'.length ≤ (tr' w).length := by
        simp only [tr', List.length_map, List.length_range]; omega
      apply List.ext_getElem (by rw [List.length_take, Nat.min_eq_left hlen_le])
      intro j _ _
      rw [List.getElem_take]
      simp only [tr', List.getElem_map, List.getElem_range]
      by_cases hj : j < T'.length - 1
      · exact (hlt j hj).1.symm
      · have hjeq : j = T'.length - 1 := by omega
        subst hjeq; exact hrx_last.symm
    · intro hpref
      have hlen_le : T'.length ≤ (tr' w).length := hpref.length_le
      have hstop_ge : T'.length - 1 ≤ stopIdx' w := by
        simp only [tr', List.length_map, List.length_range] at hlen_le; omega
      have hget_tr : ∀ j (hj : j < T'.length), roundX' w j = T'[j]'hj := by
        intro j hj
        have h1 := hpref.getElem hj
        simp only [tr', List.getElem_map, List.getElem_range] at h1
        exact h1.symm
      have hsim_ind : ∀ (k0 : ℕ) (hk0 : k0 ≤ T'.length - 1),
          simHist k0 hk0 y = (List.range k0).map (runRow' w) := by
        intro k0
        induction k0 with
        | zero => intro _; simp [simHist]
        | succ k0 ih =>
          intro hk0
          have hprev := ih (by omega)
          rw [List.range_succ, List.map_append, List.map_singleton, ← hprev]
          simp only [simHist, List.finRange_succ_last, List.map_append, List.map_singleton,
            List.map_map, Function.comp_def, Fin.val_castSucc, Fin.val_last]
          congr 1; congr 1
          dsimp only [runRow']
          rw [hrunHist'_eq]
          congr 1
          have hxb : unpair3_1 ((f_S' (X_in w, k0, (List.range k0).map (runRow' w))).getD 0 []) =
              xBits (T'[k0]'(by omega)) := by
            rw [← hget_tr k0 (by omega)]; exact (hxBits_eq _ (hfixCand_ok w _).2).symm
          rw [hxb]
          apply List.ext_getElem (by rw [List.length_ofFn, hteacherAns_len])
          intro b _ h2; rw [List.getElem_ofFn]; exact List.getD_eq_getElem _ _ h2
      simp only [prefOk, allChecks, List.all_append, Bool.and_eq_true, List.all_eq_true,
        List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff]
      refine ⟨fun i => ?_, fun i => ?_⟩
      · simp only [roundCheckX, checkXPred', decide_eq_true_eq]
        rw [hsim_ind i.1 (by omega), ← hget_tr i.1 i.2]
        exact (hxBits_eq _ (hfixCand_ok w _).2).symm
      · simp only [roundCheckNW, checkNWPred', Bool.not_eq_true']
        rw [hsim_ind i.1 (by omega)]
        have hans_eq : List.ofFn (ansFn i y) = (runRow' w i.1).getD 0 [] := by
          dsimp only [runRow']
          rw [hrunHist'_eq]
          have hxb : unpair3_1 ((f_S' (X_in w, i.1, (List.range i.1).map (runRow' w))).getD 0 []) =
              xBits (T'[i.1]'(by omega)) := by
            rw [← hget_tr i.1 (by omega)]; exact (hxBits_eq _ (hfixCand_ok w _).2).symm
          rw [hxb]
          apply List.ext_getElem (by rw [List.length_ofFn, List.getD_cons_zero, hteacherAns_len])
          intro b _ h2
          rw [List.getElem_ofFn]
          simp only [List.getD_cons_zero] at h2 ⊢
          exact List.getD_eq_getElem _ _ h2
        rw [hans_eq]
        have hmin := hstop'_min w i.1 (by omega)
        dsimp only [winRound', P] at hmin
        rw [lbSearchProblem_φ] at hmin
        exact hmin
  -- 10. Verify `𝒟.size ≤ deltaSizeBound p q N` and invoke `ps_accuracy_contradiction`!
  have h𝒟_sz_le : 𝒟.size ≤ deltaSizeBound p q N := by
    rw [hds_N]
    exact h𝒟_sz0.trans (ps_approx_size_le hn_ge_16 hm_le_n rfl hp (le_max_right _ _)
      hm_M4 hMX_bound hPZ_eq hr_le hm_rk_2m rfl)
  have havg_ub := nat_models_lbSentence_avg_bound hV hp hpq hN_ge_n0 hN_pos
    (fun x hx => hVspec x (deltaSizeBound p q N) (by
      rw [hx]
      have h2 : 2 * m ≤ n ^ (p * (k + 3)) := by
        have : 2 * m ≤ n :=
          (by nlinarith only [hm16] : 2 * m ≤ m ^ 2).trans (Nat.pow_le_pow_right hm_pos (by omega))
        have hpk : p * (k + 3) ≠ 0 := by
          have := Nat.mul_pos (by omega : 0 < p) (by omega : 0 < k + 3); omega
        exact this.trans (Nat.le_self_pow hpk n)
      rw [hds_N]; exact hLN_le.trans (Nat.pow_le_pow_right (by norm_num) h2)))
    hNatLB 𝒟 h𝒟_sz_le
  have h𝒟_eval : ∀ y : Fin N → Bool,
      𝒟.eval interpretation y 0 = if prefOk y then b₁ else b₀ := by
    intro y
    dsimp only [prefOk, allChecks, roundCheckX, roundCheckNW, simHist]
    exact h𝒟_eval0 y
  exact ps_accuracy_contradiction (A := A)
    (prefEv := fun y => T' <+: tr' (D_des.extend xL y a'))
    (exactEv := fun y => tr' (D_des.extend xL y a') = T')
    𝒟 b₁ b₀ hn_ge_16 hp hk2 (hT'r.trans hr_le) hds_N
    (fun _ h => by rw [h])
    (fun y hy => by rw [h𝒟_eval y, (hprefOk_iff y).mpr hy]; rfl)
    (fun y hy => by
      have hpf : prefOk y = false := by
        cases h : prefOk y
        · rfl
        · exact absurd ((hprefOk_iff y).mp h) hy
      rw [h𝒟_eval y, hpf]; rfl)
    (fun y hy => by
      set w := D_des.extend xL y a'
      have hlast_eq : roundX' w (stopIdx' w) = xL := by
        have h1 : (tr' w).getLast (by rw [hy]; exact hT'ne) = xL := by simp only [xL, hy]
        rw [← h1, List.getLast_eq_getElem]
        simp only [tr', List.length_map, List.length_range, Nat.add_sub_cancel,
          List.getElem_map, List.getElem_range]
      have hw := hwin_iff w
        ((f_S' (X_in w, stopIdx' w, (List.range (stopIdx' w)).map (runRow' w))).getD 0 []) (by
          have hw0 := hstop'_win w
          dsimp only [winRound'] at hw0
          have hrow_stop : (runRow' w (stopIdx' w)).getD 0 [] =
              teacherAns w (unpair3_1 ((f_S' (X_in w, stopIdx' w,
                (List.range (stopIdx' w)).map (runRow' w))).getD 0 [])) := by
            dsimp only [runRow']
            rw [hrunHist'_eq, List.getD_cons_zero]
          rwa [hrow_stop] at hw0)
      have hxb : unpair3_1 ((f_S' (X_in w, stopIdx' w,
          (List.range (stopIdx' w)).map (runRow' w))).getD 0 []) = xBits xL := by
        rw [← hlast_eq]; exact (hxBits_eq _ hw.1).symm
      have h2 := hw.2
      rw [hxb, hxBits_ofList, Design.restrict_extend] at h2
      exact h2)
    (by rw [Bool.eq_iff_iff])
    (by dsimp only [P_c] at hP'_lb; convert hP'_lb)
    (by dsimp only [P_c, E_c] at hE'_lb; convert hE'_lb) havg_ub

/-- Corollary of `theorem_psllind` directly from `A ∈ NTIME encBits t` via
`Cslib.Complexity.exists_verifier_of_mem_NTIME`. -/
theorem theorem_psllind_of_NTIME {A : Set (List Bool)} {t : ℕ → ℕ}
    (ht : IsSubExpBound t) (hA : A ∈ NTIME encBits t)
    {p q : ℕ} (hp : 1 ≤ p) (hpq : p < q) (n₀ : ℕ) :
    ∃ (V : List Bool × List Bool → Bool)
      (hV : ComputableInPolyTime V (encPair encBits encBits) encBool) (cV : ℕ),
      (∀ (x : List Bool) (L : ℕ), cV * t x.length + cV ≤ L →
        (x ∈ A ↔ ∃ y : List Bool, y.length = L ∧ V (x, y) = true)) ∧
      ¬ (pv1LLINDTheory ⊨ᵇ lbSentence V hV p q (by omega) n₀) := by
  obtain ⟨V, cV, hVO, hVspec⟩ := exists_verifier_of_mem_NTIME hA
  have hV : ComputableInPolyTime V (encPair encBits encBits) encBool :=
    hVO.computableInPolyTime ⟨fun m => m, by fun_prop, fun _ => le_rfl⟩
      ⟨fun m => m, by fun_prop, fun _ => le_rfl⟩
  refine ⟨V, hV, cV, fun x L hL => hVspec x L (by simpa using hL), ?_⟩
  exact theorem_psllind ht hV (fun x L hL => hVspec x L (by simpa using hL)) hp hpq n₀

/-! ### Theory Containments and Combined Unprovability (Section 5.3, `unprovability.tex:180-199`) -/

/-- `PV_1 + BB(Σ^b_1) ⊢ PV_1 + BB(sΣ^b_1, log)` (`unprovability.tex:182`). -/
theorem pv1BBTheory_models_pv1BBSigmaLogTheory :
    ∀ σ ∈ pv1BBSigmaLogTheory, pv1BBTheory ⊨ᵇ σ := by
  intro σ hσ
  rw [Theory.models_sentence_iff]
  intro M
  rcases hσ with htpv | ⟨m, φ, hφ, rfl⟩
  · exact M.is_model.realize_of_mem _ (Or.inl htpv)
  · have hM0 : M.Carrier ⊨ TPV 0 := Theory.Model.mono M.is_model Set.subset_union_left
    have : M.Carrier ⊨ TPV 0 := hM0
    have hbb := (realize_bbBAxiom pvId (pvIdFn 0) φ).mp
      (M.is_model.realize_of_mem _ (Or.inr ⟨m, φ, hφ.isBArith, rfl⟩))
    let fv0 : (PVLang 0).Term (Fin 1 ⊕ Fin 0) := Term.var (Sum.inl 0)
    have hid_eq : ∀ a : M.Carrier,
        Structure.funMap (pvId.onFunction (pvIdFn 0)) ![a] = a := fun a => by
      have h := pv0_fact (M := M.Carrier)
        (pvFuncT pvId (pvIdFn 0) ![fv0] =' fv0)
        (BoundedFormula.IsAtomic.equal _ _).isQF
        (fun v => by
          let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
          have hfun0 : ∀ {k : ℕ} (f : PVFunc 0 k) (w : Fin k → ℕ),
              Structure.funMap (pvId.onFunction f) w = f.fn w :=
            fun f w => pvNatStructure_funMap f w
          simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1, fv0,
            Term.realize, Sum.elim_inl, hfun0, pvIdFn_fn, Matrix.cons_val_zero])
        ![a]
      simpa only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvFuncT1, fv0,
        Term.realize, Sum.elim_inl, Matrix.cons_val_zero] using h
    rw [realize_bbBAxiom]
    intro p x t
    dsimp only
    intro hprem
    let x' : M.Carrier := Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x]
    have hbd_eq : Structure.funMap (pvId.onFunction (pvIdFn 0))
        ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x'] ] =
        Structure.funMap (pvId.onFunction (pvBitLen 0))
          ![Structure.funMap (pvId.onFunction (pvBitLen 0)) ![x] ] :=
      hid_eq _
    obtain ⟨w, hw⟩ := hbb p x' t (fun j hj => hprem j (by rwa [← hbd_eq]))
    exact ⟨w, fun j hj => hw j (by rwa [hbd_eq])⟩

/-- `PV_1 + LLIND(sΣ^b_1) ⊢ PV_1 + BB(sΣ^b_1, log)` (`unprovability.tex:182, 196`). -/
theorem pv1LLINDTheory_models_pv1BBSigmaLogTheory :
    ∀ σ ∈ pv1BBSigmaLogTheory, pv1LLINDTheory ⊨ᵇ σ := by
  intro σ hσ
  rw [Theory.models_sentence_iff]
  intro M
  rcases hσ with htpv | hbb
  · exact M.is_model.realize_of_mem _ (Or.inl htpv)
  · exact (tpv_lind_strict_proves_bb_strict isValidBound_pvBitLen 0 (M := M.Carrier)).realize_of_mem
      _ hbb

/-- **Corollary (`corollarybothunprovabilities`, `unprovability.tex:184-199`)**:
The single theory `PV_1 + BB(sΣ^b_1, log)` simultaneously satisfies:
1. Unprovability of circuit upper bounds `UP_{k, c}(h)` (for every `k ≥ 1`, some unary `PV_1`
   symbol `h`, and every `c ≥ 1`);
2. Unprovability of average-case circuit lower bounds
   `LB(M, 2^{n^{p/q}}, 2^n/2 - 2^n/2^{n^{p/q}}, n₀)`
   for every `NSubExp` verifier `(A, t, V)` and `p / q ∈ (0, 1)`;
3. Proper strength over `PV_1` (`PV_1 ≢ PV_1 + BB(sΣ^b_1, log)`) assuming `NP ⊈ P/poly`. -/
theorem corollary_both_unprovabilities :
    (∀ k : ℕ, 1 ≤ k → ∃ h : PVFunc 0 1, ∀ c ≥ 1, ¬ (pv1BBSigmaLogTheory ⊨ᵇ upSentence k c h)) ∧
    (∀ (A : Set (List Bool)) (t : ℕ → ℕ), IsSubExpBound t →
      ∀ (V : List Bool × List Bool → Bool)
        (hV : ComputableInPolyTime V (encPair encBits encBits) encBool) (cV : ℕ),
        (∀ (x : List Bool) (L : ℕ), cV * t x.length + cV ≤ L →
          (x ∈ A ↔ ∃ y : List Bool, y.length = L ∧ V (x, y) = true)) →
        ∀ (p q : ℕ) (hp : 1 ≤ p) (hpq : p < q) (n₀ : ℕ),
          ¬ (pv1BBSigmaLogTheory ⊨ᵇ lbSentence V hV p q (by omega) n₀)) ∧
    ((¬ SigmaP 1 encBits ⊆ DeltaPPoly 1) →
      ∃ σ ∈ pv1BBSigmaLogTheory, ¬ (TPV 0 ⊨ᵇ σ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨h, hh⟩ := theorem_kobb hk
    refine ⟨h, fun c hc hprov => hh c hc ?_⟩
    rw [Theory.models_sentence_iff] at hprov ⊢
    intro M
    have : M.Carrier ⊨ pv1BBSigmaLogTheory :=
      ⟨fun σ hσ => Theory.models_sentence_iff.mp (pv1BBTheory_models_pv1BBSigmaLogTheory σ hσ) M⟩
    exact hprov (Theory.ModelType.of pv1BBSigmaLogTheory M.Carrier)
  · intro A t ht V hV cV hVspec p q hp hpq n₀ hprov
    refine theorem_psllind ht hV hVspec hp hpq n₀ ?_
    rw [Theory.models_sentence_iff] at hprov ⊢
    intro M
    have : M.Carrier ⊨ pv1BBSigmaLogTheory :=
      ⟨fun σ hσ => Theory.models_sentence_iff.mp
        (pv1LLINDTheory_models_pv1BBSigmaLogTheory σ hσ) M⟩
    exact hprov (Theory.ModelType.of pv1BBSigmaLogTheory M.Carrier)
  · intro hsep
    have hunbdd : IsUnbounded (fun n => (pvBitLen 0).fn ![n]) := by
      intro k
      refine ⟨2 ^ k, ?_⟩
      simp only [pvBitLen_fn, Matrix.cons_val_zero, Nat.size_pow]; omega
    obtain ⟨σ, hσ, hnot⟩ := thm_t2_not_proves_bb (i := 0) hsep isValidBound_pvBitLen hunbdd
    refine ⟨σ, Or.inr hσ, fun htpv => hnot ?_⟩
    rw [Theory.models_sentence_iff] at htpv ⊢
    intro M
    have : M.Carrier ⊨ TPV 0 := Theory.Model.mono M.is_model Set.subset_union_left
    exact htpv (Theory.ModelType.of (TPV 0) M.Carrier)

/-! ### Unconditional Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Non-degenerate unconditional joint non-vacuity witness for `theorem_psllind` and
`corollary_both_unprovabilities` Part 2: the non-trivial language `A = {x | x.getD 0 false = true}`
with linear time bound `t(n) = n + 1` (`IsSubExpBound t`) and verifier `V (x, _) = x.getD 0 false`
jointly satisfies all hypotheses of `theorem_psllind`, witnessing both `x ∈ A` (`[true]`) and
`x ∉ A` (`[false]`) and yielding `PV_1 + LLIND(sΣ^b_1) ⊬ LB(...)`. -/
theorem theorem_psllind_nonvacuity_witness :
    ∃ (A : Set (List Bool)) (t : ℕ → ℕ), IsSubExpBound t ∧
      ∃ (V : List Bool × List Bool → Bool)
        (hV : ComputableInPolyTime V (encPair encBits encBits) encBool) (cV : ℕ),
        ([true] ∈ A ∧ [false] ∉ A) ∧
        (∀ (x : List Bool) (L : ℕ), cV * t x.length + cV ≤ L →
          (x ∈ A ↔ ∃ y : List Bool, y.length = L ∧ V (x, y) = true)) ∧
        ¬ (pv1LLINDTheory ⊨ᵇ lbSentence V hV 1 2 (by decide) 1) := by
  let A : Set (List Bool) := {x | x.getD 0 false = true}
  let t : ℕ → ℕ := fun n => n + 1
  let V : List Bool × List Bool → Bool := fun p => p.1.getD 0 false
  have hV : ComputableInPolyTime V (encPair encBits encBits) encBool :=
    (ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.fst encBits encBits)
      (ComputableInPolyTime.const (encOut := encUnary) 0) false).of_enc_eq fun _ => rfl
  have hspec : ∀ (x : List Bool) (L : ℕ), 1 * t x.length + 1 ≤ L →
      (x ∈ A ↔ ∃ y : List Bool, y.length = L ∧ V (x, y) = true) := by
    intro x L _
    refine ⟨fun hx => ⟨List.replicate L false, List.length_replicate, hx⟩, fun ⟨_, _, h⟩ => h⟩
  exact ⟨A, t, isSubExpBound_linear, V, hV, 1, ⟨rfl, by simp [A]⟩, hspec,
    theorem_psllind isSubExpBound_linear hV hspec le_rfl (by decide) 1⟩

end Papers.arxiv_2602_19934
