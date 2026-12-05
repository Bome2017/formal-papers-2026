module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Akherati, Xinmiao Zhang,
   "Multi-Input Ciphertext Multiplication for Homomorphic Encryption", arXiv:2601.15401,
   https://arxiv.org/abs/2601.15401, DOI: https://doi.org/10.1109/TCSI.2026.3674689. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15401.RnsNtt
public import Papers.arxiv_2601_15401.MultiInputRelin
public import Papers.arxiv_2601_15401.MultiRescaling
public import Papers.arxiv_2601_15401.InputPartition
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Intended-Domain Non-Vacuity Witnesses

This module constructs concrete, non-degenerate intended-domain objects (ring dimension `N = 4`,
3-prime ciphertext modulus chain `Q = 17 · 41 · 73 = 50881`, 3-prime auxiliary modulus chain
`P = 89 · 97 · 113 = 975529`, explicit primitive 8th roots of unity `ψ^4 = -1`, non-zero ternary
secret key `s = 1 - X + X^2`, non-zero 3-input ciphertexts, and non-zero evaluation keys with
explicit error and wrap-around polynomials) and jointly inhabits every headline theorem across
`RnsNtt`, `MultiInputRelin`, `MultiRescaling`, and `InputPartition`.

## Main definitions

* `Papers.arxiv_2601_15401.concreteRnsQ`, `Papers.arxiv_2601_15401.concreteRnsP`:
  3-prime pairwise-coprime NTT-friendly RNS modulus chains `(17, 41, 73)` and `(89, 97, 113)`.
* `Papers.arxiv_2601_15401.concreteSysQ`, `Papers.arxiv_2601_15401.concreteSysP`:
  negacyclic NTT systems of degree `N = 4 = 2 ^ 2` over `concreteRnsQ` and `concreteRnsP`.
* `Papers.arxiv_2601_15401.concreteCt3`, `Papers.arxiv_2601_15401.concreteEk2`:
  concrete non-zero 3-input CKKS ciphertexts and evaluation keys over `Negacyclic ℤ 4`.

## Main results

* `Papers.arxiv_2601_15401.nonvacuity_rnsAdjoinRootEquiv`: concrete CRT isomorphism and moduli.
* `Papers.arxiv_2601_15401.nonvacuity_bconv_scBconv_modDown`: concrete basis conversion and
  `ModDown` identities on `(P, q₀)`.
* `Papers.arxiv_2601_15401.nonvacuity_evalKeyRns_crt_decrypt`: concrete CRT decryption of `ek₂`
  and `ek₃` over `Negacyclic (ZMod (P * Q)) 4`.
* `Papers.arxiv_2601_15401.nonvacuity_relinCombined_and_relinExtended`: concrete joint
  instantiation of both combined and per-term relinearization noise bounds.
* `Papers.arxiv_2601_15401.nonvacuity_improvedThreeInput`: concrete Section 4 3-input
  equivalence witness.
* `Papers.arxiv_2601_15401.nonvacuity_multiRsAlg`: concrete Algorithm 1 (`multi-RS`) soundness
  and integer division witness for `L = 3, μ = 2`.
* `Papers.arxiv_2601_15401.nonvacuity_complexity_and_partition`: concrete Section 6 (`L = 24`)
  complexity savings and depth-optimal partition feasibility/infeasibility witnesses.
-/

public section

namespace Papers.arxiv_2601_15401

open Cslib

/-! ### Concrete 3-Prime NTT-Friendly RNS Chains (`N = 4`) -/

/-- Prime moduli `(17, 41, 73)`, all `≡ 1 [MOD 8]`, forming a concrete 3-channel ciphertext RNS
chain `Q = 50881`. -/
@[expose]
def concreteQMod : Fin 3 → ℕ
  | 0 => 17
  | 1 => 41
  | 2 => 73

/-- Prime moduli `(89, 97, 113)`, all `≡ 1 [MOD 8]` and coprime to `Q`, forming a concrete
3-channel auxiliary RNS chain `P = 975529`. -/
@[expose]
def concretePMod : Fin 3 → ℕ
  | 0 => 89
  | 1 => 97
  | 2 => 113

/-- Concrete 3-channel ciphertext RNS modulus chain `Q = 17 · 41 · 73 = 50881`. -/
@[expose]
def concreteRnsQ : RnsModuli 3 where
  q := concreteQMod
  pos j := by fin_cases j <;> decide
  coprime i j hij := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Concrete 3-channel auxiliary RNS modulus chain `P = 89 · 97 · 113 = 975529`. -/
@[expose]
def concreteRnsP : RnsModuli 3 where
  q := concretePMod
  pos j := by fin_cases j <;> decide
  coprime i j hij := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Exact numerical values of the concrete total moduli `Q = 50881` and `P = 975529`. -/
theorem concreteModuli_eq :
    concreteRnsQ.modulus = 50881 ∧ concreteRnsP.modulus = 975529 := by
  decide

/-- `P = 975529` and `Q = 50881` are coprime. -/
theorem concretePQ_coprime : Nat.Coprime concreteRnsP.modulus concreteRnsQ.modulus := by
  rw [concreteModuli_eq.1, concreteModuli_eq.2]
  decide

private theorem root4_q0 : (2 : ZMod 17) ^ (2 ^ 2) = -1 := by decide
private theorem root4_q1 : (3 : ZMod 41) ^ (2 ^ 2) = -1 := by decide
private theorem root4_q2 : (10 : ZMod 73) ^ (2 ^ 2) = -1 := by decide
private theorem root4_p0 : (12 : ZMod 89) ^ (2 ^ 2) = -1 := by decide
private theorem root4_p1 : (33 : ZMod 97) ^ (2 ^ 2) = -1 := by decide
private theorem root4_p2 : (18 : ZMod 113) ^ (2 ^ 2) = -1 := by decide
private theorem unit4_q0 : IsUnit ((2 ^ 2 : ℕ) : ZMod 17) :=
  isUnit_iff_exists_inv.mpr ⟨(13 : ZMod 17), by decide⟩
private theorem unit4_q1 : IsUnit ((2 ^ 2 : ℕ) : ZMod 41) :=
  isUnit_iff_exists_inv.mpr ⟨(31 : ZMod 41), by decide⟩
private theorem unit4_q2 : IsUnit ((2 ^ 2 : ℕ) : ZMod 73) :=
  isUnit_iff_exists_inv.mpr ⟨(55 : ZMod 73), by decide⟩
private theorem unit4_p0 : IsUnit ((2 ^ 2 : ℕ) : ZMod 89) :=
  isUnit_iff_exists_inv.mpr ⟨(67 : ZMod 89), by decide⟩
private theorem unit4_p1 : IsUnit ((2 ^ 2 : ℕ) : ZMod 97) :=
  isUnit_iff_exists_inv.mpr ⟨(73 : ZMod 97), by decide⟩
private theorem unit4_p2 : IsUnit ((2 ^ 2 : ℕ) : ZMod 113) :=
  isUnit_iff_exists_inv.mpr ⟨(85 : ZMod 113), by decide⟩

/-- Concrete `N = 4` negacyclic NTT system on `Q = (17, 41, 73)` with primitive 8th roots
`(2, 3, 10)` satisfying `ψ^4 = -1`. -/
def concreteSysQ : RnsNttSystem concreteRnsQ (2 ^ 2) where
  root j :=
    match j with
    | ⟨0, _⟩ => NegacyclicNttRoot.ofPowTwo (k := 2) (2 : ZMod 17) root4_q0 unit4_q0
    | ⟨1, _⟩ => NegacyclicNttRoot.ofPowTwo (k := 2) (3 : ZMod 41) root4_q1 unit4_q1
    | ⟨2, _⟩ => NegacyclicNttRoot.ofPowTwo (k := 2) (10 : ZMod 73) root4_q2 unit4_q2

/-- Concrete `N = 4` negacyclic NTT system on `P = (89, 97, 113)` with primitive 8th roots
`(12, 33, 18)` satisfying `ψ^4 = -1`. -/
def concreteSysP : RnsNttSystem concreteRnsP (2 ^ 2) where
  root i :=
    match i with
    | ⟨0, _⟩ => NegacyclicNttRoot.ofPowTwo (k := 2) (12 : ZMod 89) root4_p0 unit4_p0
    | ⟨1, _⟩ => NegacyclicNttRoot.ofPowTwo (k := 2) (33 : ZMod 97) root4_p1 unit4_p1
    | ⟨2, _⟩ => NegacyclicNttRoot.ofPowTwo (k := 2) (18 : ZMod 113) root4_p2 unit4_p2

/-! ### Non-Vacuity Witnesses for `RnsNtt` -/

/-- Joint non-vacuity of `rnsAdjoinRootEquiv` and `NegacyclicNttRoot.exists_of_prime_dvd` on
non-degenerate moduli `Q = (17, 41, 73)` and `N = 4`. -/
theorem nonvacuity_rnsAdjoinRootEquiv :
    Nonempty (AdjoinRoot ((Polynomial.X : Polynomial (ZMod concreteRnsQ.modulus)) ^ 4 + 1) ≃+*
      (∀ j : Fin 3,
        AdjoinRoot ((Polynomial.X : Polynomial (ZMod (concreteRnsQ.q j))) ^ 4 + 1))) ∧
    Nonempty (NegacyclicNttRoot (ZMod 17) (2 ^ 3)) := by
  refine ⟨⟨rnsAdjoinRootEquiv concreteRnsQ (by decide) (fun j ↦ by fin_cases j <;> decide)
    (by decide)⟩, NegacyclicNttRoot.exists_of_prime_dvd (q := 17) (k := 3) (by decide) (by decide)⟩

/-- Joint non-vacuity of `bconvInt_modEq`, `inv_modulus_mul_bconvScalar_eq_scBconvScalar`, and
`modDownScalar_exact` on `P = (89, 97, 113)` and `q₀ = 17` with non-zero residue vector
`(5, 11, 23)` and concrete integer `x = 123456789`. -/
theorem nonvacuity_bconv_scBconv_modDown :
    let v : ∀ i : Fin 3, ZMod (concreteRnsP.q i) := fun
      | 0 => 5
      | 1 => 11
      | 2 => 23
    let x : ℤ := 123456789
    (∀ i : Fin 3, (bconvInt concreteRnsP v : ZMod (concreteRnsP.q i)) = v i) ∧
    (concreteRnsP.modulus : ZMod 17)⁻¹ * bconvScalar concreteRnsP v 17 =
      scBconvScalar concreteRnsP v 17 ∧
    ((concreteRnsP.modulus : ℤ) ∣
      x - (bconvInt concreteRnsP (fun i ↦ (x : ZMod (concreteRnsP.q i))) : ℤ)) ∧
    modDownScalar concreteRnsP 17 (fun i ↦ (x : ZMod (concreteRnsP.q i))) (x : ZMod 17) =
      (((x - (bconvInt concreteRnsP (fun i ↦ (x : ZMod (concreteRnsP.q i))) : ℤ)) /
        (concreteRnsP.modulus : ℤ)) : ZMod 17) := by
  have hcop : Nat.Coprime concreteRnsP.modulus 17 := by
    rw [concreteModuli_eq.2]
    decide
  have hmd := modDownScalar_exact concreteRnsP 17 hcop (123456789 : ℤ)
  refine ⟨fun i ↦ bconvInt_modEq concreteRnsP _ i,
    inv_modulus_mul_bconvScalar_eq_scBconvScalar concreteRnsP _ 17 hcop, hmd.1, hmd.2.symm⟩

/-! ### Non-Vacuity Witnesses for `MultiInputRelin` -/

/-- Helper constructing a `Negacyclic ℤ 4` polynomial from its four integer coefficients. -/
def poly4 (c0 c1 c2 c3 : ℤ) : Negacyclic ℤ 4 :=
  Negacyclic.ofCoeffs fun
    | 0 => c0
    | 1 => c1
    | 2 => c2
    | 3 => c3

/-- Non-zero ternary secret key `s = 1 - X + X^2` with `ℓ₁`-norm `h = 3`. -/
def concreteSecret : Negacyclic ℤ 4 :=
  poly4 1 (-1) 1 0

/-- Three genuinely non-zero CKKS ciphertexts over `Negacyclic ℤ 4` with coefficients bounded
by `3`. -/
def concreteCt3 : Fin 3 → Ciphertext ℤ 4
  | 0 => ⟨poly4 2 1 0 (-1), poly4 1 0 1 0⟩
  | 1 => ⟨poly4 1 (-1) 2 0, poly4 0 1 0 1⟩
  | 2 => ⟨poly4 3 0 (-1) 1, poly4 1 1 0 0⟩

/-- Two non-zero evaluation-key error polynomials with `|e_i| ≤ 2`. -/
def concreteErr2 : Fin 2 → Negacyclic ℤ 4
  | 0 => poly4 1 (-2) 1 0
  | 1 => poly4 (-1) 2 0 (-1)

/-- Two non-zero wrap-around polynomials `k_2, k_3`. -/
def concreteWrap2 : Fin 2 → Negacyclic ℤ 4
  | 0 => poly4 1 0 (-1) 1
  | 1 => poly4 0 1 1 (-1)

/-- Two non-zero random masks `a_2, a_3` for the evaluation keys. -/
def concreteMask2 : Fin 2 → Negacyclic ℤ 4
  | 0 => poly4 7 (-3) 5 2
  | 1 => poly4 (-4) 9 1 (-6)

/-- Concrete evaluation keys `(ek_2, ek_3)` satisfying
`ek_t.decrypt s = P • s^(t + 2) + e_t + (P * Q) • k_t` over `Negacyclic ℤ 4`. -/
def concreteEk2 : Fin 2 → Ciphertext ℤ 4 := fun t ↦
  let P := concreteRnsP.modulus
  let Q := concreteRnsQ.modulus
  ⟨(P : ℤ) • concreteSecret ^ (t.val + 2) + concreteErr2 t +
      ((P * Q : ℕ) : ℤ) • concreteWrap2 t - concreteMask2 t * concreteSecret,
    concreteMask2 t⟩

/-- Helper bounding a triple negacyclic product of polynomials with coefficients bounded by `3`. -/
private theorem abs_triple_mul_le {a b c : Negacyclic ℤ 4}
    (ha : ∀ i : Fin 4, |a.coeffs i| ≤ 3) (hb : ∀ i : Fin 4, |b.coeffs i| ≤ 3)
    (hc : ∀ i : Fin 4, |c.coeffs i| ≤ 3) (i : Fin 4) :
    |(a * b * c).coeffs i| ≤ (432 : ℤ) := by
  have hab : ∀ j : Fin 4, |(a * b).coeffs j| ≤ (36 : ℤ) := fun j ↦ by
    have h1 := Cslib.abs_negacyclicMul_le ha hb j
    simpa [Negacyclic.coeffs_mul] using h1
  have habc := Cslib.abs_negacyclicMul_le hab hc i
  simpa [Negacyclic.coeffs_mul] using habc

/-- Joint non-vacuity of `relinCombined_noise_bound` and `relinExtended_noise_bound` on
non-degenerate 3-input ciphertexts (`N = 4`, `P = 975529`, `Q = 50881`, `h = 3`, `Be = 2`),
proving that combined relinearization noise is `< 3` and extended relinearization noise is
`< 5` at every coefficient `i : Fin 4`. -/
theorem nonvacuity_relinCombined_and_relinExtended (i : Fin 4) :
    let toQ := negacyclicMapHom (Int.castRingHom ℚ)
    let P := concreteRnsP.modulus
    let Q := concreteRnsQ.modulus
    let errComb := toQ ((relinCombined P concreteCt3 concreteEk2).decrypt concreteSecret) -
      (∏ u : Fin 3, toQ ((concreteCt3 u).decrypt concreteSecret)) -
      (Q : ℚ) • (∑ t : Fin 2, toQ (pmN concreteCt3 ⟨t.val + 2, by omega⟩) * toQ (concreteWrap2 t))
    let errExt := toQ ((relinExtended P concreteCt3 concreteEk2).decrypt concreteSecret) -
      (∏ u : Fin 3, toQ ((concreteCt3 u).decrypt concreteSecret)) -
      (Q : ℚ) • (∑ t : Fin 2, toQ (pmN concreteCt3 ⟨t.val + 2, by omega⟩) * toQ (concreteWrap2 t))
    |errComb.coeffs i| < 3 ∧ |errExt.coeffs i| < 5 := by
  intro toQ P Q errComb errExt
  have hP : 0 < P := concreteRnsP.modulus_pos
  have hek : ∀ t : Fin 2, (concreteEk2 t).decrypt concreteSecret =
      (P : ℤ) • concreteSecret ^ (t.val + 2) + concreteErr2 t +
      ((P * Q : ℕ) : ℤ) • concreteWrap2 t := by
    intro t
    dsimp only [concreteEk2, P, Q]
    rw [Ciphertext.decrypt_mk]
    ring
  have hct_le : ∀ u : Fin 3, (∀ j : Fin 4, |(concreteCt3 u).c0.coeffs j| ≤ 3) ∧
      (∀ j : Fin 4, |(concreteCt3 u).c1.coeffs j| ≤ 3) := by
    intro u
    fin_cases u <;> constructor <;> intro j <;> fin_cases j <;>
      simp [concreteCt3, poly4]
  have hct3 : concreteCt3 = ![concreteCt3 0, concreteCt3 1, concreteCt3 2] := by
    funext u; fin_cases u <;> rfl
  have hd : ∀ t : Fin 2, ∀ j : Fin 4,
      |(pmN concreteCt3 ⟨t.val + 2, by omega⟩).coeffs j| ≤ (1296 : ℕ) := by
    intro t j
    rw [hct3, pmN_three_eq_pm3]
    fin_cases t
    · change |(pm3 (concreteCt3 0) (concreteCt3 1) (concreteCt3 2) 2).coeffs j| ≤ (1296 : ℤ)
      rw [pm3_two]
      simp only [Negacyclic.coeffs_add, Pi.add_apply]
      have h1 := abs_triple_mul_le (hct_le 0).2 (hct_le 1).2 (hct_le 2).1 j
      have h2 := abs_triple_mul_le (hct_le 0).2 (hct_le 1).1 (hct_le 2).2 j
      have h3 := abs_triple_mul_le (hct_le 0).1 (hct_le 1).2 (hct_le 2).2 j
      have ht1 := abs_add_le
        (((concreteCt3 0).c1 * (concreteCt3 1).c1 * (concreteCt3 2).c0).coeffs j +
          ((concreteCt3 0).c1 * (concreteCt3 1).c0 * (concreteCt3 2).c1).coeffs j)
        (((concreteCt3 0).c0 * (concreteCt3 1).c1 * (concreteCt3 2).c1).coeffs j)
      have ht2 := abs_add_le
        (((concreteCt3 0).c1 * (concreteCt3 1).c1 * (concreteCt3 2).c0).coeffs j)
        (((concreteCt3 0).c1 * (concreteCt3 1).c0 * (concreteCt3 2).c1).coeffs j)
      linarith
    · change |(pm3 (concreteCt3 0) (concreteCt3 1) (concreteCt3 2) 3).coeffs j| ≤ (1296 : ℤ)
      rw [pm3_three]
      have h1 := abs_triple_mul_le (hct_le 0).2 (hct_le 1).2 (hct_le 2).2 j
      linarith
  have he : ∀ t : Fin 2, ∀ j : Fin 4, |(concreteErr2 t).coeffs j| ≤ (2 : ℕ) := by
    intro t j
    fin_cases t <;> fin_cases j <;> simp [concreteErr2, poly4]
  have hs : ∑ j : Fin 4, |concreteSecret.coeffs j| ≤ (3 : ℕ) := by
    rw [Fin.sum_univ_four]
    simp [concreteSecret, poly4]
  have hcomb := relinCombined_noise_bound (N := 4) (n := 1) (P := P) (Q := Q)
    (Bd := 1296) (Be := 2) (h := 3) hP concreteCt3 concreteEk2 concreteSecret
    concreteErr2 concreteWrap2 hek hd he hs i
  have hext := relinExtended_noise_bound (N := 4) (n := 1) (P := P) (Q := Q)
    (Bd := 1296) (Be := 2) (h := 3) hP concreteCt3 concreteEk2 concreteSecret
    concreteErr2 concreteWrap2 hek hd he hs i
  have hPval : (P : ℚ) = 975529 := by
    have := concreteModuli_eq.2
    exact_mod_cast this
  constructor
  · refine lt_of_le_of_lt hcomb ?_
    rw [hPval]
    norm_num
  · refine lt_of_le_of_lt hext ?_
    rw [hPval]
    norm_num

/-- Joint non-vacuity of `EvalKeyRns.crt_decrypt_ofSecret` for both `t = 2` and `t = 3` on
`P = (89, 97, 113)`, `Q = (17, 41, 73)`, and non-zero secret, mask, and error polynomials. -/
theorem nonvacuity_evalKeyRns_crt_decrypt :
    let R := ZMod (concreteRnsP.modulus * concreteRnsQ.modulus)
    let toR := negacyclicMapHom (Int.castRingHom R)
    let s := toR concreteSecret
    let a := toR (concreteMask2 0)
    let e := toR (concreteErr2 0)
    ((EvalKeyRns.ofSecret concreteRnsP concreteRnsQ concretePQ_coprime 2 s a e).toCiphertext
        concretePQ_coprime).decrypt s = (concreteRnsP.modulus : R) • s ^ 2 + e ∧
    ((EvalKeyRns.ofSecret concreteRnsP concreteRnsQ concretePQ_coprime 3 s a e).toCiphertext
        concretePQ_coprime).decrypt s = (concreteRnsP.modulus : R) • s ^ 3 + e :=
  ⟨EvalKeyRns.crt_decrypt_ofSecret concreteRnsP concreteRnsQ concretePQ_coprime 2 _ _ _,
   EvalKeyRns.crt_decrypt_ofSecret concreteRnsP concreteRnsQ concretePQ_coprime 3 _ _ _⟩

/-- Joint non-vacuity of `improvedThreeInput_eq_priorThreeInput` on `concreteSysP`, `concreteSysQ`
(`K = 3`, `L = 1`, `L + 2 = 3`, `N = 4`) with non-zero NTT-domain inputs. -/
theorem nonvacuity_improvedThreeInput :
    let D : ∀ j : Fin 3, Fin 4 → ZMod (concreteRnsQ.q j) := fun j k ↦ (j.val + k.val + 1 : ℕ)
    let CtildeP : ∀ i : Fin 3, Fin 4 → ZMod (concreteRnsP.q i) :=
      fun i k ↦ (2 * i.val + k.val + 3 : ℕ)
    let CtildeQ : ∀ j : Fin 3, Fin 4 → ZMod (concreteRnsQ.q j) :=
      fun j k ↦ (3 * j.val + 2 * k.val + 5 : ℕ)
    let Q1 := concreteRnsQ.take 2 (Nat.le_succ 2)
    let sysQ1 := concreteSysQ.take 2 (Nat.le_succ 2)
    let cImp := improvedRelinCoeff concreteSysP concreteSysQ D CtildeP CtildeQ
    let rs1Imp : ∀ i : Fin 2, Negacyclic (ZMod (Q1.q i)) 4 := singleRescale concreteRnsQ cImp
    let rs2Imp := singleRescale Q1 rs1Imp
    let Cpri := priorRelinNtt concreteSysP concreteSysQ D CtildeP CtildeQ
    let rs1Pri : ∀ i : Fin 2, Fin 4 → ZMod (Q1.q i) := singleRescaleNtt concreteSysQ Cpri
    let rs2Pri := singleRescaleNtt sysQ1 rs1Pri
    sysQ1.ntt (0 : Fin 1).castSucc (rs2Imp 0) = rs2Pri 0 :=
  improvedThreeInput_eq_priorThreeInput (L := 1) concretePQ_coprime concreteSysP concreteSysQ
    _ _ _ 0

/-! ### Non-Vacuity Witnesses for `MultiRescaling` and `InputPartition` -/

/-- Joint non-vacuity of Algorithm 1 (`multiRsAlg_eq_iterRescaleNtt` and `multiRsAlg_rnsInt`) on
`concreteSysQ` (`L = 3`, `μ = 2`, `N = 4`, output channel `η = 0`, dropped modulus product
`41 · 73 = 2993`) for a concrete non-zero integer polynomial. -/
theorem nonvacuity_multiRsAlg :
    let p : Negacyclic ℤ 4 := poly4 10000 (-5000) 12345 777
    let A : ∀ j : Fin 3, Fin 4 → ZMod (concreteRnsQ.q j) :=
      fun j ↦ concreteSysQ.ntt j (rnsInt concreteRnsQ p j)
    droppedModulusProd concreteRnsQ 2 = 2993 ∧
    multiRsAlg concreteSysQ A 2 (by decide) 0 (by decide) =
      iterRescaleNtt concreteSysQ A 2 0 (by decide) ∧
    multiRsAlg concreteSysQ A 2 (by decide) 0 (by decide) =
      concreteSysQ.ntt 0 (rnsInt concreteRnsQ (polyEdiv p 2993) 0) := by
  have hdrop : droppedModulusProd concreteRnsQ 2 = 2993 := by
    rw [droppedModulusProd_succ concreteRnsQ (μ := 1) (by decide),
      droppedModulusProd_succ concreteRnsQ (μ := 0) (by decide),
      droppedModulusProd_zero concreteRnsQ]
    decide
  refine ⟨hdrop,
    multiRsAlg_eq_iterRescaleNtt concreteSysQ _ 2 (by decide) (by decide) 0 (by decide), ?_⟩
  rw [← hdrop]
  exact multiRsAlg_rnsInt concreteSysQ _ 2 (by decide) (by decide) 0 (by decide)

/-- Joint non-vacuity of Section 6 complexity theorems (`multiRs_complexity_tradeoff` at
`L = 24, μ = 3`, `improvedThreeInput_savings` at `L = 24, K = 3, logN = 16`, `main.tex:708`) and
both directions of `exists_depthOptimal_usesMultiRS_iff` (`n = 17` vs. `n = 16`). -/
theorem nonvacuity_complexity_and_partition :
    ((24 - 3 + 24) - (24 - 3 + 3) = 21 ∧
      proposedMultiRsConstMult 24 3 - baselineMultiRsConstMult 24 3 = 21) ∧
    ((priorThreeInputCost 24 3 16).totalINtt - (improvedThreeInputCost 24 3 16).totalINtt = 98 ∧
      (priorThreeInputCost 24 3 16).totalModMult -
        (improvedThreeInputCost 24 3 16).totalModMult = 96) ∧
    (∃ T : PartitionTree, T.IsDepthOptimal ∧ T.leafCount = 17 ∧ T.UsesMultiRS) ∧
    (¬ ∃ T : PartitionTree, T.IsDepthOptimal ∧ T.leafCount = 16 ∧ T.UsesMultiRS) := by
  have htr := multiRs_complexity_tradeoff 24 3 (by decide) (by decide)
  have h3 := improvedThreeInput_savings (L := 24) (K := 3) (logN := 16) (by decide) (by decide)
  have h17 : ¬ ∃ a : ℕ, 17 = 2 ^ a := by
    rintro ⟨a, ha⟩
    rcases a with _ | _ | _ | _ | _ | a
    · simp at ha
    · simp at ha
    · simp at ha
    · simp at ha
    · simp at ha
    · have hge : 2 ^ 5 ≤ 2 ^ (a + 5) := Nat.pow_le_pow_right two_pos (by omega)
      omega
  have h16 : ∃ a : ℕ, 16 = 2 ^ a := ⟨4, by decide⟩
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    (exists_depthOptimal_usesMultiRS_iff (n := 17) (by decide)).mpr h17, ?_⟩
  rw [exists_depthOptimal_usesMultiRS_iff (n := 16) (by decide)]
  exact not_not.mpr h16

end Papers.arxiv_2601_15401
