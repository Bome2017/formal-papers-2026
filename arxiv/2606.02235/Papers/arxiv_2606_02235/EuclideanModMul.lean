module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Schrottenloher, "Optimized Point
   Addition Circuits for Elliptic Curve Discrete Logarithms", arXiv:2606.02235,
   https://arxiv.org/abs/2606.02235. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02235.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Section 3: Modular In-Place Multiplication via Binary EEA (`arXiv:2606.02235`)

Formalizes Section 3 (`sec:modmul`, `main.tex:357-493`) of André Schrottenloher,
*Optimized Point Addition Circuits for Elliptic Curve Discrete Logarithms* (`arXiv:2606.02235`):

- **Algorithm 2 (`algo:ea`, `main.tex:372-393`)**: binary Euclidean algorithm producing a
  garbage bit-vector $\mathbf{g} \in (\{0,1\}^2)^L$, with oddness and GCD invariance, exact step
  reversibility, product-halving termination bound ($2^L > uv \implies (u_L, v_L) = (\gcd(u,v),0)$,
  in particular $L = 2n$ suffices for $n$-bit inputs), and validity of garbage pairs.
- **Figure 1 (`fig:compressor`, `main.tex:416-422`)**: explicit 6-qubit reversible quantum circuit
  (`Cslib.Quantum.GateCode`) using **5 Toffoli gates**, compressing all $3^3 = 27 < 2^5$ valid
  triples of garbage pairs $(b_0, b_0 \& b_1)$ into 5 bits with bit 5 cleared to `0`, plus
  lossless decompression and block-wise garbage compression ($6k \to 5k$ bits).
- **Algorithm 3 (`algo:dialog-reconstruction`, `main.tex:434-453`)**: Bézout reconstruction over
  reversed $\mathbf{g}$ modulo $q$, proving exact linearity, reversibility for odd $q$, forward
  multiplication $(y, 0) \mapsto (0, yx \bmod q)$, inverse modular division
  $(0, y) \mapsto (yx^{-1} \bmod q, 0)$, and exact characterization of the unique iteration
  $k = v_2(x)$ where the intermediate modular addition hits $r + (2s \bmod q) = q$
  (`main.tex:524`).
- **Algorithm 4 (`algo:ipmul`, `main.tex:470-483`) & Remark 1 (`main.tex:457-459`)**: three-stage
  reversible in-place modular multiplication $\ket{x}\ket{y} \mapsto \ket{x}\ket{yx \bmod q}$ and
  its exact inverse $\ket{x}\ket{y} \mapsto \ket{x}\ket{yx^{-1} \bmod q}$, cleanly restoring all
  ancillas and lifted to a unitary operator on register basis states.
- **Asymptotic iteration and space constants (`main.tex:167,240,400,404,424,490`)**:
  rigorous proofs of $\frac{1}{2}\cdot\frac{1}{2} + \frac{1}{2}\cdot\frac{1}{4} = \frac{3}{8}$,
  the iteration formula $\ell = 2n / (3 - \log_2 3)$, and tight rational intervals for
  $1.413$, $2.12$, $2.355$, $4.12$, and $4.355$.

## Main definitions

* `Papers.arxiv_2606_02235.eaStep`, `eaRun`, `eaStepInv`, `eaUnrun`: Algorithm 2 and its exact
  inverse.
* `Papers.arxiv_2606_02235.ValidGarbageTriple`, `compressorCodes`, `compressGarbage`,
  `decompressGarbage`: Figure 1 5-Toffoli quantum garbage compressor and block encoder.
* `Papers.arxiv_2606_02235.bezoutStep`, `bezoutReconstruction`, `bezoutStepInv`,
  `bezoutReconstructionInv`, `bezoutReconstructionPerm`: Algorithm 3 and its inverse.
* `Papers.arxiv_2606_02235.inPlaceModMul`, `inPlaceModDiv`, `inPlaceModMulPerm`,
  `inPlaceModMulUnitary`: Algorithm 4 and its unitary lifting.

## Main results

* `Papers.arxiv_2606_02235.eaRun_terminates_coprime`, `eaUnrun_eaRun`: convergence and
  exact reversibility of Algorithm 2.
* `Papers.arxiv_2606_02235.toffoliCount_compressorCodes`, `compressor_clears_last_bit`,
  `compressor_quantum_eval`: Figure 1 5-Toffoli compression and quantum circuit verification.
* `Papers.arxiv_2606_02235.bezoutReconstruction_eaRun`, `bezoutReconstruction_eq_mul`,
  `bezoutReconstructionInv_eq_div`: exactness of Algorithm 3 and its inverse.
* `Papers.arxiv_2606_02235.bezoutReconstruction_sum_eq_q_iff`: exact characterization of
  $r + (2s \bmod q) = q$ occurring uniquely at $k = v_2(x)$.
* `Papers.arxiv_2606_02235.inPlaceModMul_correct`, `inPlaceModDiv_correct`: correctness and
  clean ancilla uncomputation of Algorithm 4.
* `Papers.arxiv_2606_02235.ea_space_constants_bounds`: verified bounds for the asymptotic
  iteration and space constants.
-/

public section

namespace Papers.arxiv_2606_02235

open Cslib.Quantum
open Cslib.Quantum.GateCode

/-! ### Algorithm 2: Binary Euclidean Algorithm (`algo:ea`, `main.tex:372-393`) -/

/-- One iteration of Algorithm 2 (`algo:ea`, `main.tex:380-390`) on `(u, v)`, returning the
updated pair `(u', v')` together with the garbage bit-pair `(b₀, b₀ & b₁)`. -/
def eaStep (u v : ℕ) : (ℕ × ℕ) × (Bool × Bool) :=
  let b0 : Bool := decide (v % 2 = 1)
  let b1 : Bool := decide (u > v)
  let b01 : Bool := b0 && b1
  let u₁ : ℕ := if b01 then v else u
  let v₁ : ℕ := if b01 then u else v
  let v₂ : ℕ := if b0 then v₁ - u₁ else v₁
  ((u₁, v₂ / 2), (b0, b01))

/-- `L` iterations of Algorithm 2 (`algo:ea`, `main.tex:379-390`), returning the final `(u_L, v_L)`
and the length-`L` garbage bit-vector `g = [g₀, ..., g_{L-1}]`. -/
def eaRun : ℕ → ℕ → ℕ → (ℕ × ℕ) × List (Bool × Bool)
  | 0, u, v => ((u, v), [])
  | L + 1, u, v =>
    let res := eaStep u v
    let tail := eaRun L res.1.1 res.1.2
    (tail.1, res.2 :: tail.2)

/-- Exact inverse of one iteration of Algorithm 2 given the garbage pair `(b₀, b₀ & b₁)`. -/
def eaStepInv (b0 b01 : Bool) (u' v' : ℕ) : ℕ × ℕ :=
  let s := if b0 then 2 * v' + u' else 2 * v'
  if b01 then (s, u') else (u', s)

/-- Exact inverse of Algorithm 2 reconstructing `(u, v)` from `(u_L, v_L)` and garbage `g`. -/
def eaUnrun (g : List (Bool × Bool)) (u v : ℕ) : ℕ × ℕ :=
  g.foldr (fun p acc => eaStepInv p.1 p.2 acc.1 acc.2) (u, v)

/-- Validity predicate for a single garbage pair `(b₀, b₀ & b₁)`: `b₀ & b₁ = true → b₀ = true`. -/
def ValidGarbagePair (p : Bool × Bool) : Prop :=
  p.2 = true → p.1 = true

@[simp]
theorem eaRun_zero (u v : ℕ) : eaRun 0 u v = ((u, v), []) := by rfl

theorem eaRun_succ (L u v : ℕ) :
    eaRun (L + 1) u v =
      ((eaRun L (eaStep u v).1.1 (eaStep u v).1.2).1,
        (eaStep u v).2 :: (eaRun L (eaStep u v).1.1 (eaStep u v).1.2).2) := by rfl

/-- The garbage vector produced by `eaRun L u v` has length `L`. -/
theorem length_eaRun_snd (L u v : ℕ) : (eaRun L u v).2.length = L := by
  induction L generalizing u v with
  | zero => rfl
  | succ L ih =>
    rw [eaRun_succ, List.length_cons, ih]

/-- Every step of Algorithm 2 emits a valid garbage pair `(b₀, b₀ & b₁)` (`main.tex:416`). -/
theorem eaStep_valid_pair (u v : ℕ) : ValidGarbagePair (eaStep u v).2 := by
  simp only [eaStep, ValidGarbagePair, Bool.and_eq_true]
  exact fun h => h.1

/-- Every entry in the garbage vector of `eaRun` is a valid garbage pair. -/
theorem eaRun_valid_pairs (L u v : ℕ) :
    ∀ p ∈ (eaRun L u v).2, ValidGarbagePair p := by
  induction L generalizing u v with
  | zero => simp [eaRun]
  | succ L ih =>
    intro p hp
    rw [eaRun_succ, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact eaStep_valid_pair u v
    · exact ih _ _ p hp

/-- Algorithm 2 fixes `(u, 0)` and emits `(false, false)`. -/
@[simp]
theorem eaStep_zero (u : ℕ) : eaStep u 0 = ((u, 0), (false, false)) := by
  simp [eaStep]

/-- Running `eaRun` from `(u, 0)` stays at `(u, 0)` and emits `L` pairs `(false, false)`. -/
theorem eaRun_zero_right (L u : ℕ) :
    eaRun L u 0 = ((u, 0), List.replicate L (false, false)) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [eaRun_succ, eaStep_zero, ih]
    rfl

/-- Oddness of `u` is invariant under `eaStep`. -/
theorem eaStep_odd {u : ℕ} (hu : Odd u) (v : ℕ) : Odd (eaStep u v).1.1 := by
  unfold eaStep
  by_cases hv : v % 2 = 1
  · by_cases hgt : u > v
    · simp only [hv, decide_true, hgt, Bool.and_self, ↓reduceIte]
      exact Nat.odd_iff.mpr hv
    · simp only [hv, decide_true, hgt, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact hu
  · simp only [hv, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hu

/-- Oddness of `u` is invariant under `eaRun`. -/
theorem eaRun_odd (L : ℕ) {u : ℕ} (hu : Odd u) (v : ℕ) : Odd (eaRun L u v).1.1 := by
  induction L generalizing u v with
  | zero => exact hu
  | succ L ih =>
    rw [eaRun_succ]
    exact ih (eaStep_odd hu v) _

/-- `eaStep` preserves `Nat.gcd u v` whenever `Odd u`. -/
theorem eaStep_gcd {u : ℕ} (hu : Odd u) (v : ℕ) :
    Nat.gcd (eaStep u v).1.1 (eaStep u v).1.2 = Nat.gcd u v := by
  have hcop_two : ∀ {a : ℕ}, Odd a → ∀ b, Nat.gcd a (2 * b) = Nat.gcd a b := by
    intro a ha b
    have hcop : Nat.Coprime 2 a := by
      rw [Nat.coprime_two_left]
      exact ha
    rw [Nat.gcd_comm, hcop.gcd_mul_left_cancel b, Nat.gcd_comm]
  have hu1 : u % 2 = 1 := Nat.odd_iff.mp hu
  unfold eaStep
  by_cases hv : v % 2 = 1
  · by_cases hgt : u > v
    · have hvodd : Odd v := Nat.odd_iff.mpr hv
      have heven : 2 * ((u - v) / 2) = u - v := by omega
      simp only [hv, decide_true, hgt, Bool.and_self, ↓reduceIte]
      rw [← hcop_two hvodd, heven, Nat.gcd_sub_self_right (le_of_lt hgt), Nat.gcd_comm]
    · have heven : 2 * ((v - u) / 2) = v - u := by omega
      simp only [hv, decide_true, hgt, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [← hcop_two hu, heven, Nat.gcd_sub_self_right (not_lt.mp hgt)]
  · have heven : 2 * (v / 2) = v := by omega
    simp only [hv, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [← hcop_two hu, heven]

/-- `eaRun` preserves `Nat.gcd u v` whenever `Odd u`. -/
theorem eaRun_gcd (L : ℕ) {u : ℕ} (hu : Odd u) (v : ℕ) :
    Nat.gcd (eaRun L u v).1.1 (eaRun L u v).1.2 = Nat.gcd u v := by
  induction L generalizing u v with
  | zero => rfl
  | succ L ih =>
    rw [eaRun_succ, ih (eaStep_odd hu v), eaStep_gcd hu v]

/-- **Exact step reconstruction of Algorithm 2**: for any odd `u` and any `v`, `eaStepInv`
recovers `(u, v)` from `(u', v')` and the garbage pair `(b₀, b₀ & b₁)`. -/
theorem eaStep_reconstruct {u : ℕ} (hu : Odd u) (v : ℕ) :
    let res := eaStep u v
    eaStepInv res.2.1 res.2.2 res.1.1 res.1.2 = (u, v) := by
  have hu1 : u % 2 = 1 := Nat.odd_iff.mp hu
  simp only [eaStep, eaStepInv]
  by_cases hv : v % 2 = 1
  · by_cases hgt : u > v
    · simp only [hv, decide_true, hgt, Bool.and_self, ↓reduceIte, Prod.mk.injEq, and_true]
      omega
    · simp only [hv, decide_true, hgt, decide_false, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, Prod.mk.injEq, true_and]
      omega
  · simp only [hv, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Prod.mk.injEq, true_and]
    omega

/-- **Exact reversibility of Algorithm 2**: running `eaUnrun` on the final pair and garbage
bit-vector of `eaRun` recovers `(u, v)` identically whenever `Odd u`. -/
theorem eaUnrun_eaRun (L : ℕ) {u : ℕ} (hu : Odd u) (v : ℕ) :
    eaUnrun (eaRun L u v).2 (eaRun L u v).1.1 (eaRun L u v).1.2 = (u, v) := by
  induction L generalizing u v with
  | zero => rfl
  | succ L ih =>
    rw [eaRun_succ]
    simp only [eaUnrun, List.foldr_cons]
    have hrec := ih (eaStep_odd hu v) (eaStep u v).1.2
    rw [show (eaRun L (eaStep u v).1.1 (eaStep u v).1.2).2.foldr
        (fun p acc => eaStepInv p.1 p.2 acc.1 acc.2)
        ((eaRun L (eaStep u v).1.1 (eaStep u v).1.2).1.1,
          (eaRun L (eaStep u v).1.1 (eaStep u v).1.2).1.2) =
        ((eaStep u v).1.1, (eaStep u v).1.2) from hrec]
    exact eaStep_reconstruct hu v

/-- Every iteration of Algorithm 2 at least halves the product `u * v`. -/
theorem eaStep_prod_le (u v : ℕ) :
    2 * ((eaStep u v).1.1 * (eaStep u v).1.2) ≤ u * v := by
  unfold eaStep
  by_cases hv : v % 2 = 1
  · by_cases hgt : u > v
    · simp only [hv, decide_true, hgt, Bool.and_self, ↓reduceIte]
      have h1 : 2 * ((u - v) / 2) ≤ u := by omega
      calc 2 * (v * ((u - v) / 2)) = v * (2 * ((u - v) / 2)) := by ring
        _ ≤ v * u := Nat.mul_le_mul_left v h1
        _ = u * v := mul_comm v u
    · simp only [hv, decide_true, hgt, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have h1 : 2 * ((v - u) / 2) ≤ v := by omega
      calc 2 * (u * ((v - u) / 2)) = u * (2 * ((v - u) / 2)) := by ring
        _ ≤ u * v := Nat.mul_le_mul_left u h1
  · simp only [hv, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have h1 : 2 * (v / 2) ≤ v := by omega
    calc 2 * (u * (v / 2)) = u * (2 * (v / 2)) := by ring
      _ ≤ u * v := Nat.mul_le_mul_left u h1

/-- After `L` iterations of Algorithm 2, $2^L u_L v_L \le u v$. -/
theorem eaRun_prod_le (L u v : ℕ) :
    2 ^ L * ((eaRun L u v).1.1 * (eaRun L u v).1.2) ≤ u * v := by
  induction L generalizing u v with
  | zero => simp [eaRun]
  | succ L ih =>
    rw [eaRun_succ, pow_succ, mul_assoc]
    calc 2 ^ L * (2 * ((eaRun L (eaStep u v).1.1 (eaStep u v).1.2).1.1 *
            (eaRun L (eaStep u v).1.1 (eaStep u v).1.2).1.2))
        = 2 * (2 ^ L * ((eaRun L (eaStep u v).1.1 (eaStep u v).1.2).1.1 *
            (eaRun L (eaStep u v).1.1 (eaStep u v).1.2).1.2)) := by ring
      _ ≤ 2 * ((eaStep u v).1.1 * (eaStep u v).1.2) := Nat.mul_le_mul_left 2 (ih _ _)
      _ ≤ u * v := eaStep_prod_le u v

/-- **Termination of Algorithm 2**: whenever `Odd u` and $u v < 2^L$, Algorithm 2 terminates at
$(\gcd(u, v), 0)$. -/
theorem eaRun_terminates (L : ℕ) {u : ℕ} (hu : Odd u) (v : ℕ) (hL : u * v < 2 ^ L) :
    (eaRun L u v).1 = (Nat.gcd u v, 0) := by
  have hprod := eaRun_prod_le L u v
  have hzero : (eaRun L u v).1.1 * (eaRun L u v).1.2 = 0 := by
    by_contra hne
    have hpos : 1 ≤ (eaRun L u v).1.1 * (eaRun L u v).1.2 := Nat.one_le_iff_ne_zero.mpr hne
    have hge : 2 ^ L ≤ 2 ^ L * ((eaRun L u v).1.1 * (eaRun L u v).1.2) :=
      Nat.le_mul_of_pos_right _ hpos
    omega
  have hu_pos : (eaRun L u v).1.1 ≠ 0 := by
    intro h0
    have hodd := eaRun_odd L hu v
    rw [h0] at hodd
    exact Nat.not_odd_zero hodd
  have hv0 : (eaRun L u v).1.2 = 0 := (Nat.mul_eq_zero.mp hzero).resolve_left hu_pos
  have hgcd := eaRun_gcd L hu v
  rw [hv0, Nat.gcd_zero_right] at hgcd
  exact Prod.ext hgcd hv0

/-- **Coprime termination (`main.tex:391`)**: if `Odd q`, `Nat.gcd q x = 1`, and `q * x < 2 ^ L`,
then Algorithm 2 terminates at `(1, 0)`. -/
theorem eaRun_terminates_coprime (L : ℕ) {q x : ℕ} (hq : Odd q) (hcop : Nat.gcd q x = 1)
    (hL : q * x < 2 ^ L) :
    (eaRun L q x).1 = (1, 0) := by
  rw [eaRun_terminates L hq x hL, hcop]

/-- **$2n$-iteration worst-case termination bound**: for $n$-bit inputs $q, x < 2^n$ with `Odd q`
and $\gcd(q, x) = 1$, $L \ge 2n$ iterations always reach $(1, 0)$. -/
theorem eaRun_terminates_bitLength {n L q x : ℕ} (hq : Odd q) (hcop : Nat.gcd q x = 1)
    (hqn : q < 2 ^ n) (hxn : x < 2 ^ n) (hL : 2 * n ≤ L) :
    (eaRun L q x).1 = (1, 0) := by
  apply eaRun_terminates_coprime L hq hcop
  calc q * x < 2 ^ n * 2 ^ n := Nat.mul_lt_mul'' hqn hxn
    _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
    _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL

/-! ### Figure 1: 5-Toffoli Garbage Compression Circuit (`fig:compressor`, `main.tex:416-422`) -/

/-- Valid 6-bit input to the 3-pair garbage compressor: three pairs `(a₀, b₀), (a₁, b₁), (a₂, b₂)`
with each pair in `{(0, 0), (1, 0), (1, 1)}` (`main.tex:416`). -/
def ValidGarbageTriple (x : Fin 6 → Bool) : Prop :=
  (x 1 = true → x 0 = true) ∧ (x 3 = true → x 2 = true) ∧ (x 5 = true → x 4 = true)

instance instDecidablePredValidGarbageTriple : DecidablePred ValidGarbageTriple :=
  fun x => inferInstanceAs (Decidable
    ((x 1 = true → x 0 = true) ∧ (x 3 = true → x 2 = true) ∧ (x 5 = true → x 4 = true)))

/-- There are exactly $3^3 = 27 < 2^5$ valid 3-pair garbage inputs (`main.tex:416`). -/
theorem card_validGarbageTriple :
    (Finset.univ.filter ValidGarbageTriple).card = 27 := by
  let S : Finset (Bool × Bool) := {(false, false), (true, false), (true, true)}
  have hS : S.card = 3 := by decide
  let e : (Fin 6 → Bool) ≃ (Bool × Bool) × (Bool × Bool) × (Bool × Bool) :=
    { toFun := fun x => ((x 0, x 1), (x 2, x 3), (x 4, x 5))
      invFun := fun p => ![p.1.1, p.1.2, p.2.1.1, p.2.1.2, p.2.2.1, p.2.2.2]
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have hbij : (Finset.univ.filter ValidGarbageTriple).card = (S ×ˢ (S ×ˢ S)).card := by
    refine Finset.card_bij (fun x _ => e x) (fun x hx => ?_) (fun x _ y _ h => e.injective h) ?_
    · rw [Finset.mem_filter] at hx
      rcases hx.2 with ⟨h0, h1, h2⟩
      simp only [Finset.mem_product, S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, e,
        Equiv.coe_fn_mk]
      refine ⟨?_, ?_, ?_⟩
      · cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp_all
      · cases hx2 : x 2 <;> cases hx3 : x 3 <;> simp_all
      · cases hx4 : x 4 <;> cases hx5 : x 5 <;> simp_all
    · intro p hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_product, S, Finset.mem_insert, Finset.mem_singleton] at hp
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases p with ⟨p0, p1, p2⟩
      rcases hp with ⟨hp0, hp1, hp2⟩
      have hpair : ∀ q : Bool × Bool,
          q = (false, false) ∨ q = (true, false) ∨ q = (true, true) →
          (q.2 = true → q.1 = true) := by
        rintro q (rfl | rfl | rfl) <;> simp
      exact ⟨hpair p0 hp0, hpair p1 hp1, hpair p2 hp2⟩
  rw [hbij, Finset.card_product, Finset.card_product, hS]

/-- Explicit 6-qubit reversible quantum compression circuit (`Cslib.Quantum.GateCode`) mapping
all 27 valid triples `(a₀, b₀, a₁, b₁, a₂, b₂)` injectively into 5 bits (clearing qubit 5 to
`false`) using **5 Toffoli gates** (`fig:compressor`, `main.tex:416-422`). -/
def compressorCodes : List GateCode :=
  [ (false, 4, [1]),      -- CX(b₀ → a₂)
    (false, 1, [5, 4]),   -- Toffoli 1: CCX(b₂, a₂ → b₀)
    (false, 0, [5]),      -- CX(b₂ → a₀)
    (false, 0, []),       -- X(a₀)
    (false, 5, [0, 1]),   -- Toffoli 2: CCX(¬a₀, b₀ → b₂)
    (false, 0, []),       -- X(a₀)
    (false, 0, [2]),      -- CX(a₁ → a₀)
    (false, 1, [3]),      -- CX(b₁ → b₀)
    (false, 0, []),       -- X(a₀)
    (false, 2, [5, 0]),   -- Toffoli 3: CCX(b₂, ¬a₀ → a₁)
    (false, 0, []),       -- X(a₀)
    (false, 3, [5, 1]),   -- Toffoli 4: CCX(b₂, b₀ → b₁)
    (false, 2, []),       -- X(a₁)
    (false, 5, [2, 3]),   -- Toffoli 5: CCX(¬a₁, b₁ → b₂)
    (false, 2, []) ]      -- X(a₁)

/-- `compressorCodes` is a well-formed 6-qubit classical quantum circuit. -/
theorem isClassical_compressorCodes : IsClassical 6 compressorCodes := by
  intro g hg
  simp only [compressorCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> exact ⟨rfl, by decide⟩

/-- **Toffoli count of Figure 1 (`main.tex:416`)**: `compressorCodes` uses exactly 5 Toffoli
gates. -/
theorem toffoliCount_compressorCodes : toffoliCount compressorCodes = 5 := by
  simp [compressorCodes]

private def pack6 (v : Bool × Bool × Bool × Bool × Bool × Bool) : Fin 6 → Bool
  | ⟨0, _⟩ => v.1
  | ⟨1, _⟩ => v.2.1
  | ⟨2, _⟩ => v.2.2.1
  | ⟨3, _⟩ => v.2.2.2.1
  | ⟨4, _⟩ => v.2.2.2.2.1
  | ⟨5, _⟩ => v.2.2.2.2.2

private def step6 (g : GateCode) (v : Bool × Bool × Bool × Bool × Bool × Bool) :
    Bool × Bool × Bool × Bool × Bool × Bool :=
  let s := classicalStep g (pack6 v)
  (s 0, s 1, s 2, s 3, s 4, s 5)

private lemma classicalStep_pack6 (g : GateCode) (v : Bool × Bool × Bool × Bool × Bool × Bool) :
    classicalStep g (pack6 v) = pack6 (step6 g v) := by
  funext i
  fin_cases i <;> rfl

private lemma classicalRun_pack6 (cs : List GateCode)
    (v : Bool × Bool × Bool × Bool × Bool × Bool) :
    classicalRun cs (pack6 v) = pack6 (cs.foldl (fun acc g => step6 g acc) v) := by
  induction cs generalizing v with
  | nil => rfl
  | cons g gs ih =>
    rw [classicalRun_cons, classicalStep_pack6, List.foldl_cons, ih]

private lemma compressor_fold6_last (a0 b0 a1 b1 a2 b2 : Bool)
    (h0 : b0 = true → a0 = true) (h1 : b1 = true → a1 = true) (h2 : b2 = true → a2 = true) :
    (compressorCodes.foldl (fun acc g => step6 g acc) (a0, b0, a1, b1, a2, b2)).2.2.2.2.2 =
      false := by
  cases a0 <;> cases b0 <;> cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;>
    first
    | (exfalso; exact Bool.false_ne_true (h0 rfl))
    | (exfalso; exact Bool.false_ne_true (h1 rfl))
    | (exfalso; exact Bool.false_ne_true (h2 rfl))
    | rfl

/-- **Compression correctness (`fig:compressor`, `main.tex:416-422`)**: on every valid 6-bit
input (3 pairs from `{(0,0), (1,0), (1,1)}`), `compressorCodes` clears bit 5 to `false`. -/
theorem compressor_clears_last_bit (x : Fin 6 → Bool) (hx : ValidGarbageTriple x) :
    classicalRun compressorCodes x 5 = false := by
  have hx_eq : x = pack6 (x 0, x 1, x 2, x 3, x 4, x 5) := by
    funext i
    fin_cases i <;> rfl
  rw [hx_eq, classicalRun_pack6]
  exact compressor_fold6_last (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) hx.1 hx.2.1 hx.2.2

/-- **Lossless decompression of Figure 1**: running the reversed circuit `compressorCodes.reverse`
recovers the original 6-bit triple identically on every input. -/
theorem compressor_unrun (x : Fin 6 → Bool) :
    classicalRun compressorCodes.reverse (classicalRun compressorCodes x) = x := by
  rw [classicalRun_reverse_eq_classicalUnrun,
    classicalUnrun_classicalRun isClassical_compressorCodes]

/-- **Quantum circuit semantics of Figure 1**: on `Cslib.Quantum.Qubits 6`, evaluating the
compiled circuit `Circuit.ofCodes 6 compressorCodes` on basis state `|x⟩` produces
`|classicalRun compressorCodes x⟩`. -/
theorem compressor_quantum_eval (x : Fin 6 → Bool) :
    Circuit.eval (Circuit.ofCodes 6 compressorCodes) (ket x) =
      ket (classicalRun compressorCodes x) :=
  Circuit.eval_ofCodes_ket isClassical_compressorCodes x

/-- Pack three garbage pairs `(p₀, p₁, p₂)` into a 6-bit vector. -/
def packGarbageTriple (p₀ p₁ p₂ : Bool × Bool) : Fin 6 → Bool
  | ⟨0, _⟩ => p₀.1
  | ⟨1, _⟩ => p₀.2
  | ⟨2, _⟩ => p₁.1
  | ⟨3, _⟩ => p₁.2
  | ⟨4, _⟩ => p₂.1
  | ⟨5, _⟩ => p₂.2

/-- Unpack a 6-bit vector into three garbage pairs. -/
def unpackGarbageTriple (x : Fin 6 → Bool) : (Bool × Bool) × (Bool × Bool) × (Bool × Bool) :=
  ((x 0, x 1), (x 2, x 3), (x 4, x 5))

/-- Compress a single triple of valid garbage pairs into 5 bits (`Fin 5 → Bool`). -/
def compressTriple (p₀ p₁ p₂ : Bool × Bool) : Fin 5 → Bool :=
  fun i => classicalRun compressorCodes (packGarbageTriple p₀ p₁ p₂) i.castSucc

/-- Decompress 5 bits back into three garbage pairs by appending `false` in bit 5 and running
`compressorCodes.reverse`. -/
def decompressTriple (y : Fin 5 → Bool) : (Bool × Bool) × (Bool × Bool) × (Bool × Bool) :=
  let ext : Fin 6 → Bool := fun i =>
    if h : i.val < 5 then y ⟨i.val, h⟩ else false
  unpackGarbageTriple (classicalRun compressorCodes.reverse ext)

/-- Lossless 6-to-5-bit compression round-trip on every triple of valid garbage pairs. -/
theorem decompressTriple_compressTriple {p₀ p₁ p₂ : Bool × Bool}
    (h₀ : ValidGarbagePair p₀) (h₁ : ValidGarbagePair p₁) (h₂ : ValidGarbagePair p₂) :
    decompressTriple (compressTriple p₀ p₁ p₂) = (p₀, p₁, p₂) := by
  have hvalid : ValidGarbageTriple (packGarbageTriple p₀ p₁ p₂) := ⟨h₀, h₁, h₂⟩
  have hlast := compressor_clears_last_bit _ hvalid
  have hext :
      (fun i : Fin 6 =>
        if h : i.val < 5 then compressTriple p₀ p₁ p₂ ⟨i.val, h⟩ else false) =
      classicalRun compressorCodes (packGarbageTriple p₀ p₁ p₂) := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simpa using hlast.symm
  unfold decompressTriple
  dsimp only
  rw [hext, compressor_unrun]
  rfl

/-- Compress a garbage list in blocks of 3 pairs (`3k` pairs = `6k` bits) into `5k` bits
(`main.tex:424`). -/
def compressGarbage : List (Bool × Bool) → List Bool
  | p₀ :: p₁ :: p₂ :: rest =>
    (List.ofFn (compressTriple p₀ p₁ p₂)) ++ compressGarbage rest
  | _ => []

/-- Decompress a list of `5k` compressed garbage bits back into `3k` garbage pairs. -/
def decompressGarbage : List Bool → List (Bool × Bool)
  | b₀ :: b₁ :: b₂ :: b₃ :: b₄ :: rest =>
    let y : Fin 5 → Bool := ![b₀, b₁, b₂, b₃, b₄]
    let (p₀, p₁, p₂) := decompressTriple y
    p₀ :: p₁ :: p₂ :: decompressGarbage rest
  | _ => []

/-- Compressing `3k` garbage pairs produces exactly `5k` bits (`5/3` bits per iteration,
`main.tex:424`). -/
theorem length_compressGarbage {g : List (Bool × Bool)} (h3 : 3 ∣ g.length) :
    (compressGarbage g).length * 3 = g.length * 5 := by
  match g with
  | [] => simp [compressGarbage]
  | [_] => simp at h3
  | [_, _] => simp at h3
  | p₀ :: p₁ :: p₂ :: rest =>
    have hrest : 3 ∣ rest.length := by
      simp only [List.length_cons] at h3
      omega
    have ih := length_compressGarbage hrest
    simp only [compressGarbage, List.length_append, List.length_ofFn, List.length_cons]
    omega

/-- Block-wise garbage compression is lossless on every valid garbage vector whose length is a
multiple of 3. -/
theorem decompressGarbage_compressGarbage {g : List (Bool × Bool)}
    (h3 : 3 ∣ g.length) (hvalid : ∀ p ∈ g, ValidGarbagePair p) :
    decompressGarbage (compressGarbage g) = g := by
  match g with
  | [] => rfl
  | [_] => simp at h3
  | [_, _] => simp at h3
  | p₀ :: p₁ :: p₂ :: rest =>
    have hrest : 3 ∣ rest.length := by
      simp only [List.length_cons] at h3
      omega
    have h0 : ValidGarbagePair p₀ := hvalid p₀ (by simp)
    have h1 : ValidGarbagePair p₁ := hvalid p₁ (by simp)
    have h2 : ValidGarbagePair p₂ := hvalid p₂ (by simp)
    have hvr : ∀ p ∈ rest, ValidGarbagePair p := fun p hp => hvalid p (by simp [hp])
    have ih := decompressGarbage_compressGarbage hrest hvr
    simp only [compressGarbage, List.ofFn_succ, List.ofFn_zero, List.cons_append,
      List.nil_append, decompressGarbage]
    have hvec' :
        ![compressTriple p₀ p₁ p₂ 0, compressTriple p₀ p₁ p₂ (Fin.succ 0),
          compressTriple p₀ p₁ p₂ (Fin.succ (Fin.succ 0)),
          compressTriple p₀ p₁ p₂ (Fin.succ (Fin.succ (Fin.succ 0))),
          compressTriple p₀ p₁ p₂ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))] =
          compressTriple p₀ p₁ p₂ := by
      funext i
      fin_cases i <;> rfl
    rw [hvec', decompressTriple_compressTriple h0 h1 h2, ih]

/-! ### Algorithm 3: Bézout Reconstruction (`algo:dialog-reconstruction`, `main.tex:434-453`) -/

/-- One iteration of Algorithm 3 (`algo:dialog-reconstruction`, `main.tex:444-450`) modulo `q`
controlled by garbage pair `(b₀, b₀ & b₁)`. -/
def bezoutStep (q : ℕ) (b0 b01 : Bool) (r s : ZMod q) : ZMod q × ZMod q :=
  let s₁ := 2 * s
  let s₂ := if b0 then s₁ + r else s₁
  if b01 then (s₂, r) else (r, s₂)

/-- Algorithm 3 (`algo:dialog-reconstruction`, `main.tex:442-451`): iterates `bezoutStep q` over
the garbage bit-vector `g` in **reversed** order. -/
def bezoutReconstruction (q : ℕ) (g : List (Bool × Bool)) (r s : ZMod q) : ZMod q × ZMod q :=
  g.reverse.foldl (fun acc p => bezoutStep q p.1 p.2 acc.1 acc.2) (r, s)

/-- Explicit multiplicative inverse `(q + 1) / 2` of `2` in `ZMod q` for odd `q`. -/
def invTwo (q : ℕ) : ZMod q :=
  (((q + 1) / 2 : ℕ) : ZMod q)

/-- For odd `q`, `2 * invTwo q = 1` in `ZMod q`. -/
theorem two_mul_invTwo {q : ℕ} (hq : Odd q) : (2 : ZMod q) * invTwo q = 1 := by
  rw [invTwo]
  have h2 : 2 * ((q + 1) / 2) = q + 1 := by
    rcases hq with ⟨k, rfl⟩
    omega
  have hcast : ((2 * ((q + 1) / 2) : ℕ) : ZMod q) = ((q + 1 : ℕ) : ZMod q) := by rw [h2]
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, ZMod.natCast_self, Nat.cast_one,
    zero_add] using hcast

/-- For odd `q`, `invTwo q * 2 = 1` in `ZMod q`. -/
theorem invTwo_mul_two {q : ℕ} (hq : Odd q) : invTwo q * (2 : ZMod q) = 1 := by
  rw [mul_comm, two_mul_invTwo hq]

/-- Exact inverse of one step of Algorithm 3 modulo an odd integer `q`. -/
def bezoutStepInv (q : ℕ) (b0 b01 : Bool) (r s : ZMod q) : ZMod q × ZMod q :=
  let r₁ := if b01 then s else r
  let s₁ := if b01 then r else s
  let s₂ := if b0 then s₁ - r₁ else s₁
  (r₁, invTwo q * s₂)

/-- Exact inverse of Algorithm 3, scanning `g` in forward order with `bezoutStepInv`. -/
def bezoutReconstructionInv (q : ℕ) (g : List (Bool × Bool)) (r s : ZMod q) : ZMod q × ZMod q :=
  g.foldl (fun acc p => bezoutStepInv q p.1 p.2 acc.1 acc.2) (r, s)

/-- `bezoutStepInv` is a left inverse of `bezoutStep` for odd `q`. -/
theorem bezoutStepInv_bezoutStep {q : ℕ} (hq : Odd q) (b0 b01 : Bool) (r s : ZMod q) :
    let p := bezoutStep q b0 b01 r s
    bezoutStepInv q b0 b01 p.1 p.2 = (r, s) := by
  cases b0 <;> cases b01 <;>
    simp only [bezoutStep, bezoutStepInv, ↓reduceIte, Bool.false_eq_true, add_sub_cancel_right,
      Prod.mk.injEq, true_and]
  · rw [← mul_assoc, invTwo_mul_two hq, one_mul]
  · rw [← mul_assoc, invTwo_mul_two hq, one_mul]
  · rw [← mul_assoc, invTwo_mul_two hq, one_mul]
  · rw [← mul_assoc, invTwo_mul_two hq, one_mul]

/-- `bezoutStepInv` is a right inverse of `bezoutStep` for odd `q`. -/
theorem bezoutStep_bezoutStepInv {q : ℕ} (hq : Odd q) (b0 b01 : Bool) (r s : ZMod q) :
    let p := bezoutStepInv q b0 b01 r s
    bezoutStep q b0 b01 p.1 p.2 = (r, s) := by
  cases b0 <;> cases b01 <;>
    simp only [bezoutStep, bezoutStepInv, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq,
      true_and, and_true]
  · rw [← mul_assoc, two_mul_invTwo hq, one_mul]
  · rw [← mul_assoc, two_mul_invTwo hq, one_mul]
  · rw [← mul_assoc, two_mul_invTwo hq, one_mul, sub_add_cancel]
  · rw [← mul_assoc, two_mul_invTwo hq, one_mul, sub_add_cancel]

/-- `bezoutReconstruction` rewritten as a right fold over `g`. -/
theorem bezoutReconstruction_eq_foldr (q : ℕ) (g : List (Bool × Bool)) (r s : ZMod q) :
    bezoutReconstruction q g r s =
      g.foldr (fun p acc => bezoutStep q p.1 p.2 acc.1 acc.2) (r, s) := by
  rw [bezoutReconstruction, List.foldl_reverse]

/-- `bezoutReconstructionInv` is a left inverse of `bezoutReconstruction` for odd `q`. -/
theorem bezoutReconstructionInv_bezoutReconstruction {q : ℕ} (hq : Odd q)
    (g : List (Bool × Bool)) (r s : ZMod q) :
    let p := bezoutReconstruction q g r s
    bezoutReconstructionInv q g p.1 p.2 = (r, s) := by
  induction g generalizing r s with
  | nil => rfl
  | cons hd tl ih =>
    dsimp only
    rw [bezoutReconstruction_eq_foldr, List.foldr_cons]
    unfold bezoutReconstructionInv
    rw [List.foldl_cons]
    have hstep := bezoutStepInv_bezoutStep hq hd.1 hd.2
      (tl.foldr (fun p acc => bezoutStep q p.1 p.2 acc.1 acc.2) (r, s)).1
      (tl.foldr (fun p acc => bezoutStep q p.1 p.2 acc.1 acc.2) (r, s)).2
    rw [hstep]
    simpa only [bezoutReconstruction_eq_foldr, bezoutReconstructionInv] using ih r s

/-- `bezoutReconstructionInv` is a right inverse of `bezoutReconstruction` for odd `q`. -/
theorem bezoutReconstruction_bezoutReconstructionInv {q : ℕ} (hq : Odd q)
    (g : List (Bool × Bool)) (r s : ZMod q) :
    let p := bezoutReconstructionInv q g r s
    bezoutReconstruction q g p.1 p.2 = (r, s) := by
  induction g generalizing r s with
  | nil => rfl
  | cons hd tl ih =>
    dsimp only
    rw [bezoutReconstruction_eq_foldr, List.foldr_cons]
    unfold bezoutReconstructionInv
    rw [List.foldl_cons]
    have htl := ih (bezoutStepInv q hd.1 hd.2 r s).1 (bezoutStepInv q hd.1 hd.2 r s).2
    dsimp only at htl
    rw [bezoutReconstruction_eq_foldr] at htl
    unfold bezoutReconstructionInv at htl
    rw [htl]
    exact bezoutStep_bezoutStepInv hq hd.1 hd.2 r s

/-- Algorithm 3 as a genuine bijection `Equiv.Perm (ZMod q × ZMod q)` for any odd modulus `q`. -/
def bezoutReconstructionPerm (q : ℕ) (hq : Odd q) (g : List (Bool × Bool)) :
    Equiv.Perm (ZMod q × ZMod q) where
  toFun p := bezoutReconstruction q g p.1 p.2
  invFun p := bezoutReconstructionInv q g p.1 p.2
  left_inv p := bezoutReconstructionInv_bezoutReconstruction hq g p.1 p.2
  right_inv p := bezoutReconstruction_bezoutReconstructionInv hq g p.1 p.2

/-- **Linearity of Algorithm 3 (`main.tex:431`)**: scaling the input `(r, s)` by `y : ZMod q`
scales the output by `y`. -/
theorem bezoutReconstruction_smul (q : ℕ) (g : List (Bool × Bool)) (y r s : ZMod q) :
    let p := bezoutReconstruction q g r s
    bezoutReconstruction q g (y * r) (y * s) = (y * p.1, y * p.2) := by
  induction g with
  | nil => rfl
  | cons hd tl ih =>
    dsimp only at ih ⊢
    rw [bezoutReconstruction_eq_foldr, List.foldr_cons, bezoutReconstruction_eq_foldr,
      List.foldr_cons]
    rw [bezoutReconstruction_eq_foldr, bezoutReconstruction_eq_foldr] at ih
    rw [ih]
    rcases hd with ⟨b0, b01⟩
    cases b0 <;> cases b01 <;> simp [bezoutStep] <;> ring

/-- One step of Algorithm 3 inverts one step of Algorithm 2 on scaled `ZMod q` coordinates. -/
theorem bezoutStep_eaStep (q : ℕ) {u : ℕ} (hu : Odd u) (v : ℕ) (y : ZMod q) :
    let res := eaStep u v
    bezoutStep q res.2.1 res.2.2 (y * (res.1.1 : ZMod q)) (y * (res.1.2 : ZMod q)) =
      (y * (u : ZMod q), y * (v : ZMod q)) := by
  have hrec := eaStep_reconstruct hu v
  rcases hstep : eaStep u v with ⟨⟨u', v'⟩, ⟨b0, b01⟩⟩
  rw [hstep] at hrec
  dsimp only
  simp only [eaStepInv] at hrec
  cases b0 <;> cases b01 <;> simp only [↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at hrec
  · rcases hrec with ⟨rfl, rfl⟩
    simp only [bezoutStep, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat,
      Prod.mk.injEq, true_and]
    ring
  · rcases hrec with ⟨rfl, rfl⟩
    simp only [bezoutStep, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat,
      Prod.mk.injEq, and_true]
    ring
  · rcases hrec with ⟨rfl, rfl⟩
    simp only [bezoutStep, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Prod.mk.injEq, true_and]
    ring
  · rcases hrec with ⟨rfl, rfl⟩
    simp only [bezoutStep, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Prod.mk.injEq, and_true]
    ring

/-- **Fundamental correspondence between Algorithm 2 and Algorithm 3 (`main.tex:455`)**:
for any odd `u`, any `v`, any modulus `q`, and any `y : ZMod q`, running Algorithm 3 over the
garbage vector of `eaRun L u v` starting from `(y * u_L, y * v_L)` produces `(y * u, y * v)`
in `ZMod q`. -/
theorem bezoutReconstruction_eaRun (q L : ℕ) {u : ℕ} (hu : Odd u) (v : ℕ) (y : ZMod q) :
    let res := eaRun L u v
    bezoutReconstruction q res.2 (y * (res.1.1 : ZMod q)) (y * (res.1.2 : ZMod q)) =
      (y * (u : ZMod q), y * (v : ZMod q)) := by
  induction L generalizing u v with
  | zero => simp [eaRun, bezoutReconstruction]
  | succ L ih =>
    dsimp only
    rw [eaRun_succ, bezoutReconstruction_eq_foldr, List.foldr_cons]
    have htl := ih (eaStep_odd hu v) (eaStep u v).1.2
    dsimp only at htl
    rw [bezoutReconstruction_eq_foldr] at htl
    rw [htl]
    exact bezoutStep_eaStep q hu v y

/-- **Algorithm 3 computes modular multiplication (`main.tex:455`)**: if Algorithm 2 on `(q, x)`
terminates at `(1, 0)` (in particular whenever `Odd q`, `Nat.gcd q x = 1`, and `q * x < 2 ^ L`),
then Algorithm 3 on `(y, 0)` outputs `(0, y * x)` in `ZMod q`. -/
theorem bezoutReconstruction_eq_mul {q L x : ℕ} (hq : Odd q) (hcop : Nat.gcd q x = 1)
    (hL : q * x < 2 ^ L) (y : ZMod q) :
    bezoutReconstruction q (eaRun L q x).2 y 0 = (0, y * (x : ZMod q)) := by
  have hterm := eaRun_terminates_coprime L hq hcop hL
  have hmain := bezoutReconstruction_eaRun q L hq x y
  dsimp only at hmain
  rw [hterm] at hmain
  simpa only [Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, ZMod.natCast_self] using hmain

/-- **Inverse of Algorithm 3 computes modular division (`main.tex:429-431,455`)**:
for an odd prime `q`, `0 < x < q`, and `q * x < 2 ^ L`, `bezoutReconstructionInv` maps `(0, y)`
to `(y * x⁻¹, 0)` in `ZMod q`. -/
theorem bezoutReconstructionInv_eq_div {q L x : ℕ} [Fact q.Prime] (hq : Odd q)
    (hx0 : 0 < x) (hxq : x < q) (hL : q * x < 2 ^ L) (y : ZMod q) :
    bezoutReconstructionInv q (eaRun L q x).2 0 y = (y * (x : ZMod q)⁻¹, 0) := by
  have hcop : Nat.gcd q x = 1 :=
    (Fact.out : q.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hx0 hxq)
  have hxne : (x : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ x := (ZMod.natCast_eq_zero_iff x q).mp h0
    exact Nat.not_dvd_of_pos_of_lt hx0 hxq hdvd
  have hmul := bezoutReconstruction_eq_mul hq hcop hL (y * (x : ZMod q)⁻¹)
  rw [mul_assoc, inv_mul_cancel₀ hxne, mul_one] at hmul
  have hinv := bezoutReconstructionInv_bezoutReconstruction hq (eaRun L q x).2
    (y * (x : ZMod q)⁻¹) 0
  dsimp only at hinv
  rw [hmul] at hinv
  exact hinv

/-! ### Exact location of `r + (2s mod q) = q` in Algorithm 3 (`main.tex:524`) -/

private lemma eaRun_drop_eq (L k u v : ℕ) (hk : k ≤ L) :
    (eaRun L u v).2.drop k = (eaRun (L - k) (eaRun k u v).1.1 (eaRun k u v).1.2).2 ∧
    (eaRun L u v).1 = (eaRun (L - k) (eaRun k u v).1.1 (eaRun k u v).1.2).1 := by
  induction k generalizing L u v with
  | zero => simp [eaRun]
  | succ k ih =>
    cases L with
    | zero => omega
    | succ L =>
      have hk' : k ≤ L := Nat.le_of_succ_le_succ hk
      simp only [eaRun_succ, List.drop_succ_cons, Nat.succ_sub_succ_eq_sub]
      exact ih L (eaStep u v).1.1 (eaStep u v).1.2 hk'

private lemma eaRun_getElem_eq (L k u v : ℕ) (hk : k < L) :
    (eaRun L u v).2[k]'(by rw [length_eaRun_snd]; exact hk) =
      (eaStep (eaRun k u v).1.1 (eaRun k u v).1.2).2 := by
  induction k generalizing L u v with
  | zero =>
    cases L with
    | zero => omega
    | succ L => simp [eaRun_succ]
  | succ k ih =>
    cases L with
    | zero => omega
    | succ L =>
      simp only [eaRun_succ, List.getElem_cons_succ]
      exact ih L (eaStep u v).1.1 (eaStep u v).1.2 (Nat.lt_of_succ_lt_succ hk)

private lemma eaStep_lt_left {q u v : ℕ} (hu : u ≤ q) (hv : v < q) :
    (eaStep u v).1.1 ≤ q ∧ (eaStep u v).1.2 < q := by
  unfold eaStep
  by_cases h1 : v % 2 = 1
  · by_cases h2 : u > v
    · simp only [h1, decide_true, h2, Bool.and_self, ↓reduceIte]
      omega
    · simp only [h1, decide_true, h2, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      omega
  · simp only [h1, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    omega

private lemma eaRun_bounds (k q x : ℕ) (hxq : x < q) :
    (eaRun k q x).1.1 ≤ q ∧ (eaRun k q x).1.2 < q := by
  induction k generalizing q x with
  | zero => exact ⟨le_rfl, hxq⟩
  | succ k ih =>
    have hstep : ∀ (m a b : ℕ), a ≤ q → b < q →
        (eaRun m a b).1.1 ≤ q ∧ (eaRun m a b).1.2 < q := by
      intro m
      induction m with
      | zero => intro a b ha hb; exact ⟨ha, hb⟩
      | succ m ihm =>
        intro a b ha hb
        rw [eaRun_succ]
        have hs := eaStep_lt_left ha hb
        exact ihm _ _ hs.1 hs.2
    rw [eaRun_succ]
    have hs := eaStep_lt_left (le_refl q) hxq
    exact hstep k _ _ hs.1 hs.2

private lemma eaRun_lt_of_lt (m q a b : ℕ) (ha : a < q) (hb : b < q) :
    (eaRun m a b).1.1 < q ∧ (eaRun m a b).1.2 < q := by
  induction m generalizing a b with
  | zero => exact ⟨ha, hb⟩
  | succ m ih =>
    rw [eaRun_succ]
    have hs : (eaStep a b).1.1 < q ∧ (eaStep a b).1.2 < q := by
      unfold eaStep
      by_cases h1 : b % 2 = 1
      · by_cases h2 : a > b
        · simp only [h1, decide_true, h2, Bool.and_self, ↓reduceIte]; omega
        · simp only [h1, decide_true, h2, decide_false, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte]; omega
      · simp only [h1, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega
    exact ih _ _ hs.1 hs.2

private lemma eaRun_succ_fst (k u v : ℕ) :
    (eaRun (k + 1) u v).1 = (eaStep (eaRun k u v).1.1 (eaRun k u v).1.2).1 := by
  have hd := (eaRun_drop_eq (k + 1) k u v (Nat.le_succ k)).2
  rw [Nat.add_sub_cancel_left] at hd
  simpa only [eaRun_succ, eaRun_zero] using hd

private lemma eaRun_before_multiplicity (q x k : ℕ) (hx0 : x ≠ 0) (hk : k ≤ multiplicity 2 x) :
    (eaRun k q x).1 = (q, x / 2 ^ k) := by
  induction k with
  | zero => simp [eaRun]
  | succ k ih =>
    have hk' : k ≤ multiplicity 2 x := Nat.le_of_succ_le hk
    have heq := ih hk'
    have hdvd : 2 ^ (k + 1) ∣ x := (multiplicity_dvd_iff_le hx0).mpr hk
    have heven : (x / 2 ^ k) % 2 = 0 := by
      rcases hdvd with ⟨m, rfl⟩
      rw [pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
      omega
    have hne1 : (x / 2 ^ k) % 2 ≠ 1 := by omega
    rw [eaRun_succ_fst, heq]
    simp only [eaStep, hne1, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Nat.div_div_eq_div_mul, ← pow_succ]

/-- **Exact characterization of $r + (2s \bmod q) = q$ in Algorithm 3 (`main.tex:524`)**:
for an odd prime `q`, $0 < x < q$, $0 < y < q$, and $q x < 2^L$, let $(r_{k+1}, s_{k+1})$ be the
state of Algorithm 3 right before processing forward iteration `k < L` (so `g[k] = (b₀, b₀ & b₁)`).
Then the controlled modular addition `b₀ = true` hits `(2 * s_{k+1}).val + r_{k+1}.val = q`
**if and only if** `k = multiplicity 2 x` (the 2-adic valuation of `x`). -/
theorem bezoutReconstruction_sum_eq_q_iff {q L x : ℕ} [Fact q.Prime] (hq : Odd q)
    (hx0 : 0 < x) (hxq : x < q) (hL : q * x < 2 ^ L)
    {y : ZMod q} (hy : y ≠ 0) {k : ℕ} (hk : k < L) :
    let g := (eaRun L q x).2
    let st := bezoutReconstruction q (g.drop (k + 1)) y 0
    (g[k]'(by rw [length_eaRun_snd]; exact hk)).1 = true ∧
      (2 * st.2).val + st.1.val = q ↔
      k = multiplicity 2 x := by
  have hcop : Nat.gcd q x = 1 :=
    (Fact.out : q.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hx0 hxq)
  have hterm : (eaRun L q x).1 = (1, 0) := eaRun_terminates_coprime L hq hcop hL
  have hdrop := eaRun_drop_eq L (k + 1) q x hk
  have hget := eaRun_getElem_eq L k q x hk
  have hst : bezoutReconstruction q ((eaRun L q x).2.drop (k + 1)) y 0 =
      (y * ((eaRun (k + 1) q x).1.1 : ZMod q), y * ((eaRun (k + 1) q x).1.2 : ZMod q)) := by
    rw [hdrop.1]
    have hmain := bezoutReconstruction_eaRun q (L - (k + 1))
      (eaRun_odd (k + 1) hq x) (eaRun (k + 1) q x).1.2 y
    dsimp only at hmain
    rw [← hdrop.2, hterm] at hmain
    simpa only [Nat.cast_one, mul_one, Nat.cast_zero, mul_zero] using hmain
  have hstep_k : (eaRun (k + 1) q x).1 = (eaStep (eaRun k q x).1.1 (eaRun k q x).1.2).1 := by
    have hd := eaRun_drop_eq (k + 1) k q x (Nat.le_succ k)
    have := hd.2
    simp only [Nat.add_sub_cancel_left, eaRun_succ, eaRun_zero] at this
    exact this
  have hval_lt : ∀ a : ZMod q, a.val < q := fun a => ZMod.val_lt a
  have hsum_eq_q_iff : ∀ a b : ZMod q,
      a.val + b.val = q ↔ a + b = 0 ∧ b ≠ 0 := by
    intro a b
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have hcast : ((a.val + b.val : ℕ) : ZMod q) = (q : ZMod q) := by rw [h]
        simpa only [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self] using hcast
      · intro hb0
        have ha := hval_lt a
        rw [hb0, ZMod.val_zero, add_zero] at h
        omega
    · rintro ⟨hab, hb⟩
      have hpos : 0 < b.val := Nat.pos_of_ne_zero fun h0 =>
        hb (by rw [← ZMod.natCast_zmod_val b, h0, Nat.cast_zero])
      have ha := hval_lt a
      have hbv := hval_lt b
      have hdvd : q ∣ a.val + b.val := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        exact hab
      rcases hdvd with ⟨m, hm⟩
      have hlt2q : a.val + b.val < 2 * q := by omega
      have hpos_sum : 0 < a.val + b.val := by omega
      have hm_lt : m < 2 := by
        by_contra hge
        have h2le : 2 ≤ m := not_lt.mp hge
        have h2q : 2 * q ≤ q * m := by nlinarith
        omega
      have hm_ne0 : m ≠ 0 := by rintro rfl; omega
      have hm1 : m = 1 := by omega
      rw [hm, hm1, mul_one]
  dsimp only
  rw [hst, hget, hsum_eq_q_iff]
  have hne0 : x ≠ 0 := Nat.ne_of_gt hx0
  have hodd_v : (x / 2 ^ multiplicity 2 x) % 2 = 1 := by
    have hdvd : 2 ^ multiplicity 2 x ∣ x := pow_multiplicity_dvd 2 x
    have hndvd : ¬ 2 ^ (multiplicity 2 x + 1) ∣ x := by
      rw [multiplicity_dvd_iff_le hne0]
      omega
    rcases hdvd with ⟨m, hm⟩
    have hdiv : x / 2 ^ multiplicity 2 x = m := by
      calc x / 2 ^ multiplicity 2 x
          = (2 ^ multiplicity 2 x * m) / 2 ^ multiplicity 2 x := congrArg (· / _) hm
        _ = m := Nat.mul_div_cancel_left m (Nat.two_pow_pos _)
    rw [hdiv]
    by_contra hne
    have h2m : 2 ∣ m := by omega
    rcases h2m with ⟨r, rfl⟩
    apply hndvd
    refine ⟨r, ?_⟩
    calc x = 2 ^ multiplicity 2 x * (2 * r) := hm
      _ = 2 ^ (multiplicity 2 x + 1) * r := by rw [pow_succ]; ring
  constructor
  · rintro ⟨hb0, hsum0, hrne0⟩
    by_contra hkne
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · have hprev := eaRun_before_multiplicity q x k hne0 (le_of_lt hlt)
      have hdvd : 2 ^ (k + 1) ∣ x := (multiplicity_dvd_iff_le hne0).mpr hlt
      have heven : (x / 2 ^ k) % 2 = 0 := by
        rcases hdvd with ⟨m, rfl⟩
        rw [pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
        omega
      have hne1 : (x / 2 ^ k) % 2 ≠ 1 := by omega
      rw [hprev] at hb0
      simp only [eaStep, hne1, decide_false] at hb0
      exact Bool.false_ne_true hb0
    · have hbase := eaRun_before_multiplicity q x (multiplicity 2 x) hne0 le_rfl
      have hv_lt_q : x / 2 ^ multiplicity 2 x < q := lt_of_le_of_lt (Nat.div_le_self _ _) hxq
      have hafter : (eaRun (multiplicity 2 x + 1) q x).1.1 < q ∧
          (eaRun (multiplicity 2 x + 1) q x).1.2 < q := by
        rw [eaRun_succ_fst, hbase]
        have hstep_m : eaStep q (x / 2 ^ multiplicity 2 x) =
            ((x / 2 ^ multiplicity 2 x, (q - x / 2 ^ multiplicity 2 x) / 2), (true, true)) := by
          simp only [eaStep, hodd_v, decide_true, hv_lt_q, Bool.and_self, ↓reduceIte]
        rw [hstep_m]
        dsimp only
        exact ⟨hv_lt_q,
          Nat.div_lt_of_lt_mul (lt_of_le_of_lt (Nat.sub_le q _) (by linarith [hx0, hxq]))⟩
      have hd2 := eaRun_drop_eq k (multiplicity 2 x + 1) q x hgt
      have hkb : (eaRun k q x).1.1 < q ∧ (eaRun k q x).1.2 < q := by
        rw [hd2.2]
        exact eaRun_lt_of_lt _ q _ _ hafter.1 hafter.2
      have hrec := bezoutStep_eaStep q (eaRun_odd k hq x) (eaRun k q x).1.2 y
      dsimp only at hrec
      rw [← hstep_k] at hrec
      have hrec_eq : (2 * (y * ((eaRun (k + 1) q x).1.2 : ZMod q)) +
          y * ((eaRun (k + 1) q x).1.1 : ZMod q)) =
          if (eaStep (eaRun k q x).1.1 (eaRun k q x).1.2).2.2 then
            y * ((eaRun k q x).1.1 : ZMod q)
          else y * ((eaRun k q x).1.2 : ZMod q) := by
        have hbz : bezoutStep q (eaStep (eaRun k q x).1.1 (eaRun k q x).1.2).2.1
            (eaStep (eaRun k q x).1.1 (eaRun k q x).1.2).2.2
            (y * ((eaRun (k + 1) q x).1.1 : ZMod q))
            (y * ((eaRun (k + 1) q x).1.2 : ZMod q)) =
            (y * ((eaRun k q x).1.1 : ZMod q), y * ((eaRun k q x).1.2 : ZMod q)) := hrec
        rw [hb0] at hbz
        cases hb01 : (eaStep (eaRun k q x).1.1 (eaRun k q x).1.2).2.2
        · rw [hb01] at hbz
          simp only [bezoutStep, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at hbz
          exact hbz.2
        · rw [hb01] at hbz
          simp only [bezoutStep, ↓reduceIte, Prod.mk.injEq] at hbz
          exact hbz.1
      dsimp only at hsum0
      rw [hrec_eq] at hsum0
      cases hb01 : (eaStep (eaRun k q x).1.1 (eaRun k q x).1.2).2.2
      · simp only [hb01, Bool.false_eq_true, ↓reduceIte] at hsum0
        have hv0 : ((eaRun k q x).1.2 : ZMod q) = 0 := (mul_eq_zero.mp hsum0).resolve_left hy
        have hv_nat0 : (eaRun k q x).1.2 = 0 := by
          have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hv0
          exact Nat.eq_zero_of_dvd_of_lt hdvd hkb.2
        rw [hv_nat0] at hb0
        simp [eaStep] at hb0
      · simp only [hb01, ↓reduceIte] at hsum0
        have hu0 : ((eaRun k q x).1.1 : ZMod q) = 0 := (mul_eq_zero.mp hsum0).resolve_left hy
        have hu_nat0 : (eaRun k q x).1.1 = 0 := by
          have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hu0
          exact Nat.eq_zero_of_dvd_of_lt hdvd hkb.1
        have hodd := eaRun_odd k hq x
        rw [hu_nat0] at hodd
        exact Nat.not_odd_zero hodd
  · rintro rfl
    dsimp only
    have hbase := eaRun_before_multiplicity q x (multiplicity 2 x) hne0 le_rfl
    have hv_lt_q : x / 2 ^ multiplicity 2 x < q := lt_of_le_of_lt (Nat.div_le_self _ _) hxq
    have hv_pos : 0 < x / 2 ^ multiplicity 2 x := by
      have hdvd : 2 ^ multiplicity 2 x ∣ x := pow_multiplicity_dvd 2 x
      have hle : 2 ^ multiplicity 2 x ≤ x := Nat.le_of_dvd hx0 hdvd
      exact Nat.div_pos hle (Nat.two_pow_pos _)
    have hstep_val : (eaRun (multiplicity 2 x + 1) q x).1 =
        (x / 2 ^ multiplicity 2 x, (q - x / 2 ^ multiplicity 2 x) / 2) := by
      rw [hstep_k, hbase]
      simp only [eaStep, hodd_v, decide_true, hv_lt_q, Bool.and_self, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [hbase]
      simp [eaStep, hodd_v]
    · have hrec := bezoutStep_eaStep q (eaRun_odd (multiplicity 2 x) hq x)
        (eaRun (multiplicity 2 x) q x).1.2 y
      dsimp only at hrec
      rw [← hstep_k, hbase] at hrec
      simp only [eaStep, hodd_v, decide_true, hv_lt_q, Bool.and_self, ↓reduceIte,
        bezoutStep, ZMod.natCast_self, mul_zero, Prod.mk.injEq] at hrec
      simpa only [hstep_val] using hrec.1
    · rw [hstep_val]
      intro h0
      have hv0 : ((x / 2 ^ multiplicity 2 x : ℕ) : ZMod q) = 0 :=
        (mul_eq_zero.mp h0).resolve_left hy
      have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hv0
      exact Nat.not_dvd_of_pos_of_lt hv_pos hv_lt_q hdvd

/-! ### Algorithm 4: In-Place Modular Multiplication (`algo:ipmul`, `main.tex:470-483`) -/

/-- Three-stage reversible state of Algorithm 4 (`algo:ipmul`, `main.tex:470-483`), tracking
the Euclidean registers `(u, v)`, garbage bit-vector `g`, and Bézout registers `(r, s)`. -/
@[ext]
structure InPlaceMulState (q : ℕ) where
  /-- Euclidean register `u` (initialized to `q`). -/
  u : ℕ
  /-- Euclidean / multiplier input register `v` (initialized to `x`). -/
  v : ℕ
  /-- Garbage bit-vector register `g` (initialized to `[]`). -/
  g : List (Bool × Bool)
  /-- Bézout register `r` (initialized to `y`, ends at `0`). -/
  r : ZMod q
  /-- Bézout register `s` (initialized to `0`, ends at `y * x`). -/
  s : ZMod q
  deriving DecidableEq

/-- **Algorithm 4 (`algo:ipmul`, `main.tex:470-483`)**:
1. Convert `(u, v)` into garbage bit-vector `g` via `eaRun L`;
2. Run Bézout reconstruction (`algo:dialog-reconstruction`) on `(r, s)` with `g`;
3. Uncompute `g` back to `(u, v)` via `eaUnrun`, clearing `g`. -/
def inPlaceModMul (q L : ℕ) (st : InPlaceMulState q) : InPlaceMulState q :=
  -- Step 1: Convert x to bit-vector g using Algorithm 2
  let ea := eaRun L st.u st.v
  -- Step 2: Run Bézout reconstruction (Algorithm 3) on (r, s)
  let bz := bezoutReconstruction q ea.2 st.r st.s
  -- Step 3: Convert g back to (u, v) and erase g
  let uv := eaUnrun ea.2 ea.1.1 ea.1.2
  ⟨uv.1, uv.2, [], bz.1, bz.2⟩

/-- **Exact inverse of Algorithm 4 (`main.tex:363,470-483`)**: computes in-place modular division
by running Algorithm 2 forward, `bezoutReconstructionInv`, and Algorithm 2 backward. -/
def inPlaceModDiv (q L : ℕ) (st : InPlaceMulState q) : InPlaceMulState q :=
  let ea := eaRun L st.u st.v
  let bz := bezoutReconstructionInv q ea.2 st.r st.s
  let uv := eaUnrun ea.2 ea.1.1 ea.1.2
  ⟨uv.1, uv.2, [], bz.1, bz.2⟩

/-- **Algorithm 4 correctness and clean ancilla uncomputation (`algo:ipmul`, `main.tex:470-483`)**:
for odd `q`, `Nat.gcd q x = 1`, `q * x < 2 ^ L`, and any `y : ZMod q`, Algorithm 4 maps
`(q, x, [], y, 0)` to `(q, x, [], 0, y * x)`, cleanly restoring `(q, x)` and clearing `g`. -/
theorem inPlaceModMul_correct {q L x : ℕ} (hq : Odd q) (hcop : Nat.gcd q x = 1)
    (hL : q * x < 2 ^ L) (y : ZMod q) :
    inPlaceModMul q L ⟨q, x, [], y, 0⟩ = ⟨q, x, [], 0, y * (x : ZMod q)⟩ := by
  unfold inPlaceModMul
  dsimp only
  rw [eaUnrun_eaRun L hq x, bezoutReconstruction_eq_mul hq hcop hL y]

/-- **Inverse of Algorithm 4 correctness (`main.tex:363`)**: for an odd prime `q`, `0 < x < q`,
`q * x < 2 ^ L`, and any `y : ZMod q`, `inPlaceModDiv` maps `(q, x, [], 0, y)` to
`(q, x, [], y * x⁻¹, 0)` cleanly restoring `(q, x)` and clearing `g`. -/
theorem inPlaceModDiv_correct {q L x : ℕ} [Fact q.Prime] (hq : Odd q)
    (hx0 : 0 < x) (hxq : x < q) (hL : q * x < 2 ^ L) (y : ZMod q) :
    inPlaceModDiv q L ⟨q, x, [], 0, y⟩ = ⟨q, x, [], y * (x : ZMod q)⁻¹, 0⟩ := by
  unfold inPlaceModDiv
  dsimp only
  rw [eaUnrun_eaRun L hq x, bezoutReconstructionInv_eq_div hq hx0 hxq hL y]

/-- Algorithm 4 as a genuine reversible permutation on `(ZMod q) × (ZMod q × ZMod q)` for any
odd modulus `q` and iteration count `L`: on each input `(x, (r, s))`, it runs `eaRun L q x.val`,
applies `bezoutReconstructionPerm q hq g` to `(r, s)`, and uncomputes `g`. -/
def inPlaceModMulPerm (q L : ℕ) (hq : Odd q) : Equiv.Perm (ZMod q × ZMod q × ZMod q) where
  toFun p := (p.1, bezoutReconstruction q (eaRun L q p.1.val).2 p.2.1 p.2.2)
  invFun p := (p.1, bezoutReconstructionInv q (eaRun L q p.1.val).2 p.2.1 p.2.2)
  left_inv p := by
    rcases p with ⟨x, r, s⟩
    simp only [Prod.mk.injEq, true_and]
    exact bezoutReconstructionInv_bezoutReconstruction hq _ r s
  right_inv p := by
    rcases p with ⟨x, r, s⟩
    simp only [Prod.mk.injEq, true_and]
    exact bezoutReconstruction_bezoutReconstructionInv hq _ r s

/-- Genuine quantum unitary operator on `EuclideanSpace ℂ (ZMod q × ZMod q × ZMod q)`
realizing Algorithm 4 (`main.tex:361,470-483`). -/
noncomputable def inPlaceModMulUnitary (q L : ℕ) [NeZero q] (hq : Odd q) :
    EuclideanSpace ℂ (ZMod q × ZMod q × ZMod q) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (ZMod q × ZMod q × ZMod q) :=
  statePermUnitary (inPlaceModMulPerm q L hq)

/-- **Unitary action of Algorithm 4 on basis states**: for odd `q`, `x : ZMod q` coprime to `q`,
`q * x.val < 2 ^ L`, and `y : ZMod q`, `inPlaceModMulUnitary` maps `|x, y, 0⟩` to
`|x, 0, y * x⟩`. -/
theorem inPlaceModMulUnitary_ket {q L : ℕ} [NeZero q] (hq : Odd q)
    {x : ZMod q} (hcop : Nat.gcd q x.val = 1) (hL : q * x.val < 2 ^ L) (y : ZMod q) :
    inPlaceModMulUnitary q L hq (ket (x, y, (0 : ZMod q))) = ket (x, (0 : ZMod q), y * x) := by
  rw [inPlaceModMulUnitary, statePermUnitary_ket]
  simp only [inPlaceModMulPerm, Equiv.coe_fn_mk]
  rw [bezoutReconstruction_eq_mul hq hcop hL y, ZMod.natCast_zmod_val]

/-- **Unitary action of the inverse of Algorithm 4**: for odd prime `q`, `x ≠ 0`,
`q * x.val < 2 ^ L`, `(inPlaceModMulUnitary q L hq).symm` maps `|x, 0, y⟩` to `|x, y * x⁻¹, 0⟩`. -/
theorem inPlaceModMulUnitary_symm_ket {q L : ℕ} [Fact q.Prime] (hq : Odd q)
    {x : ZMod q} (hx : x ≠ 0) (hL : q * x.val < 2 ^ L) (y : ZMod q) :
    (inPlaceModMulUnitary q L hq).symm (ket (x, (0 : ZMod q), y)) =
      ket (x, y * x⁻¹, (0 : ZMod q)) := by
  have hx0 : 0 < x.val := Nat.pos_of_ne_zero fun h0 =>
    hx (by rw [← ZMod.natCast_zmod_val x, h0, Nat.cast_zero])
  rw [inPlaceModMulUnitary, statePermUnitary_symm_ket]
  simp only [inPlaceModMulPerm, Equiv.coe_fn_symm_mk]
  rw [bezoutReconstructionInv_eq_div hq hx0 (ZMod.val_lt x) hL y, ZMod.natCast_zmod_val]

/-! ### Asymptotic iteration and space constants (`main.tex:167,240,400,404,424,490`) -/

/-- Average per-iteration product reduction factor $\frac{1}{2}\cdot\frac{1}{2} +
\frac{1}{2}\cdot\frac{1}{4} = \frac{3}{8}$ (`main.tex:400`). -/
theorem ea_expected_product_factor :
    (1 / 2 : ℝ) * (1 / 2) + (1 / 2) * (1 / 4) = 3 / 8 := by
  norm_num

/-- Identity $\log_2(8/3) = 3 - \log_2 3$ (`main.tex:400`). -/
theorem logb_two_eight_thirds : Real.logb 2 (8 / 3 : ℝ) = 3 - Real.logb 2 3 := by
  rw [Real.logb_div (by norm_num) (by norm_num),
    show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]
  ring

/-- Tight rational bracket $84/53 < \log_2 3 < 149/94$ proved from $2^{84} < 3^{53}$ and
$3^{94} < 2^{149}$. -/
theorem logb_two_three_bounds : (84 / 53 : ℝ) < Real.logb 2 3 ∧ Real.logb 2 3 < 149 / 94 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [Real.logb, lt_div_iff₀ hlog2]
    have hpow : ((2 : ℝ) ^ (84 : ℕ)) < (3 : ℝ) ^ (53 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  · rw [Real.logb, div_lt_iff₀ hlog2]
    have hpow : ((3 : ℝ) ^ (94 : ℕ)) < (2 : ℝ) ^ (149 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith

/-- Heuristic iteration count equation
$2n - \ell \log_2(8/3) = 0 \iff \ell = \frac{2n}{3 - \log_2 3}$ (`main.tex:400`). -/
theorem ea_expected_iterations_iff (n ℓ : ℝ) :
    2 * n - ℓ * Real.logb 2 (8 / 3) = 0 ↔ ℓ = 2 * n / (3 - Real.logb 2 3) := by
  have hpos : 0 < 3 - Real.logb 2 3 := by linarith [logb_two_three_bounds.2]
  have hne : 3 - Real.logb 2 3 ≠ 0 := ne_of_gt hpos
  rw [logb_two_eight_thirds]
  constructor
  · intro h
    rw [eq_div_iff hne]
    linarith
  · intro h
    rw [h, div_mul_cancel₀ _ hne]
    ring

/-- **Verified asymptotic iteration and space-complexity constants** (`main.tex:167,240,400,404,
424,490`):
- Iteration constant $2 / (3 - \log_2 3) \in (1.413, 1.414)$ (`≈ 1.413`),
- Uncompressed garbage constant $3 / (3 - \log_2 3) \in (2.119, 2.121)$ (`≈ 2.12`),
- 3-to-5 compressed garbage constant $10 / (3(3 - \log_2 3)) \in (2.355, 2.356)$ (`≈ 2.355`),
- Uncompressed total space constant $2 + 3 / (3 - \log_2 3) \in (4.119, 4.121)$ (`≈ 4.12`),
- Compressed total space constant $2 + 10 / (3(3 - \log_2 3)) \in (4.355, 4.356)$ (`≈ 4.355`). -/
theorem ea_space_constants_bounds :
    (1.413 : ℝ) < 2 / (3 - Real.logb 2 3) ∧ 2 / (3 - Real.logb 2 3) < 1.414 ∧
    (2.119 : ℝ) < 3 / (3 - Real.logb 2 3) ∧ 3 / (3 - Real.logb 2 3) < 2.121 ∧
    (2.355 : ℝ) < 10 / (3 * (3 - Real.logb 2 3)) ∧
      10 / (3 * (3 - Real.logb 2 3)) < 2.356 ∧
    (4.119 : ℝ) < 2 + 3 / (3 - Real.logb 2 3) ∧ 2 + 3 / (3 - Real.logb 2 3) < 4.121 ∧
    (4.355 : ℝ) < 2 + 10 / (3 * (3 - Real.logb 2 3)) ∧
      2 + 10 / (3 * (3 - Real.logb 2 3)) < 4.356 := by
  obtain ⟨hlo, hhi⟩ := logb_two_three_bounds
  have hd_pos : 0 < 3 - Real.logb 2 3 := by linarith
  have h1a : (1.413 : ℝ) < 2 / (3 - Real.logb 2 3) := by
    rw [lt_div_iff₀ hd_pos]; linarith
  have h1b : 2 / (3 - Real.logb 2 3) < 1.414 := by
    rw [div_lt_iff₀ hd_pos]; linarith
  have h2a : (2.119 : ℝ) < 3 / (3 - Real.logb 2 3) := by
    rw [lt_div_iff₀ hd_pos]; linarith
  have h2b : 3 / (3 - Real.logb 2 3) < 2.121 := by
    rw [div_lt_iff₀ hd_pos]; linarith
  have h3a : (2.355 : ℝ) < 10 / (3 * (3 - Real.logb 2 3)) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have h3b : 10 / (3 * (3 - Real.logb 2 3)) < 2.356 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  refine ⟨h1a, h1b, h2a, h2b, h3a, h3b, by linarith, by linarith, by linarith, by linarith⟩

/-! ### Concrete non-degenerate witness for Section 3 over $\mathbb{F}_{251}$ -/

/-- **Joint non-degenerate witness for Section 3 (Algorithms 2, 3, 4)**:
over the prime modulus $q = 251$ with $x = 44$ ($v_2(44) = 2$), $y = 37$, and $L = 16$:
- Algorithm 2 terminates at `(1, 0)` and `eaUnrun` restores `(251, 44)`;
- Algorithm 3 maps `(37, 0) ↦ (0, 37 * 44) = (0, 122)` in `ZMod 251`;
- Algorithm 4 maps `(251, 44, [], 37, 0) ↦ (251, 44, [], 0, 122)` cleanly;
- The intermediate sum `r + (2s mod 251) = 251` occurs at `k = 2 = multiplicity 2 44`. -/
theorem euclideanModMul_witness_251 :
    (eaRun 16 251 44).1 = (1, 0) ∧
    eaUnrun (eaRun 16 251 44).2 1 0 = (251, 44) ∧
    bezoutReconstruction 251 (eaRun 16 251 44).2 37 0 = (0, 122) ∧
    inPlaceModMul 251 16 ⟨251, 44, [], 37, 0⟩ = ⟨251, 44, [], 0, 122⟩ := by
  have hq : Odd 251 := ⟨125, rfl⟩
  have hcop : Nat.gcd 251 44 = 1 := by decide
  have hL : 251 * 44 < 2 ^ 16 := by norm_num
  have hterm := eaRun_terminates_coprime 16 hq hcop hL
  have hunrun := eaUnrun_eaRun 16 hq 44
  rw [hterm] at hunrun
  have hbz := bezoutReconstruction_eq_mul hq hcop hL (37 : ZMod 251)
  have hip := inPlaceModMul_correct hq hcop hL (37 : ZMod 251)
  have hprod : (37 : ZMod 251) * ((44 : ℕ) : ZMod 251) = 122 := by decide
  rw [hprod] at hbz hip
  exact ⟨hterm, hunrun, hbz, hip⟩

end Papers.arxiv_2606_02235
