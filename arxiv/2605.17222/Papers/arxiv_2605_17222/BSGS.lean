module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Akherati, Xinmiao Zhang,
   "Triple-Hoisted Baby-Step Giant-Step Linear Transformation over CKKS Homomorphic Encryption
   and Hardware Accelerator", arXiv:2605.17222, https://arxiv.org/abs/2605.17222. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2605_17222.RNSCKKS
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Diagonal, BSGS, Double-Hoisted BSGS, and Triple-Hoisted BSGS Linear Transformations

This module formalizes Sections II-B and III of Sajjad Akherati and Xinmiao Zhang,
*Triple-Hoisted Baby-Step Giant-Step Linear Transformation over CKKS Homomorphic Encryption
and Hardware Accelerator* (`arXiv:2605.17222`, `main.tex`):

- **Slot-level linear transformations**:
  - Diagonal method `diagLT` and exact equality `diagLT F v = F.mulVec v` (Section II-B, line 202),
    with a compiling counterexample to the literal `∑_{i=0}^n` upper-index typo on line 202.
  - Two-layer BSGS factorization `bsgsLT` (Eq. (5) / `eq:bsgs`, line 206) and equivalence to
    `F *ᵥ v`.
  - Proposed three-layer TH-BSGS factorization `thBsgsLT` (Eq. (6) / `eq:bsgs new`, lines 222–225)
    and exact equivalence to both `F *ᵥ v` and `bsgsLT`.
- **Ciphertext-level execution over `ℛ_Q` / `ℛ_{PQ}`**:
  - Exact execution of **Algorithm 1 (DH-BSGS, lines 161–199)** and **Algorithm 2 (Proposed
    TH-BSGS, lines 230–273)** on genuine `NegacyclicRing N (ZMod Q)` /
    `NegacyclicRing N (ZMod (P * Q))` ciphertexts using `rotAuto`, hoisted switching keys
    `SwitchKey.hoist`, and `modDownPoly`.
  - Exact pre-`ModDown` decryption identities tracking all switching-key errors and
    delayed-`ModDown` remainder terms (`dhBabyStep_decrypt`, `thPhase3_decrypt_with_error`).
  - Exact post-`ModDown` noiseless correctness (`dhBsgs_noiseless_correct`,
    `thBsgs_noiseless_correct`, `thBsgs_eq_dhBsgs_noiseless`).
  - Compiling counterexamples `diagLT_upper_bound_counterexample` and
    `thBsgs_alg2_upper_bound_counterexample` for the inclusive upper-bound typos (lines 202,
    255, 257).
  - Unconditional non-degenerate joint-hypothesis witness (`thBsgs_joint_nonvacuity`) on `N = 16`,
    `n = 8 = 2 * 2 * 2`, `Q = 17 * 97`, `P = 113`, `β = 2`.
-/

public section

namespace Papers.arxiv_2605_17222

open Polynomial

/-! ### Slot-Level Linear Transformation, BSGS (Eq. 5), and TH-BSGS (Eq. 6) -/

/-- Cyclic slot rotation of an `n`-entry vector by `r : ℤ` slots toward slot `0`
(Section II-A, line 131; Section II-B, line 202). -/
public def slotRot {R : Type*} {n : ℕ} (v : ZMod n → R) (r : ℤ) : ZMod n → R :=
  fun m ↦ v (m + r)

@[simp]
theorem slotRot_apply {R : Type*} {n : ℕ} (v : ZMod n → R) (r : ℤ) (m : ZMod n) :
    slotRot v r m = v (m + r) := by unfold slotRot; rfl

@[simp]
theorem slotRot_zero {R : Type*} {n : ℕ} (v : ZMod n → R) : slotRot v 0 = v := by
  ext m; simp [slotRot_apply]

theorem slotRot_add {R : Type*} {n : ℕ} (v : ZMod n → R) (a b : ℤ) :
    slotRot (slotRot v a) b = slotRot v (a + b) := by
  ext m
  simp only [slotRot_apply, Int.cast_add]
  congr 1
  ring

/-- The `d`-th cyclic diagonal of an `n × n` matrix `F` (Section II-B, line 202):
`(matrixDiag F d) m = F m (m + d)`. -/
public def matrixDiag {R : Type*} {n : ℕ} (F : Matrix (ZMod n) (ZMod n) R) (d : ℤ) :
    ZMod n → R :=
  fun m ↦ F m (m + d)

@[simp]
theorem matrixDiag_apply {R : Type*} {n : ℕ} (F : Matrix (ZMod n) (ZMod n) R) (d : ℤ)
    (m : ZMod n) : matrixDiag F d m = F m (m + d) := by unfold matrixDiag; rfl

/-- Diagonal method for linear transformation (Section II-B, line 202, with repaired upper
bound `0 ≤ i < n`): `LT_F(v) = ∑_{i=0}^{n-1} Rot(v, i) ⊙ f_i`. -/
public def diagLT {R : Type*} [CommRing R] {n : ℕ} (F : Matrix (ZMod n) (ZMod n) R)
    (v : ZMod n → R) : ZMod n → R :=
  fun m ↦ ∑ i ∈ Finset.range n, slotRot v (i : ℤ) m * matrixDiag F (i : ℤ) m

/-- **Diagonal Linear Transformation Theorem** (Section II-B, line 202):
for any `n ≥ 1`, `n × n` matrix `F`, and vector `v`, `diagLT F v = F.mulVec v`. -/
theorem diagLT_eq_mulVec {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (F : Matrix (ZMod n) (ZMod n) R) (v : ZMod n → R) :
    diagLT F v = F.mulVec v := by
  ext m
  unfold diagLT
  simp only [slotRot_apply, matrixDiag_apply, Int.cast_natCast, Matrix.mulVec, dotProduct]
  have hsum : ∑ i ∈ Finset.range n, v (m + (i : ZMod n)) * F m (m + (i : ZMod n)) =
      ∑ d : Fin n, v (m + (d.val : ZMod n)) * F m (m + (d.val : ZMod n)) :=
    (Fin.sum_univ_eq_sum_range (fun i ↦ v (m + (i : ZMod n)) * F m (m + (i : ZMod n))) n).symm
  rw [hsum]
  let eFin : Fin n ≃ ZMod n :=
    { toFun := fun d ↦ (d.val : ZMod n)
      invFun := fun z ↦ ⟨z.val, z.val_lt⟩
      left_inv := fun d ↦ Fin.ext (ZMod.val_natCast_of_lt d.isLt)
      right_inv := fun z ↦ ZMod.natCast_zmod_val z }
  let e : Fin n ≃ ZMod n := eFin.trans (Equiv.addLeft m)
  refine Finset.sum_equiv e (fun _ ↦ by simp) fun d _ ↦ ?_
  change v (m + (d.val : ZMod n)) * F m (m + (d.val : ZMod n)) =
    F m (m + (d.val : ZMod n)) * v (m + (d.val : ZMod n))
  ring

/-- **Formalization Note Counterexample (Section II-B, line 202)**:
Summing `i` from `0` to `n` inclusive (`Finset.range (n + 1)`) instead of `0 ≤ i < n`
double-counts the `0`-th diagonal (`i = 0` and `i = n` coincide modulo `n`): for `n = 2`,
`F = 1`, `v = (1, 1)`, the inclusive sum evaluates to `2 ≠ 1 = (F *ᵥ v) 0`. -/
theorem diagLT_upper_bound_counterexample :
    let F : Matrix (ZMod 2) (ZMod 2) ℤ := 1
    let v : ZMod 2 → ℤ := fun _ ↦ 1
    (∑ i ∈ Finset.range (2 + 1), slotRot v (i : ℤ) 0 * matrixDiag F (i : ℤ) 0) ≠
      F.mulVec v 0 := by
  decide

/-- Pre-rotated diagonal `f̂_{n₁ j + i} = Rot(f_{n₁ j + i}, -n₁ j)` for BSGS (Eq. 5, line 208). -/
public def bsgsDiagHat {R : Type*} {n : ℕ} (F : Matrix (ZMod n) (ZMod n) R)
    (n₁ j i : ℕ) : ZMod n → R :=
  slotRot (matrixDiag F ((n₁ * j + i : ℕ) : ℤ)) (-((n₁ * j : ℕ) : ℤ))

/-- Two-layer BSGS linear transformation (Eq. (5) / `eq:bsgs`, line 206):
`∑_{j=0}^{n₂-1} Rot(∑_{i=0}^{n₁-1} Rot(v, i) ⊙ f̂_{n₁ j + i}, n₁ j)`. -/
public def bsgsLT {R : Type*} [CommRing R] {n : ℕ} (n₁ n₂ : ℕ)
    (F : Matrix (ZMod n) (ZMod n) R) (v : ZMod n → R) : ZMod n → R :=
  fun m ↦ ∑ j ∈ Finset.range n₂,
    slotRot (fun x ↦ ∑ i ∈ Finset.range n₁,
      slotRot v (i : ℤ) x * bsgsDiagHat F n₁ j i x) ((n₁ * j : ℕ) : ℤ) m

private theorem sum_range_mul_decomp {M : Type*} [AddCommMonoid M] (a b : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.range b, ∑ i ∈ Finset.range a, f (a * j + i) =
      ∑ d ∈ Finset.range (a * b), f d := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]

/-- **BSGS Equivalence Theorem (Eq. (5) / `eq:bsgs`, line 206)**:
whenever `n₁ * n₂ = n`, `bsgsLT n₁ n₂ F v = diagLT F v = F.mulVec v`. -/
theorem bsgsLT_eq_diagLT {R : Type*} [CommRing R] {n n₁ n₂ : ℕ} (hprod : n₁ * n₂ = n)
    (F : Matrix (ZMod n) (ZMod n) R) (v : ZMod n → R) :
    bsgsLT n₁ n₂ F v = diagLT F v := by
  ext m
  unfold bsgsLT diagLT bsgsDiagHat
  simp only [slotRot_apply]
  have hterm : ∀ j i : ℕ,
      v (m + ((n₁ * j : ℕ) : ZMod n) + (i : ZMod n)) *
        matrixDiag F ((n₁ * j + i : ℕ) : ℤ)
          (m + ((n₁ * j : ℕ) : ZMod n) + -((n₁ * j : ℕ) : ZMod n)) =
      v (m + ((n₁ * j + i : ℕ) : ZMod n)) *
        matrixDiag F ((n₁ * j + i : ℕ) : ℤ) m := by
    intro j i
    have h1 : m + ((n₁ * j : ℕ) : ZMod n) + (i : ZMod n) =
        m + ((n₁ * j + i : ℕ) : ZMod n) := by push_cast; ring
    have h2 : m + ((n₁ * j : ℕ) : ZMod n) + -((n₁ * j : ℕ) : ZMod n) = m := by ring
    rw [h1, h2]
  have hsimp : ∑ j ∈ Finset.range n₂, ∑ i ∈ Finset.range n₁,
        v (m + ↑(n₁ * j) + ↑i) *
          matrixDiag F ↑(n₁ * j + i) (m + ↑(n₁ * j) + -↑(n₁ * j)) =
      ∑ j ∈ Finset.range n₂, ∑ i ∈ Finset.range n₁,
        v (m + ↑(n₁ * j + i)) * matrixDiag F ↑(n₁ * j + i) m := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simpa only [Int.cast_natCast, Int.cast_neg] using hterm j i
  simp only [Int.cast_natCast, Int.cast_neg]
  rw [hsimp, sum_range_mul_decomp n₁ n₂
    (fun d ↦ v (m + (d : ZMod n)) * matrixDiag F (d : ℤ) m), hprod]

/-- Corollary: two-layer BSGS computes `F *ᵥ v` exactly when `n₁ * n₂ = n`. -/
theorem bsgsLT_eq_mulVec {R : Type*} [CommRing R] {n n₁ n₂ : ℕ} [NeZero n]
    (hprod : n₁ * n₂ = n) (F : Matrix (ZMod n) (ZMod n) R) (v : ZMod n → R) :
    bsgsLT n₁ n₂ F v = F.mulVec v :=
  (bsgsLT_eq_diagLT hprod F v).trans (diagLT_eq_mulVec F v)

/-- Pre-rotated diagonal `f̂_{n'₁ n'₂ k + n'₁ j + i} = Rot(f_{…}, -n'₁ n'₂ k)` for TH-BSGS
(Algorithm 2, line 234). -/
public def thBsgsDiagHat {R : Type*} {n : ℕ} (F : Matrix (ZMod n) (ZMod n) R)
    (n'₁ n'₂ k j i : ℕ) : ZMod n → R :=
  slotRot (matrixDiag F ((n'₁ * n'₂ * k + n'₁ * j + i : ℕ) : ℤ))
    (-((n'₁ * n'₂ * k : ℕ) : ℤ))

/-- Proposed three-layer TH-BSGS linear transformation (Eq. (6) / `eq:bsgs new`, lines 222–225):
`∑_{k=0}^{n'₃-1} Rot(∑_{j=0}^{n'₂-1} ∑_{i=0}^{n'₁-1} Rot(Rot(v, i), n'₁ j) ⊙ f̂_{…}, n'₁ n'₂ k)`. -/
public def thBsgsLT {R : Type*} [CommRing R] {n : ℕ} (n'₁ n'₂ n'₃ : ℕ)
    (F : Matrix (ZMod n) (ZMod n) R) (v : ZMod n → R) : ZMod n → R :=
  fun m ↦ ∑ k ∈ Finset.range n'₃,
    slotRot (fun x ↦ ∑ j ∈ Finset.range n'₂, ∑ i ∈ Finset.range n'₁,
      slotRot (slotRot v (i : ℤ)) ((n'₁ * j : ℕ) : ℤ) x *
        thBsgsDiagHat F n'₁ n'₂ k j i x) ((n'₁ * n'₂ * k : ℕ) : ℤ) m

/-- **Triple-Hoisted BSGS Three-Layer Equivalence Theorem (Eq. (6) / `eq:bsgs new`,
lines 222–225)**: whenever `n'₁ * n'₂ * n'₃ = n`, `thBsgsLT n'₁ n'₂ n'₃ F v = diagLT F v`. -/
theorem thBsgsLT_eq_diagLT {R : Type*} [CommRing R] {n n'₁ n'₂ n'₃ : ℕ}
    (hprod : n'₁ * n'₂ * n'₃ = n) (F : Matrix (ZMod n) (ZMod n) R) (v : ZMod n → R) :
    thBsgsLT n'₁ n'₂ n'₃ F v = diagLT F v := by
  ext m
  unfold thBsgsLT diagLT thBsgsDiagHat
  simp only [slotRot_apply, Int.cast_natCast, Int.cast_neg]
  have hterm : ∀ k j i : ℕ,
      v (m + ((n'₁ * n'₂ * k : ℕ) : ZMod n) + ((n'₁ * j : ℕ) : ZMod n) + (i : ZMod n)) *
        matrixDiag F ((n'₁ * n'₂ * k + n'₁ * j + i : ℕ) : ℤ)
          (m + ((n'₁ * n'₂ * k : ℕ) : ZMod n) + -((n'₁ * n'₂ * k : ℕ) : ZMod n)) =
      v (m + ((n'₁ * n'₂ * k + (n'₁ * j + i) : ℕ) : ZMod n)) *
        matrixDiag F ((n'₁ * n'₂ * k + (n'₁ * j + i) : ℕ) : ℤ) m := by
    intro k j i
    have hidx : n'₁ * n'₂ * k + n'₁ * j + i = n'₁ * n'₂ * k + (n'₁ * j + i) := by omega
    have h1 : m + ((n'₁ * n'₂ * k : ℕ) : ZMod n) + ((n'₁ * j : ℕ) : ZMod n) + (i : ZMod n) =
        m + ((n'₁ * n'₂ * k + (n'₁ * j + i) : ℕ) : ZMod n) := by push_cast; ring
    have h2 : m + ((n'₁ * n'₂ * k : ℕ) : ZMod n) + -((n'₁ * n'₂ * k : ℕ) : ZMod n) = m := by ring
    rw [h1, h2, hidx]
  have hsimp : ∑ k ∈ Finset.range n'₃, ∑ j ∈ Finset.range n'₂, ∑ i ∈ Finset.range n'₁,
        v (m + ↑(n'₁ * n'₂ * k) + ↑(n'₁ * j) + ↑i) *
          matrixDiag F ↑(n'₁ * n'₂ * k + n'₁ * j + i)
            (m + ↑(n'₁ * n'₂ * k) + -↑(n'₁ * n'₂ * k)) =
      ∑ k ∈ Finset.range n'₃, ∑ j ∈ Finset.range n'₂, ∑ i ∈ Finset.range n'₁,
        v (m + ↑(n'₁ * n'₂ * k + (n'₁ * j + i))) *
          matrixDiag F ↑(n'₁ * n'₂ * k + (n'₁ * j + i)) m :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun i _ ↦ hterm k j i
  rw [hsimp]
  have hinner : ∀ k : ℕ,
      ∑ j ∈ Finset.range n'₂, ∑ i ∈ Finset.range n'₁,
        v (m + ↑(n'₁ * n'₂ * k + (n'₁ * j + i))) *
          matrixDiag F ↑(n'₁ * n'₂ * k + (n'₁ * j + i)) m =
      ∑ t ∈ Finset.range (n'₁ * n'₂),
        v (m + ↑(n'₁ * n'₂ * k + t)) * matrixDiag F ↑(n'₁ * n'₂ * k + t) m :=
    fun k ↦ sum_range_mul_decomp n'₁ n'₂
      (fun t ↦ v (m + ↑(n'₁ * n'₂ * k + t)) * matrixDiag F ↑(n'₁ * n'₂ * k + t) m)
  simp_rw [hinner]
  rw [sum_range_mul_decomp (n'₁ * n'₂) n'₃
    (fun d ↦ v (m + (d : ZMod n)) * matrixDiag F (d : ℤ) m), hprod]

/-- Corollary: three-layer TH-BSGS computes `F *ᵥ v` exactly when `n'₁ * n'₂ * n'₃ = n`. -/
theorem thBsgsLT_eq_mulVec {R : Type*} [CommRing R] {n n'₁ n'₂ n'₃ : ℕ} [NeZero n]
    (hprod : n'₁ * n'₂ * n'₃ = n) (F : Matrix (ZMod n) (ZMod n) R) (v : ZMod n → R) :
    thBsgsLT n'₁ n'₂ n'₃ F v = F.mulVec v :=
  (thBsgsLT_eq_diagLT hprod F v).trans (diagLT_eq_mulVec F v)

/-- Direct equivalence between TH-BSGS (Eq. 6) and BSGS (Eq. 5). -/
theorem thBsgsLT_eq_bsgsLT {R : Type*} [CommRing R] {n n₁ n₂ n'₁ n'₂ n'₃ : ℕ}
    (h12 : n₁ * n₂ = n) (h123 : n'₁ * n'₂ * n'₃ = n)
    (F : Matrix (ZMod n) (ZMod n) R) (v : ZMod n → R) :
    thBsgsLT n'₁ n'₂ n'₃ F v = bsgsLT n₁ n₂ F v :=
  (thBsgsLT_eq_diagLT h123 F v).trans (bsgsLT_eq_diagLT h12 F v).symm

/-! ### Ciphertext Execution of Algorithms 1 (DH-BSGS) and 2 (TH-BSGS) over `ℛ_Q` / `ℛ_{PQ}` -/

/-- Ring-level homomorphic context for evaluating Algorithms 1 and 2 over
`ℛ_Q = ZMod Q[x]/(x^N + 1)` and `ℛ_{PQ} = ZMod (P * Q)[x]/(x^N + 1)`. -/
public structure CKKSLTRingCtx (N α L β : ℕ) where
  /-- Ring dimension positivity `N > 0`. -/
  hN : 0 < N
  /-- Galois rotation generator `g` (typically `g = 5`). -/
  g : ℕ
  /-- `g` is coprime to `2N`. -/
  hg : Nat.Coprime g (2 * N)
  /-- Auxiliary modulus RNS basis `P = p_0 ⋯ p_{α-1}`. -/
  P : RNSBasis α
  /-- Ciphertext modulus RNS basis `Q = q_0 ⋯ q_L`. -/
  Q : RNSBasis (L + 1)
  /-- `P` and `Q` are coprime (`gcd(P, Q) = 1`). -/
  hPQ : Nat.Coprime P.prod Q.prod
  /-- Coefficient lift `ℛ_Q → ℛ_{PQ}` used for `(P * c'_0, P * c'_1)` and lifted plaintexts. -/
  liftPQ : NegacyclicRing N (ZMod Q.prod) → NegacyclicRing N (ZMod (P.prod * Q.prod))
  /-- Reduction of `liftPQ` modulo `Q` is the identity on `ℛ_Q`. -/
  projQ_liftPQ : ∀ x,
    negacyclicMap N (ZMod.castHom (dvd_mul_left Q.prod P.prod) (ZMod Q.prod)) (liftPQ x) = x
  /-- Digit decomposition `Decompose(c, α, β, Q, P) : Fin β → ℛ_{PQ}`. -/
  decomp : NegacyclicRing N (ZMod Q.prod) → Fin β → NegacyclicRing N (ZMod (P.prod * Q.prod))
  /-- CRT reconstruction weights `w : Fin β → ℛ_Q` fixed by all Galois automorphisms. -/
  weights : Fin β → NegacyclicRing N (ZMod Q.prod)
  /-- Galois invariance of the scalar CRT weights `w_b`. -/
  weights_fixed : ∀ (r : ℤ) (b : Fin β),
    rotAuto N (ZMod Q.prod) hN g hg r (weights b) = weights b
  /-- Exact decomposition reconstruction modulo `Q`: `∑ b, proj_Q(decomp(c)_b) * w_b = c`. -/
  decomp_reconstruct : ∀ c,
    keyInnerProd (fun b ↦ negacyclicMap N
      (ZMod.castHom (dvd_mul_left Q.prod P.prod) (ZMod Q.prod)) (decomp c b)) weights = c

namespace CKKSLTRingCtx

variable {N α L β : ℕ} (ctx : CKKSLTRingCtx N α L β)

/-- Projection homomorphism `ℛ_{PQ} →+* ℛ_Q`. -/
public noncomputable def projQ :
    NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod)) →+* NegacyclicRing N (ZMod ctx.Q.prod) :=
  negacyclicMap N (ZMod.castHom (dvd_mul_left ctx.Q.prod ctx.P.prod) (ZMod ctx.Q.prod))

/-- Galois automorphism `φ_r` on `ℛ_Q`. -/
public noncomputable def phiQ (r : ℤ) :
    NegacyclicRing N (ZMod ctx.Q.prod) ≃+* NegacyclicRing N (ZMod ctx.Q.prod) :=
  rotAuto N (ZMod ctx.Q.prod) ctx.hN ctx.g ctx.hg r

/-- Galois automorphism `φ_r` on `ℛ_{PQ}`. -/
public noncomputable def phiPQ (r : ℤ) :
    NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod)) ≃+*
      NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod)) :=
  rotAuto N (ZMod (ctx.P.prod * ctx.Q.prod)) ctx.hN ctx.g ctx.hg r

/-- `projQ` commutes with `φ_r`. -/
theorem projQ_phiPQ (r : ℤ) (x : NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) :
    ctx.projQ (ctx.phiPQ r x) = ctx.phiQ r (ctx.projQ x) :=
  negacyclicMap_rotAuto N ctx.hN _ ctx.g ctx.hg r x

/-- `projQ` sends `ModDown(c)` to `P⁻¹ (projQ c - rem c)` in `ℛ_Q`. -/
theorem mul_modDown (c : NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) :
    (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) * modDownPoly N ctx.hN ctx.P ctx.Q c =
      ctx.projQ c - modDownRemPoly N ctx.hN ctx.P ctx.Q c :=
  mul_modDownPoly_eq_sub_rem N ctx.hN ctx.P ctx.Q ctx.hPQ c

/-- Validity specification for a rotation switching key `swk` for shift `r` under secret key
`s_Q ∈ ℛ_Q` with key-switching noise vector `err : Fin β → ℛ_Q`:
`projQ(swk_{b,0}) + projQ(swk_{b,1}) * s_Q = P * w_b * φ_r(s_Q) + err_b`. -/
public def ValidSwitchKey (sQ : NegacyclicRing N (ZMod ctx.Q.prod)) (r : ℤ)
    (swk : SwitchKey (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) β)
    (err : Fin β → NegacyclicRing N (ZMod ctx.Q.prod)) : Prop :=
  ∀ b : Fin β,
    ctx.projQ (swk.swk0 b) + ctx.projQ (swk.swk1 b) * sQ =
      (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) * ctx.weights b * ctx.phiQ r sQ + err b

/-- Decryption identity modulo `Q` for a hoisted rotation step using `ctx.ValidSwitchKey`. -/
theorem hoistedKeySwitch_projQ_decrypt (sQ : NegacyclicRing N (ZMod ctx.Q.prod)) (r : ℤ)
    (a0 : NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod)))
    (bSrc : NegacyclicRing N (ZMod ctx.Q.prod))
    (swk : SwitchKey (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) β)
    (err : Fin β → NegacyclicRing N (ZMod ctx.Q.prod))
    (hswk : ctx.ValidSwitchKey sQ r swk err) :
    ((hoistedKeySwitch (ctx.phiPQ r) a0 (ctx.decomp bSrc) (swk.hoist (ctx.phiPQ r))).map
        ctx.projQ).decrypt sQ =
      ctx.phiQ r (ctx.projQ a0 +
        (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) * bSrc * sQ) +
      keyInnerProd (fun b ↦ ctx.phiQ r (ctx.projQ (ctx.decomp bSrc b))) err := by
  rw [map_hoistedKeySwitch ctx.projQ (ctx.phiPQ r) (ctx.phiQ r) (ctx.projQ_phiPQ r)]
  have hdec := hoistedKeySwitch_decrypt (ctx.phiQ r) sQ
    (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) (ctx.projQ a0) bSrc
    (fun b ↦ ctx.projQ (ctx.decomp bSrc b)) ctx.weights err (swk.map ctx.projQ)
    (fun b ↦ by simpa [SwitchKey.map_swk0, SwitchKey.map_swk1] using hswk b)
    (ctx.decomp_reconstruct bSrc)
    (ctx.weights_fixed r)
  rw [hdec]
  have hP : ctx.phiQ r (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) =
      (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) := map_natCast _ _
  simp only [map_add, map_mul, hP]

/-! #### Algorithm 1: Double-Hoisted BSGS (DH-BSGS, lines 161–199) -/

/-- Inner baby-step ciphertext `(a_i, b_i)` of Algorithm 1 (lines 170–176, skipping redundant
key-switching at `i = 0` per line 210's `n₁ + n₂ - 2` switching-key count). -/
public noncomputable def dhBabyStep
    (ct' : Ciphertext (NegacyclicRing N (ZMod ctx.Q.prod)))
    (swkInner : ℕ → SwitchKey (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) β)
    (i : ℕ) : Ciphertext (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) :=
  let a0 := (ctx.P.prod : NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) * ctx.liftPQ ct'.c0
  let b0 := (ctx.P.prod : NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) * ctx.liftPQ ct'.c1
  if i = 0 then ⟨a0, b0⟩
  else hoistedKeySwitch (ctx.phiPQ (i : ℤ)) a0 (ctx.decomp ct'.c1)
    ((swkInner i).hoist (ctx.phiPQ (i : ℤ)))

/-- Giant-step inner product `(u_{0,j}, u_{1,j})` of Algorithm 1 (line 180). -/
public noncomputable def dhGiantInner (n₁ : ℕ)
    (ct' : Ciphertext (NegacyclicRing N (ZMod ctx.Q.prod)))
    (swkInner : ℕ → SwitchKey (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) β)
    (f : ℕ → NegacyclicRing N (ZMod ctx.Q.prod)) (j : ℕ) :
    Ciphertext (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) :=
  Ciphertext.sum (Finset.range n₁) fun i ↦
    (ctx.dhBabyStep ct' swkInner i).ptMul
      (ctx.liftPQ (ctx.phiQ (-((n₁ * j : ℕ) : ℤ)) (f (n₁ * j + i))))

/-- Accumulated pre-`ModDown` ciphertext `(c_0, c_1) ∈ ℛ_{PQ}^2` of Algorithm 1 (lines 177–186). -/
public noncomputable def dhBsgsPreModDown (n₁ n₂ : ℕ)
    (ct' : Ciphertext (NegacyclicRing N (ZMod ctx.Q.prod)))
    (swkInner swkOuter : ℕ → SwitchKey (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) β)
    (f : ℕ → NegacyclicRing N (ZMod ctx.Q.prod)) :
    Ciphertext (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) :=
  Ciphertext.sum (Finset.range n₂) fun j ↦
    let u := ctx.dhGiantInner n₁ ct' swkInner f j
    if j = 0 then u
    else
      let u1' := modDownPoly N ctx.hN ctx.P ctx.Q u.c1
      hoistedKeySwitch (ctx.phiPQ ((n₁ * j : ℕ) : ℤ)) u.c0 (ctx.decomp u1')
        ((swkOuter j).hoist (ctx.phiPQ ((n₁ * j : ℕ) : ℤ)))

/-- Final post-`ModDown` ciphertext `(ModDown(c_0), ModDown(c_1)) ∈ ℛ_Q^2` of Algorithm 1
(lines 189–190, before optional rescaling). -/
public noncomputable def dhBsgsEval (n₁ n₂ : ℕ)
    (ct' : Ciphertext (NegacyclicRing N (ZMod ctx.Q.prod)))
    (swkInner swkOuter : ℕ → SwitchKey (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) β)
    (f : ℕ → NegacyclicRing N (ZMod ctx.Q.prod)) :
    Ciphertext (NegacyclicRing N (ZMod ctx.Q.prod)) :=
  let c := ctx.dhBsgsPreModDown n₁ n₂ ct' swkInner swkOuter f
  ⟨modDownPoly N ctx.hN ctx.P ctx.Q c.c0, modDownPoly N ctx.hN ctx.P ctx.Q c.c1⟩

/-- Factored helper for scaled `a_0` decryption under `φ_r`. -/
private theorem phiQ_projQ_scaled_decrypt (sQ : NegacyclicRing N (ZMod ctx.Q.prod))
    (ct' : Ciphertext (NegacyclicRing N (ZMod ctx.Q.prod))) (r : ℤ) :
    ctx.phiQ r (ctx.projQ
        ((ctx.P.prod : NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) * ctx.liftPQ ct'.c0) +
      (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) * ct'.c1 * sQ) =
      (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) * ctx.phiQ r (ct'.decrypt sQ) := by
  have ha0 : ctx.projQ ((ctx.P.prod : NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) *
      ctx.liftPQ ct'.c0) =
      (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) * ct'.c0 := by
    rw [map_mul, map_natCast]; exact congrArg _ (ctx.projQ_liftPQ ct'.c0)
  rw [ha0]
  have hfac : (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) * ct'.c0 +
      (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) * ct'.c1 * sQ =
      (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) * ct'.decrypt sQ := by
    rw [Ciphertext.decrypt_eq]; ring
  rw [hfac, map_mul, map_natCast]

/-- Baby-step decryption identity modulo `Q` for Algorithm 1. -/
theorem dhBabyStep_decrypt (sQ : NegacyclicRing N (ZMod ctx.Q.prod))
    (ct' : Ciphertext (NegacyclicRing N (ZMod ctx.Q.prod)))
    (swkInner : ℕ → SwitchKey (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) β)
    (errInner : ℕ → Fin β → NegacyclicRing N (ZMod ctx.Q.prod))
    (hInner : ∀ i : ℕ, 0 < i → ctx.ValidSwitchKey sQ (i : ℤ) (swkInner i) (errInner i))
    (i : ℕ) :
    ((ctx.dhBabyStep ct' swkInner i).map ctx.projQ).decrypt sQ =
      (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) * ctx.phiQ (i : ℤ) (ct'.decrypt sQ) +
    (if i = 0 then 0 else
      keyInnerProd (fun b ↦ ctx.phiQ (i : ℤ) (ctx.projQ (ctx.decomp ct'.c1 b))) (errInner i)) := by
  unfold dhBabyStep
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte, add_zero, Nat.cast_zero, phiQ, rotAuto_zero, RingEquiv.refl_apply,
      Ciphertext.decrypt_eq, Ciphertext.map_c0, Ciphertext.map_c1, map_mul, map_natCast,
      projQ, ctx.projQ_liftPQ]
    ring
  · simp only [hi, ↓reduceIte]
    rw [ctx.hoistedKeySwitch_projQ_decrypt sQ (i : ℤ) _ ct'.c1 (swkInner i) (errInner i)
      (hInner i (Nat.pos_of_ne_zero hi))]
    congr 1
    exact ctx.phiQ_projQ_scaled_decrypt sQ ct' (i : ℤ)

/-- **Algorithm 1 (DH-BSGS) Noiseless Correctness Theorem** (lines 161–191):
when switching-key errors and `ModDown` remainders vanish, Algorithm 1 outputs a ciphertext
whose exact decryption in `ℛ_Q` equals the homomorphic linear transformation
`∑_{d=0}^{n₁ n₂ - 1} φ_d(ct'.decrypt s) * f_d`. -/
theorem dhBsgs_noiseless_correct (n₁ n₂ : ℕ)
    (sQ : NegacyclicRing N (ZMod ctx.Q.prod))
    (ct' : Ciphertext (NegacyclicRing N (ZMod ctx.Q.prod)))
    (swkInner swkOuter : ℕ → SwitchKey (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) β)
    (f : ℕ → NegacyclicRing N (ZMod ctx.Q.prod))
    (hInner : ∀ i, 0 < i → i < n₁ → ctx.ValidSwitchKey sQ (i : ℤ) (swkInner i) (fun _ ↦ 0))
    (hOuter : ∀ j, 0 < j → j < n₂ →
      ctx.ValidSwitchKey sQ ((n₁ * j : ℕ) : ℤ) (swkOuter j) (fun _ ↦ 0))
    (hRemOuter : ∀ j, 0 < j → j < n₂ →
      modDownRemPoly N ctx.hN ctx.P ctx.Q (ctx.dhGiantInner n₁ ct' swkInner f j).c1 = 0)
    (hRemFinal0 : modDownRemPoly N ctx.hN ctx.P ctx.Q
      (ctx.dhBsgsPreModDown n₁ n₂ ct' swkInner swkOuter f).c0 = 0)
    (hRemFinal1 : modDownRemPoly N ctx.hN ctx.P ctx.Q
      (ctx.dhBsgsPreModDown n₁ n₂ ct' swkInner swkOuter f).c1 = 0) :
    (ctx.dhBsgsEval n₁ n₂ ct' swkInner swkOuter f).decrypt sQ =
      ∑ d ∈ Finset.range (n₁ * n₂), ctx.phiQ (d : ℤ) (ct'.decrypt sQ) * f d := by
  have hunitZ : IsUnit (ctx.P.prod : ZMod ctx.Q.prod) :=
    (ZMod.isUnit_iff_coprime ctx.P.prod ctx.Q.prod).mpr ctx.hPQ
  have hunitP : IsUnit (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) := by
    simpa [map_natCast] using hunitZ.map (AdjoinRoot.of (negacyclicPoly N (ZMod ctx.Q.prod)))
  apply hunitP.mul_left_cancel
  set c := ctx.dhBsgsPreModDown n₁ n₂ ct' swkInner swkOuter f
  have hfinal : (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) *
      (ctx.dhBsgsEval n₁ n₂ ct' swkInner swkOuter f).decrypt sQ =
      (c.map ctx.projQ).decrypt sQ := by
    unfold dhBsgsEval
    rw [Ciphertext.decrypt_eq, Ciphertext.decrypt_eq, Ciphertext.map_c0, Ciphertext.map_c1,
      mul_add, ← mul_assoc, ctx.mul_modDown c.c0, ctx.mul_modDown c.c1,
      hRemFinal0, hRemFinal1, sub_zero, sub_zero]
  rw [hfinal]
  have hbaby : ∀ i ∈ Finset.range n₁,
      ((ctx.dhBabyStep ct' swkInner i).map ctx.projQ).decrypt sQ =
        (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) * ctx.phiQ (i : ℤ) (ct'.decrypt sQ) := by
    intro i hi
    have hi' : i < n₁ := Finset.mem_range.mp hi
    by_cases h0 : i = 0
    · subst h0
      unfold dhBabyStep
      simp only [↓reduceIte, Nat.cast_zero, phiQ, rotAuto_zero, RingEquiv.refl_apply,
        Ciphertext.decrypt_eq, Ciphertext.map_c0, Ciphertext.map_c1, map_mul, map_natCast,
        projQ, ctx.projQ_liftPQ]
      ring
    · have hkey0 : keyInnerProd
          (fun b ↦ ctx.phiQ (i : ℤ) (ctx.projQ (ctx.decomp ct'.c1 b))) (fun _ ↦ 0) = 0 := by
        rw [keyInnerProd_eq]; simp
      unfold dhBabyStep
      simp only [h0, ↓reduceIte]
      rw [ctx.hoistedKeySwitch_projQ_decrypt sQ (i : ℤ) _ ct'.c1 (swkInner i) (fun _ ↦ 0)
        (hInner i (Nat.pos_of_ne_zero h0) hi'), hkey0, add_zero]
      exact ctx.phiQ_projQ_scaled_decrypt sQ ct' (i : ℤ)
  have hgiant : ∀ j : ℕ,
      ((ctx.dhGiantInner n₁ ct' swkInner f j).map ctx.projQ).decrypt sQ =
        (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) *
          ∑ i ∈ Finset.range n₁,
            ctx.phiQ (i : ℤ) (ct'.decrypt sQ) *
              ctx.phiQ (-((n₁ * j : ℕ) : ℤ)) (f (n₁ * j + i)) := by
    intro j
    unfold dhGiantInner
    rw [Ciphertext.decrypt_eq, Ciphertext.map_c0, Ciphertext.map_c1, Ciphertext.sum_c0,
      Ciphertext.sum_c1, map_sum, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Ciphertext.ptMul_c0, Ciphertext.ptMul_c1, map_mul, projQ, ctx.projQ_liftPQ]
    have hbi := hbaby i hi
    rw [Ciphertext.decrypt_eq, Ciphertext.map_c0, Ciphertext.map_c1] at hbi
    calc ctx.phiQ (-((n₁ * j : ℕ) : ℤ)) (f (n₁ * j + i)) *
            ctx.projQ (ctx.dhBabyStep ct' swkInner i).c0 +
          ctx.phiQ (-((n₁ * j : ℕ) : ℤ)) (f (n₁ * j + i)) *
            ctx.projQ (ctx.dhBabyStep ct' swkInner i).c1 * sQ
        = ctx.phiQ (-((n₁ * j : ℕ) : ℤ)) (f (n₁ * j + i)) *
            (ctx.projQ (ctx.dhBabyStep ct' swkInner i).c0 +
              ctx.projQ (ctx.dhBabyStep ct' swkInner i).c1 * sQ) := by ring
      _ = ctx.phiQ (-((n₁ * j : ℕ) : ℤ)) (f (n₁ * j + i)) *
            ((ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) *
              ctx.phiQ (i : ℤ) (ct'.decrypt sQ)) := by rw [hbi]
      _ = (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) *
            (ctx.phiQ (i : ℤ) (ct'.decrypt sQ) *
              ctx.phiQ (-((n₁ * j : ℕ) : ℤ)) (f (n₁ * j + i))) := by ring
  change ((ctx.dhBsgsPreModDown n₁ n₂ ct' swkInner swkOuter f).map ctx.projQ).decrypt sQ = _
  unfold dhBsgsPreModDown
  rw [Ciphertext.decrypt_eq, Ciphertext.map_c0, Ciphertext.map_c1, Ciphertext.sum_c0,
    Ciphertext.sum_c1, map_sum, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  have houter : ∑ j ∈ Finset.range n₂,
      (ctx.projQ (if j = 0 then ctx.dhGiantInner n₁ ct' swkInner f j
        else hoistedKeySwitch (ctx.phiPQ ((n₁ * j : ℕ) : ℤ))
          (ctx.dhGiantInner n₁ ct' swkInner f j).c0
          (ctx.decomp (modDownPoly N ctx.hN ctx.P ctx.Q
            (ctx.dhGiantInner n₁ ct' swkInner f j).c1))
          ((swkOuter j).hoist (ctx.phiPQ ((n₁ * j : ℕ) : ℤ)))).c0 +
       ctx.projQ (if j = 0 then ctx.dhGiantInner n₁ ct' swkInner f j
        else hoistedKeySwitch (ctx.phiPQ ((n₁ * j : ℕ) : ℤ))
          (ctx.dhGiantInner n₁ ct' swkInner f j).c0
          (ctx.decomp (modDownPoly N ctx.hN ctx.P ctx.Q
            (ctx.dhGiantInner n₁ ct' swkInner f j).c1))
          ((swkOuter j).hoist (ctx.phiPQ ((n₁ * j : ℕ) : ℤ)))).c1 * sQ) =
      ∑ j ∈ Finset.range n₂,
        (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) *
          ∑ i ∈ Finset.range n₁,
            ctx.phiQ ((n₁ * j + i : ℕ) : ℤ) (ct'.decrypt sQ) * f (n₁ * j + i) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < n₂ := Finset.mem_range.mp hj
    by_cases hj0 : j = 0
    · subst hj0
      simp only [↓reduceIte, mul_zero, zero_add]
      have hg0 := hgiant 0
      rw [Ciphertext.decrypt_eq, Ciphertext.map_c0, Ciphertext.map_c1] at hg0
      simpa [phiQ, rotAuto_zero] using hg0
    · simp only [hj0, ↓reduceIte]
      set u := ctx.dhGiantInner n₁ ct' swkInner f j
      have hks := ctx.hoistedKeySwitch_projQ_decrypt sQ ((n₁ * j : ℕ) : ℤ) u.c0
        (modDownPoly N ctx.hN ctx.P ctx.Q u.c1) (swkOuter j) (fun _ ↦ 0)
        (hOuter j (Nat.pos_of_ne_zero hj0) hj')
      have hkey0 : keyInnerProd (fun b ↦ ctx.phiQ ((n₁ * j : ℕ) : ℤ)
          (ctx.projQ (ctx.decomp (modDownPoly N ctx.hN ctx.P ctx.Q u.c1) b))) (fun _ ↦ 0) = 0 := by
        rw [keyInnerProd_eq]; simp
      rw [Ciphertext.decrypt_eq, Ciphertext.map_c0, Ciphertext.map_c1, hkey0, add_zero] at hks
      rw [hks, ctx.mul_modDown u.c1, hRemOuter j (Nat.pos_of_ne_zero hj0) hj', sub_zero]
      have hgj := hgiant j
      rw [Ciphertext.decrypt_eq, Ciphertext.map_c0, Ciphertext.map_c1] at hgj
      rw [hgj, map_mul, map_natCast, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul]
      congr 1
      · simp only [phiQ, rotAuto_apply_comp, Nat.cast_add]
      · simp only [phiQ, rotAuto_apply_comp, add_neg_cancel, rotAuto_zero, RingEquiv.refl_apply]
  rw [houter, ← Finset.mul_sum, sum_range_mul_decomp n₁ n₂
    (fun d ↦ ctx.phiQ (d : ℤ) (ct'.decrypt sQ) * f d)]

/-! #### Algorithm 2: Proposed Triple-Hoisted BSGS (TH-BSGS, lines 230–273) -/

/-- Phase 1 of Algorithm 2 (lines 239–244): computes `(a_i, b_i)` for `0 ≤ i < n'₁`. -/
public noncomputable def thPhase1
    (ct' : Ciphertext (NegacyclicRing N (ZMod ctx.Q.prod)))
    (swkInner : ℕ → SwitchKey (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) β)
    (i : ℕ) : Ciphertext (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) :=
  ctx.dhBabyStep ct' swkInner i

/-- Phase 2 of Algorithm 2 (lines 245–246): computes `d_i = Decompose(ModDown(b_i))` for
`1 ≤ i < n'₁` (and `d_0 = Decompose(c'_1)` at `i = 0`, line 239). -/
public noncomputable def thPhase2Decomp
    (ct' : Ciphertext (NegacyclicRing N (ZMod ctx.Q.prod)))
    (swkInner : ℕ → SwitchKey (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) β)
    (i : ℕ) : Fin β → NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod)) :=
  if i = 0 then ctx.decomp ct'.c1
  else ctx.decomp (modDownPoly N ctx.hN ctx.P ctx.Q (ctx.thPhase1 ct' swkInner i).c1)

/-- Phase 3 of Algorithm 2 (lines 249–254): computes `(a_{n'₁ j + i}, b_{n'₁ j + i})` for
`0 ≤ i < n'₁`, `0 ≤ j < n'₂` with delayed `ModDown` on `a_i`. -/
public noncomputable def thPhase3 (n'₁ : ℕ)
    (ct' : Ciphertext (NegacyclicRing N (ZMod ctx.Q.prod)))
    (swkInner swkMid : ℕ → SwitchKey (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) β)
    (i j : ℕ) : Ciphertext (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) :=
  let base := ctx.thPhase1 ct' swkInner i
  if j = 0 then base
  else hoistedKeySwitch (ctx.phiPQ ((n'₁ * j : ℕ) : ℤ)) base.c0
    (ctx.thPhase2Decomp ct' swkInner i)
    ((swkMid j).hoist (ctx.phiPQ ((n'₁ * j : ℕ) : ℤ)))

/-- Phase 4 of Algorithm 2 (lines 255, 257, with repaired upper bound `0 ≤ t < n'₁ n'₂`):
computes `(u_{0,k}, u_{1,k}) = ∑_{j < n'₂} ∑_{i < n'₁} (a_{n'₁ j + i}, b_{n'₁ j + i}) * f̂_{…}`. -/
public noncomputable def thPhase4 (n'₁ n'₂ : ℕ)
    (ct' : Ciphertext (NegacyclicRing N (ZMod ctx.Q.prod)))
    (swkInner swkMid : ℕ → SwitchKey (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) β)
    (f : ℕ → NegacyclicRing N (ZMod ctx.Q.prod)) (k : ℕ) :
    Ciphertext (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) :=
  Ciphertext.sum (Finset.range n'₂) fun j ↦
    Ciphertext.sum (Finset.range n'₁) fun i ↦
      (ctx.thPhase3 n'₁ ct' swkInner swkMid i j).ptMul
        (ctx.liftPQ (ctx.phiQ (-((n'₁ * n'₂ * k : ℕ) : ℤ)) (f (n'₁ * n'₂ * k + n'₁ * j + i))))

/-- Phase 5 of Algorithm 2 (lines 255–262): accumulates `(c_0, c_1) ∈ ℛ_{PQ}^2` across
`0 ≤ k < n'₃`. -/
public noncomputable def thBsgsPreModDown (n'₁ n'₂ n'₃ : ℕ)
    (ct' : Ciphertext (NegacyclicRing N (ZMod ctx.Q.prod)))
    (swkInner swkMid swkOuter :
      ℕ → SwitchKey (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) β)
    (f : ℕ → NegacyclicRing N (ZMod ctx.Q.prod)) :
    Ciphertext (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) :=
  Ciphertext.sum (Finset.range n'₃) fun k ↦
    let u := ctx.thPhase4 n'₁ n'₂ ct' swkInner swkMid f k
    if k = 0 then u
    else
      let u1' := modDownPoly N ctx.hN ctx.P ctx.Q u.c1
      hoistedKeySwitch (ctx.phiPQ ((n'₁ * n'₂ * k : ℕ) : ℤ)) u.c0 (ctx.decomp u1')
        ((swkOuter k).hoist (ctx.phiPQ ((n'₁ * n'₂ * k : ℕ) : ℤ)))

/-- Phase 6 (ModDown stage) of Algorithm 2 (lines 265–266):
returns `(ModDown(c_0), ModDown(c_1)) ∈ ℛ_Q^2`. -/
public noncomputable def thBsgsEval (n'₁ n'₂ n'₃ : ℕ)
    (ct' : Ciphertext (NegacyclicRing N (ZMod ctx.Q.prod)))
    (swkInner swkMid swkOuter :
      ℕ → SwitchKey (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) β)
    (f : ℕ → NegacyclicRing N (ZMod ctx.Q.prod)) :
    Ciphertext (NegacyclicRing N (ZMod ctx.Q.prod)) :=
  let c := ctx.thBsgsPreModDown n'₁ n'₂ n'₃ ct' swkInner swkMid swkOuter f
  ⟨modDownPoly N ctx.hN ctx.P ctx.Q c.c0, modDownPoly N ctx.hN ctx.P ctx.Q c.c1⟩

/-- Equation lemma for `thPhase2Decomp`. -/
theorem thPhase2Decomp_eq (ct' : Ciphertext (NegacyclicRing N (ZMod ctx.Q.prod)))
    (swkInner : ℕ → SwitchKey (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) β) (i : ℕ) :
    ctx.thPhase2Decomp ct' swkInner i =
      if i = 0 then ctx.decomp ct'.c1
      else ctx.decomp (modDownPoly N ctx.hN ctx.P ctx.Q (ctx.thPhase1 ct' swkInner i).c1) := by
  unfold thPhase2Decomp; rfl

/-- Equation lemma for `thPhase3`. -/
theorem thPhase3_eq (n'₁ : ℕ) (ct' : Ciphertext (NegacyclicRing N (ZMod ctx.Q.prod)))
    (swkInner swkMid : ℕ → SwitchKey (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) β)
    (i j : ℕ) :
    ctx.thPhase3 n'₁ ct' swkInner swkMid i j =
      if j = 0 then ctx.thPhase1 ct' swkInner i
      else hoistedKeySwitch (ctx.phiPQ ((n'₁ * j : ℕ) : ℤ))
        (ctx.thPhase1 ct' swkInner i).c0 (ctx.thPhase2Decomp ct' swkInner i)
        ((swkMid j).hoist (ctx.phiPQ ((n'₁ * j : ℕ) : ℤ))) := by
  unfold thPhase3; rfl

/-- Equation lemma for `thPhase4`. -/
theorem thPhase4_eq (n'₁ n'₂ : ℕ) (ct' : Ciphertext (NegacyclicRing N (ZMod ctx.Q.prod)))
    (swkInner swkMid : ℕ → SwitchKey (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) β)
    (f : ℕ → NegacyclicRing N (ZMod ctx.Q.prod)) (k : ℕ) :
    ctx.thPhase4 n'₁ n'₂ ct' swkInner swkMid f k =
      Ciphertext.sum (Finset.range n'₂) fun j ↦
        Ciphertext.sum (Finset.range n'₁) fun i ↦
          (ctx.thPhase3 n'₁ ct' swkInner swkMid i j).ptMul
            (ctx.liftPQ (ctx.phiQ (-((n'₁ * n'₂ * k : ℕ) : ℤ))
              (f (n'₁ * n'₂ * k + n'₁ * j + i)))) := by
  unfold thPhase4; rfl

/-- Equation lemma for `thBsgsPreModDown`. -/
theorem thBsgsPreModDown_eq (n'₁ n'₂ n'₃ : ℕ)
    (ct' : Ciphertext (NegacyclicRing N (ZMod ctx.Q.prod)))
    (swkInner swkMid swkOuter :
      ℕ → SwitchKey (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) β)
    (f : ℕ → NegacyclicRing N (ZMod ctx.Q.prod)) :
    ctx.thBsgsPreModDown n'₁ n'₂ n'₃ ct' swkInner swkMid swkOuter f =
      Ciphertext.sum (Finset.range n'₃) fun k ↦
        if k = 0 then ctx.thPhase4 n'₁ n'₂ ct' swkInner swkMid f k
        else hoistedKeySwitch (ctx.phiPQ ((n'₁ * n'₂ * k : ℕ) : ℤ))
          (ctx.thPhase4 n'₁ n'₂ ct' swkInner swkMid f k).c0
          (ctx.decomp (modDownPoly N ctx.hN ctx.P ctx.Q
            (ctx.thPhase4 n'₁ n'₂ ct' swkInner swkMid f k).c1))
          ((swkOuter k).hoist (ctx.phiPQ ((n'₁ * n'₂ * k : ℕ) : ℤ))) := by
  unfold thBsgsPreModDown; rfl

/-- Equation lemma for `thBsgsEval`. -/
theorem thBsgsEval_eq (n'₁ n'₂ n'₃ : ℕ)
    (ct' : Ciphertext (NegacyclicRing N (ZMod ctx.Q.prod)))
    (swkInner swkMid swkOuter :
      ℕ → SwitchKey (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) β)
    (f : ℕ → NegacyclicRing N (ZMod ctx.Q.prod)) :
    ctx.thBsgsEval n'₁ n'₂ n'₃ ct' swkInner swkMid swkOuter f =
      ⟨modDownPoly N ctx.hN ctx.P ctx.Q
          (ctx.thBsgsPreModDown n'₁ n'₂ n'₃ ct' swkInner swkMid swkOuter f).c0,
       modDownPoly N ctx.hN ctx.P ctx.Q
          (ctx.thBsgsPreModDown n'₁ n'₂ n'₃ ct' swkInner swkMid swkOuter f).c1⟩ := by
  unfold thBsgsEval; rfl

/-- **Delayed-`ModDown` Phase 3 Decryption Identity (Algorithm 2, lines 242–254)**:
explicitly tracks the exact error propagation across Phases 1–3, including the delayed-`ModDown`
remainder `-φ_{n'₁ j}(modDownRemPoly(b_i) * s_Q)` from postponing `ModDown` on `a_i`. -/
theorem thPhase3_decrypt_with_error (n'₁ : ℕ)
    (sQ : NegacyclicRing N (ZMod ctx.Q.prod))
    (ct' : Ciphertext (NegacyclicRing N (ZMod ctx.Q.prod)))
    (swkInner swkMid : ℕ → SwitchKey (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) β)
    (errInner errMid : ℕ → Fin β → NegacyclicRing N (ZMod ctx.Q.prod))
    (hInner : ∀ i : ℕ, 0 < i → ctx.ValidSwitchKey sQ (i : ℤ) (swkInner i) (errInner i))
    (hMid : ∀ j : ℕ, 0 < j → ctx.ValidSwitchKey sQ ((n'₁ * j : ℕ) : ℤ) (swkMid j) (errMid j))
    (i j : ℕ) :
    ((ctx.thPhase3 n'₁ ct' swkInner swkMid i j).map ctx.projQ).decrypt sQ =
      (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) *
        ctx.phiQ ((n'₁ * j + i : ℕ) : ℤ) (ct'.decrypt sQ) +
      (if j = 0 then
        (if i = 0 then 0 else
          keyInnerProd (fun b ↦ ctx.phiQ (i : ℤ) (ctx.projQ (ctx.decomp ct'.c1 b))) (errInner i))
      else
        ctx.phiQ ((n'₁ * j : ℕ) : ℤ)
          ((if i = 0 then 0 else
            keyInnerProd (fun b ↦ ctx.phiQ (i : ℤ) (ctx.projQ (ctx.decomp ct'.c1 b)))
              (errInner i) -
            modDownRemPoly N ctx.hN ctx.P ctx.Q (ctx.thPhase1 ct' swkInner i).c1 * sQ)) +
        keyInnerProd (fun b ↦ ctx.phiQ ((n'₁ * j : ℕ) : ℤ)
          (ctx.projQ (ctx.thPhase2Decomp ct' swkInner i b))) (errMid j)) := by
  unfold thPhase3
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte, mul_zero, zero_add]
    exact ctx.dhBabyStep_decrypt sQ ct' swkInner errInner hInner i
  · simp only [hj, ↓reduceIte]
    set base := ctx.thPhase1 ct' swkInner i
    have hbase := ctx.dhBabyStep_decrypt sQ ct' swkInner errInner hInner i
    have hbase_eq : ctx.projQ base.c0 + ctx.projQ base.c1 * sQ =
        (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) * ctx.phiQ (i : ℤ) (ct'.decrypt sQ) +
        (if i = 0 then 0 else
          keyInnerProd (fun b ↦ ctx.phiQ (i : ℤ) (ctx.projQ (ctx.decomp ct'.c1 b)))
            (errInner i)) := by
      simpa [base, thPhase1, Ciphertext.decrypt_eq, Ciphertext.map_c0, Ciphertext.map_c1]
        using hbase
    by_cases hi : i = 0
    · subst hi
      have hdecomp0 : ctx.thPhase2Decomp ct' swkInner 0 = ctx.decomp ct'.c1 := by
        unfold thPhase2Decomp; simp
      rw [hdecomp0]
      rw [ctx.hoistedKeySwitch_projQ_decrypt sQ ((n'₁ * j : ℕ) : ℤ) base.c0 ct'.c1 (swkMid j)
        (errMid j) (hMid j (Nat.pos_of_ne_zero hj))]
      simp only [↓reduceIte, map_zero, zero_add, add_zero]
      exact congrArg (· + _) (ctx.phiQ_projQ_scaled_decrypt sQ ct' ((n'₁ * j : ℕ) : ℤ))
    · have hdecompi : ctx.thPhase2Decomp ct' swkInner i =
          ctx.decomp (modDownPoly N ctx.hN ctx.P ctx.Q base.c1) := by
        unfold thPhase2Decomp; simp [hi, base]
      rw [hdecompi]
      rw [ctx.hoistedKeySwitch_projQ_decrypt sQ ((n'₁ * j : ℕ) : ℤ) base.c0
        (modDownPoly N ctx.hN ctx.P ctx.Q base.c1) (swkMid j) (errMid j)
        (hMid j (Nat.pos_of_ne_zero hj))]
      simp only [hi, ↓reduceIte] at hbase_eq ⊢
      rw [ctx.mul_modDown base.c1]
      have hinner_id : ctx.projQ base.c0 +
          (ctx.projQ base.c1 - modDownRemPoly N ctx.hN ctx.P ctx.Q base.c1) * sQ =
          (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) * ctx.phiQ (i : ℤ) (ct'.decrypt sQ) +
          (keyInnerProd (fun b ↦ ctx.phiQ (i : ℤ) (ctx.projQ (ctx.decomp ct'.c1 b))) (errInner i) -
            modDownRemPoly N ctx.hN ctx.P ctx.Q base.c1 * sQ) := by
        calc ctx.projQ base.c0 +
              (ctx.projQ base.c1 - modDownRemPoly N ctx.hN ctx.P ctx.Q base.c1) * sQ
            = (ctx.projQ base.c0 + ctx.projQ base.c1 * sQ) -
                modDownRemPoly N ctx.hN ctx.P ctx.Q base.c1 * sQ := by ring
          _ = (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) *
                ctx.phiQ (i : ℤ) (ct'.decrypt sQ) +
                (keyInnerProd (fun b ↦ ctx.phiQ (i : ℤ) (ctx.projQ (ctx.decomp ct'.c1 b)))
                  (errInner i) - modDownRemPoly N ctx.hN ctx.P ctx.Q base.c1 * sQ) := by
              rw [hbase_eq]; ring
      rw [hinner_id, map_add, map_mul, map_natCast]
      have hcomp : ctx.phiQ ((n'₁ * j : ℕ) : ℤ) (ctx.phiQ (i : ℤ) (ct'.decrypt sQ)) =
          ctx.phiQ ((n'₁ * j + i : ℕ) : ℤ) (ct'.decrypt sQ) := by
        simp only [phiQ, rotAuto_apply_comp, Nat.cast_add]
      rw [hcomp, add_assoc]

/-- **Main Theorem: Algorithm 2 (Proposed TH-BSGS) Noiseless Correctness** (lines 230–273):
when switching-key errors and `ModDown` remainders vanish across Phases 1–6, Algorithm 2
outputs a ciphertext in `ℛ_Q^2` whose exact decryption under `s_Q` equals the full homomorphic
linear transformation `∑_{d=0}^{n'₁ n'₂ n'₃ - 1} φ_d(ct'.decrypt s_Q) * f_d`. -/
theorem thBsgs_noiseless_correct (n'₁ n'₂ n'₃ : ℕ)
    (sQ : NegacyclicRing N (ZMod ctx.Q.prod))
    (ct' : Ciphertext (NegacyclicRing N (ZMod ctx.Q.prod)))
    (swkInner swkMid swkOuter :
      ℕ → SwitchKey (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) β)
    (f : ℕ → NegacyclicRing N (ZMod ctx.Q.prod))
    (hInner : ∀ i, 0 < i → i < n'₁ → ctx.ValidSwitchKey sQ (i : ℤ) (swkInner i) (fun _ ↦ 0))
    (hMid : ∀ j, 0 < j → j < n'₂ →
      ctx.ValidSwitchKey sQ ((n'₁ * j : ℕ) : ℤ) (swkMid j) (fun _ ↦ 0))
    (hOuter : ∀ k, 0 < k → k < n'₃ →
      ctx.ValidSwitchKey sQ ((n'₁ * n'₂ * k : ℕ) : ℤ) (swkOuter k) (fun _ ↦ 0))
    (hRemMid : ∀ i, 0 < i → i < n'₁ →
      modDownRemPoly N ctx.hN ctx.P ctx.Q (ctx.thPhase1 ct' swkInner i).c1 = 0)
    (hRemOuter : ∀ k, 0 < k → k < n'₃ →
      modDownRemPoly N ctx.hN ctx.P ctx.Q (ctx.thPhase4 n'₁ n'₂ ct' swkInner swkMid f k).c1 = 0)
    (hRemFinal0 : modDownRemPoly N ctx.hN ctx.P ctx.Q
      (ctx.thBsgsPreModDown n'₁ n'₂ n'₃ ct' swkInner swkMid swkOuter f).c0 = 0)
    (hRemFinal1 : modDownRemPoly N ctx.hN ctx.P ctx.Q
      (ctx.thBsgsPreModDown n'₁ n'₂ n'₃ ct' swkInner swkMid swkOuter f).c1 = 0) :
    (ctx.thBsgsEval n'₁ n'₂ n'₃ ct' swkInner swkMid swkOuter f).decrypt sQ =
      ∑ d ∈ Finset.range (n'₁ * n'₂ * n'₃), ctx.phiQ (d : ℤ) (ct'.decrypt sQ) * f d := by
  have hunitZ : IsUnit (ctx.P.prod : ZMod ctx.Q.prod) :=
    (ZMod.isUnit_iff_coprime ctx.P.prod ctx.Q.prod).mpr ctx.hPQ
  have hunitP : IsUnit (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) := by
    simpa [map_natCast] using hunitZ.map (AdjoinRoot.of (negacyclicPoly N (ZMod ctx.Q.prod)))
  apply hunitP.mul_left_cancel
  set c := ctx.thBsgsPreModDown n'₁ n'₂ n'₃ ct' swkInner swkMid swkOuter f
  have hfinal : (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) *
      (ctx.thBsgsEval n'₁ n'₂ n'₃ ct' swkInner swkMid swkOuter f).decrypt sQ =
      (c.map ctx.projQ).decrypt sQ := by
    unfold thBsgsEval
    rw [Ciphertext.decrypt_eq, Ciphertext.decrypt_eq, Ciphertext.map_c0, Ciphertext.map_c1,
      mul_add, ← mul_assoc, ctx.mul_modDown c.c0, ctx.mul_modDown c.c1,
      hRemFinal0, hRemFinal1, sub_zero, sub_zero]
  rw [hfinal]
  have hp1 : ∀ i, i < n'₁ →
      ((ctx.thPhase1 ct' swkInner i).map ctx.projQ).decrypt sQ =
        (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) * ctx.phiQ (i : ℤ) (ct'.decrypt sQ) := by
    intro i hi
    unfold thPhase1 dhBabyStep
    by_cases h0 : i = 0
    · subst h0
      simp only [↓reduceIte, Nat.cast_zero, phiQ, rotAuto_zero, RingEquiv.refl_apply,
        Ciphertext.decrypt_eq, Ciphertext.map_c0, Ciphertext.map_c1, map_mul, map_natCast,
        projQ, ctx.projQ_liftPQ]
      ring
    · simp only [h0, ↓reduceIte]
      have hkey0 : keyInnerProd
          (fun b ↦ ctx.phiQ (i : ℤ) (ctx.projQ (ctx.decomp ct'.c1 b))) (fun _ ↦ 0) = 0 := by
        rw [keyInnerProd_eq]; simp
      rw [ctx.hoistedKeySwitch_projQ_decrypt sQ (i : ℤ) _ ct'.c1 (swkInner i) (fun _ ↦ 0)
        (hInner i (Nat.pos_of_ne_zero h0) hi), hkey0, add_zero]
      exact ctx.phiQ_projQ_scaled_decrypt sQ ct' (i : ℤ)
  have hp3 : ∀ i j, i < n'₁ → j < n'₂ →
      ((ctx.thPhase3 n'₁ ct' swkInner swkMid i j).map ctx.projQ).decrypt sQ =
        (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) *
          ctx.phiQ ((n'₁ * j + i : ℕ) : ℤ) (ct'.decrypt sQ) := by
    intro i j hi hj
    unfold thPhase3
    by_cases hj0 : j = 0
    · subst hj0
      simp only [↓reduceIte, mul_zero, zero_add]
      exact hp1 i hi
    · simp only [hj0, ↓reduceIte]
      set base := ctx.thPhase1 ct' swkInner i
      have hkey0 : ∀ d : Fin β → NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod)),
          keyInnerProd (fun b ↦ ctx.phiQ ((n'₁ * j : ℕ) : ℤ)
            (ctx.projQ (d b))) (fun _ ↦ 0) = 0 := fun d ↦ by rw [keyInnerProd_eq]; simp
      by_cases hi0 : i = 0
      · subst hi0
        have hdecomp0 : ctx.thPhase2Decomp ct' swkInner 0 = ctx.decomp ct'.c1 := by
          unfold thPhase2Decomp; simp
        rw [hdecomp0, ctx.hoistedKeySwitch_projQ_decrypt sQ ((n'₁ * j : ℕ) : ℤ) base.c0 ct'.c1
          (swkMid j) (fun _ ↦ 0) (hMid j (Nat.pos_of_ne_zero hj0) hj), hkey0, add_zero, add_zero]
        exact ctx.phiQ_projQ_scaled_decrypt sQ ct' ((n'₁ * j : ℕ) : ℤ)
      · have hdecompi : ctx.thPhase2Decomp ct' swkInner i =
            ctx.decomp (modDownPoly N ctx.hN ctx.P ctx.Q base.c1) := by
          unfold thPhase2Decomp; simp [hi0, base]
        rw [hdecompi, ctx.hoistedKeySwitch_projQ_decrypt sQ ((n'₁ * j : ℕ) : ℤ) base.c0
          (modDownPoly N ctx.hN ctx.P ctx.Q base.c1) (swkMid j) (fun _ ↦ 0)
          (hMid j (Nat.pos_of_ne_zero hj0) hj), hkey0, add_zero, ctx.mul_modDown base.c1,
          hRemMid i (Nat.pos_of_ne_zero hi0) hi, sub_zero]
        have hbase := hp1 i hi
        rw [Ciphertext.decrypt_eq, Ciphertext.map_c0, Ciphertext.map_c1] at hbase
        change ctx.phiQ ((n'₁ * j : ℕ) : ℤ) (ctx.projQ base.c0 + ctx.projQ base.c1 * sQ) = _
        rw [hbase, map_mul, map_natCast]
        congr 1
        simp only [phiQ, rotAuto_apply_comp, Nat.cast_add]
  have hp4 : ∀ k : ℕ,
      ((ctx.thPhase4 n'₁ n'₂ ct' swkInner swkMid f k).map ctx.projQ).decrypt sQ =
        (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) *
          ∑ j ∈ Finset.range n'₂, ∑ i ∈ Finset.range n'₁,
            ctx.phiQ ((n'₁ * j + i : ℕ) : ℤ) (ct'.decrypt sQ) *
              ctx.phiQ (-((n'₁ * n'₂ * k : ℕ) : ℤ)) (f (n'₁ * n'₂ * k + n'₁ * j + i)) := by
    intro k
    unfold thPhase4
    rw [Ciphertext.decrypt_eq, Ciphertext.map_c0, Ciphertext.map_c1, Ciphertext.sum_c0,
      Ciphertext.sum_c1, map_sum, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Ciphertext.sum_c0, Ciphertext.sum_c1, map_sum, map_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Ciphertext.ptMul_c0, Ciphertext.ptMul_c1, map_mul, projQ, ctx.projQ_liftPQ]
    have h3 := hp3 i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
    rw [Ciphertext.decrypt_eq, Ciphertext.map_c0, Ciphertext.map_c1] at h3
    calc ctx.phiQ (-((n'₁ * n'₂ * k : ℕ) : ℤ)) (f (n'₁ * n'₂ * k + n'₁ * j + i)) *
            ctx.projQ (ctx.thPhase3 n'₁ ct' swkInner swkMid i j).c0 +
          ctx.phiQ (-((n'₁ * n'₂ * k : ℕ) : ℤ)) (f (n'₁ * n'₂ * k + n'₁ * j + i)) *
            ctx.projQ (ctx.thPhase3 n'₁ ct' swkInner swkMid i j).c1 * sQ
        = ctx.phiQ (-((n'₁ * n'₂ * k : ℕ) : ℤ)) (f (n'₁ * n'₂ * k + n'₁ * j + i)) *
            (ctx.projQ (ctx.thPhase3 n'₁ ct' swkInner swkMid i j).c0 +
              ctx.projQ (ctx.thPhase3 n'₁ ct' swkInner swkMid i j).c1 * sQ) := by ring
      _ = ctx.phiQ (-((n'₁ * n'₂ * k : ℕ) : ℤ)) (f (n'₁ * n'₂ * k + n'₁ * j + i)) *
            ((ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) *
              ctx.phiQ ((n'₁ * j + i : ℕ) : ℤ) (ct'.decrypt sQ)) := by rw [h3]
      _ = (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) *
            (ctx.phiQ ((n'₁ * j + i : ℕ) : ℤ) (ct'.decrypt sQ) *
              ctx.phiQ (-((n'₁ * n'₂ * k : ℕ) : ℤ)) (f (n'₁ * n'₂ * k + n'₁ * j + i))) := by ring
  change ((ctx.thBsgsPreModDown n'₁ n'₂ n'₃ ct' swkInner swkMid swkOuter f).map ctx.projQ).decrypt
    sQ = _
  unfold thBsgsPreModDown
  rw [Ciphertext.decrypt_eq, Ciphertext.map_c0, Ciphertext.map_c1, Ciphertext.sum_c0,
    Ciphertext.sum_c1, map_sum, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  have houter : ∑ k ∈ Finset.range n'₃,
      (ctx.projQ (if k = 0 then ctx.thPhase4 n'₁ n'₂ ct' swkInner swkMid f k
        else hoistedKeySwitch (ctx.phiPQ ((n'₁ * n'₂ * k : ℕ) : ℤ))
          (ctx.thPhase4 n'₁ n'₂ ct' swkInner swkMid f k).c0
          (ctx.decomp (modDownPoly N ctx.hN ctx.P ctx.Q
            (ctx.thPhase4 n'₁ n'₂ ct' swkInner swkMid f k).c1))
          ((swkOuter k).hoist (ctx.phiPQ ((n'₁ * n'₂ * k : ℕ) : ℤ)))).c0 +
       ctx.projQ (if k = 0 then ctx.thPhase4 n'₁ n'₂ ct' swkInner swkMid f k
        else hoistedKeySwitch (ctx.phiPQ ((n'₁ * n'₂ * k : ℕ) : ℤ))
          (ctx.thPhase4 n'₁ n'₂ ct' swkInner swkMid f k).c0
          (ctx.decomp (modDownPoly N ctx.hN ctx.P ctx.Q
            (ctx.thPhase4 n'₁ n'₂ ct' swkInner swkMid f k).c1))
          ((swkOuter k).hoist (ctx.phiPQ ((n'₁ * n'₂ * k : ℕ) : ℤ)))).c1 * sQ) =
      ∑ k ∈ Finset.range n'₃,
        (ctx.P.prod : NegacyclicRing N (ZMod ctx.Q.prod)) *
          ∑ j ∈ Finset.range n'₂, ∑ i ∈ Finset.range n'₁,
            ctx.phiQ ((n'₁ * n'₂ * k + (n'₁ * j + i) : ℕ) : ℤ) (ct'.decrypt sQ) *
              f (n'₁ * n'₂ * k + (n'₁ * j + i)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < n'₃ := Finset.mem_range.mp hk
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, mul_zero, zero_add]
      have h40 := hp4 0
      rw [Ciphertext.decrypt_eq, Ciphertext.map_c0, Ciphertext.map_c1] at h40
      simpa [phiQ, rotAuto_zero] using h40
    · simp only [hk0, ↓reduceIte]
      set u := ctx.thPhase4 n'₁ n'₂ ct' swkInner swkMid f k
      have hks := ctx.hoistedKeySwitch_projQ_decrypt sQ ((n'₁ * n'₂ * k : ℕ) : ℤ) u.c0
        (modDownPoly N ctx.hN ctx.P ctx.Q u.c1) (swkOuter k) (fun _ ↦ 0)
        (hOuter k (Nat.pos_of_ne_zero hk0) hk')
      have hkey0 : keyInnerProd (fun b ↦ ctx.phiQ ((n'₁ * n'₂ * k : ℕ) : ℤ)
          (ctx.projQ (ctx.decomp (modDownPoly N ctx.hN ctx.P ctx.Q u.c1) b))) (fun _ ↦ 0) = 0 := by
        rw [keyInnerProd_eq]; simp
      rw [Ciphertext.decrypt_eq, Ciphertext.map_c0, Ciphertext.map_c1, hkey0, add_zero] at hks
      rw [hks, ctx.mul_modDown u.c1, hRemOuter k (Nat.pos_of_ne_zero hk0) hk', sub_zero]
      have h4k := hp4 k
      rw [Ciphertext.decrypt_eq, Ciphertext.map_c0, Ciphertext.map_c1] at h4k
      rw [h4k, map_mul, map_natCast, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul]
      have hidx : n'₁ * n'₂ * k + n'₁ * j + i = n'₁ * n'₂ * k + (n'₁ * j + i) := by omega
      rw [hidx]
      congr 1
      · simp only [phiQ, rotAuto_apply_comp, Nat.cast_add]
      · simp only [phiQ, rotAuto_apply_comp, add_neg_cancel, rotAuto_zero, RingEquiv.refl_apply]
  rw [houter, ← Finset.mul_sum]
  congr 1
  have hinner : ∀ k : ℕ,
      ∑ j ∈ Finset.range n'₂, ∑ i ∈ Finset.range n'₁,
        ctx.phiQ ((n'₁ * n'₂ * k + (n'₁ * j + i) : ℕ) : ℤ) (ct'.decrypt sQ) *
          f (n'₁ * n'₂ * k + (n'₁ * j + i)) =
      ∑ t ∈ Finset.range (n'₁ * n'₂),
        ctx.phiQ ((n'₁ * n'₂ * k + t : ℕ) : ℤ) (ct'.decrypt sQ) *
          f (n'₁ * n'₂ * k + t) :=
    fun k ↦ sum_range_mul_decomp n'₁ n'₂
      (fun t ↦ ctx.phiQ ((n'₁ * n'₂ * k + t : ℕ) : ℤ) (ct'.decrypt sQ) * f (n'₁ * n'₂ * k + t))
  simp_rw [hinner]
  exact sum_range_mul_decomp (n'₁ * n'₂) n'₃
    (fun d ↦ ctx.phiQ (d : ℤ) (ct'.decrypt sQ) * f d)

/-- **Equivalence of Algorithm 2 (TH-BSGS) and Algorithm 1 (DH-BSGS)**:
whenever `n₁ * n₂ = n'₁ * n'₂ * n'₃`, Algorithm 2 and Algorithm 1 decrypt to the exact
same polynomial in `ℛ_Q`. -/
theorem thBsgs_eq_dhBsgs_noiseless (n₁ n₂ n'₁ n'₂ n'₃ : ℕ) (heq : n₁ * n₂ = n'₁ * n'₂ * n'₃)
    (sQ : NegacyclicRing N (ZMod ctx.Q.prod))
    (ct' : Ciphertext (NegacyclicRing N (ZMod ctx.Q.prod)))
    (swkDH1 swkDH2 swkTH1 swkTH2 swkTH3 :
      ℕ → SwitchKey (NegacyclicRing N (ZMod (ctx.P.prod * ctx.Q.prod))) β)
    (f : ℕ → NegacyclicRing N (ZMod ctx.Q.prod))
    (hDH1 : ∀ i, 0 < i → i < n₁ → ctx.ValidSwitchKey sQ (i : ℤ) (swkDH1 i) (fun _ ↦ 0))
    (hDH2 : ∀ j, 0 < j → j < n₂ →
      ctx.ValidSwitchKey sQ ((n₁ * j : ℕ) : ℤ) (swkDH2 j) (fun _ ↦ 0))
    (hDHRem : ∀ j, 0 < j → j < n₂ →
      modDownRemPoly N ctx.hN ctx.P ctx.Q (ctx.dhGiantInner n₁ ct' swkDH1 f j).c1 = 0)
    (hDHFinal0 : modDownRemPoly N ctx.hN ctx.P ctx.Q
      (ctx.dhBsgsPreModDown n₁ n₂ ct' swkDH1 swkDH2 f).c0 = 0)
    (hDHFinal1 : modDownRemPoly N ctx.hN ctx.P ctx.Q
      (ctx.dhBsgsPreModDown n₁ n₂ ct' swkDH1 swkDH2 f).c1 = 0)
    (hTH1 : ∀ i, 0 < i → i < n'₁ → ctx.ValidSwitchKey sQ (i : ℤ) (swkTH1 i) (fun _ ↦ 0))
    (hTH2 : ∀ j, 0 < j → j < n'₂ →
      ctx.ValidSwitchKey sQ ((n'₁ * j : ℕ) : ℤ) (swkTH2 j) (fun _ ↦ 0))
    (hTH3 : ∀ k, 0 < k → k < n'₃ →
      ctx.ValidSwitchKey sQ ((n'₁ * n'₂ * k : ℕ) : ℤ) (swkTH3 k) (fun _ ↦ 0))
    (hTHRemMid : ∀ i, 0 < i → i < n'₁ →
      modDownRemPoly N ctx.hN ctx.P ctx.Q (ctx.thPhase1 ct' swkTH1 i).c1 = 0)
    (hTHRemOut : ∀ k, 0 < k → k < n'₃ →
      modDownRemPoly N ctx.hN ctx.P ctx.Q (ctx.thPhase4 n'₁ n'₂ ct' swkTH1 swkTH2 f k).c1 = 0)
    (hTHFinal0 : modDownRemPoly N ctx.hN ctx.P ctx.Q
      (ctx.thBsgsPreModDown n'₁ n'₂ n'₃ ct' swkTH1 swkTH2 swkTH3 f).c0 = 0)
    (hTHFinal1 : modDownRemPoly N ctx.hN ctx.P ctx.Q
      (ctx.thBsgsPreModDown n'₁ n'₂ n'₃ ct' swkTH1 swkTH2 swkTH3 f).c1 = 0) :
    (ctx.thBsgsEval n'₁ n'₂ n'₃ ct' swkTH1 swkTH2 swkTH3 f).decrypt sQ =
      (ctx.dhBsgsEval n₁ n₂ ct' swkDH1 swkDH2 f).decrypt sQ := by
  rw [ctx.thBsgs_noiseless_correct n'₁ n'₂ n'₃ sQ ct' swkTH1 swkTH2 swkTH3 f hTH1 hTH2 hTH3
    hTHRemMid hTHRemOut hTHFinal0 hTHFinal1,
    ctx.dhBsgs_noiseless_correct n₁ n₂ sQ ct' swkDH1 swkDH2 f hDH1 hDH2 hDHRem
      hDHFinal0 hDHFinal1, heq]

end CKKSLTRingCtx

/-! ### Formalization Note Counterexample (Algorithm 2 lines 255 & 257 Upper Bound) -/

/-- **Formalization Note Counterexample (Algorithm 2, lines 255 & 257)**:
Lines 255 and 257 write `∑_{i=0}^{n'₁ n'₂}` (`n'₁ n'₂ + 1` terms) instead of
`∑_{i=0}^{n'₁ n'₂ - 1}` (`n'₁ n'₂` terms). With `n = 4`, `n'₁ = 2`, `n'₂ = 2`, `n'₃ = 1`,
`F = 1`, and `v = (1, 1, 1, 1)`, summing `i` over `Finset.range (2 * 2 + 1)` double-counts
diagonal `0` (`2 ≠ 1 = thBsgsLT 2 2 1 F v 0`). -/
theorem thBsgs_alg2_upper_bound_counterexample :
    let F : Matrix (ZMod 4) (ZMod 4) ℤ := 1
    let v : ZMod 4 → ℤ := fun _ ↦ 1
    (∑ i ∈ Finset.range (2 * 2 + 1), slotRot v (i : ℤ) 0 * matrixDiag F (i : ℤ) 0) ≠
      thBsgsLT 2 2 1 F v 0 := by
  decide

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness (`N = 16`, `n = 8`, `β = 2`) -/

/-- Canonical coefficient lift `ℛ_Q → ℛ_{PQ}` preserving residues modulo `Q`. -/
private noncomputable def canonLiftPQ {N α m : ℕ} (hN : 0 < N)
    (P : RNSBasis α) (Q : RNSBasis m) (x : NegacyclicRing N (ZMod Q.prod)) :
    NegacyclicRing N (ZMod (P.prod * Q.prod)) :=
  AdjoinRoot.mk (negacyclicPoly N (ZMod (P.prod * Q.prod)))
    (∑ i ∈ Finset.range N, Polynomial.monomial i
      (((AdjoinRoot.modByMonicHom (negacyclicPoly_monic hN (ZMod Q.prod)) x).coeff i).val :
        ZMod (P.prod * Q.prod)))

private theorem projQ_canonLiftPQ {N α m : ℕ} (hN : 0 < N)
    (P : RNSBasis α) (Q : RNSBasis m) (x : NegacyclicRing N (ZMod Q.prod)) :
    negacyclicMap N (ZMod.castHom (dvd_mul_left Q.prod P.prod) (ZMod Q.prod))
      (canonLiftPQ hN P Q x) = x := by
  have : NeZero Q.prod := ⟨Q.prod_pos.ne'⟩
  have hmk : ∀ p : (ZMod (P.prod * Q.prod))[X],
      negacyclicMap N (ZMod.castHom (dvd_mul_left Q.prod P.prod) (ZMod Q.prod))
        (AdjoinRoot.mk (negacyclicPoly N (ZMod (P.prod * Q.prod))) p) =
      AdjoinRoot.mk (negacyclicPoly N (ZMod Q.prod))
        (p.map (ZMod.castHom (dvd_mul_left Q.prod P.prod) (ZMod Q.prod))) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      simp only [map_add, Polynomial.map_add, ihp, ihq]
    | monomial k a =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
        negacyclicMap_of, negacyclicMap_root]
  unfold canonLiftPQ
  rw [hmk, Polynomial.map_sum]
  have hsum : (∑ i ∈ Finset.range N, (Polynomial.monomial i
      (((AdjoinRoot.modByMonicHom (negacyclicPoly_monic hN (ZMod Q.prod)) x).coeff i).val :
        ZMod (P.prod * Q.prod))).map
        (ZMod.castHom (dvd_mul_left Q.prod P.prod) (ZMod Q.prod))) =
      AdjoinRoot.modByMonicHom (negacyclicPoly_monic hN (ZMod Q.prod)) x := by
    have hasSum : AdjoinRoot.modByMonicHom (negacyclicPoly_monic hN (ZMod Q.prod)) x =
        ∑ i ∈ Finset.range N, Polynomial.monomial i
          ((AdjoinRoot.modByMonicHom (negacyclicPoly_monic hN (ZMod Q.prod)) x).coeff i) := by
      rcases subsingleton_or_nontrivial (ZMod Q.prod) with _ | _
      · exact Subsingleton.elim _ _
      · induction x using AdjoinRoot.induction_on with
        | ih p =>
          rw [AdjoinRoot.modByMonicHom_mk]
          have hdeg := Polynomial.degree_modByMonic_lt p (negacyclicPoly_monic hN (ZMod Q.prod))
          have hnat : (negacyclicPoly N (ZMod Q.prod)).degree = (N : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree (negacyclicPoly_monic hN (ZMod Q.prod)).ne_zero,
              negacyclicPoly_natDegree hN (ZMod Q.prod)]
          rw [hnat] at hdeg
          exact (Polynomial.as_sum_range_C_mul_X_pow' (p %ₘ negacyclicPoly N (ZMod Q.prod)) (n := N)
            (by
              by_cases h0 : p %ₘ negacyclicPoly N (ZMod Q.prod) = 0
              · simp [h0, hN]
              · exact WithBot.coe_lt_coe.mp (by
                  rwa [Polynomial.degree_eq_natDegree h0] at hdeg))).trans
            (Finset.sum_congr rfl fun i _ ↦ Polynomial.C_mul_X_pow_eq_monomial)
    conv_rhs => rw [hasSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.map_monomial, map_natCast, ZMod.natCast_zmod_val]
  rw [hsum]
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    rw [AdjoinRoot.modByMonicHom_mk, AdjoinRoot.mk_eq_mk]
    have hdiv := Polynomial.modByMonic_add_div p (negacyclicPoly N (ZMod Q.prod))
    refine ⟨-(p /ₘ negacyclicPoly N (ZMod Q.prod)), ?_⟩
    calc p %ₘ negacyclicPoly N (ZMod Q.prod) - p
        = p %ₘ negacyclicPoly N (ZMod Q.prod) -
            (p %ₘ negacyclicPoly N (ZMod Q.prod) +
              negacyclicPoly N (ZMod Q.prod) * (p /ₘ negacyclicPoly N (ZMod Q.prod))) := by
            rw [hdiv]
      _ = negacyclicPoly N (ZMod Q.prod) * -(p /ₘ negacyclicPoly N (ZMod Q.prod)) := by ring

/-- Concrete non-degenerate RNS basis `Q = 17 * 97` (`L = 1`, `2` coprime prime limbs). -/
private def witnessBasisQ : RNSBasis 2 where
  moduli := ![17, 97]
  two_le := fun j ↦ by fin_cases j <;> decide
  pairwise_coprime := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [Nat.Coprime]

/-- Concrete non-degenerate auxiliary RNS basis `P = 113` (`α = 1`, coprime to `Q`). -/
private def witnessBasisP : RNSBasis 1 where
  moduli := ![113]
  two_le := fun j ↦ by fin_cases j; decide
  pairwise_coprime := fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd rfl hij

/-- **Unconditional Non-Degenerate Joint-Hypothesis Witness for Algorithm 2 (TH-BSGS)**:
instantiates `CKKSLTRingCtx` and EVERY hypothesis of `thBsgs_noiseless_correct` simultaneously
on genuine nontrivial parameters `N = 16`, `g = 5`, `n = 8 = 2 * 2 * 2` (so all three loops
`i = 1`, `j = 1`, `k = 1` execute non-vacuously), `Q = 17 * 97` (`L + 1 = 2` RNS limbs),
`P = 113` (`α = 1`), `β = 2` distinct RNS digit groups with explicit CRT weights, nontrivial
secret key `s_Q = x`, nontrivial ciphertext `ct' = (1 + 3x, 2 + x)`, and `8` distinct nonzero
diagonal polynomials `f_d`. -/
theorem thBsgs_joint_nonvacuity :
    ∃ (ctx : CKKSLTRingCtx 16 1 1 2)
      (sQ : NegacyclicRing 16 (ZMod ctx.Q.prod))
      (ct' : Ciphertext (NegacyclicRing 16 (ZMod ctx.Q.prod)))
      (swkInner swkMid swkOuter :
        ℕ → SwitchKey (NegacyclicRing 16 (ZMod (ctx.P.prod * ctx.Q.prod))) 2)
      (f : ℕ → NegacyclicRing 16 (ZMod ctx.Q.prod)),
      ctx.Q.prod = 17 * 97 ∧
      ctx.P.prod = 113 ∧
      sQ ≠ 0 ∧
      ct'.c0 ≠ 0 ∧
      ct'.c1 ≠ 0 ∧
      (∀ i : ℕ, 0 < i → i < 2 → ctx.ValidSwitchKey sQ (i : ℤ) (swkInner i) (fun _ ↦ 0)) ∧
      (∀ j : ℕ, 0 < j → j < 2 → ctx.ValidSwitchKey sQ ((2 * j : ℕ) : ℤ) (swkMid j) (fun _ ↦ 0)) ∧
      (∀ k : ℕ, 0 < k → k < 2 →
        ctx.ValidSwitchKey sQ ((2 * 2 * k : ℕ) : ℤ) (swkOuter k) (fun _ ↦ 0)) ∧
      (∀ i : ℕ, 0 < i → i < 2 →
        modDownRemPoly 16 ctx.hN ctx.P ctx.Q (ctx.thPhase1 ct' swkInner i).c1 = 0) ∧
      (∀ k : ℕ, 0 < k → k < 2 →
        modDownRemPoly 16 ctx.hN ctx.P ctx.Q (ctx.thPhase4 2 2 ct' swkInner swkMid f k).c1 = 0) ∧
      modDownRemPoly 16 ctx.hN ctx.P ctx.Q
        (ctx.thBsgsPreModDown 2 2 2 ct' swkInner swkMid swkOuter f).c0 = 0 ∧
      modDownRemPoly 16 ctx.hN ctx.P ctx.Q
        (ctx.thBsgsPreModDown 2 2 2 ct' swkInner swkMid swkOuter f).c1 = 0 ∧
      (ctx.thBsgsEval 2 2 2 ct' swkInner swkMid swkOuter f).decrypt sQ =
        ∑ d ∈ Finset.range (2 * 2 * 2), ctx.phiQ (d : ℤ) (ct'.decrypt sQ) * f d := by
  have hQprod : witnessBasisQ.prod = 17 * 97 := by
    rw [RNSBasis.prod_eq, Fin.prod_univ_two]; rfl
  have hPprod : witnessBasisP.prod = 113 := by
    rw [RNSBasis.prod_eq, Fin.prod_univ_one]; rfl
  have hPQ : Nat.Coprime witnessBasisP.prod witnessBasisQ.prod := by
    rw [hPprod, hQprod]; decide
  have hN : (0 : ℕ) < 16 := by omega
  have hg : Nat.Coprime 5 (2 * 16) := by decide
  let w0Z : ZMod witnessBasisQ.prod := (1164 : ZMod witnessBasisQ.prod)
  let w1Z : ZMod witnessBasisQ.prod := (486 : ZMod witnessBasisQ.prod)
  have hwSum : w0Z + w1Z = 1 := by
    have h1649 : (1164 + 486 : ℕ) = witnessBasisQ.prod + 1 := by rw [hQprod]
    change ((1164 : ℕ) : ZMod witnessBasisQ.prod) + ((486 : ℕ) : ZMod witnessBasisQ.prod) = 1
    rw [← Nat.cast_add, h1649, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  let weights : Fin 2 → NegacyclicRing 16 (ZMod witnessBasisQ.prod) :=
    ![AdjoinRoot.of (negacyclicPoly 16 (ZMod witnessBasisQ.prod)) w0Z,
      AdjoinRoot.of (negacyclicPoly 16 (ZMod witnessBasisQ.prod)) w1Z]
  let ctx : CKKSLTRingCtx 16 1 1 2 :=
    { hN := hN
      g := 5
      hg := hg
      P := witnessBasisP
      Q := witnessBasisQ
      hPQ := hPQ
      liftPQ := canonLiftPQ hN witnessBasisP witnessBasisQ
      projQ_liftPQ := projQ_canonLiftPQ hN witnessBasisP witnessBasisQ
      decomp := fun c _ ↦ canonLiftPQ hN witnessBasisP witnessBasisQ c
      weights := weights
      weights_fixed := fun r b ↦ by
        fin_cases b <;> exact rotAuto_of 16 _ hN 5 hg r _
      decomp_reconstruct := fun c ↦ by
        rw [keyInnerProd_eq, Fin.sum_univ_two]
        simp only [projQ_canonLiftPQ, weights, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, ← mul_add, ← map_add, hwSum, map_one, mul_one] }
  let sQ : NegacyclicRing 16 (ZMod ctx.Q.prod) := negacyclicRoot 16 (ZMod ctx.Q.prod)
  let ct' : Ciphertext (NegacyclicRing 16 (ZMod ctx.Q.prod)) :=
    ⟨1 + (3 : NegacyclicRing 16 (ZMod ctx.Q.prod)) * sQ,
     (2 : NegacyclicRing 16 (ZMod ctx.Q.prod)) + sQ⟩
  let mkSwk : ℤ → SwitchKey (NegacyclicRing 16 (ZMod (ctx.P.prod * ctx.Q.prod))) 2 := fun r ↦
    let mask : Fin 2 → NegacyclicRing 16 (ZMod ctx.Q.prod) := ![1 + sQ, 2 + 5 * sQ]
    ⟨fun b ↦ (ctx.P.prod : NegacyclicRing 16 (ZMod (ctx.P.prod * ctx.Q.prod))) *
        ctx.liftPQ (ctx.weights b * ctx.phiQ r sQ - mask b * sQ),
     fun b ↦ (ctx.P.prod : NegacyclicRing 16 (ZMod (ctx.P.prod * ctx.Q.prod))) *
        ctx.liftPQ (mask b)⟩
  let swkInner : ℕ → SwitchKey (NegacyclicRing 16 (ZMod (ctx.P.prod * ctx.Q.prod))) 2 :=
    fun i ↦ mkSwk (i : ℤ)
  let swkMid : ℕ → SwitchKey (NegacyclicRing 16 (ZMod (ctx.P.prod * ctx.Q.prod))) 2 :=
    fun j ↦ mkSwk ((2 * j : ℕ) : ℤ)
  let swkOuter : ℕ → SwitchKey (NegacyclicRing 16 (ZMod (ctx.P.prod * ctx.Q.prod))) 2 :=
    fun k ↦ mkSwk ((2 * 2 * k : ℕ) : ℤ)
  let f : ℕ → NegacyclicRing 16 (ZMod ctx.Q.prod) :=
    fun d ↦ AdjoinRoot.of (negacyclicPoly 16 (ZMod ctx.Q.prod)) ((d + 1 : ℕ) : ZMod ctx.Q.prod)
  have hvalid : ∀ r : ℤ, ctx.ValidSwitchKey sQ r (mkSwk r) (fun _ ↦ 0) := by
    intro r b
    dsimp only [CKKSLTRingCtx.ValidSwitchKey, mkSwk]
    simp only [map_mul, map_natCast, CKKSLTRingCtx.projQ, ctx.projQ_liftPQ, add_zero]
    ring
  let projP : NegacyclicRing 16 (ZMod (ctx.P.prod * ctx.Q.prod)) →+*
      NegacyclicRing 16 (ZMod ctx.P.prod) :=
    negacyclicMap 16 (ZMod.castHom (dvd_mul_right ctx.P.prod ctx.Q.prod) (ZMod ctx.P.prod))
  have hprojP_P : projP (ctx.P.prod : NegacyclicRing 16 (ZMod (ctx.P.prod * ctx.Q.prod))) = 0 := by
    rw [map_natCast]
    have h0 : (ctx.P.prod : ZMod ctx.P.prod) = 0 := ZMod.natCast_self _
    rw [← map_natCast (AdjoinRoot.of (negacyclicPoly 16 (ZMod ctx.P.prod))), h0, map_zero]
  have hprojP_swk0 : ∀ r b, projP ((mkSwk r).swk0 b) = 0 := fun r b ↦ by
    dsimp only [mkSwk]; rw [map_mul, hprojP_P, zero_mul]
  have hprojP_swk1 : ∀ r b, projP ((mkSwk r).swk1 b) = 0 := fun r b ↦ by
    dsimp only [mkSwk]; rw [map_mul, hprojP_P, zero_mul]
  have hprojP_phi : ∀ (r : ℤ) x, projP x = 0 → projP (ctx.phiPQ r x) = 0 := by
    intro r x hx
    change negacyclicMap 16 _ (rotAuto 16 _ ctx.hN ctx.g ctx.hg r x) = 0
    rw [negacyclicMap_rotAuto, show negacyclicMap 16 _ x = 0 from hx, map_zero]
  have hprojP_ks : ∀ (r : ℤ) a0 d, projP a0 = 0 →
      projP (hoistedKeySwitch (ctx.phiPQ r) a0 d ((mkSwk r).hoist (ctx.phiPQ r))).c0 = 0 ∧
      projP (hoistedKeySwitch (ctx.phiPQ r) a0 d ((mkSwk r).hoist (ctx.phiPQ r))).c1 = 0 := by
    intro r a0 d ha0
    have hhoist0 : ∀ b, projP (((mkSwk r).hoist (ctx.phiPQ r)).swk0 b) = 0 := by
      intro b
      rw [SwitchKey.hoist_swk0, CKKSLTRingCtx.phiPQ, rotAuto_symm]
      exact hprojP_phi (-r) _ (hprojP_swk0 r b)
    have hhoist1 : ∀ b, projP (((mkSwk r).hoist (ctx.phiPQ r)).swk1 b) = 0 := by
      intro b
      rw [SwitchKey.hoist_swk1, CKKSLTRingCtx.phiPQ, rotAuto_symm]
      exact hprojP_phi (-r) _ (hprojP_swk1 r b)
    constructor
    · rw [hoistedKeySwitch_c0]
      apply hprojP_phi
      rw [map_add, ha0, zero_add, map_keyInnerProd, keyInnerProd_eq]
      exact Finset.sum_eq_zero fun b _ ↦ by rw [hhoist0 b, mul_zero]
    · rw [hoistedKeySwitch_c1]
      apply hprojP_phi
      rw [map_keyInnerProd, keyInnerProd_eq]
      exact Finset.sum_eq_zero fun b _ ↦ by rw [hhoist1 b, mul_zero]
  have hprojP_p1 : ∀ i, projP (ctx.thPhase1 ct' swkInner i).c0 = 0 ∧
      projP (ctx.thPhase1 ct' swkInner i).c1 = 0 := by
    intro i
    unfold CKKSLTRingCtx.thPhase1 CKKSLTRingCtx.dhBabyStep
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte, map_mul, hprojP_P, zero_mul, and_self]
    · simp only [hi, ↓reduceIte]
      exact hprojP_ks (i : ℤ) _ _ (by rw [map_mul, hprojP_P, zero_mul])
  have hprojP_p3 : ∀ i j, projP (ctx.thPhase3 2 ct' swkInner swkMid i j).c0 = 0 ∧
      projP (ctx.thPhase3 2 ct' swkInner swkMid i j).c1 = 0 := by
    intro i j
    unfold CKKSLTRingCtx.thPhase3
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte]; exact hprojP_p1 i
    · simp only [hj, ↓reduceIte]
      exact hprojP_ks ((2 * j : ℕ) : ℤ) _ _ (hprojP_p1 i).1
  have hprojP_p4 : ∀ k, projP (ctx.thPhase4 2 2 ct' swkInner swkMid f k).c0 = 0 ∧
      projP (ctx.thPhase4 2 2 ct' swkInner swkMid f k).c1 = 0 := by
    intro k
    unfold CKKSLTRingCtx.thPhase4
    constructor
    · rw [Ciphertext.sum_c0, map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [Ciphertext.sum_c0, map_sum]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [Ciphertext.ptMul_c0, map_mul, (hprojP_p3 i j).1, mul_zero]
    · rw [Ciphertext.sum_c1, map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [Ciphertext.sum_c1, map_sum]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [Ciphertext.ptMul_c1, map_mul, (hprojP_p3 i j).2, mul_zero]
  have hprojP_pre : projP (ctx.thBsgsPreModDown 2 2 2 ct' swkInner swkMid swkOuter f).c0 = 0 ∧
      projP (ctx.thBsgsPreModDown 2 2 2 ct' swkInner swkMid swkOuter f).c1 = 0 := by
    unfold CKKSLTRingCtx.thBsgsPreModDown
    constructor
    · rw [Ciphertext.sum_c0, map_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte]; exact (hprojP_p4 0).1
      · simp only [hk, ↓reduceIte]
        exact (hprojP_ks ((2 * 2 * k : ℕ) : ℤ) _ _ (hprojP_p4 k).1).1
    · rw [Ciphertext.sum_c1, map_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte]; exact (hprojP_p4 0).2
      · simp only [hk, ↓reduceIte]
        exact (hprojP_ks ((2 * 2 * k : ℕ) : ℤ) _ _ (hprojP_p4 k).1).2
  have hRemMid : ∀ i, 0 < i → i < 2 →
      modDownRemPoly 16 ctx.hN ctx.P ctx.Q (ctx.thPhase1 ct' swkInner i).c1 = 0 :=
    fun i _ _ ↦ modDownRemPoly_eq_zero_of_projP_eq_zero ctx.hN ctx.P ctx.Q _ (hprojP_p1 i).2
  have hRemOut : ∀ k, 0 < k → k < 2 →
      modDownRemPoly 16 ctx.hN ctx.P ctx.Q (ctx.thPhase4 2 2 ct' swkInner swkMid f k).c1 = 0 :=
    fun k _ _ ↦ modDownRemPoly_eq_zero_of_projP_eq_zero ctx.hN ctx.P ctx.Q _ (hprojP_p4 k).2
  have hRem0 : modDownRemPoly 16 ctx.hN ctx.P ctx.Q
      (ctx.thBsgsPreModDown 2 2 2 ct' swkInner swkMid swkOuter f).c0 = 0 :=
    modDownRemPoly_eq_zero_of_projP_eq_zero ctx.hN ctx.P ctx.Q _ hprojP_pre.1
  have hRem1 : modDownRemPoly 16 ctx.hN ctx.P ctx.Q
      (ctx.thBsgsPreModDown 2 2 2 ct' swkInner swkMid swkOuter f).c1 = 0 :=
    modDownRemPoly_eq_zero_of_projP_eq_zero ctx.hN ctx.P ctx.Q _ hprojP_pre.2
  have : Nontrivial (ZMod ctx.Q.prod) :=
    ZMod.nontrivial_iff.mpr (by rw [show ctx.Q.prod = 17 * 97 from hQprod]; decide)
  have hne_poly : ∀ (p : (ZMod ctx.Q.prod)[X]), p ≠ 0 → p.natDegree < 16 →
      AdjoinRoot.mk (negacyclicPoly 16 (ZMod ctx.Q.prod)) p ≠ 0 := fun p hp hdeg ↦ by
    apply AdjoinRoot.mk_ne_zero_of_natDegree_lt (negacyclicPoly_monic hN (ZMod ctx.Q.prod)) hp
    rwa [negacyclicPoly_natDegree hN (ZMod ctx.Q.prod)]
  have hsQ_ne : sQ ≠ 0 := by
    change AdjoinRoot.mk (negacyclicPoly 16 (ZMod ctx.Q.prod)) Polynomial.X ≠ 0
    exact hne_poly Polynomial.X Polynomial.X_ne_zero (by simp)
  have hc0_ne : ct'.c0 ≠ 0 := by
    have heq : ct'.c0 = AdjoinRoot.mk (negacyclicPoly 16 (ZMod ctx.Q.prod))
        (1 + Polynomial.C 3 * Polynomial.X) := by
      rw [map_add, map_one, map_mul, AdjoinRoot.mk_C, map_ofNat, mk_X_eq_negacyclicRoot]
    rw [heq]
    apply hne_poly
    · intro h0
      have hc := congrArg (fun p : (ZMod ctx.Q.prod)[X] ↦ p.coeff 0) h0
      simp only [Polynomial.coeff_add, Polynomial.coeff_one, ↓reduceIte, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_zero, mul_zero, add_zero, Polynomial.coeff_zero] at hc
      exact one_ne_zero hc
    · calc (1 + Polynomial.C (3 : ZMod ctx.Q.prod) * Polynomial.X).natDegree
          ≤ max (1 : (ZMod ctx.Q.prod)[X]).natDegree
              (Polynomial.C (3 : ZMod ctx.Q.prod) * Polynomial.X).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max 0 ((Polynomial.C (3 : ZMod ctx.Q.prod)).natDegree +
              (Polynomial.X : (ZMod ctx.Q.prod)[X]).natDegree) := by
            gcongr
            · simp
            · exact Polynomial.natDegree_mul_le
        _ < 16 := by simp
  have hc1_ne : ct'.c1 ≠ 0 := by
    have heq : ct'.c1 =
        AdjoinRoot.mk (negacyclicPoly 16 (ZMod ctx.Q.prod)) (Polynomial.C 2 + Polynomial.X) := by
      rw [map_add, AdjoinRoot.mk_C, map_ofNat, mk_X_eq_negacyclicRoot]
    rw [heq]
    apply hne_poly
    · intro h0
      have hc := congrArg (fun p : (ZMod ctx.Q.prod)[X] ↦ p.coeff 1) h0
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_one,
        zero_add, Polynomial.coeff_zero] at hc
      exact one_ne_zero hc
    · calc (Polynomial.C (2 : ZMod ctx.Q.prod) + Polynomial.X).natDegree
          ≤ max (Polynomial.C (2 : ZMod ctx.Q.prod)).natDegree
              (Polynomial.X : (ZMod ctx.Q.prod)[X]).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ < 16 := by simp
  refine ⟨ctx, sQ, ct', swkInner, swkMid, swkOuter, f, hQprod, hPprod, hsQ_ne, hc0_ne, hc1_ne,
    fun i _ _ ↦ hvalid (i : ℤ),
    fun j _ _ ↦ hvalid ((2 * j : ℕ) : ℤ),
    fun k _ _ ↦ hvalid ((2 * 2 * k : ℕ) : ℤ),
    hRemMid, hRemOut, hRem0, hRem1,
    ctx.thBsgs_noiseless_correct 2 2 2 sQ ct' swkInner swkMid swkOuter f
      (fun i _ _ ↦ hvalid (i : ℤ))
      (fun j _ _ ↦ hvalid ((2 * j : ℕ) : ℤ))
      (fun k _ _ ↦ hvalid ((2 * 2 * k : ℕ) : ℤ))
      hRemMid hRemOut hRem0 hRem1⟩

end Papers.arxiv_2605_17222
