module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Sandeep Damera, John S. Baras,
   "Stability Buys Time: A Re-Keying Game for Encrypted Multi-Agent Control", arXiv:2607.12742,
   https://arxiv.org/abs/2607.12742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.SIS.Polynomial
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CKKS Algebraic Ring, Leakage Primitive, and Fisher Information Growth

Formalizes Section 3.2–3.3 (`apte:subsec:ckks`, `apte:subsec:loop`), Section 4.2
(`apte:subsec:leakage`), and Section 6.4 (`apte:subsec:exp_rank`) of Damera and Baras,
*Stability Buys Time: A Re-Keying Game for Encrypted Multi-Agent Control* (`arXiv:2607.12742`).

Uses the canonical upstream negacyclic ring `Cslib.Negacyclic (ZMod q) N` and polynomial-quotient
isomorphism `Cslib.Crypto.negacyclicEquiv` representing $R_q = \mathbb{Z}_q[X]/(X^N + 1)$.

## Main definitions

- `CKKSCiphertext`, `IsTernaryKey`, `CKKSInvariant`: CKKS ciphertext pair `(c0, c1)` in $R_q^2$,
  ternary key predicate, and decryption invariant $c_0 + c_1 s = \Delta z + e \pmod q$
  (`apte:eq:ckks`).
- `approxDecrypt`, `approxDecryptVec`: approximate real decryption $\tilde{z} = z + e / \Delta$
  (`apte:eq:dec`).
- `homAdd`, `homSmul`, `homMatrixMul`: homomorphic addition ($\oplus$) and plaintext-linear
  evaluation ($\odot$, `apte:eq:encloop`).
- `leakageMatrix`: negacyclic multiplication matrix `Cslib.rotMatrix ct.c1.coeffs` (`apte:eq:leak`).
- `frobNormSq`, `cumulativeFisherTrace`: cumulative Fisher information trace
  $\mathrm{tr}\!\left(\sum_{k < K} M(k)^\top M(k)\right)$ (`apte:subsec:exp_rank`).

## Main results

- `ckks_leakage_iff`, `ckks_leakage_rotMatrix_iff`, `ckks_leakage_adjoinRoot_iff`: equivalence
  between `apte:eq:ckks` and the negacyclic linear leakage constraint `apte:eq:leak`.
- `ckks_key_recovery_of_isUnit`, `ckks_single_ciphertext_full_rank`: a single ciphertext with
  invertible $c_1$ yields a full-rank $N \times N$ system uniquely determining $s$.
- `ckks_homAdd_invariant`, `ckks_homSmul_invariant`, `ckks_homMatrixMul_invariant`: homomorphic
  operations preserve the CKKS invariant under the same key $s$.
- `fisher_trace_saturates_of_contraction`, `fisher_trace_linear_growth_of_fresh`: structural
  dichotomy between contractive in-place evolution (bounded Fisher trace) and fresh-measurement
  re-encryption under a fixed key (linear growth).
-/

public section

namespace Papers.arxiv_2607_12742

open Matrix

section CKKSRing

/-- A CKKS ciphertext pair `(c0, c1) ∈ R_q^2` over the negacyclic ring
$R_q = \mathbb{Z}_q[X] / (X^N + 1)$ (`apte:subsec:ckks`, `main.tex:239`). -/
@[ext]
structure CKKSCiphertext (N q : ℕ) where
  /-- First ciphertext ring element $c_0 \in R_q$. -/
  c0 : Cslib.Negacyclic (ZMod q) N
  /-- Second ciphertext ring element $c_1 \in R_q$. -/
  c1 : Cslib.Negacyclic (ZMod q) N

/-- Ternary secret-key predicate: every coefficient of $s \in R_q$ lies in $\{-1, 0, 1\}$
(`apte:subsec:ckks`, `main.tex:239`). -/
def IsTernaryKey {N q : ℕ} (s : Cslib.Negacyclic (ZMod q) N) : Prop :=
  ∀ i : Fin N, s.coeffs i = -1 ∨ s.coeffs i = 0 ∨ s.coeffs i = 1

/-- The CKKS encryption/decryption ring invariant $c_0 + c_1 s = \Delta z + e \pmod q$
(`apte:eq:ckks`, `main.tex:242`). -/
def CKKSInvariant {N q : ℕ} (ct : CKKSCiphertext N q)
    (s z e : Cslib.Negacyclic (ZMod q) N) (Δ : ZMod q) : Prop :=
  ct.c0 + ct.c1 * s = Δ • z + e

/-- Approximate real-valued CKKS decryption $\tilde{z} = z + e / \Delta$
(`apte:eq:dec`, `main.tex:247`). -/
noncomputable def approxDecrypt (z e Δ : ℝ) : ℝ :=
  z + e / Δ

/-- Vector form of approximate CKKS decryption $\tilde{z}_i = z_i + e_i / \Delta$
(`apte:eq:dec`, `main.tex:247`). -/
noncomputable def approxDecryptVec {ι : Type*} (z e : ι → ℝ) (Δ : ℝ) : ι → ℝ :=
  fun i ↦ approxDecrypt (z i) (e i) Δ

/-- Homomorphic addition $\mathsf{ct}_1 \oplus \mathsf{ct}_2$ of CKKS ciphertexts
(`apte:subsec:ckks`, `main.tex:251`). -/
def homAdd {N q : ℕ} (ct₁ ct₂ : CKKSCiphertext N q) : CKKSCiphertext N q where
  c0 := ct₁.c0 + ct₂.c0
  c1 := ct₁.c1 + ct₂.c1

/-- Homomorphic plaintext-scalar multiplication $a \odot \mathsf{ct}$
(`apte:subsec:ckks`, `main.tex:251`). -/
def homSmul {N q : ℕ} (a : ZMod q) (ct : CKKSCiphertext N q) : CKKSCiphertext N q where
  c0 := a • ct.c0
  c1 := a • ct.c1

/-- Homomorphic plaintext-matrix multiplication $W \odot \mathsf{ct}$ applied to a vector of
ciphertexts (`apte:eq:encloop`, `main.tex:259`). -/
def homMatrixMul {M N q : ℕ} (W : Matrix (Fin M) (Fin M) (ZMod q))
    (cts : Fin M → CKKSCiphertext N q) : Fin M → CKKSCiphertext N q :=
  fun i ↦
    { c0 := ∑ j : Fin M, W i j • (cts j).c0
      c1 := ∑ j : Fin M, W i j • (cts j).c1 }

/-- Negacyclic coefficient matrix of the ciphertext component $c_1$
(`apte:eq:leak`, `apte:subsec:exp_rank`, `main.tex:302, 503`). -/
def leakageMatrix {N q : ℕ} (ct : CKKSCiphertext N q) : Matrix (Fin N) (Fin N) (ZMod q) :=
  Cslib.rotMatrix ct.c1.coeffs

/-- Equivalence between the CKKS decryption relation `apte:eq:ckks` and the leakage constraint
$c_1 s = \Delta z + e - c_0 \pmod q$ (`apte:eq:leak`, `main.tex:302`). -/
theorem ckks_leakage_iff {N q : ℕ} (ct : CKKSCiphertext N q)
    (s z e : Cslib.Negacyclic (ZMod q) N) (Δ : ZMod q) :
    CKKSInvariant ct s z e Δ ↔ ct.c1 * s = Δ • z + e - ct.c0 := by
  unfold CKKSInvariant
  constructor
  · intro h
    rw [← h]
    abel
  · intro h
    rw [h]
    abel

/-- Coefficient-vector form of the leakage constraint via the negacyclic rotation matrix
`Cslib.rotMatrix` (`apte:eq:leak`, `apte:subsec:exp_rank`, `main.tex:302, 503`). -/
theorem ckks_leakage_rotMatrix_iff {N q : ℕ} (ct : CKKSCiphertext N q)
    (s z e : Cslib.Negacyclic (ZMod q) N) (Δ : ZMod q) :
    CKKSInvariant ct s z e Δ ↔
      leakageMatrix ct *ᵥ s.coeffs = (Δ • z + e - ct.c0).coeffs := by
  rw [ckks_leakage_iff, ← Cslib.Negacyclic.coeffs_injective.eq_iff,
    Cslib.Negacyclic.coeffs_mul, ← Cslib.rotMatrix_mulVec, leakageMatrix]

/-- Polynomial-quotient form of the leakage constraint in
$R_q \cong \mathbb{Z}_q[X]/(X^N + 1)$ via `Cslib.Crypto.negacyclicEquiv`
(`apte:subsec:ckks`, `apte:eq:leak`, `main.tex:239, 302`). -/
theorem ckks_leakage_adjoinRoot_iff {N q : ℕ} [Nontrivial (ZMod q)] (hN : N ≠ 0)
    (ct : CKKSCiphertext N q) (s z e : Cslib.Negacyclic (ZMod q) N) (Δ : ZMod q) :
    CKKSInvariant ct s z e Δ ↔
      Cslib.Crypto.negacyclicEquiv hN ct.c1 * Cslib.Crypto.negacyclicEquiv hN s =
        Cslib.Crypto.negacyclicEquiv hN (Δ • z + e - ct.c0) := by
  rw [ckks_leakage_iff, ← map_mul, (Cslib.Crypto.negacyclicEquiv hN).injective.eq_iff]

/-- Exact key recovery from a single ciphertext with unit component $c_1 \in R_q^\times$
(`apte:subsec:leakage`, `main.tex:306`). -/
theorem ckks_key_recovery_of_isUnit {N q : ℕ} {ct : CKKSCiphertext N q}
    {s z e : Cslib.Negacyclic (ZMod q) N} {Δ : ZMod q}
    (hinv : CKKSInvariant ct s z e Δ) {u : (Cslib.Negacyclic (ZMod q) N)ˣ} (hu : (u : _) = ct.c1) :
    s = (u⁻¹ : _) * (Δ • z + e - ct.c0) := by
  have hleak := (ckks_leakage_iff ct s z e Δ).mp hinv
  rw [← hleak, ← hu, ← mul_assoc, Units.inv_mul, one_mul]

/-- Uniqueness of the secret key from a single tapped ciphertext with invertible $c_1$
(`apte:subsec:leakage`, `main.tex:306`). -/
theorem ckks_key_unique_of_isUnit {N q : ℕ} {ct : CKKSCiphertext N q}
    {s₁ s₂ z e : Cslib.Negacyclic (ZMod q) N} {Δ : ZMod q}
    (hu : IsUnit ct.c1) (h₁ : CKKSInvariant ct s₁ z e Δ) (h₂ : CKKSInvariant ct s₂ z e Δ) :
    s₁ = s₂ := by
  obtain ⟨u, hu⟩ := hu
  rw [ckks_key_recovery_of_isUnit h₁ hu, ckks_key_recovery_of_isUnit h₂ hu]

/-- Invertibility of $c_1 \in R_q$ implies invertibility of its $N \times N$ negacyclic matrix
`leakageMatrix ct` (`apte:subsec:leakage`, `apte:subsec:exp_rank`, `main.tex:306, 503`). -/
theorem isUnit_leakageMatrix_of_isUnit {N q : ℕ} {ct : CKKSCiphertext N q}
    (hu : IsUnit ct.c1) : IsUnit (leakageMatrix ct) := by
  obtain ⟨u, hu⟩ := hu
  let uInv : Cslib.Negacyclic (ZMod q) N := (u⁻¹ : (Cslib.Negacyclic (ZMod q) N)ˣ)
  refine ⟨⟨leakageMatrix ct, Cslib.rotMatrix uInv.coeffs, ?_, ?_⟩, rfl⟩
  · rw [leakageMatrix, ← hu, ← Cslib.rotMatrix_negacyclicMul, ← Cslib.Negacyclic.coeffs_mul]
    have hmul : (u : Cslib.Negacyclic (ZMod q) N) * uInv = 1 := Units.mul_inv u
    rw [hmul, Cslib.Negacyclic.rotMatrix_coeffs_one]
  · rw [leakageMatrix, ← hu, ← Cslib.rotMatrix_negacyclicMul, ← Cslib.Negacyclic.coeffs_mul]
    have hmul : uInv * (u : Cslib.Negacyclic (ZMod q) N) = 1 := Units.inv_mul u
    rw [hmul, Cslib.Negacyclic.rotMatrix_coeffs_one]

/-- Over a prime modulus $q$, a single ciphertext with invertible $c_1$ already produces a
full-rank $N \times N$ linear system in $s$ (`apte:subsec:leakage`, `apte:subsec:exp_rank`,
`main.tex:306, 503`). -/
theorem ckks_single_ciphertext_full_rank {N q : ℕ} [Fact (Nat.Prime q)]
    {ct : CKKSCiphertext N q} (hu : IsUnit ct.c1) :
    (leakageMatrix ct).rank = N := by
  have hmat : IsUnit (leakageMatrix ct) := isUnit_leakageMatrix_of_isUnit hu
  rw [Matrix.rank_of_isUnit _ hmat, Fintype.card_fin]

/-- Homomorphic addition preserves the CKKS invariant under the same secret key `s`
(`apte:subsec:ckks`, `main.tex:251`). -/
theorem ckks_homAdd_invariant {N q : ℕ} {ct₁ ct₂ : CKKSCiphertext N q}
    {s z₁ z₂ e₁ e₂ : Cslib.Negacyclic (ZMod q) N} {Δ : ZMod q}
    (h₁ : CKKSInvariant ct₁ s z₁ e₁ Δ) (h₂ : CKKSInvariant ct₂ s z₂ e₂ Δ) :
    CKKSInvariant (homAdd ct₁ ct₂) s (z₁ + z₂) (e₁ + e₂) Δ := by
  unfold CKKSInvariant homAdd at *
  calc
    ct₁.c0 + ct₂.c0 + (ct₁.c1 + ct₂.c1) * s
      = (ct₁.c0 + ct₁.c1 * s) + (ct₂.c0 + ct₂.c1 * s) := by ring
    _ = (Δ • z₁ + e₁) + (Δ • z₂ + e₂) := by rw [h₁, h₂]
    _ = Δ • (z₁ + z₂) + (e₁ + e₂) := by rw [smul_add]; abel

/-- Homomorphic plaintext-scalar multiplication preserves the CKKS invariant under the same
secret key `s` (`apte:subsec:ckks`, `main.tex:251`). -/
theorem ckks_homSmul_invariant {N q : ℕ} {ct : CKKSCiphertext N q}
    {s z e : Cslib.Negacyclic (ZMod q) N} {a Δ : ZMod q}
    (h : CKKSInvariant ct s z e Δ) :
    CKKSInvariant (homSmul a ct) s (a • z) (a • e) Δ := by
  unfold CKKSInvariant homSmul at *
  calc
    a • ct.c0 + a • ct.c1 * s = a • (ct.c0 + ct.c1 * s) := by
      rw [smul_add, smul_mul_assoc]
    _ = a • (Δ • z + e) := by rw [h]
    _ = Δ • (a • z) + a • e := by rw [smul_add, smul_comm]

/-- Homomorphic plaintext-matrix evolution (`apte:eq:encloop`, `main.tex:259`) preserves the CKKS
invariant under the same secret key `s` across every slot. -/
theorem ckks_homMatrixMul_invariant {M N q : ℕ}
    (W : Matrix (Fin M) (Fin M) (ZMod q))
    {cts : Fin M → CKKSCiphertext N q} {s : Cslib.Negacyclic (ZMod q) N}
    {z e : Fin M → Cslib.Negacyclic (ZMod q) N} {Δ : ZMod q}
    (h : ∀ j, CKKSInvariant (cts j) s (z j) (e j) Δ) (i : Fin M) :
    CKKSInvariant (homMatrixMul W cts i) s
      (∑ j : Fin M, W i j • z j) (∑ j : Fin M, W i j • e j) Δ := by
  unfold CKKSInvariant homMatrixMul at *
  calc
    (∑ j : Fin M, W i j • (cts j).c0) + (∑ j : Fin M, W i j • (cts j).c1) * s
      = ∑ j : Fin M, W i j • ((cts j).c0 + (cts j).c1 * s) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_add, smul_mul_assoc]
    _ = ∑ j : Fin M, W i j • (Δ • z j + e j) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [h j]
    _ = Δ • (∑ j : Fin M, W i j • z j) + ∑ j : Fin M, W i j • e j := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_add, smul_comm]

/-- Rescaled noise carried in a released CKKS decryption (`apte:eq:dec`, `main.tex:247`). -/
theorem approxDecrypt_sub_plaintext (z e Δ : ℝ) :
    approxDecrypt z e Δ - z = e / Δ := by
  unfold approxDecrypt
  ring

/-- Known plaintext $z$ and approximate decryption $\tilde{z}$ expose the raw ciphertext error
$e = \Delta (\tilde{z} - z)$ whenever $\Delta \ne 0$ (`apte:eq:dec`, `main.tex:247`). -/
theorem error_of_approxDecrypt {z e Δ : ℝ} (hΔ : Δ ≠ 0) :
    Δ * (approxDecrypt z e Δ - z) = e := by
  rw [approxDecrypt_sub_plaintext]
  field_simp [hΔ]

end CKKSRing

section FisherInformation

/-- Squared Frobenius norm $\sum_{i,j} M_{ij}^2$ of a real matrix. -/
def frobNormSq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, M i j ^ 2

/-- Cumulative Fisher information trace $\sum_{k=0}^{K-1} \mathrm{tr}(M(k)^\top M(k))$
over `K` observation cycles (`apte:subsec:exp_rank`, `main.tex:503`). -/
def cumulativeFisherTrace {m n : ℕ} (M : ℕ → Matrix (Fin m) (Fin n) ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, frobNormSq (M k)

/-- The squared Frobenius norm equals $\mathrm{tr}(M^\top M)$. -/
theorem frobNormSq_eq_trace_transpose_mul {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    frobNormSq M = (Mᵀ * M).trace := by
  rw [frobNormSq, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- Cumulative Fisher trace equals the trace of the accumulated Fisher information matrix
$\sum_{k < K} M(k)^\top M(k)$ (`apte:subsec:exp_rank`, `main.tex:503`). -/
theorem cumulativeFisherTrace_eq_trace_sum {m n : ℕ}
    (M : ℕ → Matrix (Fin m) (Fin n) ℝ) (K : ℕ) :
    cumulativeFisherTrace M K = (∑ k ∈ Finset.range K, (M k)ᵀ * M k).trace := by
  rw [cumulativeFisherTrace, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun k _ ↦ frobNormSq_eq_trace_transpose_mul (M k)

/-- Geometric saturation of cumulative Fisher information under contractive in-place evolution
(`apte:subsec:exp_rank`, `main.tex:503`): when per-cycle squared Frobenius norm decays as
$\rho^{2k} B$ with $0 \le \rho < 1$, the cumulative Fisher trace is uniformly bounded by
$B / (1 - \rho^2)$ for every horizon $K$. -/
theorem fisher_trace_saturates_of_contraction {m n : ℕ}
    (M : ℕ → Matrix (Fin m) (Fin n) ℝ) {ρ B : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hB : 0 ≤ B)
    (hdecay : ∀ k : ℕ, frobNormSq (M k) ≤ ρ ^ (2 * k) * B) (K : ℕ) :
    cumulativeFisherTrace M K ≤ B / (1 - ρ ^ 2) := by
  have hρ2_nonneg : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hρ2_lt : ρ ^ 2 < 1 := by nlinarith
  have h1sub_pos : 0 < 1 - ρ ^ 2 := by linarith
  have hgeom_mul : (1 - ρ ^ 2) * ∑ k ∈ Finset.range K, (ρ ^ 2) ^ k = 1 - (ρ ^ 2) ^ K := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hgeom_le : ∑ k ∈ Finset.range K, (ρ ^ 2) ^ k ≤ 1 / (1 - ρ ^ 2) := by
    have hpow_nonneg : 0 ≤ (ρ ^ 2) ^ K := pow_nonneg hρ2_nonneg K
    have h1 : (1 - ρ ^ 2) * ∑ k ∈ Finset.range K, (ρ ^ 2) ^ k ≤ 1 := by linarith
    exact (le_div_iff₀ h1sub_pos).mpr (by linarith)
  calc
    cumulativeFisherTrace M K
      ≤ ∑ k ∈ Finset.range K, ρ ^ (2 * k) * B :=
        Finset.sum_le_sum fun k _ ↦ hdecay k
    _ = (∑ k ∈ Finset.range K, (ρ ^ 2) ^ k) * B := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_mul]
    _ ≤ (1 / (1 - ρ ^ 2)) * B := mul_le_mul_of_nonneg_right hgeom_le hB
    _ = B / (1 - ρ ^ 2) := by ring

/-- Linear growth of cumulative Fisher information under fresh per-cycle measurements encrypted
under the same secret key (`apte:subsec:exp_rank`, `main.tex:503`). -/
theorem fisher_trace_linear_growth_of_fresh {m n : ℕ}
    (M : ℕ → Matrix (Fin m) (Fin n) ℝ) {c : ℝ}
    (hfresh : ∀ k : ℕ, c ≤ frobNormSq (M k)) (K : ℕ) :
    (K : ℝ) * c ≤ cumulativeFisherTrace M K := by
  calc
    (K : ℝ) * c = ∑ _k ∈ Finset.range K, c := by simp
    _ ≤ cumulativeFisherTrace M K := Finset.sum_le_sum fun k _ ↦ hfresh k

end FisherInformation

section Witness

/-- Concrete non-vacuity witness for the CKKS ring invariant, ternary key, full-rank single
ciphertext, and unique algebraic key recovery over $R_{17} = \mathbb{Z}_{17}[X]/(X^4 + 1)$. -/
theorem ckks_leakage_nonvacuity :
    ∃ (ct : CKKSCiphertext 4 17) (s z e : Cslib.Negacyclic (ZMod 17) 4) (Δ : ZMod 17),
      IsTernaryKey s ∧ IsUnit ct.c1 ∧ CKKSInvariant ct s z e Δ ∧
      (leakageMatrix ct).rank = 4 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  let s : Cslib.Negacyclic (ZMod 17) 4 := Cslib.Negacyclic.ofCoeffs ![1, -1, 0, 1]
  let z : Cslib.Negacyclic (ZMod 17) 4 := Cslib.Negacyclic.ofCoeffs ![2, 3, 4, 5]
  let e : Cslib.Negacyclic (ZMod 17) 4 := Cslib.Negacyclic.ofCoeffs ![1, 0, 0, 0]
  let c1 : Cslib.Negacyclic (ZMod 17) 4 := 1
  let Δ : ZMod 17 := 4
  let ct : CKKSCiphertext 4 17 := { c0 := Δ • z + e - c1 * s, c1 := c1 }
  refine ⟨ct, s, z, e, Δ, ?_, isUnit_one, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [s]
  · unfold CKKSInvariant
    simp [ct]
  · exact ckks_single_ciphertext_full_rank (ct := ct) isUnit_one

end Witness

end Papers.arxiv_2607_12742
