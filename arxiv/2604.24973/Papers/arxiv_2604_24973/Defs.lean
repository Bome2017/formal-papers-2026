module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debora Ramacciotti, Martin Steinbach, Bence
   Temesi, Andreea-Iulia Lefterovici, Antonio F. Rotundo, "Approximate Sparse State Preparation
   with the Grover-Rudolph Algorithm", arXiv:2604.24973, https://arxiv.org/abs/2604.24973.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bitstring Prefixes, Real Quantum States, `R_y` Gates, and Control Patterns

Foundational definitions and properties for *Approximate Sparse State Preparation with the
Grover--Rudolph Algorithm* (`arXiv:2604.24973`, Section 2 and Section 3.1).

## Main definitions

* `Papers.arxiv_2604_24973.prefixBits`, `Papers.arxiv_2604_24973.extendBits`,
  `Papers.arxiv_2604_24973.suffixBits`: bitstring prefix and suffix operations on
  `Fin n → Bool`.
* `Papers.arxiv_2604_24973.realState`: embeds a real amplitude vector into
  `EuclideanSpace ℂ ι`.
* `Papers.arxiv_2604_24973.ryMatrix`, `Papers.arxiv_2604_24973.ryGate`: single-qubit
  `R_y(θ)` rotation matrix and unitary gate.
* `Papers.arxiv_2604_24973.ControlBit`, `Papers.arxiv_2604_24973.ControlPattern`,
  `Papers.arxiv_2604_24973.consistentBitstrings`: ternary control patterns in `{0, 1, e}^k`
  and consistent bitstring sets `B(x)` (Definition 1, `main.tex:376-380`).

## Main results

* `Papers.arxiv_2604_24973.rootFidelity_pureState`,
  `Papers.arxiv_2604_24973.rootFidelity_realState_eq_overlap`: for nonnegative normalized real
  states, square-root fidelity equals the real overlap `⟨ψ | ψ'⟩` (`main.tex:538-541`).
* `Papers.arxiv_2604_24973.braZero_ryMatrix_mul_ketZero`:
  `⟨0| R_y(-θ_C) R_y(θ_w) |0⟩ = cos((θ_w - θ_C) / 2)` (`main.tex:634-636`).
* `Papers.arxiv_2604_24973.card_consistentBitstrings`: `|B(x)| = 2^m` where `m` is the
  number of empty controls (Definition 1, `main.tex:378-379`).
* `Papers.arxiv_2604_24973.consistentBitstrings_strip`,
  `Papers.arxiv_2604_24973.consistentBitstrings_neighbor_merge`: disjoint-union identities for
  control stripping and neighboring merges (`main.tex:387, 426-427`).
-/

public section

namespace Papers.arxiv_2604_24973

open Finset Matrix Real
open scoped BigOperators MatrixOrder ComplexOrder

/-! ### Bitstring prefix and extension utilities -/

/-- Extract the length-`k` prefix of an `m`-bit string for `k ≤ m`. -/
def prefixBits {m : ℕ} (b : Fin m → Bool) (k : ℕ) (hk : k ≤ m) : Fin k → Bool :=
  fun i ↦ b ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩

/-- Concatenate a `k`-bit prefix and an `(n - k)`-bit suffix into an `n`-bit string. -/
def extendBits {n k : ℕ} (hk : k ≤ n) (s : Fin k → Bool) (t : Fin (n - k) → Bool) :
    Fin n → Bool :=
  fun i ↦ if h : i.1 < k then s ⟨i.1, h⟩ else t ⟨i.1 - k, by omega⟩

/-- Extract the `(n - k)`-bit suffix of an `n`-bit string starting at position `k`. -/
def suffixBits {n : ℕ} (b : Fin n → Bool) (k : ℕ) (hk : k ≤ n) : Fin (n - k) → Bool :=
  fun j ↦ b ⟨k + j.1, by omega⟩

/-- Equivalence splitting `Fin n → Bool` into its length-`k` prefix and length-`(n - k)` suffix. -/
def splitBitsEquiv {n k : ℕ} (hk : k ≤ n) :
    (Fin n → Bool) ≃ (Fin k → Bool) × (Fin (n - k) → Bool) where
  toFun b := (prefixBits b k hk, suffixBits b k hk)
  invFun p := extendBits hk p.1 p.2
  left_inv b := by
    funext i
    simp only [extendBits, prefixBits, suffixBits]
    split_ifs with h
    · rfl
    · exact congrArg b (Fin.ext (by dsimp; omega))
  right_inv p := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simp only [prefixBits, extendBits, i.2, ↓reduceDIte]
    · simp only [suffixBits, extendBits]
      split_ifs with h
      · omega
      · exact congrArg p.2 (Fin.ext (by dsimp; omega))

/-- Equivalence splitting a nonempty suffix `Fin (n - k) → Bool` into its leading bit and tail. -/
def splitSuffixEquiv {n k : ℕ} (hk : k + 1 ≤ n) :
    (Fin (n - k) → Bool) ≃ Bool × (Fin (n - (k + 1)) → Bool) where
  toFun t := (t ⟨0, by omega⟩, fun j ↦ t ⟨j.1 + 1, by omega⟩)
  invFun p := fun j ↦ if h : j.1 = 0 then p.1 else p.2 ⟨j.1 - 1, by omega⟩
  left_inv t := by
    funext j
    dsimp only
    split_ifs with h
    · exact congrArg t (Fin.ext h.symm)
    · exact congrArg t (Fin.ext (by dsimp; omega))
  right_inv p := by
    refine Prod.ext ?_ (funext fun j ↦ ?_)
    · simp
    · simp

theorem splitBitsEquiv_apply {n k : ℕ} (hk : k ≤ n) (b : Fin n → Bool) :
    splitBitsEquiv hk b = (prefixBits b k hk, suffixBits b k hk) := by
  rfl

theorem splitBitsEquiv_symm_apply {n k : ℕ} (hk : k ≤ n)
    (p : (Fin k → Bool) × (Fin (n - k) → Bool)) :
    (splitBitsEquiv hk).symm p = extendBits hk p.1 p.2 := by
  rfl

theorem prefixBits_apply {m k : ℕ} (b : Fin m → Bool) (hk : k ≤ m) (i : Fin k) :
    prefixBits b k hk i = b ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ := by
  rfl

theorem extendBits_apply {n k : ℕ} (hk : k ≤ n) (s : Fin k → Bool) (t : Fin (n - k) → Bool)
    (i : Fin n) :
    extendBits hk s t i = if h : i.1 < k then s ⟨i.1, h⟩ else t ⟨i.1 - k, by omega⟩ := by
  rfl

@[simp]
theorem prefixBits_refl {n : ℕ} (b : Fin n → Bool) : prefixBits b n le_rfl = b := by
  funext i
  rfl

theorem prefixBits_prefixBits {m k l : ℕ} (b : Fin m → Bool) (hk : k ≤ m) (hl : l ≤ k) :
    prefixBits (prefixBits b k hk) l hl = prefixBits b l (le_trans hl hk) := by
  funext i
  rfl

theorem prefixBits_extendBits {n k : ℕ} (hk : k ≤ n) (s : Fin k → Bool) (t : Fin (n - k) → Bool) :
    prefixBits (extendBits hk s t) k hk = s := by
  funext i
  simp [prefixBits, extendBits, i.2]

theorem prefixBits_snoc {k : ℕ} (s : Fin k → Bool) (a : Bool) :
    prefixBits (Fin.snoc s a) k (Nat.le_succ k) = s := by
  funext i
  simp [prefixBits, Fin.snoc, i.2]

theorem snoc_prefixBits {k : ℕ} (s : Fin (k + 1) → Bool) :
    Fin.snoc (prefixBits s k (Nat.le_succ k)) (s (Fin.last k)) = s := by
  funext i
  by_cases h : i.1 < k
  · simp [Fin.snoc, prefixBits, h]
  · have hi : i = Fin.last k := by
      apply Fin.ext
      rw [Fin.val_last]
      omega
    subst hi
    simp [Fin.snoc]

theorem extendBits_splitSuffix_symm {n k : ℕ} (hk : k + 1 ≤ n) (s : Fin k → Bool)
    (a : Bool) (t : Fin (n - (k + 1)) → Bool) :
    extendBits (Nat.le_of_succ_le hk) s ((splitSuffixEquiv hk).symm (a, t)) =
      extendBits hk (Fin.snoc s a) t := by
  funext i
  simp only [extendBits, splitSuffixEquiv, Equiv.coe_fn_symm_mk]
  by_cases h1 : i.1 < k
  · have h2 : i.1 < k + 1 := Nat.lt_succ_of_lt h1
    simp [h1, h2, Fin.snoc]
  · by_cases h2 : i.1 < k + 1
    · have hsub : i.1 - k = 0 := by omega
      simp [h1, hsub, h2, Fin.snoc]
    · have hsub : i.1 - k ≠ 0 := by omega
      simp only [h1, ↓reduceDIte, hsub, h2]
      exact congrArg t (Fin.ext (by dsimp; omega))

theorem sum_suffix_eq_add {n k : ℕ} {α : Type*} [AddCommMonoid α] (hk : k + 1 ≤ n)
    (s : Fin k → Bool) (f : (Fin n → Bool) → α) :
    ∑ t : Fin (n - k) → Bool, f (extendBits (Nat.le_of_succ_le hk) s t) =
      (∑ t : Fin (n - (k + 1)) → Bool, f (extendBits hk (Fin.snoc s false) t)) +
      (∑ t : Fin (n - (k + 1)) → Bool, f (extendBits hk (Fin.snoc s true) t)) := by
  rw [Fintype.sum_equiv (splitSuffixEquiv hk) _
    (fun p ↦ f (extendBits (Nat.le_of_succ_le hk) s ((splitSuffixEquiv hk).symm p)))
    (fun t ↦ by simp)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun t _ ↦ by rw [extendBits_splitSuffix_symm]
  · exact Finset.sum_congr rfl fun t _ ↦ by rw [extendBits_splitSuffix_symm]

theorem extendBits_eq_self_of_refl {n : ℕ} (s : Fin n → Bool) (t : Fin (n - n) → Bool) :
    extendBits le_rfl s t = s := by
  funext i
  simp [extendBits, i.2]

theorem sum_extendBits_refl {n : ℕ} {α : Type*} [AddCommMonoid α] (s : Fin n → Bool)
    (f : (Fin n → Bool) → α) :
    ∑ t : Fin (n - n) → Bool, f (extendBits le_rfl s t) = f s := by
  have : Unique (Fin (n - n) → Bool) :=
    { default := fun i ↦ absurd i.2 (by simp)
      uniq := fun t ↦ funext fun i ↦ absurd i.2 (by simp) }
  rw [Fintype.sum_unique, extendBits_eq_self_of_refl]

theorem sum_extendBits_zero {n : ℕ} {α : Type*} [AddCommMonoid α] (s : Fin 0 → Bool)
    (f : (Fin n → Bool) → α) :
    ∑ t : Fin (n - 0) → Bool, f (extendBits (Nat.zero_le n) s t) = ∑ b : Fin n → Bool, f b := by
  let e : (Fin (n - 0) → Bool) ≃ (Fin n → Bool) :=
    { toFun := extendBits (Nat.zero_le n) s
      invFun := fun b i ↦ b ⟨i.1, by omega⟩
      left_inv := fun t ↦ funext fun i ↦ by simp [extendBits]
      right_inv := fun b ↦ funext fun i ↦ by simp [extendBits] }
  exact Fintype.sum_equiv e _ f fun _ ↦ rfl

theorem prefixBits_update_of_eq {n : ℕ} (b : Fin n → Bool) (k : Fin n) (a : Bool) :
    prefixBits (Function.update b k a) k.1 k.2.le = prefixBits b k.1 k.2.le := by
  funext i
  simp only [prefixBits, Function.update]
  have hne : (⟨i.1, Nat.lt_trans i.2 k.2⟩ : Fin n) ≠ k := by
    intro h
    have hv : i.1 = k.1 := congrArg Fin.val h
    exact Nat.ne_of_lt i.2 hv
  simp [hne]

/-! ### Real quantum states, overlaps, and square-root fidelity -/

/-- Embed a real amplitude function `ψ : ι → ℝ` into the complex Hilbert space
`EuclideanSpace ℂ ι`. -/
noncomputable def realState {ι : Type*} (ψ : ι → ℝ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun b ↦ (ψ b : ℂ))

theorem realState_apply {ι : Type*} (ψ : ι → ℝ) (b : ι) :
    (realState ψ).ofLp b = (ψ b : ℂ) := by
  rfl

/-- The complex inner product of two real-amplitude states equals the real Euclidean inner product
coerced to `ℂ`. -/
theorem inner_realState {ι : Type*} [Fintype ι] (φ ψ : ι → ℝ) :
    inner ℂ (realState φ) (realState ψ) = ((∑ b : ι, φ b * ψ b : ℝ) : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  push_cast
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [realState_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal, mul_comm]

/-- The real part of the inner product of two real-amplitude states is `∑ b, φ b * ψ b`. -/
theorem re_inner_realState {ι : Type*} [Fintype ι] (φ ψ : ι → ℝ) :
    (inner ℂ (realState φ) (realState ψ)).re = ∑ b : ι, φ b * ψ b := by
  rw [inner_realState, Complex.ofReal_re]

/-- Squared Euclidean norm of a real-amplitude state. -/
theorem norm_sq_realState {ι : Type*} [Fintype ι] (ψ : ι → ℝ) :
    ‖realState ψ‖ ^ 2 = ∑ b : ι, ψ b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp [realState_apply, sq_abs]

/-- A normalized real amplitude vector embeds as a unit vector in `EuclideanSpace ℂ ι`. -/
theorem norm_realState_eq_one {ι : Type*} [Fintype ι] {ψ : ι → ℝ}
    (hψ : ∑ b : ι, ψ b ^ 2 = 1) : ‖realState ψ‖ = 1 := by
  have hsq : ‖realState ψ‖ ^ 2 = 1 := by rw [norm_sq_realState, hψ]
  nlinarith [norm_nonneg (realState ψ)]

/-- For two pure unit states `φ` and `ψ`, the matrix square-root fidelity
`Cslib.Quantum.rootFidelity (pureState φ) (pureState ψ)` equals the modulus `‖⟨φ | ψ⟩‖`. -/
theorem rootFidelity_pureState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ ψ : EuclideanSpace ℂ ι) (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    Cslib.Quantum.rootFidelity (Cslib.Quantum.pureState φ) (Cslib.Quantum.pureState ψ) =
      ‖inner ℂ φ ψ‖ := by
  let P := Cslib.Quantum.pureState φ
  let Q := Cslib.Quantum.pureState ψ
  have hP_psd : P.PosSemidef := Cslib.Quantum.posSemidef_pureState φ
  have hQ_psd : Q.PosSemidef := Cslib.Quantum.posSemidef_pureState ψ
  have hP_sq : P * P = P := Cslib.Quantum.pureState_mul_self_of_norm_eq_one φ hφ
  have hQ_sq : Q * Q = Q := Cslib.Quantum.pureState_mul_self_of_norm_eq_one ψ hψ
  have hsqrtP : CFC.sqrt P = P :=
    (CFC.sqrt_eq_iff P P hP_psd.nonneg hP_psd.nonneg).mpr hP_sq
  have hsqrtQ : CFC.sqrt Q = Q :=
    (CFC.sqrt_eq_iff Q Q hQ_psd.nonneg hQ_psd.nonneg).mpr hQ_sq
  have hPQ_gram : (P * Q)ᴴ * (P * Q) = ((‖inner ℂ φ ψ‖ ^ 2 : ℝ) : ℂ) • Q := by
    have hP_herm : Pᴴ = P := hP_psd.isHermitian.eq
    have hQ_herm : Qᴴ = Q := hQ_psd.isHermitian.eq
    rw [Matrix.conjTranspose_mul, hP_herm, hQ_herm, Matrix.mul_assoc,
      ← Matrix.mul_assoc P P Q, hP_sq, ← Matrix.mul_assoc]
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Cslib.Quantum.pureState_apply, P, Q]
    have hQPQ : ∑ k : ι, (∑ x : ι, ψ.ofLp i * star (ψ.ofLp x) * (φ.ofLp x * star (φ.ofLp k))) *
        (ψ.ofLp k * star (ψ.ofLp j)) =
        (inner ℂ ψ φ * inner ℂ φ ψ) * (ψ.ofLp i * star (ψ.ofLp j)) := by
      have hrewrite : ∀ k : ι,
          (∑ x : ι, ψ.ofLp i * star (ψ.ofLp x) * (φ.ofLp x * star (φ.ofLp k))) *
            (ψ.ofLp k * star (ψ.ofLp j)) =
          (ψ.ofLp i * star (ψ.ofLp j) * inner ℂ ψ φ) * (ψ.ofLp k * star (φ.ofLp k)) := by
        intro k
        have hk : ∑ x : ι, ψ.ofLp i * star (ψ.ofLp x) * (φ.ofLp x * star (φ.ofLp k)) =
            (ψ.ofLp i * star (φ.ofLp k)) * inner ℂ ψ φ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [Pi.star_apply]
          ring
        rw [hk]
        ring
      simp_rw [hrewrite, ← Finset.mul_sum]
      have hinner : ∑ k : ι, ψ.ofLp k * star (φ.ofLp k) = inner ℂ φ ψ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        rfl
      rw [hinner]
      ring
    rw [hQPQ]
    have hnorm : inner ℂ ψ φ * inner ℂ φ ψ = ((‖inner ℂ φ ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm φ ψ, Complex.mul_conj', Complex.norm_conj, Complex.ofReal_pow]
    rw [hnorm]
  have hR_psd : (((‖inner ℂ φ ψ‖ : ℝ) : ℂ) • Q).PosSemidef := by
    have hnn : (0 : ℝ) ≤ ‖inner ℂ φ ψ‖ := norm_nonneg _
    simpa [Complex.real_smul] using hQ_psd.smul hnn
  have hR_sq : (((‖inner ℂ φ ψ‖ : ℝ) : ℂ) • Q) * (((‖inner ℂ φ ψ‖ : ℝ) : ℂ) • Q) =
      ((‖inner ℂ φ ψ‖ ^ 2 : ℝ) : ℂ) • Q := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hQ_sq, smul_smul, ← Complex.ofReal_mul, ← sq]
  have hsqrt_gram :
      CFC.sqrt ((P * Q)ᴴ * (P * Q)) = ((‖inner ℂ φ ψ‖ : ℝ) : ℂ) • Q := by
    rw [hPQ_gram]
    refine (CFC.sqrt_eq_iff _ _ ?_ hR_psd.nonneg).mpr hR_sq
    rw [← hPQ_gram]
    exact (Matrix.posSemidef_conjTranspose_mul_self (P * Q)).nonneg
  change (CFC.sqrt P * CFC.sqrt Q).traceNorm = ‖inner ℂ φ ψ‖
  rw [hsqrtP, hsqrtQ]
  change (CFC.sqrt ((P * Q)ᴴ * (P * Q))).trace.re = ‖inner ℂ φ ψ‖
  rw [hsqrt_gram, Matrix.trace_smul, Cslib.Quantum.trace_pureState, hψ, one_pow,
    Complex.ofReal_one, smul_eq_mul, mul_one, Complex.ofReal_re]

/-- For normalized nonnegative real states, the square-root fidelity equals the real overlap
`⟨ψ | ψ'⟩` (`main.tex:538-541`). -/
theorem rootFidelity_realState_eq_overlap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ ψ : ι → ℝ} (hφ_nn : ∀ b, 0 ≤ φ b) (hψ_nn : ∀ b, 0 ≤ ψ b)
    (hφ_norm : ∑ b, φ b ^ 2 = 1) (hψ_norm : ∑ b, ψ b ^ 2 = 1) :
    Cslib.Quantum.rootFidelity (Cslib.Quantum.pureState (realState φ))
      (Cslib.Quantum.pureState (realState ψ)) =
      (inner ℂ (realState φ) (realState ψ)).re := by
  rw [rootFidelity_pureState _ _ (norm_realState_eq_one hφ_norm) (norm_realState_eq_one hψ_norm),
    inner_realState, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg]
  exact Finset.sum_nonneg fun b _ ↦ mul_nonneg (hφ_nn b) (hψ_nn b)

/-! ### Single-qubit `R_y(θ)` rotation matrices and gates -/

/-- The single-qubit `y`-axis rotation matrix
`R_y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]` indexed by `Bool`. -/
noncomputable def ryMatrix (θ : ℝ) : Matrix Bool Bool ℂ :=
  fun b c ↦
    match b, c with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true => -(Real.sin (θ / 2) : ℂ)
    | true, false => (Real.sin (θ / 2) : ℂ)
    | true, true => (Real.cos (θ / 2) : ℂ)

@[simp]
theorem ryMatrix_false_false (θ : ℝ) : ryMatrix θ false false = (Real.cos (θ / 2) : ℂ) := by
  rfl

@[simp]
theorem ryMatrix_false_true (θ : ℝ) : ryMatrix θ false true = -(Real.sin (θ / 2) : ℂ) := by
  rfl

@[simp]
theorem ryMatrix_true_false (θ : ℝ) : ryMatrix θ true false = (Real.sin (θ / 2) : ℂ) := by
  rfl

@[simp]
theorem ryMatrix_true_true (θ : ℝ) : ryMatrix θ true true = (Real.cos (θ / 2) : ℂ) := by
  rfl

/-- `R_y(0)` is the `2 × 2` identity matrix. -/
@[simp]
theorem ryMatrix_zero : ryMatrix 0 = 1 := by
  ext b c
  cases b <;> cases c <;> simp [ryMatrix]

/-- `R_y` is a one-parameter group homomorphism: `R_y(θ₁) R_y(θ₂) = R_y(θ₁ + θ₂)`. -/
theorem ryMatrix_mul (θ₁ θ₂ : ℝ) : ryMatrix θ₁ * ryMatrix θ₂ = ryMatrix (θ₁ + θ₂) := by
  ext b c
  have hadd : (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 := by ring
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, ryMatrix, hadd,
      Real.cos_add, Real.sin_add] <;>
    push_cast <;> ring

/-- The conjugate transpose of `R_y(θ)` is `R_y(-θ)`. -/
theorem ryMatrix_conjTranspose (θ : ℝ) : (ryMatrix θ)ᴴ = ryMatrix (-θ) := by
  ext b c
  have hneg : -θ / 2 = -(θ / 2) := by ring
  cases b <;> cases c <;>
    simp only [Matrix.conjTranspose_apply, ryMatrix, hneg, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg, star_neg, Complex.star_def, Complex.conj_ofReal, neg_neg]

/-- Every `R_y(θ)` matrix is unitary. -/
theorem ryMatrix_mem_unitaryGroup (θ : ℝ) : ryMatrix θ ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, ryMatrix_conjTranspose, ryMatrix_mul,
    add_neg_cancel, ryMatrix_zero]

/-- The single-qubit `R_y(θ)` gate on `Cslib.Quantum.Gate 1`. -/
noncomputable def ryGate (θ : ℝ) : Cslib.Quantum.Gate 1 :=
  ⟨(ryMatrix θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr (ryMatrix_mem_unitaryGroup θ)⟩

/-- Key single-qubit overlap identity used in Proposition 1 (`main.tex:634-636`):
`⟨0| R_y(-θ_C) R_y(θ_w) |0⟩ = cos((θ_w - θ_C) / 2)`. -/
theorem braZero_ryMatrix_mul_ketZero (θC θw : ℝ) :
    inner ℂ (Cslib.Quantum.ket false)
      (WithLp.toLp 2 ((ryMatrix (-θC) * ryMatrix θw) *ᵥ (Cslib.Quantum.ket false).ofLp)) =
      (Real.cos ((θw - θC) / 2) : ℂ) := by
  rw [ryMatrix_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_bool]
  simp only [Pi.star_apply, Cslib.Quantum.ket_apply, Bool.true_eq_false, ↓reduceIte,
    star_zero, mul_zero, star_one, mul_one, zero_add, Matrix.mulVec, dotProduct,
    Fintype.sum_bool, ryMatrix_false_false]
  congr 1
  have h : (-θC + θw) / 2 = (θw - θC) / 2 := by ring
  rw [h]

/-! ### Control patterns and consistent bitstrings (Definition 1) -/

/-- Ternary control symbol in `{0, 1, e}`, where `empty` (`e`) denotes no control applied
(`main.tex:256, 377`). -/
inductive ControlBit where
  /-- Control active on `|0⟩`. -/
  | zero
  /-- Control active on `|1⟩`. -/
  | one
  /-- Empty control (`e`): no control applied at this qubit. -/
  | empty
  deriving DecidableEq, Repr

instance : Fintype ControlBit where
  elems := {.zero, .one, .empty}
  complete c := by cases c <;> simp

/-- Flip a non-empty control symbol (`0 ↔ 1`), leaving `e` unchanged. -/
@[expose] def ControlBit.flip : ControlBit → ControlBit
  | .zero => .one
  | .one => .zero
  | .empty => .empty

@[simp]
theorem ControlBit.flip_zero : ControlBit.zero.flip = .one := by rfl

@[simp]
theorem ControlBit.flip_one : ControlBit.one.flip = .zero := by rfl

@[simp]
theorem ControlBit.flip_empty : ControlBit.empty.flip = .empty := by rfl

@[simp]
theorem ControlBit.flip_flip (c : ControlBit) : c.flip.flip = c := by
  cases c <;> rfl

theorem ControlBit.flip_ne_empty {c : ControlBit} (hc : c ≠ .empty) : c.flip ≠ .empty := by
  cases c <;> simp_all

/-- Convert a Boolean bit into a non-empty control symbol (`false ↦ 0`, `true ↦ 1`). -/
@[expose] def ControlBit.ofBool (b : Bool) : ControlBit :=
  if b then .one else .zero

/-- A control pattern `x ∈ {0, 1, e}^k` at layer `k` (`main.tex:377`). -/
abbrev ControlPattern (k : ℕ) := Fin k → ControlBit

/-- Concrete control pattern corresponding to a bitstring `b ∈ {0, 1}^k`. -/
@[expose] def ControlPattern.ofBits {k : ℕ} (b : Fin k → Bool) : ControlPattern k :=
  fun t ↦ ControlBit.ofBool (b t)

/-- A bitstring `b ∈ {0, 1}^k` is consistent with control pattern `x ∈ {0, 1, e}^k` iff
`b_t = x_t` for all `t` with `x_t ≠ e` (Definition 1, `main.tex:377`). -/
@[expose] def ControlPattern.Consistent {k : ℕ} (x : ControlPattern k) (b : Fin k → Bool) : Prop :=
  ∀ t : Fin k, x t ≠ .empty → b t = (x t == .one)

instance ControlPattern.decidableConsistent {k : ℕ} (x : ControlPattern k) (b : Fin k → Bool) :
    Decidable (x.Consistent b) :=
  inferInstanceAs (Decidable (∀ t : Fin k, x t ≠ .empty → b t = (x t == .one)))

/-- **Definition 1** (`main.tex:376-380`): for a control pattern `x ∈ {0, 1, e}^k`, the set
`B(x) = { b ∈ {0, 1}^k : b_t = x_t ∀ t with x_t ≠ e }` of bitstrings consistent with `x`. -/
@[expose] def consistentBitstrings {k : ℕ} (x : ControlPattern k) : Finset (Fin k → Bool) :=
  Finset.univ.filter (fun b ↦ x.Consistent b)

theorem mem_consistentBitstrings {k : ℕ} {x : ControlPattern k} {b : Fin k → Bool} :
    b ∈ consistentBitstrings x ↔ ∀ t : Fin k, x t ≠ .empty → b t = (x t == .one) := by
  rw [consistentBitstrings, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, ControlPattern.Consistent]

/-- The number `m = |{ t : x_t = e }|` of empty controls in `x`. -/
@[expose] def ControlPattern.numEmpty {k : ℕ} (x : ControlPattern k) : ℕ :=
  (Finset.univ.filter (fun t : Fin k ↦ x t = .empty)).card

/-- The number `N_ctrl = |{ t : x_t ≠ e }|` of active (non-empty) controls in `x`. -/
@[expose] def ControlPattern.numControls {k : ℕ} (x : ControlPattern k) : ℕ :=
  (Finset.univ.filter (fun t : Fin k ↦ x t ≠ .empty)).card

theorem ControlPattern.numControls_eq_card_filter {k : ℕ} (x : ControlPattern k) :
    x.numControls = (Finset.univ.filter (fun t : Fin k ↦ x t ≠ .empty)).card := by
  rfl

theorem ControlPattern.numEmpty_add_numControls {k : ℕ} (x : ControlPattern k) :
    x.numEmpty + x.numControls = k := by
  unfold ControlPattern.numEmpty ControlPattern.numControls
  rw [← Finset.card_union_of_disjoint]
  · have hunion :
        Finset.univ.filter (fun t : Fin k ↦ x t = .empty) ∪
          Finset.univ.filter (fun t : Fin k ↦ x t ≠ .empty) = Finset.univ := by
      ext t
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em (x t = .empty)
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
    exact ht2 ht1

/-- **Definition 1 cardinality identity** (`main.tex:378-379`): `|B(x)| = 2^m`, where `m` is the
number of empty controls in `x`. -/
theorem card_consistentBitstrings {k : ℕ} (x : ControlPattern k) :
    (consistentBitstrings x).card = 2 ^ x.numEmpty := by
  let E : Finset (Fin k) := Finset.univ.filter (fun t ↦ x t = .empty)
  let e : { b : Fin k → Bool // b ∈ consistentBitstrings x } ≃ (E → Bool) :=
    { toFun := fun b i ↦ b.1 i.1
      invFun := fun f ↦
        ⟨fun t ↦ if h : t ∈ E then f ⟨t, h⟩ else (x t == .one), by
          rw [mem_consistentBitstrings]
          intro t ht
          have htE : t ∉ E := by simp [E, ht]
          simp [htE]⟩
      left_inv := fun b ↦ by
        ext t
        by_cases h : t ∈ E
        · simp [h]
        · have ht : x t ≠ .empty := by simpa [E] using h
          simp [h, (mem_consistentBitstrings.mp b.2 t ht).symm]
      right_inv := fun f ↦ by
        ext i
        simp [i.2] }
  calc
    (consistentBitstrings x).card
        = Fintype.card { b : Fin k → Bool // b ∈ consistentBitstrings x } :=
          (Fintype.card_coe (consistentBitstrings x)).symm
    _ = Fintype.card (E → Bool) := Fintype.card_congr e
    _ = 2 ^ E.card := by simp
    _ = 2 ^ x.numEmpty := rfl

private theorem beq_zero_one : (ControlBit.zero == ControlBit.one) = false := rfl

private theorem beq_one_one : (ControlBit.one == ControlBit.one) = true := rfl

/-- Consistent bitstrings of a concrete bitstring pattern `ofBits b` is the singleton `{b}`. -/
@[simp]
theorem consistentBitstrings_ofBits {k : ℕ} (b : Fin k → Bool) :
    consistentBitstrings (ControlPattern.ofBits b) = {b} := by
  ext c
  rw [mem_consistentBitstrings, Finset.mem_singleton]
  constructor
  · intro h
    funext t
    have hne : ControlPattern.ofBits b t ≠ .empty := by
      cases hb : b t <;> simp [ControlPattern.ofBits, ControlBit.ofBool, hb]
    have ht := h t hne
    cases hb : b t
    · simpa [ControlPattern.ofBits, ControlBit.ofBool, hb, beq_zero_one] using ht
    · simpa [ControlPattern.ofBits, ControlBit.ofBool, hb, beq_one_one] using ht
  · rintro rfl t _
    cases hc : c t
    · simp [ControlPattern.ofBits, ControlBit.ofBool, hc, beq_zero_one]
    · simp [ControlPattern.ofBits, ControlBit.ofBool, hc]

/-- Strip the control at position `j` by replacing `x j` with `e`. -/
@[expose] def ControlPattern.strip {k : ℕ} (x : ControlPattern k) (j : Fin k) : ControlPattern k :=
  Function.update x j .empty

theorem ControlPattern.strip_apply {k : ℕ} (x : ControlPattern k) (j t : Fin k) :
    x.strip j t = Function.update x j .empty t := by
  rfl

/-- Flip the non-empty control at position `j` (`0 ↔ 1`). -/
@[expose] def ControlPattern.flipAt {k : ℕ} (x : ControlPattern k) (j : Fin k) : ControlPattern k :=
  Function.update x j (x j).flip

theorem ControlPattern.flipAt_apply {k : ℕ} (x : ControlPattern k) (j t : Fin k) :
    x.flipAt j t = Function.update x j (x j).flip t := by
  rfl

/-- Two control patterns `x` and `y` are neighbors at position `j` iff they agree off `j` and
hold opposite non-empty control bits (`0` and `1`) at `j` (`main.tex:253, 361, 514`). -/
def ControlPattern.IsNeighbor {k : ℕ} (x y : ControlPattern k) (j : Fin k) : Prop :=
  x j ≠ .empty ∧ y = x.flipAt j

/-- Characterization of `ControlPattern.IsNeighbor`. -/
theorem ControlPattern.isNeighbor_iff {k : ℕ} {x y : ControlPattern k} {j : Fin k} :
    x.IsNeighbor y j ↔ x j ≠ .empty ∧ y = x.flipAt j :=
  Iff.rfl

theorem ControlPattern.IsNeighbor.symm {k : ℕ} {x y : ControlPattern k} {j : Fin k}
    (h : x.IsNeighbor y j) : y.IsNeighbor x j := by
  rcases h with ⟨hxj, rfl⟩
  refine ⟨by simpa [ControlPattern.flipAt] using ControlBit.flip_ne_empty hxj, ?_⟩
  funext t
  by_cases ht : t = j
  · subst ht; simp [ControlPattern.flipAt]
  · simp [ControlPattern.flipAt, ht]

theorem ControlPattern.strip_flipAt {k : ℕ} (x : ControlPattern k) (j : Fin k) :
    (x.flipAt j).strip j = x.strip j := by
  funext t
  by_cases ht : t = j
  · subst ht; simp [ControlPattern.strip, ControlPattern.flipAt]
  · simp [ControlPattern.strip, ControlPattern.flipAt, ht]

/-- Stripping a non-empty control reduces `numControls` by `1`. -/
theorem ControlPattern.numControls_strip {k : ℕ} {x : ControlPattern k} {j : Fin k}
    (hxj : x j ≠ .empty) : (x.strip j).numControls + 1 = x.numControls := by
  unfold ControlPattern.numControls
  have hfilt :
      Finset.univ.filter (fun t : Fin k ↦ x.strip j t ≠ .empty) =
        (Finset.univ.filter (fun t : Fin k ↦ x t ≠ .empty)).erase j := by
    ext t
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, ControlPattern.strip]
    by_cases ht : t = j
    · subst ht
      simp only [Function.update_self, ne_eq, not_true_eq_false, false_and]
    · simp only [Function.update_of_ne ht, ne_eq, ht, not_false_eq_true, true_and]
  rw [hfilt, Finset.card_erase_add_one (by simp [hxj])]

/-- Flipping a non-empty control yields a disjoint set of consistent bitstrings. -/
theorem disjoint_consistentBitstrings_flipAt {k : ℕ} {x : ControlPattern k} {j : Fin k}
    (hxj : x j ≠ .empty) :
    Disjoint (consistentBitstrings x) (consistentBitstrings (x.flipAt j)) := by
  rw [Finset.disjoint_left]
  intro b hbx hbx'
  have h1 := mem_consistentBitstrings.mp hbx j hxj
  have h2 := mem_consistentBitstrings.mp hbx' j
    (by simp [ControlPattern.flipAt, ControlBit.flip_ne_empty hxj])
  simp only [ControlPattern.flipAt, Function.update_self] at h2
  cases hval : x j
  · rw [hval, beq_zero_one] at h1
    rw [hval, ControlBit.flip_zero, beq_one_one] at h2
    rw [h1] at h2
    cases h2
  · rw [hval, beq_one_one] at h1
    rw [hval, ControlBit.flip_one, beq_zero_one] at h2
    rw [h1] at h2
    cases h2
  · exact hxj hval

/-- **Disjoint union identity for control stripping** (`main.tex:387`):
`B(z) = B(x) ∪ B(x')`, where `z = x.strip j` and `x' = x.flipAt j`. -/
theorem consistentBitstrings_strip {k : ℕ} {x : ControlPattern k} {j : Fin k}
    (hxj : x j ≠ .empty) :
    consistentBitstrings (x.strip j) =
      consistentBitstrings x ∪ consistentBitstrings (x.flipAt j) := by
  ext b
  simp only [Finset.mem_union, mem_consistentBitstrings, ControlPattern.strip,
    ControlPattern.flipAt]
  constructor
  · intro hz
    by_cases hbj : b j = (x j == .one)
    · left
      intro t ht
      by_cases htj : t = j
      · subst htj; exact hbj
      · simpa [htj] using hz t (by simpa [htj] using ht)
    · right
      intro t ht
      by_cases htj : t = j
      · subst htj
        simp only [Function.update_self]
        cases hval : x t with
        | zero =>
          rw [hval, beq_zero_one] at hbj
          rw [ControlBit.flip_zero, beq_one_one]
          cases hbt : b t <;> simp_all
        | one =>
          rw [hval, beq_one_one] at hbj
          rw [ControlBit.flip_one, beq_zero_one]
          cases hbt : b t <;> simp_all
        | empty => exact absurd hval hxj
      · simpa [htj] using hz t (by simpa [htj] using ht)
  · rintro (hx | hx') t ht
    · by_cases htj : t = j
      · subst htj; simp at ht
      · simp only [Function.update_of_ne htj] at ht ⊢
        exact hx t ht
    · by_cases htj : t = j
      · subst htj; simp at ht
      · simp only [Function.update_of_ne htj] at ht ⊢
        simpa [htj] using hx' t (by simpa [htj] using ht)

/-- **Disjoint union identity for neighboring merges** (`main.tex:426-427`):
if `x` and `y` are neighbors at `j`, then `B(x.strip j) = B(x) ∪ B(y)` and `B(x) ∩ B(y) = ∅`. -/
theorem consistentBitstrings_neighbor_merge {k : ℕ} {x y : ControlPattern k} {j : Fin k}
    (h : x.IsNeighbor y j) :
    consistentBitstrings (x.strip j) = consistentBitstrings x ∪ consistentBitstrings y ∧
      Disjoint (consistentBitstrings x) (consistentBitstrings y) := by
  rcases h with ⟨hxj, rfl⟩
  exact ⟨consistentBitstrings_strip hxj, disjoint_consistentBitstrings_flipAt hxj⟩

end Papers.arxiv_2604_24973
