module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Xuan Zhang, Jing-Ling Chen, "The Quantum
   Hamming Bound in Arbitrary Local Dimension", arXiv:2606.22538,
   https://arxiv.org/abs/2606.22538. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22538.Defs
public import Papers.arxiv_2606_22538.HammingFourier

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Quantum Weight Enumerators, Quantum Singleton Bound, and Li–Xing LP Reduction

This module establishes the quantum coding-theoretic foundations for Yu-Xuan Zhang and Jing-Ling
Chen, *"The Quantum Hamming Bound in Arbitrary Local Dimension"* (`arXiv:2606.22538`):

1. **Shor–Laflamme–Rains weight enumerators and Quantum MacWilliams identity**
   (`exists_quantumWeightEnumerators`).
2. **General Quantum Singleton Bound** (`quantum_singleton_bound`, `four_mul_t_add_one_le_card`).
3. **Li–Xing linear programming reduction** (`liXing_lp_bound`) and the **raw Lloyd-square
   reduction** (`quantumHammingBound_of_twoCenterRatio_le_one`).

## Main results

* `Papers.arxiv_2606_22538.exists_quantumWeightEnumerators`
* `Papers.arxiv_2606_22538.quantum_singleton_bound`
* `Papers.arxiv_2606_22538.four_mul_t_add_one_le_card`
* `Papers.arxiv_2606_22538.liXing_lp_bound`
* `Papers.arxiv_2606_22538.quantumHammingBound_of_twoCenterRatio_le_one`
-/

public section

namespace Papers.arxiv_2606_22538

open Finset Polynomial

/-! ### 2. Shor–Laflamme–Rains Weight Enumerators, Quantum MacWilliams, and Singleton Bound -/

section QuantumWeightEnumerators

private lemma poly_macwilliams_from_binom {q n : ℕ} (hq : 1 ≤ q) {K : ℝ} (A B : ℕ → ℝ)
    (hbinom : ∀ r ≤ n,
      (q : ℝ) ^ n * (∑ j ∈ Finset.range (r + 1), ((n - j).choose (r - j) : ℝ) * B j) =
        K * (q : ℝ) ^ (2 * r) *
          (∑ j ∈ Finset.range (n - r + 1), ((n - j).choose (n - r - j) : ℝ) * A j)) :
    ∀ i ≤ n,
      ∑ j ∈ Finset.range (n + 1), B j * (TauCeti.krawtchouk (q ^ 2) n i j : ℝ) =
        (q : ℝ) ^ n * K * A i := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Qp : Polynomial ℝ := C ((q : ℝ) ^ 2) * X
  -- Multiply r-th identity by (1 - X)^r * (q^2 * X)^(n - r) and sum over r = 0..n
  have hpoly :
      ∑ r ∈ Finset.range (n + 1),
        C ((q : ℝ) ^ n * ∑ j ∈ Finset.range (r + 1), ((n - j).choose (r - j) : ℝ) * B j) *
          ((1 - X) ^ r * Qp ^ (n - r)) =
      ∑ r ∈ Finset.range (n + 1),
        C (K * (q : ℝ) ^ (2 * r) *
          ∑ j ∈ Finset.range (n - r + 1), ((n - j).choose (n - r - j) : ℝ) * A j) *
          ((1 - X) ^ r * Qp ^ (n - r)) :=
    Finset.sum_congr rfl fun r hr ↦ by rw [hbinom r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
  have hlhs :
      ∑ r ∈ Finset.range (n + 1),
        C ((q : ℝ) ^ n * ∑ j ∈ Finset.range (r + 1), ((n - j).choose (r - j) : ℝ) * B j) *
          ((1 - X) ^ r * Qp ^ (n - r)) =
      C ((q : ℝ) ^ n) * ∑ j ∈ Finset.range (n + 1),
        C (B j) * ((1 - X) ^ j * (1 + C ((q : ℝ) ^ 2 - 1) * X) ^ (n - j)) := by
    simp_rw [map_mul, map_sum, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    congr 1
    -- Swap sums over r ∈ [0, n] and j ∈ [0, r]
    have hswap : ∀ (f : ℕ → ℕ → Polynomial ℝ),
        ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (r + 1), f r j =
        ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n - j + 1), f (j + k) j := by
      intro f
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 - p.2⟩) (fun p hp ↦ ?_)
        (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun q hq ↦ ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩) (fun p hp ↦ ?_)
      · simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
      · rcases p₁ with ⟨r₁, j₁⟩; rcases p₂ with ⟨r₂, j₂⟩
        simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Sigma.ext (show r₁ = r₂ by omega) (heq_of_eq h.1)
      · simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega
      · ext <;> simp
      · rcases p with ⟨r, j⟩
        simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
        rw [Nat.add_sub_cancel' (by omega)]
    rw [hswap]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hinner :
        ∑ k ∈ Finset.range (n - j + 1),
          C (((n - j).choose (j + k - j) : ℝ) * B j) * ((1 - X) ^ (j + k) * Qp ^ (n - (j + k))) =
        C (B j) * (1 - X) ^ j *
          ∑ k ∈ Finset.range (n - j + 1),
            (1 - X) ^ k * Qp ^ (n - j - k) * ((n - j).choose k : Polynomial ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.add_sub_cancel_left, pow_add, show n - (j + k) = n - j - k by omega, map_mul,
        map_natCast]
      ring
    rw [hinner, ← add_pow (1 - X) Qp (n - j), mul_assoc]
    congr 2
    dsimp only [Qp]
    rw [show (1 - X : Polynomial ℝ) + C ((q : ℝ) ^ 2) * X = 1 + C ((q : ℝ) ^ 2 - 1) * X by
      rw [map_sub, map_one]; ring]
  have hrhs :
      ∑ r ∈ Finset.range (n + 1),
        C (K * (q : ℝ) ^ (2 * r) *
          ∑ j ∈ Finset.range (n - r + 1), ((n - j).choose (n - r - j) : ℝ) * A j) *
          ((1 - X) ^ r * Qp ^ (n - r)) =
      C (K * (q : ℝ) ^ (2 * n)) * ∑ j ∈ Finset.range (n + 1), C (A j) * X ^ j := by
    have hterm : ∀ r ∈ Finset.range (n + 1),
        C (K * (q : ℝ) ^ (2 * r) *
          ∑ j ∈ Finset.range (n - r + 1), ((n - j).choose (n - r - j) : ℝ) * A j) *
          ((1 - X) ^ r * Qp ^ (n - r)) =
        C (K * (q : ℝ) ^ (2 * n)) *
          ∑ j ∈ Finset.range (n - r + 1),
            C (((n - j).choose (n - r - j) : ℝ) * A j) * ((1 - X) ^ r * X ^ (n - r)) := by
      intro r hr
      rw [Finset.mem_range] at hr
      rw [Finset.mul_sum]
      dsimp only [Qp]
      rw [mul_pow, ← map_pow, map_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpow : (q : ℝ) ^ (2 * r) * ((q : ℝ) ^ 2) ^ (n - r) = (q : ℝ) ^ (2 * n) := by
        rw [← pow_mul, ← pow_add, show 2 * r + 2 * (n - r) = 2 * n by omega]
      have hCpow : C ((q : ℝ) ^ (2 * n)) =
          C ((q : ℝ) ^ (2 * r)) * C (((q : ℝ) ^ 2) ^ (n - r)) := by
        rw [← map_mul, hpow]
      simp only [map_mul]
      rw [hCpow]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    -- Swap sums over r ∈ [0, n] and j ∈ [0, n - r]
    have hswap : ∀ (f : ℕ → ℕ → Polynomial ℝ),
        ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - r + 1), f r j =
        ∑ j ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - j + 1), f r j := by
      intro f
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun p hp ↦ ?_)
        (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ⟨⟨q.2, q.1⟩, ?_, rfl⟩) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
      · cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Sigma.ext h.2 (heq_of_eq h.1)
      · simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega
    rw [hswap]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hinner :
        ∑ r ∈ Finset.range (n - j + 1),
          C (((n - j).choose (n - r - j) : ℝ) * A j) * ((1 - X) ^ r * X ^ (n - r)) =
        C (A j) * X ^ j *
          ∑ r ∈ Finset.range (n - j + 1),
            (1 - X) ^ r * X ^ (n - j - r) * ((n - j).choose r : Polynomial ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      have hsym : (n - j).choose (n - r - j) = (n - j).choose r := by
        rw [← Nat.choose_symm (by omega : r ≤ n - j), show n - j - r = n - r - j by omega]
      have hxpow : (X : Polynomial ℝ) ^ (n - r) = X ^ j * X ^ (n - j - r) := by
        rw [← pow_add, show j + (n - j - r) = n - r by omega]
      rw [hsym, hxpow, map_mul, map_natCast]
      ring
    rw [hinner, ← add_pow (1 - X) X (n - j), sub_add_cancel, one_pow, mul_one]
  rw [hlhs, hrhs] at hpoly
  intro i hi
  have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff i) hpoly
  simp only [coeff_C_mul, finsetSum_coeff] at hcoeff
  have hlhs_i :
      ∑ j ∈ Finset.range (n + 1),
        B j * ((1 - X) ^ j * (1 + C ((q : ℝ) ^ 2 - 1) * X) ^ (n - j)).coeff i =
      ∑ j ∈ Finset.range (n + 1), B j * (TauCeti.krawtchouk (q ^ 2) n i j : ℝ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm ((1 - X) ^ j)]
    congr 1
    have hgen := TauCeti.coeff_krawtchouk_generating (q ^ 2) n i j
    have hmap : (((1 + ((q ^ 2 : ℕ) - 1 : Polynomial ℤ) * X) ^ (n - j) *
        (1 - X) ^ j).map (Int.castRingHom ℝ)) =
        (1 + C ((q : ℝ) ^ 2 - 1) * X) ^ (n - j) * (1 - X) ^ j := by
      simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub,
        Polynomial.map_natCast, Polynomial.map_one, Polynomial.map_X, map_sub]
    rw [← hgen, ← hmap, Polynomial.coeff_map]
    rfl
  have hrhs_i :
      ∑ j ∈ Finset.range (n + 1), A j * (X ^ j).coeff i = A i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [coeff_X_pow, Ne.symm hji]
    · intro hi'
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hi'
  rw [hlhs_i, hrhs_i] at hcoeff
  have hqn_ne : (q : ℝ) ^ n ≠ 0 := pow_ne_zero n hq0
  have hq2n : (q : ℝ) ^ (2 * n) = (q : ℝ) ^ n * (q : ℝ) ^ n := by
    rw [← pow_add, two_mul]
  rw [hq2n] at hcoeff
  apply mul_left_cancel₀ hqn_ne
  linarith

/-- **Existence of Shor–Laflamme–Rains quantum weight enumerators** for any exact quantum subspace
code `((n, K, d))_q` (`K ≥ 1`, `q ≥ 1`): there exist nonnegative real sequences `A, B : ℕ → ℝ`
with `A 0 = B 0 = 1`, `0 ≤ A j ≤ B j` for all `j ≤ n`, `A j = B j` for all `j < d`, satisfying
both the partial-trace binomial duality (`0 ≤ r ≤ n`) and the Quantum MacWilliams identity
$\sum_{j=0}^n B_j P_i^{(q^2)}(j; n) = q^n K A_i$. -/
theorem exists_quantumWeightEnumerators {ι A : Type*}
    [Fintype ι] [Fintype A] [DecidableEq ι] [DecidableEq A]
    {C : Submodule ℂ (Coding.QuditSpace A ι)} {K d : ℕ}
    (hC : IsExactQuantumSubspaceCode C K d) (hK : 1 ≤ K) (hq : 1 ≤ Fintype.card A) :
    ∃ (Aw Bw : ℕ → ℝ),
      Aw 0 = 1 ∧ Bw 0 = 1 ∧
      (∀ j ≤ Fintype.card ι, 0 ≤ Aw j ∧ Aw j ≤ Bw j) ∧
      (∀ j < d, Aw j = Bw j) ∧
      (∀ r ≤ Fintype.card ι,
        (Fintype.card A : ℝ) ^ Fintype.card ι *
          (∑ j ∈ Finset.range (r + 1), ((Fintype.card ι - j).choose (r - j) : ℝ) * Bw j) =
        (K : ℝ) * (Fintype.card A : ℝ) ^ (2 * r) *
          (∑ j ∈ Finset.range (Fintype.card ι - r + 1),
            ((Fintype.card ι - j).choose (Fintype.card ι - r - j) : ℝ) * Aw j)) ∧
      (∀ i ≤ Fintype.card ι,
        ∑ j ∈ Finset.range (Fintype.card ι + 1),
          Bw j * (TauCeti.krawtchouk (Fintype.card A ^ 2) (Fintype.card ι) i j : ℝ) =
        (Fintype.card A : ℝ) ^ Fintype.card ι * (K : ℝ) * Aw i) := by
  classical
  set n := Fintype.card ι
  set q := Fintype.card A
  have : NeZero q := ⟨by omega⟩
  -- Transfer C to canonical carriers `Fin n` and `ZMod q`
  have eι : ι ≃ Fin n := Fintype.equivFin ι
  have eA : A ≃ ZMod q := (Fintype.equivFin A).trans (ZMod.finEquiv q).toEquiv
  have hC' := hC.map_reindex eι eA
  set C' : Submodule ℂ (Coding.QuditSpace (ZMod q) (Fin n)) :=
    C.map (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (eι.arrowCongr eA)).toLinearEquiv.toLinearMap
  have hdim' : Module.finrank ℂ C' = K := hC'.1
  have hdet' : Coding.IsQuantumErrorDetecting C' d := hC'.2.2
  rw [Coding.isQuantumErrorDetecting_iff] at hdet'
  -- Pick an orthonormal basis of C' indexed by Fin K
  let b : OrthonormalBasis (Fin K) ℂ C' := (stdOrthonormalBasis ℂ C').reindex (finCongr hdim')
  let bv : Fin K → Coding.QuditSpace (ZMod q) (Fin n) :=
    fun m ↦ (b m : Coding.QuditSpace (ZMod q) (Fin n))
  have hbv_mem : ∀ m : Fin K, bv m ∈ C' := fun m ↦ (b m).2
  have hbv_ortho : ∀ m₁ m₂ : Fin K, inner ℂ (bv m₁) (bv m₂) = if m₁ = m₂ then 1 else 0 := by
    intro m₁ m₂
    change inner ℂ (b m₁) (b m₂) = _
    exact orthonormal_iff_ite.mp b.orthonormal m₁ m₂
  -- Projection matrix entries P(x, y)
  let P : (Fin n → ZMod q) → (Fin n → ZMod q) → ℂ := fun x y ↦
    ∑ m : Fin K, (bv m).ofLp x * starRingEnd ℂ ((bv m).ofLp y)
  have hP_conj : ∀ x y, starRingEnd ℂ (P x y) = P y x := by
    intro x y
    simp only [P, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  -- Support of a Weyl operator pair (a, b)
  let supp : (Fin n → ZMod q) × (Fin n → ZMod q) → Finset (Fin n) := fun p ↦
    Finset.univ.filter fun i ↦ p.1 i ≠ 0 ∨ p.2 i ≠ 0
  -- Matrix trace invariants for a single Weyl operator
  let trEP : (Fin n → ZMod q) → (Fin n → ZMod q) → ℂ := fun a c ↦
    ∑ m : Fin K, inner ℂ (bv m) (weylOp q a c (bv m))
  let trEPEP : (Fin n → ZMod q) → (Fin n → ZMod q) → ℝ := fun a c ↦
    ∑ m₁ : Fin K, ∑ m₂ : Fin K, ‖inner ℂ (bv m₁) (weylOp q a c (bv m₂))‖ ^ 2
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
  -- Define Aw and Bw
  let Aw : ℕ → ℝ := fun j ↦
    (∑ p ∈ (Finset.univ : Finset ((Fin n → ZMod q) × (Fin n → ZMod q))).filter
        (fun p ↦ (supp p).card = j), ‖trEP p.1 p.2‖ ^ 2) / ((K : ℝ) ^ 2)
  let Bw : ℕ → ℝ := fun j ↦
    (∑ p ∈ (Finset.univ : Finset ((Fin n → ZMod q) × (Fin n → ZMod q))).filter
        (fun p ↦ (supp p).card = j), trEPEP p.1 p.2) / (K : ℝ)
  -- Helper: single-pair Cauchy–Schwarz `‖trEP a c‖^2 ≤ K * trEPEP a c`
  have hCS : ∀ a c : Fin n → ZMod q, ‖trEP a c‖ ^ 2 ≤ (K : ℝ) * trEPEP a c := by
    intro a c
    have h1 : ‖trEP a c‖ ^ 2 ≤
        (∑ m : Fin K, (1 : ℝ) * ‖inner ℂ (bv m) (weylOp q a c (bv m))‖) ^ 2 := by
      have hle : ‖trEP a c‖ ≤ ∑ m : Fin K, ‖inner ℂ (bv m) (weylOp q a c (bv m))‖ :=
        norm_sum_le _ _
      simpa only [one_mul] using sq_le_sq' (by linarith [norm_nonneg (trEP a c)]) hle
    have h2 : (∑ m : Fin K, (1 : ℝ) * ‖inner ℂ (bv m) (weylOp q a c (bv m))‖) ^ 2 ≤
        (∑ _m : Fin K, (1 : ℝ) ^ 2) *
          (∑ m : Fin K, ‖inner ℂ (bv m) (weylOp q a c (bv m))‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have h3 : ∑ m : Fin K, ‖inner ℂ (bv m) (weylOp q a c (bv m))‖ ^ 2 ≤ trEPEP a c := by
      refine Finset.sum_le_sum fun m₁ _ ↦ ?_
      exact Finset.single_le_sum
        (f := fun m₂ ↦ ‖inner ℂ (bv m₁) (weylOp q a c (bv m₂))‖ ^ 2)
        (fun m₂ _ ↦ sq_nonneg _) (Finset.mem_univ m₁)
    have hcardK : (∑ _m : Fin K, (1 : ℝ) ^ 2) = (K : ℝ) := by simp
    rw [hcardK] at h2
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left h3 hKpos.le)
  -- Helper: Knill–Laflamme equality when |(supp p)| < d
  have hKL_eq : ∀ a c : Fin n → ZMod q, (supp (a, c)).card < d →
      ‖trEP a c‖ ^ 2 = (K : ℝ) * trEPEP a c := by
    intro a c hw
    have hsupp : Coding.IsSupportedOnSites (supp (a, c)) (weylOp q a c) :=
      weylOp_isSupportedOnSites a c (supp (a, c)) fun i hi ↦ by
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_ne_iff] at hi
        exact hi
    obtain ⟨lam, hlam⟩ := hdet' (supp (a, c)) hw (weylOp q a c) hsupp
    have htr1 : trEP a c = (K : ℂ) * lam := by
      simp only [trEP]
      have hterm : ∀ m : Fin K, inner ℂ (bv m) (weylOp q a c (bv m)) = lam := fun m ↦ by
        rw [hlam (bv m) (hbv_mem m) (bv m) (hbv_mem m), hbv_ortho]
        simp
      simp [hterm]
    have htr2 : trEPEP a c = (K : ℝ) * ‖lam‖ ^ 2 := by
      simp only [trEPEP]
      have hterm : ∀ m₁ : Fin K,
          ∑ m₂ : Fin K, ‖inner ℂ (bv m₁) (weylOp q a c (bv m₂))‖ ^ 2 = ‖lam‖ ^ 2 := fun m₁ ↦ by
        rw [Finset.sum_eq_single m₁]
        · rw [hlam (bv m₁) (hbv_mem m₁) (bv m₁) (hbv_mem m₁), hbv_ortho]; simp
        · intro m₂ _ hne
          rw [hlam (bv m₁) (hbv_mem m₁) (bv m₂) (hbv_mem m₂), hbv_ortho]
          simp [hne.symm]
        · intro hm; exact absurd (Finset.mem_univ m₁) hm
      simp [hterm]
    rw [htr1, htr2, norm_mul, Complex.norm_natCast, mul_pow]
    ring
  -- Check Aw 0 = 1 and Bw 0 = 1
  have hsupp_zero_iff : ∀ p : (Fin n → ZMod q) × (Fin n → ZMod q),
      (supp p).card = 0 ↔ p = (0, 0) := by
    intro ⟨a, c⟩
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_ne_iff,
      Prod.mk.injEq, funext_iff, Pi.zero_apply, forall_and]
  have hAw0 : Aw 0 = 1 := by
    dsimp only [Aw]
    have hfilt : (Finset.univ.filter fun p ↦ (supp p).card = 0) = {(0, 0)} := by
      ext p; simp [hsupp_zero_iff]
    rw [hfilt, Finset.sum_singleton]
    have htr0 : trEP 0 0 = (K : ℂ) := by
      simp only [trEP, weylOp_zero_zero, LinearMap.id_apply, hbv_ortho, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [htr0, Complex.norm_natCast, div_self (pow_ne_zero 2 hKne)]
  have hBw0 : Bw 0 = 1 := by
    dsimp only [Bw]
    have hfilt : (Finset.univ.filter fun p ↦ (supp p).card = 0) = {(0, 0)} := by
      ext p; simp [hsupp_zero_iff]
    rw [hfilt, Finset.sum_singleton]
    have htr0 : trEPEP 0 0 = (K : ℝ) := by
      simp only [trEPEP, weylOp_zero_zero, LinearMap.id_apply, hbv_ortho]
      have hinner : ∀ m₁ : Fin K,
          ∑ m₂ : Fin K, ‖if m₁ = m₂ then (1 : ℂ) else 0‖ ^ 2 = 1 := fun m₁ ↦ by
        rw [Finset.sum_eq_single m₁]
        · simp
        · intro m₂ _ hne; simp [hne.symm]
        · intro hm; exact absurd (Finset.mem_univ m₁) hm
      simp [hinner]
    rw [htr0, div_self hKne]
  -- Partial-swap trace invariant α(S)
  let swapL : Finset (Fin n) → (Fin n → ZMod q) → (Fin n → ZMod q) → (Fin n → ZMod q) :=
    fun S x y i ↦ if i ∈ S then y i else x i
  let alphaC : Finset (Fin n) → ℂ := fun S ↦
    ∑ x : Fin n → ZMod q, ∑ y : Fin n → ZMod q, P x (swapL S x y) * P y (swapL S y x)
  -- Express `trEP` and `trEPEP` via `P`
  have htrEP_P : ∀ a c : Fin n → ZMod q,
      trEP a c = ∑ x : Fin n → ZMod q, weylPhase q c x * P (x - a) x := by
    intro a c
    simp only [trEP, PiLp.inner_apply, RCLike.inner_apply, weylOp_apply, P, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  have htrEPEP_P : ∀ a c : Fin n → ZMod q,
      (trEPEP a c : ℂ) =
        ∑ x : Fin n → ZMod q, ∑ y : Fin n → ZMod q,
          weylPhase q c (x - y) * P (x - a) (y - a) * P y x := by
    intro a c
    have hnormSq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp only [trEPEP, Complex.ofReal_sum, hnormSq]
    have hterm : ∀ m₁ m₂ : Fin K,
        inner ℂ (bv m₁) (weylOp q a c (bv m₂)) *
          starRingEnd ℂ (inner ℂ (bv m₁) (weylOp q a c (bv m₂))) =
        ∑ x : Fin n → ZMod q, ∑ y : Fin n → ZMod q,
          weylPhase q c (x - y) *
            ((bv m₂).ofLp (x - a) * starRingEnd ℂ ((bv m₂).ofLp (y - a))) *
            ((bv m₁).ofLp y * starRingEnd ℂ ((bv m₁).ofLp x)) := by
      intro m₁ m₂
      simp only [PiLp.inner_apply, RCLike.inner_apply, weylOp_apply, map_sum, map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [sub_eq_add_neg x y, weylPhase_add_right, weylPhase_neg_right]
      ring
    simp_rw [hterm]
    -- Swap sums: ∑ m₁, ∑ m₂, ∑ x, ∑ y -> ∑ x, ∑ y, ...
    conv_lhs =>
      arg 2; ext m₁
      rw [Finset.sum_comm]
      arg 2; ext x
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [P, Finset.mul_sum, Finset.sum_mul]
  -- Helper: summing `weylPhase q c (x - y)` over `c` supported in `S`
  have hsum_c_supp : ∀ (S : Finset (Fin n)) (u : Fin n → ZMod q),
      ∑ c ∈ (Finset.univ : Finset (Fin n → ZMod q)).filter (fun c ↦ ∀ i ∉ S, c i = 0),
        weylPhase q c u =
      if ∀ i ∈ S, u i = 0 then (q : ℂ) ^ S.card else 0 := by
    intro S u
    let emb : (S → ZMod q) → (Fin n → ZMod q) := fun f i ↦ if hi : i ∈ S then f ⟨i, hi⟩ else 0
    have hbij : ∑ c ∈ (Finset.univ : Finset (Fin n → ZMod q)).filter (fun c ↦ ∀ i ∉ S, c i = 0),
        weylPhase q c u = ∑ f : S → ZMod q, weylPhase q f (fun i : S ↦ u i.1) := by
      symm
      refine Finset.sum_bij (fun f _ ↦ emb f) (fun f _ ↦ ?_) (fun f₁ _ f₂ _ h ↦ ?_)
        (fun c hc ↦ ?_) (fun f _ ↦ ?_)
      · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun i hi ↦ by simp [emb, hi]⟩
      · ext ⟨i, hi⟩; simpa [emb, hi] using congr_fun h i
      · rw [Finset.mem_filter] at hc
        refine ⟨fun i : S ↦ c i.1, Finset.mem_univ _, funext fun i ↦ ?_⟩
        by_cases hi : i ∈ S <;> simp [emb, hi, hc.2]
      · simp only [weylPhase_eq_prod]
        symm
        rw [← Finset.prod_subset (Finset.subset_univ S)
          (fun i _ hi ↦ by simp [emb, hi, zetaPow_zero])]
        rw [← Finset.prod_coe_sort S]
        refine Finset.prod_congr rfl fun i _ ↦ by simp [emb, i.2]
    rw [hbij, sum_weylPhase_left, Fintype.card_coe]
    have hiff : ((fun i : S ↦ u i.1) = 0) ↔ ∀ i ∈ S, u i = 0 := by
      simp [funext_iff]
    rw [if_congr hiff rfl rfl]
  -- Factorization of `{p | supp p ⊆ S}` into `a` and `c` supported on `S`
  have hfilt_eq : ∀ S : Finset (Fin n),
      (Finset.univ.filter fun p : (Fin n → ZMod q) × (Fin n → ZMod q) ↦ supp p ⊆ S) =
      (Finset.univ.filter fun a : Fin n → ZMod q ↦ ∀ i ∉ S, a i = 0) ×ˢ
      (Finset.univ.filter fun c : Fin n → ZMod q ↦ ∀ i ∉ S, c i = 0) := by
    intro S
    ext ⟨a, c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.subset_iff, supp]
    constructor
    · intro h
      exact ⟨fun i hi ↦ by by_contra hne; exact hi (h (Or.inl hne)),
             fun i hi ↦ by by_contra hne; exact hi (h (Or.inr hne))⟩
    · rintro ⟨ha, hc⟩ i (h1 | h2)
      · by_contra hi; exact h1 (ha i hi)
      · by_contra hi; exact h2 (hc i hi)
  -- Shared bijection `(a, x, y) ↦ (x - a, y)` on `a` supported in `S` and `x = y` on `S`
  have hdom_sum : ∀ (S : Finset (Fin n))
      (g : (Fin n → ZMod q) → (Fin n → ZMod q) → (Fin n → ZMod q) → ℂ)
      (h : (Fin n → ZMod q) → (Fin n → ZMod q) → ℂ),
      (∀ a x y, (∀ i ∉ S, a i = 0) → (∀ i ∈ S, x i = y i) → g a x y = h (x - a) y) →
      (∑ a ∈ Finset.univ.filter (fun a : Fin n → ZMod q ↦ ∀ i ∉ S, a i = 0),
        ∑ x : Fin n → ZMod q, ∑ y : Fin n → ZMod q, if ∀ i ∈ S, x i = y i then g a x y else 0) =
      ∑ u : Fin n → ZMod q, ∑ v : Fin n → ZMod q, h u v := by
    intro S g h hgh
    let dom := (Finset.univ.filter fun a : Fin n → ZMod q ↦ ∀ i ∉ S, a i = 0) ×ˢ
      ((Finset.univ ×ˢ Finset.univ).filter fun p : (Fin n → ZMod q) × (Fin n → ZMod q) ↦
        ∀ i ∈ S, p.1 i = p.2 i)
    have hlhs_dom :
        (∑ a ∈ Finset.univ.filter (fun a : Fin n → ZMod q ↦ ∀ i ∉ S, a i = 0),
          ∑ x : Fin n → ZMod q, ∑ y : Fin n → ZMod q, if ∀ i ∈ S, x i = y i then g a x y else 0) =
        ∑ t ∈ dom, g t.1 t.2.1 t.2.2 := by
      dsimp only [dom]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_filter, Finset.sum_product]
    rw [hlhs_dom, ← Finset.sum_product']
    refine Finset.sum_bij (fun t _ ↦ (t.2.1 - t.1, t.2.2)) (fun _ _ ↦ Finset.mem_univ _)
      (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun uv _ ↦ ?_) (fun t ht ↦ ?_)
    · simp only [dom, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      rcases Prod.mk.inj heq with ⟨hsub, hy⟩
      have hx : t₁.2.1 = t₂.2.1 := funext fun i ↦ by
        by_cases hi : i ∈ S
        · rw [ht₁.2 i hi, ht₂.2 i hi, hy]
        · have h1 := congr_fun hsub i
          simp only [Pi.sub_apply, ht₁.1 i hi, ht₂.1 i hi, sub_zero] at h1
          exact h1
      have ha : t₁.1 = t₂.1 := funext fun i ↦ by
        have h1 := congr_fun hsub i
        simp only [Pi.sub_apply, hx] at h1
        exact sub_right_injective h1
      exact Prod.ext ha (Prod.ext hx hy)
    · refine ⟨(swapL S uv.1 uv.2 - uv.1, (swapL S uv.1 uv.2, uv.2)), ?_, ?_⟩
      · simp only [dom, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun i hi ↦ by simp [swapL, hi], fun i hi ↦ by simp [swapL, hi]⟩
      · ext i <;> simp
    · simp only [dom, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact hgh t.1 t.2.1 t.2.2 ht.1 ht.2
  -- Sum of ‖trEP‖^2 over supp(a, c) ⊆ S equals q^|S| * alphaC S
  have hsum_A_sub : ∀ S : Finset (Fin n),
      ((∑ p ∈ (Finset.univ : Finset ((Fin n → ZMod q) × (Fin n → ZMod q))).filter
          (fun p ↦ supp p ⊆ S), ‖trEP p.1 p.2‖ ^ 2 : ℝ) : ℂ) =
      (q : ℂ) ^ S.card * alphaC S := by
    intro S
    rw [hfilt_eq S, Complex.ofReal_sum, Finset.sum_product]
    have hnormSq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp_rw [hnormSq, htrEP_P]
    have hstep1 : ∀ a : Fin n → ZMod q,
        ∑ c ∈ Finset.univ.filter (fun c : Fin n → ZMod q ↦ ∀ i ∉ S, c i = 0),
          (∑ x : Fin n → ZMod q, weylPhase q c x * P (x - a) x) *
            starRingEnd ℂ (∑ y : Fin n → ZMod q, weylPhase q c y * P (y - a) y) =
        (q : ℂ) ^ S.card * ∑ x : Fin n → ZMod q, ∑ y : Fin n → ZMod q,
          if ∀ i ∈ S, x i = y i then P (x - a) x * P y (y - a) else 0 := by
      intro a
      have hexp : ∀ c : Fin n → ZMod q,
          (∑ x : Fin n → ZMod q, weylPhase q c x * P (x - a) x) *
            starRingEnd ℂ (∑ y : Fin n → ZMod q, weylPhase q c y * P (y - a) y) =
          ∑ x : Fin n → ZMod q, ∑ y : Fin n → ZMod q,
            weylPhase q c (x - y) * (P (x - a) x * P y (y - a)) := fun c ↦ by
        simp only [map_sum, map_mul, hP_conj]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [sub_eq_add_neg x y, weylPhase_add_right, weylPhase_neg_right]
        ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.sum_mul, hsum_c_supp]
      have hiff : (∀ i ∈ S, (x - y) i = 0) ↔ ∀ i ∈ S, x i = y i :=
        forall_congr' fun i ↦ imp_congr_right fun _ ↦ sub_eq_zero
      rw [if_congr hiff rfl rfl]
      split_ifs <;> ring
    simp_rw [hstep1, ← Finset.mul_sum]
    congr 1
    exact hdom_sum S (fun a x y ↦ P (x - a) x * P y (y - a))
      (fun u v ↦ P u (swapL S u v) * P v (swapL S v u)) fun a x y ha hxy ↦ by
        have h1 : swapL S (x - a) y = x := funext fun i ↦ by
          by_cases hi : i ∈ S <;> simp [swapL, hi, hxy, ha]
        have h2 : swapL S y (x - a) = y - a := funext fun i ↦ by
          by_cases hi : i ∈ S <;> simp [swapL, hi, hxy, ha]
        rw [h1, h2]
  -- Sum of trEPEP over supp(a, c) ⊆ S equals q^|S| * alphaC Sᶜ
  have hsum_B_sub : ∀ S : Finset (Fin n),
      ((∑ p ∈ (Finset.univ : Finset ((Fin n → ZMod q) × (Fin n → ZMod q))).filter
          (fun p ↦ supp p ⊆ S), trEPEP p.1 p.2 : ℝ) : ℂ) =
      (q : ℂ) ^ S.card * alphaC Sᶜ := by
    intro S
    rw [hfilt_eq S, Complex.ofReal_sum, Finset.sum_product]
    simp_rw [htrEPEP_P]
    have hstep1 : ∀ a : Fin n → ZMod q,
        ∑ c ∈ Finset.univ.filter (fun c : Fin n → ZMod q ↦ ∀ i ∉ S, c i = 0),
          ∑ x : Fin n → ZMod q, ∑ y : Fin n → ZMod q,
            weylPhase q c (x - y) * P (x - a) (y - a) * P y x =
        (q : ℂ) ^ S.card * ∑ x : Fin n → ZMod q, ∑ y : Fin n → ZMod q,
          if ∀ i ∈ S, x i = y i then P (x - a) (y - a) * P y x else 0 := by
      intro a
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp_rw [mul_assoc]
      rw [← Finset.sum_mul, hsum_c_supp]
      have hiff : (∀ i ∈ S, (x - y) i = 0) ↔ ∀ i ∈ S, x i = y i :=
        forall_congr' fun i ↦ imp_congr_right fun _ ↦ sub_eq_zero
      rw [if_congr hiff rfl rfl]
      split_ifs <;> ring
    simp_rw [hstep1, ← Finset.mul_sum]
    congr 1
    exact hdom_sum S (fun a x y ↦ P (x - a) (y - a) * P y x)
      (fun u v ↦ P u (swapL Sᶜ u v) * P v (swapL Sᶜ v u)) fun a x y ha hxy ↦ by
        have h1 : swapL Sᶜ (x - a) y = y - a := funext fun i ↦ by
          by_cases hi : i ∈ S <;> simp [swapL, hi, hxy, ha]
        have h2 : swapL Sᶜ y (x - a) = x := funext fun i ↦ by
          by_cases hi : i ∈ S <;> simp [swapL, hi, hxy, ha]
        rw [h1, h2]
  -- Deduce the binomial duality identity for all r ≤ n!
  have hbinom : ∀ r ≤ n,
      (q : ℝ) ^ n * (∑ j ∈ Finset.range (r + 1), ((n - j).choose (r - j) : ℝ) * Bw j) =
      (K : ℝ) * (q : ℝ) ^ (2 * r) *
        (∑ j ∈ Finset.range (n - r + 1), ((n - j).choose (n - r - j) : ℝ) * Aw j) := by
    intro r hr
    -- Express both sides in terms of `∑_{|S| = r} alphaC Sᶜ = ∑_{|S| = n - r} alphaC S`
    have hcomp_sum :
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, alphaC Sᶜ =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - r), alphaC S := by
      refine Finset.sum_bij (fun S _ ↦ Sᶜ) (fun S hS ↦ ?_) (fun _ _ _ _ h ↦ compl_injective h)
        (fun T hT ↦ ⟨Tᶜ, ?_, compl_compl T⟩) (fun _ _ ↦ rfl)
      · rw [Finset.mem_powersetCard] at hS ⊢
        exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, hS.2]⟩
      · rw [Finset.mem_powersetCard] at hT ⊢
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_compl, Fintype.card_fin, hT.2]; omega
    -- Compute `∑_{|S| = r} ∑_{supp p ⊆ S} f p` for any `f`!
    have hdouble : ∀ (f : (Fin n → ZMod q) × (Fin n → ZMod q) → ℝ) (r₀ : ℕ), r₀ ≤ n →
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r₀,
          ∑ p ∈ Finset.univ.filter (fun p ↦ supp p ⊆ S), f p =
        ∑ j ∈ Finset.range (r₀ + 1), ((n - j).choose (r₀ - j) : ℝ) *
          ∑ p ∈ Finset.univ.filter (fun p ↦ (supp p).card = j), f p := by
      intro f r₀ hr₀
      -- Swap sum over S and p
      have h1 : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r₀,
          ∑ p ∈ Finset.univ.filter (fun p ↦ supp p ⊆ S), f p =
          ∑ p : (Fin n → ZMod q) × (Fin n → ZMod q), if supp p ⊆ S then f p else 0 :=
        fun S _ ↦ by rw [Finset.sum_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have hcard_S : ∀ p : (Fin n → ZMod q) × (Fin n → ZMod q),
          (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r₀, if supp p ⊆ S then f p else 0) =
          (if (supp p).card ≤ r₀ then
            ((n - (supp p).card).choose (r₀ - (supp p).card) : ℝ) else 0) *
            f p := by
        intro p
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        congr 1
        split_ifs with hle
        · norm_cast
          have hbij : (((Finset.univ : Finset (Fin n)).powersetCard r₀).filter (supp p ⊆ ·)).card =
              ((supp p)ᶜ.powersetCard (r₀ - (supp p).card)).card := by
            refine Finset.card_bij (fun S _ ↦ S \ supp p) (fun S hS ↦ ?_)
              (fun S₁ hS₁ S₂ hS₂ h ↦ ?_) (fun U hU ↦ ?_)
            · rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
              rw [Finset.mem_powersetCard]
              refine ⟨fun i hi ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2, ?_⟩
              rw [Finset.card_sdiff_of_subset hS.2, hS.1.2]
            · rw [Finset.mem_filter] at hS₁ hS₂
              rw [← Finset.union_sdiff_of_subset hS₁.2, ← Finset.union_sdiff_of_subset hS₂.2, h]
            · rw [Finset.mem_powersetCard] at hU
              have hdisj : Disjoint (supp p) U := Finset.disjoint_left.mpr fun i h1 h2 ↦
                (Finset.mem_compl.mp (hU.1 h2)) h1
              refine ⟨supp p ∪ U, ?_, Finset.union_sdiff_cancel_left hdisj⟩
              rw [Finset.mem_filter, Finset.mem_powersetCard]
              exact ⟨⟨Finset.subset_univ _, by
                  rw [Finset.card_union_of_disjoint hdisj, hU.2]; omega⟩,
                Finset.subset_union_left⟩
          rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
        · norm_cast
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro S hS
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
          exact hle (hS.1.2 ▸ Finset.card_le_card hS.2)
      simp_rw [hcard_S]
      -- Group p by `(supp p).card`
      have hpart : (Finset.univ : Finset ((Fin n → ZMod q) × (Fin n → ZMod q))) =
          (Finset.range (n + 1)).biUnion
            (fun j ↦ Finset.univ.filter fun p ↦ (supp p).card = j) := by
        ext p
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
          true_and, true_iff]
        exact ⟨(supp p).card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (supp p)), rfl⟩
      conv_lhs => rw [hpart]
      rw [Finset.sum_biUnion]
      · rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr₀))]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [(Finset.mem_filter.mp hp).2]
          simp [show j ≤ r₀ by omega]
        · intro j hj hnot
          rw [Finset.mem_range] at hj hnot
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          rw [(Finset.mem_filter.mp hp).2]
          simp [show ¬ j ≤ r₀ by omega]
      · intro j₁ _ j₂ _ hne
        exact Finset.disjoint_left.mpr fun p h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    -- Apply hsum_B_sub at r and hsum_A_sub at n - r
    have hB_alpha :
        (((K : ℝ) * ∑ j ∈ Finset.range (r + 1), ((n - j).choose (r - j) : ℝ) * Bw j : ℝ) : ℂ) =
        (q : ℂ) ^ r * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, alphaC Sᶜ := by
      have h1 : (K : ℝ) * ∑ j ∈ Finset.range (r + 1), ((n - j).choose (r - j) : ℝ) * Bw j =
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            ∑ p ∈ Finset.univ.filter (fun p ↦ supp p ⊆ S), trEPEP p.1 p.2 := by
        rw [hdouble (fun p ↦ trEPEP p.1 p.2) r hr, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [Bw]; field_simp [hKne]
      rw [h1, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [hsum_B_sub S, (Finset.mem_powersetCard.mp hS).2]
    have hA_alpha :
        ((((K : ℝ) ^ 2) * ∑ j ∈ Finset.range (n - r + 1),
            ((n - j).choose (n - r - j) : ℝ) * Aw j : ℝ) : ℂ) =
        (q : ℂ) ^ (n - r) *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - r), alphaC S := by
      have h1 : ((K : ℝ) ^ 2) * ∑ j ∈ Finset.range (n - r + 1),
            ((n - j).choose (n - r - j) : ℝ) * Aw j =
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - r),
            ∑ p ∈ Finset.univ.filter (fun p ↦ supp p ⊆ S), ‖trEP p.1 p.2‖ ^ 2 := by
        rw [hdouble (fun p ↦ ‖trEP p.1 p.2‖ ^ 2) (n - r) (Nat.sub_le n r), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [Aw]; field_simp [hKne]
      rw [h1, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [hsum_A_sub S, (Finset.mem_powersetCard.mp hS).2]
    -- Combine hB_alpha, hA_alpha, hcomp_sum!
    have hcomb :
        (q : ℂ) ^ (n - r) *
          (((K : ℝ) * ∑ j ∈ Finset.range (r + 1), ((n - j).choose (r - j) : ℝ) * Bw j : ℝ) : ℂ) =
        (q : ℂ) ^ r *
          ((((K : ℝ) ^ 2) * ∑ j ∈ Finset.range (n - r + 1),
            ((n - j).choose (n - r - j) : ℝ) * Aw j : ℝ) : ℂ) := by
      rw [hB_alpha, hA_alpha, hcomp_sum]; ring
    have hcomb_r :
        (q : ℝ) ^ (n - r) *
          ((K : ℝ) * ∑ j ∈ Finset.range (r + 1), ((n - j).choose (r - j) : ℝ) * Bw j) =
        (q : ℝ) ^ r *
          (((K : ℝ) ^ 2) * ∑ j ∈ Finset.range (n - r + 1),
            ((n - j).choose (n - r - j) : ℝ) * Aw j) := by
      exact_mod_cast hcomb
    have hmulq := congrArg ((q : ℝ) ^ r * ·) hcomb_r
    have hqn : (q : ℝ) ^ r * (q : ℝ) ^ (n - r) = (q : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hr]
    have hq2r : (q : ℝ) ^ r * (q : ℝ) ^ r = (q : ℝ) ^ (2 * r) := by
      rw [← pow_add, two_mul]
    apply mul_left_cancel₀ hKne
    calc (K : ℝ) * ((q : ℝ) ^ n *
            ∑ j ∈ Finset.range (r + 1), ((n - j).choose (r - j) : ℝ) * Bw j)
        = (q : ℝ) ^ r * ((q : ℝ) ^ (n - r) *
            ((K : ℝ) * ∑ j ∈ Finset.range (r + 1), ((n - j).choose (r - j) : ℝ) * Bw j)) := by
          rw [← mul_assoc ((q : ℝ) ^ r), hqn]; ring
      _ = (q : ℝ) ^ r * ((q : ℝ) ^ r *
            ((K : ℝ) ^ 2 * ∑ j ∈ Finset.range (n - r + 1),
              ((n - j).choose (n - r - j) : ℝ) * Aw j)) := hmulq
      _ = (K : ℝ) * ((K : ℝ) * (q : ℝ) ^ (2 * r) *
            ∑ j ∈ Finset.range (n - r + 1), ((n - j).choose (n - r - j) : ℝ) * Aw j) := by
          rw [← mul_assoc ((q : ℝ) ^ r), hq2r]; ring
  refine ⟨Aw, Bw, hAw0, hBw0, ?_, ?_, hbinom, poly_macwilliams_from_binom hq Aw Bw hbinom⟩
  · intro j _
    refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _), ?_⟩
    dsimp only [Aw, Bw]
    rw [div_le_div_iff₀ (sq_pos_of_pos hKpos) hKpos]
    have hsum_le :
        ∑ p ∈ Finset.univ.filter (fun p ↦ (supp p).card = j), ‖trEP p.1 p.2‖ ^ 2 ≤
        (K : ℝ) * ∑ p ∈ Finset.univ.filter (fun p ↦ (supp p).card = j), trEPEP p.1 p.2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ ↦ hCS p.1 p.2
    nlinarith
  · intro j hj
    dsimp only [Aw, Bw]
    have hsum_eq :
        ∑ p ∈ Finset.univ.filter (fun p ↦ (supp p).card = j), ‖trEP p.1 p.2‖ ^ 2 =
        (K : ℝ) * ∑ p ∈ Finset.univ.filter (fun p ↦ (supp p).card = j), trEPEP p.1 p.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_filter] at hp
      exact hKL_eq p.1 p.2 (hp.2.symm ▸ hj)
    rw [hsum_eq]
    field_simp [hKne]

private lemma choose_le_choose_of_le_and_add_le {m u v : ℕ} (huv : u ≤ v) (hsum : u + v ≤ m) :
    m.choose u ≤ m.choose v := by
  have h1 : ∀ k, 2 * k + 1 ≤ m → m.choose k ≤ m.choose (k + 1) := fun k hk ↦ by
    have h := Nat.choose_succ_right_eq m k
    have : k + 1 ≤ m - k := by omega
    nlinarith
  have hmono : ∀ a b, a ≤ b → 2 * b ≤ m + 1 → m.choose a ≤ m.choose b := by
    intro a b hab hb
    induction b with
    | zero =>
      have ha : a = 0 := by omega
      subst ha; exact le_rfl
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans (h1 b (by omega))
  by_cases hv : 2 * v ≤ m + 1
  · exact hmono u v huv hv
  · rw [← Nat.choose_symm (by omega : v ≤ m)]
    exact hmono u (m - v) (by omega) (by omega)

/-- **General Quantum Singleton Bound** for arbitrary (possibly degenerate, nonadditive) exact
quantum subspace codes `((n, K, d))_q` with `K > 1` and `q ≥ 2`:
both `2 * (d - 1) < n` and `K * q ^ (2 * (d - 1)) ≤ q ^ n`. -/
theorem quantum_singleton_bound {ι A : Type*}
    [Fintype ι] [Fintype A] [DecidableEq ι] [DecidableEq A]
    {C : Submodule ℂ (Coding.QuditSpace A ι)} {K d : ℕ}
    (hC : IsExactQuantumSubspaceCode C K d) (hK : 1 < K) (hq : 2 ≤ Fintype.card A) :
    2 * (d - 1) < Fintype.card ι ∧
      K * Fintype.card A ^ (2 * (d - 1)) ≤ Fintype.card A ^ Fintype.card ι := by
  set n := Fintype.card ι
  set q := Fintype.card A
  obtain ⟨Aw, Bw, hA0, hB0, hAB_le, hAB_eq, hbinom, _⟩ :=
    exists_quantumWeightEnumerators hC (by omega) (by omega)
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKgt1 : (1 : ℝ) < (K : ℝ) := Nat.one_lt_cast.mpr hK
  have hBeq_of_le : ∀ r, r ≤ d - 1 →
      ∑ j ∈ Finset.range (r + 1), ((n - j).choose (r - j) : ℝ) * Bw j =
      ∑ j ∈ Finset.range (r + 1), ((n - j).choose (r - j) : ℝ) * Aw j := fun r hr ↦
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Finset.mem_range] at hj
      rw [hAB_eq j (by have := hC.2.1; omega)]
  have hS_pos_of_le : ∀ r, r ≤ n →
      0 < ∑ j ∈ Finset.range (r + 1), ((n - j).choose (r - j) : ℝ) * Aw j := fun r hr ↦ by
    have h0 : 0 < ((n - 0).choose (r - 0) : ℝ) * Aw 0 := by
      rw [hA0, mul_one, Nat.sub_zero, Nat.sub_zero]
      exact Nat.cast_pos.mpr (Nat.choose_pos hr)
    exact lt_of_lt_of_le h0 (Finset.single_le_sum
      (f := fun j ↦ ((n - j).choose (r - j) : ℝ) * Aw j)
      (fun j hj ↦ mul_nonneg (Nat.cast_nonneg _)
        (hAB_le j (by rw [Finset.mem_range] at hj; omega)).1)
      (Finset.mem_range.mpr (Nat.succ_pos r)))
  -- First show `2 * (d - 1) < n`
  have hlt : 2 * (d - 1) < n := by
    by_contra hge
    push Not at hge
    have hn_ge_1 : 1 ≤ n := by
      have hle : K ≤ q ^ n := hC.le_pow
      by_contra hn0
      have hn' : n = 0 := by omega
      rw [hn', pow_zero] at hle
      omega
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hbin : (q : ℝ) ^ n * (∑ j ∈ Finset.range (m + 1), ((n - j).choose (m - j) : ℝ) * Bw j) =
          (K : ℝ) * (q : ℝ) ^ (2 * m) *
            (∑ j ∈ Finset.range (n - m + 1), ((n - j).choose (n - m - j) : ℝ) * Aw j) :=
        hbinom m (by omega)
      rw [show n - m = m by omega, show 2 * m = n by omega, hBeq_of_le m (by omega)] at hbin
      have hSpos := hS_pos_of_le m (by omega)
      have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := pow_pos hqpos n
      have hprod : 0 < (q : ℝ) ^ n *
          ∑ j ∈ Finset.range (m + 1), ((n - j).choose (m - j) : ℝ) * Aw j :=
        mul_pos hqn_pos hSpos
      nlinarith
    · have hbin_m : (q : ℝ) ^ n *
            (∑ j ∈ Finset.range (m + 1), ((n - j).choose (m - j) : ℝ) * Bw j) =
          (K : ℝ) * (q : ℝ) ^ (2 * m) *
            (∑ j ∈ Finset.range (n - m + 1), ((n - j).choose (n - m - j) : ℝ) * Aw j) :=
        hbinom m (by omega)
      have hbin_m1 : (q : ℝ) ^ n *
            (∑ j ∈ Finset.range (m + 1 + 1), ((n - j).choose (m + 1 - j) : ℝ) * Bw j) =
          (K : ℝ) * (q : ℝ) ^ (2 * (m + 1)) *
            (∑ j ∈ Finset.range (n - (m + 1) + 1), ((n - j).choose (n - (m + 1) - j) : ℝ) * Aw j) :=
        hbinom (m + 1) (by omega)
      rw [show n - m = m + 1 by omega, hBeq_of_le m (by omega)] at hbin_m
      rw [show n - (m + 1) = m by omega, hBeq_of_le (m + 1) (by omega)] at hbin_m1
      set Sm := ∑ j ∈ Finset.range (m + 1), ((n - j).choose (m - j) : ℝ) * Aw j
      set Sm1 := ∑ j ∈ Finset.range (m + 2), ((n - j).choose (m + 1 - j) : ℝ) * Aw j
      have hSm_pos : 0 < Sm := hS_pos_of_le m (by omega)
      have hq2m : (q : ℝ) ^ n = (q : ℝ) * (q : ℝ) ^ (2 * m) := by rw [hm, pow_succ']
      have hq2m2 : (q : ℝ) ^ (2 * (m + 1)) = (q : ℝ) * (q : ℝ) ^ n := by
        rw [hm, show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ']
      have h1 : (q : ℝ) * Sm = (K : ℝ) * Sm1 := by
        rw [hq2m] at hbin_m
        have hpos : (0 : ℝ) < (q : ℝ) ^ (2 * m) := pow_pos hqpos (2 * m)
        nlinarith
      have h2 : Sm1 = (K : ℝ) * (q : ℝ) * Sm := by
        rw [hq2m2] at hbin_m1
        have hpos : (0 : ℝ) < (q : ℝ) ^ n := pow_pos hqpos n
        nlinarith
      rw [h2] at h1
      have hqSm_pos : 0 < (q : ℝ) * Sm := mul_pos hqpos hSm_pos
      have hKsq : (1 : ℝ) < (K : ℝ) * (K : ℝ) := by nlinarith
      nlinarith
  -- Now prove `K * q^(2*(d-1)) ≤ q^n` using `hbinom (d - 1)`
  have hbound_R : (K : ℝ) * (q : ℝ) ^ (2 * (d - 1)) ≤ (q : ℝ) ^ n := by
    have hbin := hbinom (d - 1) (by omega)
    rw [hBeq_of_le (d - 1) le_rfl] at hbin
    set S_left := ∑ j ∈ Finset.range (d - 1 + 1), ((n - j).choose (d - 1 - j) : ℝ) * Aw j
    set S_right := ∑ j ∈ Finset.range (n - (d - 1) + 1),
      ((n - j).choose (n - (d - 1) - j) : ℝ) * Aw j
    have hS_le : S_left ≤ S_right := by
      have hsub : Finset.range (d - 1 + 1) ⊆ Finset.range (n - (d - 1) + 1) :=
        Finset.range_mono (by omega)
      calc S_left
          ≤ ∑ j ∈ Finset.range (d - 1 + 1), ((n - j).choose (n - (d - 1) - j) : ℝ) * Aw j := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            have hA_nn : 0 ≤ Aw j := (hAB_le j (by omega)).1
            refine mul_le_mul_of_nonneg_right ?_ hA_nn
            exact_mod_cast choose_le_choose_of_le_and_add_le (by omega) (by omega)
        _ ≤ S_right := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦
            mul_nonneg (Nat.cast_nonneg _)
              (hAB_le j (by rw [Finset.mem_range] at hj; omega)).1
    have hS_pos : 0 < S_left := hS_pos_of_le (d - 1) (by omega)
    have hKq_pos : 0 ≤ (K : ℝ) * (q : ℝ) ^ (2 * (d - 1)) := by positivity
    nlinarith
  exact ⟨hlt, by exact_mod_cast hbound_R⟩

/-- Singleton threshold: every exact quantum subspace code `((n, K, d))_q` with `K > 1` and `q ≥ 2`
satisfies `4 * t + 1 ≤ n` where `t = (d - 1) / 2`. -/
theorem four_mul_t_add_one_le_card {ι A : Type*}
    [Fintype ι] [Fintype A] [DecidableEq ι] [DecidableEq A]
    {C : Submodule ℂ (Coding.QuditSpace A ι)} {K d : ℕ}
    (hC : IsExactQuantumSubspaceCode C K d) (hK : 1 < K) (hq : 2 ≤ Fintype.card A) :
    4 * ((d - 1) / 2) + 1 ≤ Fintype.card ι := by
  have h := (quantum_singleton_bound hC hK hq).1
  omega

/-- **Li–Xing Linear Programming Bound** (`LiXing2009`, `main.tex:88-100`): for any exact quantum
subspace code `((n, K, d))_q` (`K ≥ 1`, `q ≥ 1`, `Q = q^2`) and any nonnegative Fourier weights
`f : ℕ → ℝ` (`f 0 > 0`) with Krawtchouk transform
`fhat s = ∑ i ∈ range (n + 1), f i * P_i^{(Q)}(s; n)` satisfying `fhat 0 > 0`,
`fhat s ≤ (fhat 0 / f 0) * f s` for `1 ≤ s ≤ d - 1`, and `fhat s ≤ 0` for `d ≤ s ≤ n`, we have
`q^n * K ≤ fhat 0 / f 0`. -/
theorem liXing_lp_bound {ι A : Type*}
    [Fintype ι] [Fintype A] [DecidableEq ι] [DecidableEq A]
    {C : Submodule ℂ (Coding.QuditSpace A ι)} {K d : ℕ}
    (hC : IsExactQuantumSubspaceCode C K d) (hK : 1 ≤ K) (hq : 1 ≤ Fintype.card A)
    (f : ℕ → ℝ) (hf0 : 0 < f 0) (hf_nn : ∀ i ≤ Fintype.card ι, 0 ≤ f i)
    (hfhat0 : 0 ≤ ∑ i ∈ Finset.range (Fintype.card ι + 1),
      f i * (TauCeti.krawtchouk (Fintype.card A ^ 2) (Fintype.card ι) i 0 : ℝ))
    (h_overlap : ∀ s, 1 ≤ s → s < d → s ≤ Fintype.card ι →
      (∑ i ∈ Finset.range (Fintype.card ι + 1),
        f i * (TauCeti.krawtchouk (Fintype.card A ^ 2) (Fintype.card ι) i s : ℝ)) ≤
      ((∑ i ∈ Finset.range (Fintype.card ι + 1),
        f i * (TauCeti.krawtchouk (Fintype.card A ^ 2) (Fintype.card ι) i 0 : ℝ)) / f 0) * f s)
    (h_nonoverlap : ∀ s, d ≤ s → s ≤ Fintype.card ι →
      (∑ i ∈ Finset.range (Fintype.card ι + 1),
        f i * (TauCeti.krawtchouk (Fintype.card A ^ 2) (Fintype.card ι) i s : ℝ)) ≤ 0) :
    (Fintype.card A : ℝ) ^ Fintype.card ι * (K : ℝ) ≤
      (∑ i ∈ Finset.range (Fintype.card ι + 1),
        f i * (TauCeti.krawtchouk (Fintype.card A ^ 2) (Fintype.card ι) i 0 : ℝ)) / f 0 := by
  set n := Fintype.card ι
  set q := Fintype.card A
  set Q := q ^ 2
  set fhat : ℕ → ℝ := fun s ↦ ∑ i ∈ Finset.range (n + 1), f i * (TauCeti.krawtchouk Q n i s : ℝ)
  set lam : ℝ := fhat 0 / f 0
  have hlam_nn : 0 ≤ lam := div_nonneg hfhat0 hf0.le
  obtain ⟨Aw, Bw, hA0, hB0, hAB_le, hAB_eq, _, hMac⟩ :=
    exists_quantumWeightEnumerators hC hK hq
  -- Quantum MacWilliams sum identity: ∑ s, fhat s * Bw s = q^n * K * ∑ i, f i * Aw i
  have hsum_eq :
      ∑ s ∈ Finset.range (n + 1), fhat s * Bw s =
        (q : ℝ) ^ n * (K : ℝ) * ∑ i ∈ Finset.range (n + 1), f i * Aw i := by
    simp only [fhat, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp hi
    calc ∑ s ∈ Finset.range (n + 1), f i * (TauCeti.krawtchouk Q n i s : ℝ) * Bw s
        = f i * ∑ s ∈ Finset.range (n + 1), Bw s * (TauCeti.krawtchouk Q n i s : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = f i * ((q : ℝ) ^ n * (K : ℝ) * Aw i) := by rw [hMac i hi_le]
      _ = (q : ℝ) ^ n * (K : ℝ) * (f i * Aw i) := by ring
  -- Termwise upper bound: fhat s * Bw s ≤ lam * (f s * Aw s) for all s ≤ n
  have hterm_le : ∀ s ∈ Finset.range (n + 1), fhat s * Bw s ≤ lam * (f s * Aw s) := by
    intro s hs
    have hs_le : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rcases eq_or_ne s 0 with rfl | hs0
    · rw [hA0, hB0, mul_one, mul_one]
      dsimp only [lam]; rw [div_mul_cancel₀ _ hf0.ne']
    · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
      by_cases hsd : s < d
      · rw [← hAB_eq s hsd]
        have hle := h_overlap s hs1 hsd hs_le
        have hAnn : 0 ≤ Aw s := (hAB_le s hs_le).1
        have := mul_le_mul_of_nonneg_right hle hAnn
        linarith
      · have hle := h_nonoverlap s (Nat.le_of_not_lt hsd) hs_le
        have hAnn : 0 ≤ Aw s := (hAB_le s hs_le).1
        have hBnn : 0 ≤ Bw s := hAnn.trans (hAB_le s hs_le).2
        have h1 : fhat s * Bw s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hBnn
        have h2 : 0 ≤ lam * (f s * Aw s) := mul_nonneg hlam_nn (mul_nonneg (hf_nn s hs_le) hAnn)
        exact h1.trans h2
  have hsum_le :
      (q : ℝ) ^ n * (K : ℝ) * ∑ i ∈ Finset.range (n + 1), f i * Aw i ≤
        lam * ∑ i ∈ Finset.range (n + 1), f i * Aw i := by
    rw [← hsum_eq, Finset.mul_sum]
    exact Finset.sum_le_sum hterm_le
  have hSpos : 0 < ∑ i ∈ Finset.range (n + 1), f i * Aw i := by
    have h0 : 0 < f 0 * Aw 0 := by rw [hA0, mul_one]; exact hf0
    exact lt_of_lt_of_le h0 (Finset.single_le_sum
      (fun i hi ↦ mul_nonneg (hf_nn i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
        (hAB_le i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).1)
      (Finset.mem_range.mpr (Nat.succ_pos n)))
  exact le_of_mul_le_mul_right hsum_le hSpos

end QuantumWeightEnumerators

section RawLloydReduction


/-- **Raw Lloyd-square reduction** (`main.tex:88-98`): if `L_t^{(Q,n)}(s) > 0` and
`R_{Q; n, t}(s) ≤ 1` for every `1 ≤ s ≤ 2 * t`, then every exact quantum subspace code
`((n, K, d))_q` (`q ≥ 2`, `K ≥ 1`, `t = (d - 1) / 2`, `Q = q^2`) satisfies the quantum Hamming
bound `K * V_t^{(Q)}(n) ≤ q^n`. -/
theorem quantumHammingBound_of_twoCenterRatio_le_one {ι A : Type*}
    [Fintype ι] [Fintype A] [DecidableEq ι] [DecidableEq A]
    {C : Submodule ℂ (Coding.QuditSpace A ι)} {K d : ℕ}
    (hC : IsExactQuantumSubspaceCode C K d) (hK : 1 ≤ K) (hq : 2 ≤ Fintype.card A)
    (hL : ∀ s, 1 ≤ s → s ≤ 2 * ((d - 1) / 2) →
      0 < lloydSum (Fintype.card A ^ 2) (Fintype.card ι) ((d - 1) / 2) s)
    (hR : ∀ s, 1 ≤ s → s ≤ 2 * ((d - 1) / 2) →
      twoCenterRatio (Fintype.card A ^ 2) (Fintype.card ι) ((d - 1) / 2) s ≤ 1) :
    K * TauCeti.hammingBallVolume (Fintype.card A ^ 2) (Fintype.card ι) ((d - 1) / 2) ≤
      Fintype.card A ^ Fintype.card ι := by
  set n := Fintype.card ι
  set q := Fintype.card A
  set Q := q ^ 2
  set t := (d - 1) / 2
  have hQ2 : 2 ≤ Q := by dsimp [Q]; nlinarith
  have hQ1 : 1 ≤ Q := by omega
  let f : ℕ → ℝ := fun i ↦ (lloydSum Q n t i) ^ 2
  have hVpos : (0 : ℝ) < (TauCeti.hammingBallVolume Q n t : ℝ) :=
    Nat.cast_pos.mpr (TauCeti.hammingBallVolume_pos Q n t)
  have hf0_eq : f 0 = (TauCeti.hammingBallVolume Q n t : ℝ) ^ 2 := by
    simp [f, lloydSum_zero_right hQ1]
  have hf0_pos : 0 < f 0 := by rw [hf0_eq]; exact sq_pos_of_pos hVpos
  have hfhat_eq : ∀ s ≤ n,
      ∑ i ∈ Finset.range (n + 1), f i * (TauCeti.krawtchouk Q n i s : ℝ) =
      (Q : ℝ) ^ n * (twoBallInter Q n t s : ℝ) := fun s hs ↦
    (twoCenter_fourier_inversion hQ2 hs).symm
  have hfhat0 :
      ∑ i ∈ Finset.range (n + 1), f i * (TauCeti.krawtchouk Q n i 0 : ℝ) =
      (Q : ℝ) ^ n * (TauCeti.hammingBallVolume Q n t : ℝ) := by
    rw [hfhat_eq 0 (Nat.zero_le n), twoBallInter_zero_right]
  have hratio :
      (∑ i ∈ Finset.range (n + 1), f i * (TauCeti.krawtchouk Q n i 0 : ℝ)) / f 0 =
      (Q : ℝ) ^ n / (TauCeti.hammingBallVolume Q n t : ℝ) := by
    rw [hfhat0, hf0_eq, sq]
    field_simp [hVpos.ne']
  have hlp := liXing_lp_bound hC hK (by omega) f hf0_pos (fun i _ ↦ sq_nonneg _)
    (by rw [hfhat0]; positivity)
    (fun s hs1 hsd hsn ↦ by
      rw [hfhat_eq s hsn, hratio]
      by_cases hs2t : s ≤ 2 * t
      · have hLpos := hL s hs1 hs2t
        have hRle := hR s hs1 hs2t
        rw [twoCenterRatio_eq, div_le_one (sq_pos_of_pos hLpos)] at hRle
        have hQnn : (0 : ℝ) ≤ (Q : ℝ) ^ n := by positivity
        rw [div_mul_eq_mul_div, le_div_iff₀ hVpos]
        dsimp only [f]
        nlinarith
      · have hzero : twoBallInter Q n t s = 0 := twoBallInter_eq_zero_of_two_mul_lt (by omega)
        rw [hzero, Nat.cast_zero, mul_zero]
        dsimp only [f]; positivity)
    (fun s hds hsn ↦ by
      rw [hfhat_eq s hsn]
      have hd1 : 1 ≤ d := hC.2.1
      have hzero : twoBallInter Q n t s = 0 := twoBallInter_eq_zero_of_two_mul_lt (by omega)
      rw [hzero, Nat.cast_zero, mul_zero])
  rw [hratio] at hlp
  have hQn : (Q : ℝ) ^ n = (q : ℝ) ^ n * (q : ℝ) ^ n := by
    dsimp only [Q]; push_cast; rw [sq, mul_pow]
  rw [hQn, le_div_iff₀ hVpos] at hlp
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (by omega)) n
  have hfinal_R : (K : ℝ) * (TauCeti.hammingBallVolume Q n t : ℝ) ≤ (q : ℝ) ^ n := by
    nlinarith
  exact_mod_cast hfinal_R

end RawLloydReduction

end Papers.arxiv_2606_22538
