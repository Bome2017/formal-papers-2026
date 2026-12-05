module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hitomi Mori, Yuta Kikuchi, Marcello
   Benedetti, Matthias Rosenkranz, "Sparsity-dependent Complexity Lower Bound of Quantum Linear
   System Solvers", arXiv:2601.16697, https://arxiv.org/abs/2601.16697, DOI:
   https://doi.org/10.1088/2058-9565/ae89e0. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16697.SparsityLowerBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix B Sparse-Oracle Circuit and Section 4 Original-Matrix Analysis

Formalization of:
1. The paper's original Section 4 construction (`origHMat`, `origBMat`, `origAMat`,
   Eqs. `4.1`–`4.6`, `4.9`), proving its algebraic action on `|k⟩|u_m⟩`, its `‖H_t‖ ≤ 3` norm
   bound, and its `(2m + 1)`-sparsity.
2. Two compiling witnesses for `## Formalization Notes` in `README.md`:
   * `origH_norm_eq_three_witness`: for `m = 2`, `X_t = (false, true)`, `‖H_t v‖ = 3 ‖v‖` on
     `|-⟩ ⊗ |-⟩`, demonstrating that the factor `3` in `‖H_t‖ ≤ 3` is sharp.
   * `origA_clock_prob_exponential_decay`: for `A_orig = I - (3 e^{1/n})⁻¹ B_orig` (Eq. `4.1`),
     the exact probability of measuring clock `t ∈ [n, 2n)` is
     `9^{-n} e^{-2} / (1 + 9^{-n} e^{-2} + 81^{-n} e^{-4})`, strictly smaller than the paper's
     claimed `e^{-2} / (1 + e^{-2} + e^{-4})` (Eq. `4.8`) for every `n ≥ 1`.
3. Appendix B (`app:sparse_oracle`, Eqs. `eq:P_B^val`–`B.4`, Fig. `fig:circ_P_A`): explicit
   reversible quantum circuit implementing `𝒫_{B_orig}^val` on `|k, i, t⟩|k', j, t'⟩|z⟩` using
   two calls to controlled `𝒪_X^{(2)}` with clean scratch-register uncomputation (with the
   corrected backward-leg index `τ = 3n - t + 1` for `t ∈ [2n + 1, 3n]` matching Eq. `B.2` and
   Eq. `4.2`, and `Aff_{(-1, δ_{i,j})}` matching Fig. `fig:circ_P_A`).

## Main definitions

* `Papers.arxiv_2601_16697.origHMat`, `origBMat`, `origAMat`: original Section 4 matrices.
* `Papers.arxiv_2601_16697.appendixBOracleCircuit`: explicit reversible circuit for
  `𝒫_{B_orig}^val` (Appendix B, Fig. `fig:circ_P_A`) using 2 controlled `𝒪_X^{(2)}` queries.

## Main results

* `Papers.arxiv_2601_16697.applyMat_origHMat_uniform`: `H_t |k⟩|u_m⟩ = |k ⊕ f_OR(X_t)⟩|u_m⟩`.
* `Papers.arxiv_2601_16697.norm_applyMat_origHMat_le`: `‖H_t v‖ ≤ 3 ‖v‖` (Eq. `4.9`).
* `Papers.arxiv_2601_16697.origH_norm_eq_three_witness`: sharp witness `‖H_t v‖ = 3 ‖v‖`.
* `Papers.arxiv_2601_16697.origA_clock_prob_exponential_decay`: exact exponential decay
  `p_orig = 9^{-n} e^{-2} / (1 + 9^{-n} e^{-2} + 81^{-n} e^{-4}) < e^{-2} / (1 + e^{-2} + e^{-4})`.
* `Papers.arxiv_2601_16697.appendixBOracleCircuit_correct`: exact basis-state verification of
  Appendix B's 2-query circuit `𝒫_{B_orig}^val` with zero residual scratch garbage.
-/

public section

namespace Papers.arxiv_2601_16697

open Finset Matrix Cslib Cslib.Quantum
open scoped Matrix.Norms.L2Operator

/-! ### Original Section 4 matrices `H_t`, `B_orig`, and `A_orig` (Eqs. `4.1`–`4.3`) -/

/-- Original Section 4 block matrix `H_t = [[I - C_t, C_t], [C_t, I - C_t]]` on `Bool × Fin m`
(Eq. `4.3`, line 374–376). -/
def origHMat {m : ℕ} (x : BitString m) : Matrix (Bool × Fin m) (Bool × Fin m) ℂ :=
  Matrix.of fun (k, i) (k', j) =>
    if k = k' then (if i = j then 1 else 0) - circulantBlock x i j
    else circulantBlock x i j

/-- Action of `H_t` on `|k⟩ ⊗ |u_m⟩`: `H_t |k⟩|u_m⟩ = |k ⊕ f_OR(x)⟩|u_m⟩` (Eq. `4.6`, line 399). -/
theorem applyMat_origHMat_uniform {m : ℕ} {x : BitString m} (hx : orPromise m x) (k : Bool) :
    applyMat (origHMat x) (tensorVec (ket k) (uniformSuperposition m)) =
      tensorVec (ket (k ^^ partialOrFun m x)) (uniformSuperposition m) := by
  ext ⟨k', i⟩
  rw [applyMat_ofLp, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool]
  have hCu := congrFun (congrArg WithLp.ofLp (applyMat_circulantBlock_uniform hx)) i
  simp only [applyMat_ofLp, Matrix.mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul] at hCu
  cases k <;> cases k'
  · simp only [origHMat, Matrix.of_apply, tensorVec_ofLp, ket_apply, ↓reduceIte, Bool.true_eq_false,
      mul_zero, zero_mul, sum_const_zero, zero_add, sub_mul, sum_sub_distrib, ite_mul, one_mul,
      sum_ite_eq, mem_univ, hCu, Bool.false_xor]
    cases partialOrFun m x <;> simp
  · simp only [origHMat, Matrix.of_apply, tensorVec_ofLp, ket_apply, Bool.true_eq_false,
      ↓reduceIte, mul_zero, zero_mul, one_mul, sum_const_zero, zero_add, hCu, Bool.false_xor]
    cases partialOrFun m x <;> simp
  · simp only [origHMat, Matrix.of_apply, tensorVec_ofLp, ket_apply, Bool.false_eq_true,
      ↓reduceIte, mul_zero, zero_mul, one_mul, sum_const_zero, add_zero, hCu, Bool.true_xor]
    cases partialOrFun m x <;> simp
  · simp only [origHMat, Matrix.of_apply, tensorVec_ofLp, ket_apply, ↓reduceIte, Bool.false_eq_true,
      mul_zero, zero_mul, sum_const_zero, add_zero, sub_mul, sum_sub_distrib, ite_mul, one_mul,
      sum_ite_eq, mem_univ, hCu, Bool.true_xor]
    cases partialOrFun m x <;> simp

/-- Norm bound `‖H_t v‖ ≤ 3 ‖v‖` under `orPromise m x` (Eq. `4.9`, lines 454–459). -/
theorem norm_applyMat_origHMat_le {m : ℕ} {x : BitString m} (hx : orPromise m x)
    (v : EuclideanSpace ℂ (Bool × Fin m)) :
    ‖applyMat (origHMat x) v‖ ≤ 3 * ‖v‖ := by
  let v0 : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun i => v.ofLp (false, i)
  let v1 : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun i => v.ofLp (true, i)
  let diff := applyMat (circulantBlock x) (v1 - v0)
  have hsplit : applyMat (origHMat x) v = v + WithLp.toLp 2 fun (k, i) =>
      if k then -diff.ofLp i else diff.ofLp i := by
    ext ⟨k, i⟩
    simp only [applyMat_ofLp, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
      origHMat, Matrix.of_apply, PiLp.add_apply, diff, PiLp.sub_apply, v0, v1]
    cases k
    · simp only [↓reduceIte, Bool.false_eq_true, sub_mul, sum_sub_distrib, ite_mul, one_mul,
        zero_mul, sum_ite_eq, mem_univ, mul_sub]
      ring
    · simp only [Bool.true_eq_false, ↓reduceIte, sub_mul, sum_sub_distrib, ite_mul, one_mul,
        zero_mul, sum_ite_eq, mem_univ, mul_sub]
      ring
  have hdiff_norm : ‖(WithLp.toLp 2 fun (k, i) =>
      if k then -diff.ofLp i else diff.ofLp i : EuclideanSpace ℂ (Bool × Fin m))‖ ≤ 2 * ‖v‖ := by
    have h1 : ‖(WithLp.toLp 2 fun (k, i) =>
        if k then -diff.ofLp i else diff.ofLp i : EuclideanSpace ℂ (Bool × Fin m))‖ ^ 2 =
        2 * ‖diff‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool,
        EuclideanSpace.norm_sq_eq]
      simp only [↓reduceIte, Bool.false_eq_true, norm_neg]
      ring
    have h2 : ‖diff‖ ≤ ‖v1 - v0‖ := norm_applyMat_circulantBlock_le hx (v1 - v0)
    have h3 : ‖v1 - v0‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
      have hv_sq : ‖v‖ ^ 2 = ‖v1‖ ^ 2 + ‖v0‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool]
        simp [EuclideanSpace.norm_sq_eq, v0, v1]
      have hpar := parallelogram_law_with_norm ℂ v1 v0
      nlinarith [sq_nonneg ‖v1 + v0‖]
    have hsq : ‖(WithLp.toLp 2 fun (k, i) =>
        if k then -diff.ofLp i else diff.ofLp i : EuclideanSpace ℂ (Bool × Fin m))‖ ^ 2 ≤
        (2 * ‖v‖) ^ 2 := by
      have hd2 : ‖diff‖ ^ 2 ≤ ‖v1 - v0‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  rw [hsplit]
  exact (norm_add_le _ _).trans (by linarith)

/-- **Formalization Note Witness 1 (sharpness of `‖H_t‖ = 3`)**: for `m = 2` and `x = (false, true)`
(satisfying `orPromise 2 x`), the vector `v = |-⟩ ⊗ |-⟩` is an eigenvector of `H_t` with
eigenvalue `3`, so `‖H_t v‖ = 3 ‖v‖` (`‖H_t‖ = 3` is sharp). -/
theorem origH_norm_eq_three_witness :
    let x : BitString 2 := fun i => decide (i.val = 1)
    let v : EuclideanSpace ℂ (Bool × Fin 2) := WithLp.toLp 2 fun (k, i) =>
      (if k then (-1 : ℂ) else 1) * (if i.val = 1 then (-1 : ℂ) else 1)
    orPromise 2 x ∧ v ≠ 0 ∧ applyMat (origHMat x) v = (3 : ℂ) • v ∧
      ‖applyMat (origHMat x) v‖ = 3 * ‖v‖ := by
  intro x v
  have hprom : orPromise 2 x := by
    rw [orPromise_iff]
    intro i j hi hj
    simp only [x, decide_eq_true_eq] at hi hj
    exact Fin.ext (hi.trans hj.symm)
  have hv_ne : v ≠ 0 := by
    intro h0
    have h := congrFun (congrArg WithLp.ofLp h0) (false, ⟨0, by norm_num⟩)
    simp [v] at h
  have heig : applyMat (origHMat x) v = (3 : ℂ) • v := by
    ext ⟨k, i⟩
    rw [applyMat_ofLp, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool]
    fin_cases i <;> cases k <;>
      simp [origHMat, circulantBlock_apply, finSubMod_val, x, v, Fin.sum_univ_two] <;> ring
  refine ⟨hprom, hv_ne, heig, ?_⟩
  rw [heig, norm_smul, Complex.norm_ofNat]

/-- Original Section 4 clock matrix `B_orig` on `Bool × (Fin m × Fin (3 * n))` (Eq. `eq:B_def`). -/
def origBMat {n m : ℕ} (hn : 0 < n) (X : BitString (n * m)) :
    Matrix (Bool × (Fin m × Fin (3 * n))) (Bool × (Fin m × Fin (3 * n))) ℂ :=
  let step : Fin (3 * n) := ⟨1 % (3 * n), Nat.mod_lt _ (by omega)⟩
  Matrix.of fun (k, i, c) (k', j, c') =>
    if c = finAddMod c' step then
      if h1 : c'.val < n then origHMat (blockOf n m X ⟨c'.val, h1⟩) (k, i) (k', j)
      else if h2 : c'.val < 2 * n then if (k, i) = (k', j) then 1 else 0
      else origHMat (blockOf n m X ⟨3 * n - 1 - c'.val, by omega⟩) (k, i) (k', j)
    else 0

/-- Original Section 4 linear system matrix `A_orig = I - (3 e^{1/n})⁻¹ B_orig` (Eq. `4.1`). -/
noncomputable def origAMat {n m : ℕ} (hn : 0 < n) (X : BitString (n * m)) :
    Matrix (Bool × (Fin m × Fin (3 * n))) (Bool × (Fin m × Fin (3 * n))) ℂ :=
  1 - (((3 * Real.exp (1 / (n : ℝ)))⁻¹ : ℝ) : ℂ) • origBMat hn X

/-- **Formalization Note Witness 2 (exponential clock-probability decay in Eq. `4.1`/`4.7`/`4.8`)**:
for `n ≥ 1`, `m ≥ 1`, and `X` satisfying `parityOrPromise n m X`, the matrix
`A_orig = I - (3 e^{1/n})⁻¹ B_orig` is invertible and its exact normalized solution
`|Ψ_orig⟩ = A_orig⁻¹ (|0⟩ ⊗ |u_m⟩ ⊗ |0⟩_c) / ‖A_orig⁻¹ (|0⟩ ⊗ |u_m⟩ ⊗ |0⟩_c)‖` has clock
measurement probability on `[n, 2n)` equal to
`9^{-n} e^{-2} / (1 + 9^{-n} e^{-2} + 81^{-n} e^{-4})`, which is strictly smaller than the
paper's claimed constant `e^{-2} / (1 + e^{-2} + e^{-4})` (Eq. `4.8`) for every `n ≥ 1`. -/
theorem origA_clock_prob_exponential_decay {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {X : BitString (n * m)} (hX : parityOrPromise n m X) :
    let b_vec : EuclideanSpace ℂ (Bool × (Fin m × Fin (3 * n))) :=
      tensorVec (ket false) (tensorVec (uniformSuperposition m) (ket ⟨0, by omega⟩))
    let S_c : Finset (Fin m × Fin (3 * n)) :=
      univ.filter fun p => n ≤ p.2.val ∧ p.2.val < 2 * n
    let ψ := qlsTargetState (origAMat hn X) b_vec
    let p_orig : ℝ :=
      ((9 : ℝ) ^ n)⁻¹ * Real.exp (-2) /
        (1 + ((9 : ℝ) ^ n)⁻¹ * Real.exp (-2) + ((81 : ℝ) ^ n)⁻¹ * Real.exp (-4))
    IsUnit (origAMat hn X).det ∧
    (∑ q ∈ S_c, ‖ψ.ofLp (parityOrFun n m X, q)‖ ^ 2 = p_orig) ∧
    p_orig < Real.exp (-2) / (1 + Real.exp (-2) + Real.exp (-4)) := by
  intro b_vec S_c ψ p_orig
  let α : ℝ := (3 * Real.exp (1 / (n : ℝ)))⁻¹
  have hα0 : 0 < α := by positivity
  have hα_lt : 3 * α < 1 := by
    have he : 1 < Real.exp (1 / (n : ℝ)) := Real.one_lt_exp_iff.mpr (by positivity)
    simp only [α]
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
    exact inv_lt_one_of_one_lt₀ he
  -- `‖origBMat v‖ ≤ 3 ‖v‖` so `origAMat` is invertible!
  let step : Fin (3 * n) := ⟨1 % (3 * n), Nat.mod_lt _ (by omega)⟩
  have hB_norm (v : EuclideanSpace ℂ (Bool × (Fin m × Fin (3 * n)))) :
      ‖applyMat (origBMat hn X) v‖ ≤ 3 * ‖v‖ := by
    let sl (u : EuclideanSpace ℂ (Bool × (Fin m × Fin (3 * n)))) (c : Fin (3 * n)) :
        EuclideanSpace ℂ (Bool × Fin m) := WithLp.toLp 2 fun (k, i) => u.ofLp (k, i, c)
    have hnorm_sum (u : EuclideanSpace ℂ (Bool × (Fin m × Fin (3 * n)))) :
        ‖u‖ ^ 2 = ∑ c : Fin (3 * n), ‖sl u c‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have h1 : ∑ k : Bool, ∑ q : Fin m × Fin (3 * n), ‖u.ofLp (k, q)‖ ^ 2 =
          ∑ c : Fin (3 * n), ∑ k : Bool, ∑ i : Fin m, ‖u.ofLp (k, i, c)‖ ^ 2 := by
        conv_lhs => enter [2, k]; rw [Fintype.sum_prod_type, sum_comm]
        rw [sum_comm]
      rw [h1]
      refine sum_congr rfl fun c _ => by rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hsl_le (c : Fin (3 * n)) : ‖sl (applyMat (origBMat hn X) v) c‖ ≤
        3 * ‖sl v (finSubMod c step)‖ := by
      set c' := finSubMod c step
      have hB_sl : sl (applyMat (origBMat hn X) v) c =
          if h1 : c'.val < n then
            applyMat (origHMat (blockOf n m X ⟨c'.val, h1⟩)) (sl v c')
          else if h2 : c'.val < 2 * n then sl v c'
          else applyMat (origHMat (blockOf n m X ⟨3 * n - 1 - c'.val, by omega⟩)) (sl v c') := by
        ext ⟨k, i⟩
        simp only [sl, applyMat_ofLp, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, origBMat,
          Matrix.of_apply]
        have hswap : ∑ k' : Bool, ∑ j : Fin m, ∑ c'' : Fin (3 * n),
              (if c = finAddMod c'' step then
                (if h1 : c''.val < n then origHMat (blockOf n m X ⟨c''.val, h1⟩) (k, i) (k', j)
                else if h2 : c''.val < 2 * n then if (k, i) = (k', j) then (1 : ℂ) else 0
                else origHMat (blockOf n m X ⟨3 * n - 1 - c''.val, by omega⟩) (k, i) (k', j))
              else 0) * v.ofLp (k', j, c'') =
            ∑ k' : Bool, ∑ j : Fin m,
              (if h1 : c'.val < n then origHMat (blockOf n m X ⟨c'.val, h1⟩) (k, i) (k', j)
              else if h2 : c'.val < 2 * n then if (k, i) = (k', j) then (1 : ℂ) else 0
              else origHMat (blockOf n m X ⟨3 * n - 1 - c'.val, by omega⟩) (k, i) (k', j)) *
              v.ofLp (k', j, c') := by
          refine sum_congr rfl fun k' _ => sum_congr rfl fun j _ => ?_
          rw [sum_eq_single c']
          · simp [c', finAddMod_finSubMod]
          · intro c'' _ hc''
            have hne : c ≠ finAddMod c'' step := fun h => hc'' (by
              simp only [c', h, finSubMod_finAddMod])
            simp [hne]
          · intro h; exact absurd (mem_univ c') h
        rw [hswap]
        split_ifs with h1 h2
        · simp [applyMat_ofLp, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        · rw [sum_eq_single k]
          · rw [sum_eq_single i]
            · simp
            · intro j _ hj; simp [hj.symm]
            · intro h; exact absurd (mem_univ i) h
          · intro k' _ hk'; exact sum_eq_zero fun j _ => by simp [hk'.symm]
          · intro h; exact absurd (mem_univ k) h
        · simp [applyMat_ofLp, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [hB_sl]
      split_ifs with h1 h2
      · exact norm_applyMat_origHMat_le (parityOrPromise_iff.mp hX _) _
      · linarith [norm_nonneg (sl v c')]
      · exact norm_applyMat_origHMat_le (parityOrPromise_iff.mp hX _) _
    have hsq : ‖applyMat (origBMat hn X) v‖ ^ 2 ≤ (3 * ‖v‖) ^ 2 := by
      rw [hnorm_sum, mul_pow, hnorm_sum, mul_sum]
      calc ∑ c : Fin (3 * n), ‖sl (applyMat (origBMat hn X) v) c‖ ^ 2
          ≤ ∑ c : Fin (3 * n), (3 * ‖sl v (finSubMod c step)‖) ^ 2 :=
            sum_le_sum fun c _ => pow_le_pow_left₀ (norm_nonneg _) (hsl_le c) 2
        _ = ∑ c : Fin (3 * n), 3 ^ 2 * ‖sl v (finSubMod c step)‖ ^ 2 :=
            sum_congr rfl fun _ _ => mul_pow _ _ 2
        _ = ∑ c : Fin (3 * n), 3 ^ 2 * ‖sl v c‖ ^ 2 := by
            let eClk : Fin (3 * n) ≃ Fin (3 * n) :=
              { toFun := fun c => finSubMod c step
                invFun := fun c => finAddMod c step
                left_inv := fun c => finAddMod_finSubMod c step
                right_inv := fun c => finSubMod_finAddMod c step }
            exact Fintype.sum_equiv eClk _ _ fun _ => rfl
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  obtain ⟨hdet, _⟩ := isUnit_det_and_l2_opNorm_inv_le (c := 1 - 3 * α) (by linarith) fun v => by
    have hlin : applyMat (origAMat hn X) v = v - (α : ℂ) • applyMat (origBMat hn X) v := by
      ext p; simp [origAMat, applyMat_ofLp, Matrix.sub_mulVec, Matrix.smul_mulVec, α]
    rw [hlin]
    have htri := norm_sub_norm_le v ((α : ℂ) • applyMat (origBMat hn X) v)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hα0.le] at htri
    nlinarith [hB_norm v]
  -- Exact solution vector `v` with clock-`c` slice `α^c • (|cayleyOrbitBit c⟩ ⊗ |u_m⟩)`.
  let v : EuclideanSpace ℂ (Bool × (Fin m × Fin (3 * n))) := WithLp.toLp 2 fun (k, i, c) =>
    if k = cayleyOrbitBit n m X c.val then (α ^ c.val : ℂ) * (uniformSuperposition m).ofLp i
    else 0
  have hAv : applyMat (origAMat hn X) v = ((1 - α ^ (3 * n) : ℝ) : ℂ) • b_vec := by
    have hBv : applyMat (origBMat hn X) v = WithLp.toLp 2 fun (k, i, c) =>
        if c.val = 0 then
          if k = false then (α ^ (3 * n - 1) : ℂ) * (uniformSuperposition m).ofLp i else 0
        else if k = cayleyOrbitBit n m X c.val then
          (α ^ (c.val - 1) : ℂ) * (uniformSuperposition m).ofLp i
        else 0 := by
      ext ⟨k, i, c⟩
      rw [applyMat_ofLp, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      set c' := finSubMod c step
      have hc'_val : c'.val = if c.val = 0 then 3 * n - 1 else c.val - 1 := by
        simp only [c', finSubMod_val, step]
        have h1 : 1 % (3 * n) = 1 := Nat.mod_eq_of_lt (by omega)
        simp only [h1]
        split_ifs with hc0
        · rw [hc0, zero_add, Nat.mod_eq_of_lt (by omega)]
        · rw [show c.val + (3 * n - 1) = (c.val - 1) + 3 * n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
      have hswap : ∑ k' : Bool, ∑ q : Fin m × Fin (3 * n), origBMat hn X (k, i, c) (k', q) *
            v.ofLp (k', q) =
          ∑ k' : Bool, ∑ j : Fin m,
            (if h1 : c'.val < n then origHMat (blockOf n m X ⟨c'.val, h1⟩) (k, i) (k', j)
            else if h2 : c'.val < 2 * n then if (k, i) = (k', j) then (1 : ℂ) else 0
            else origHMat (blockOf n m X ⟨3 * n - 1 - c'.val, by omega⟩) (k, i) (k', j)) *
            v.ofLp (k', j, c') := by
        refine sum_congr rfl fun k' _ => ?_
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_eq_single c']
        · have heq : finAddMod c' ⟨1 % (3 * n), Nat.mod_lt _ (by omega)⟩ = c :=
            finAddMod_finSubMod c step
          simp [origBMat, heq]
        · intro c'' _ hc''
          have hne : c ≠ finAddMod c'' ⟨1 % (3 * n), Nat.mod_lt _ (by omega)⟩ := fun h => hc'' (by
            have h' : c = finAddMod c'' step := h
            simp only [c', h', finSubMod_finAddMod])
          simp [origBMat, hne]
        · intro h; exact absurd (mem_univ c') h
      rw [hswap]
      have hv_sl (k' : Bool) (j : Fin m) :
          v.ofLp (k', j, c') = (α ^ c'.val : ℂ) *
            (tensorVec (ket (cayleyOrbitBit n m X c'.val))
              (uniformSuperposition m)).ofLp (k', j) := by
        simp only [v, tensorVec_ofLp, ket_apply]
        by_cases hk : k' = cayleyOrbitBit n m X c'.val <;> simp [hk]
      simp_rw [hv_sl]
      have hstep := cayleyOrbitCount_step X (r := c'.val) (by omega)
      have hbit_next : ∀ b_next : Bool,
          (if h1 : c'.val < n then
            cayleyOrbitBit n m X c'.val ^^ partialOrFun m (blockOf n m X ⟨c'.val, h1⟩)
          else if h2 : c'.val < 2 * n then cayleyOrbitBit n m X c'.val
          else cayleyOrbitBit n m X c'.val ^^
            partialOrFun m (blockOf n m X ⟨3 * n - 1 - c'.val, by omega⟩)) = b_next →
          (∑ k' : Bool, ∑ j : Fin m,
            (if h1 : c'.val < n then origHMat (blockOf n m X ⟨c'.val, h1⟩) (k, i) (k', j)
            else if h2 : c'.val < 2 * n then if (k, i) = (k', j) then (1 : ℂ) else 0
            else origHMat (blockOf n m X ⟨3 * n - 1 - c'.val, by omega⟩) (k, i) (k', j)) *
            ((α ^ c'.val : ℂ) *
              (tensorVec (ket (cayleyOrbitBit n m X c'.val))
                (uniformSuperposition m)).ofLp (k', j))) =
          if k = b_next then (α ^ c'.val : ℂ) * (uniformSuperposition m).ofLp i else 0 := by
        intro b_next hb
        have hpull : ∀ f : Bool × Fin m → ℂ,
            (∑ k' : Bool, ∑ j : Fin m, f (k', j) * ((α ^ c'.val : ℂ) *
              (tensorVec (ket (cayleyOrbitBit n m X c'.val))
                (uniformSuperposition m)).ofLp (k', j))) =
            (α ^ c'.val : ℂ) * ∑ p : Bool × Fin m, f p *
              (tensorVec (ket (cayleyOrbitBit n m X c'.val))
                (uniformSuperposition m)).ofLp p := by
          intro f
          rw [Fintype.sum_prod_type, mul_sum]
          refine sum_congr rfl fun k' _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun j _ => by ring
        by_cases h1 : c'.val < n
        · simp only [h1, ↓reduceDIte] at hb ⊢
          rw [hpull (fun p => origHMat (blockOf n m X ⟨c'.val, h1⟩) (k, i) p)]
          have hact := congrFun (congrArg WithLp.ofLp
            (applyMat_origHMat_uniform (parityOrPromise_iff.mp hX ⟨c'.val, h1⟩)
              (cayleyOrbitBit n m X c'.val))) (k, i)
          simp only [applyMat_ofLp, Matrix.mulVec, dotProduct, tensorVec_ofLp, ket_apply] at hact
          rw [hact, hb]
          by_cases hk : k = b_next <;> simp [hk]
        · by_cases h2 : c'.val < 2 * n
          · simp only [h1, h2, ↓reduceDIte] at hb ⊢
            rw [hpull (fun p => if (k, i) = p then (1 : ℂ) else 0)]
            simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte,
              tensorVec_ofLp, ket_apply, hb]
            by_cases hk : k = b_next <;> simp [hk]
          · simp only [h1, h2, ↓reduceDIte] at hb ⊢
            rw [hpull (fun p => origHMat (blockOf n m X ⟨3 * n - 1 - c'.val, by omega⟩) (k, i) p)]
            have hact := congrFun (congrArg WithLp.ofLp
              (applyMat_origHMat_uniform
                (parityOrPromise_iff.mp hX ⟨3 * n - 1 - c'.val, by omega⟩)
                (cayleyOrbitBit n m X c'.val))) (k, i)
            simp only [applyMat_ofLp, Matrix.mulVec, dotProduct, tensorVec_ofLp, ket_apply] at hact
            rw [hact, hb]
            by_cases hk : k = b_next <;> simp [hk]
      -- Compute the target bit `b_next` via `cayleyOrbitCount_step`.
      have hnext_bit :
          (if h1 : c'.val < n then
            cayleyOrbitBit n m X c'.val ^^ partialOrFun m (blockOf n m X ⟨c'.val, h1⟩)
          else if h2 : c'.val < 2 * n then cayleyOrbitBit n m X c'.val
          else cayleyOrbitBit n m X c'.val ^^
            partialOrFun m (blockOf n m X ⟨3 * n - 1 - c'.val, by omega⟩)) =
          if c.val = 0 then false else cayleyOrbitBit n m X c.val := by
        have hxor_odd (a : ℕ) (b : Bool) :
            (decide (Odd a) ^^ b) = decide (Odd (a + if b then 1 else 0)) := by
          cases b
          · simp
          · simp only [Bool.xor_true, ↓reduceIte]
            cases ho : decide (Odd a)
            · have hev : ¬Odd a := of_decide_eq_false ho
              have ho' : Odd (a + 1) := by
                rcases Nat.even_or_odd a with ⟨q, hq⟩ | hodd
                · exact ⟨q, by omega⟩
                · exact absurd hodd hev
              simp [ho']
            · have hodd : Odd a := of_decide_eq_true ho
              have hev : ¬Odd (a + 1) := by rcases hodd with ⟨q, hq⟩; intro ⟨q', hq'⟩; omega
              simp [hev]
        have hsucc_eq : c'.val + 1 = if c.val = 0 then 3 * n else c.val := by
          rw [hc'_val]; split_ifs <;> omega
        have hbit_succ : cayleyOrbitBit n m X (c'.val + 1) =
            if c.val = 0 then false else cayleyOrbitBit n m X c.val := by
          rw [hsucc_eq]
          split_ifs with hc0
          · exact cayleyOrbitBit_three_mul hn X
          · rfl
        rw [← hbit_succ]
        split_ifs with h1 h2
        · simp only [h1, ↓reduceDIte] at hstep
          rw [cayleyOrbitBit_eq, cayleyOrbitBit_eq, hstep, hxor_odd]
        · simp only [h1, h2, ↓reduceDIte] at hstep
          rw [cayleyOrbitBit_eq, cayleyOrbitBit_eq, hstep]
        · have h3 : c'.val < 3 * n := c'.isLt
          simp only [h1, h2, h3, ↓reduceDIte] at hstep
          rw [cayleyOrbitBit_eq, cayleyOrbitBit_eq, hstep]
          have hrev := hxor_odd (cayleyOrbitCount n m X (c'.val + 1))
            (partialOrFun m (blockOf n m X ⟨3 * n - 1 - c'.val, by omega⟩))
          rw [← hrev, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      rw [hbit_next _ hnext_bit, WithLp.ofLp_toLp]
      by_cases hc0 : c.val = 0
      · simp [hc0, hc'_val]
      · simp [hc0, hc'_val]
    have hA_eq : applyMat (origAMat hn X) v = v - (α : ℂ) • applyMat (origBMat hn X) v := by
      ext p; simp [origAMat, applyMat_ofLp, Matrix.sub_mulVec, Matrix.smul_mulVec, α]
    rw [hA_eq, hBv]
    ext ⟨k, i, c⟩
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b_vec, tensorVec_ofLp, ket_apply, v]
    by_cases hc0 : c.val = 0
    · have hceq : c = ⟨0, by omega⟩ := Fin.ext hc0
      rw [hceq]
      have hbit0 : cayleyOrbitBit n m X 0 = false := cayleyOrbitBit_zero n m X
      have hpow : (α : ℂ) * (α : ℂ) ^ (3 * n - 1) = (α : ℂ) ^ (3 * n) := by
        rw [← pow_succ', show 3 * n - 1 + 1 = 3 * n by omega]
      cases k
      · simp only [hbit0, ↓reduceIte, pow_zero, one_mul, mul_one, Complex.ofReal_sub,
          Complex.ofReal_one, Complex.ofReal_pow]
        rw [← mul_assoc, hpow]
        ring
      · simp [hbit0]
    · have hne : c ≠ ⟨0, by omega⟩ := fun h => hc0 (congrArg Fin.val h)
      simp only [hc0, hne, ↓reduceIte, mul_zero]
      by_cases hk : k = cayleyOrbitBit n m X c.val
      · simp only [hk, ↓reduceIte]
        have hpow : (α : ℂ) * (α : ℂ) ^ (c.val - 1) = (α : ℂ) ^ c.val := by
          rw [← pow_succ', show c.val - 1 + 1 = c.val by omega]
        rw [← mul_assoc, hpow, sub_self]
      · simp [hk]
  -- Normalize `v` to obtain `ψ = ‖v‖⁻¹ • v` and compute `p_orig`!
  have h1sub_pos : 0 < 1 - α ^ (3 * n) := by
    have hα1 : α < 1 := by linarith
    nlinarith [pow_lt_one₀ hα0.le hα1 (by omega : 3 * n ≠ 0)]
  have hsol : applyMat (origAMat hn X) ((((1 - α ^ (3 * n) : ℝ)⁻¹ : ℝ) : ℂ) • v) = b_vec := by
    have hsmul : applyMat (origAMat hn X) ((((1 - α ^ (3 * n) : ℝ)⁻¹ : ℝ) : ℂ) • v) =
        (((1 - α ^ (3 * n) : ℝ)⁻¹ : ℝ) : ℂ) • applyMat (origAMat hn X) v := by
      ext p; simp [applyMat_ofLp, Matrix.mulVec_smul]
    rw [hsmul, hAv, smul_smul]
    have hcancel : (((1 - α ^ (3 * n) : ℝ)⁻¹ : ℝ) : ℂ) * ((1 - α ^ (3 * n) : ℝ) : ℂ) = 1 := by
      exact_mod_cast inv_mul_cancel₀ h1sub_pos.ne'
    rw [hcancel, one_smul]
  let Sn : ℝ := ∑ j ∈ range n, α ^ (2 * j)
  have hSn_pos : 0 < Sn := Finset.sum_pos (fun _ _ => pow_pos hα0 _) ⟨0, mem_range.mpr hn⟩
  have hα2n : α ^ (2 * n) = ((9 : ℝ) ^ n)⁻¹ * Real.exp (-2) := by
    simp only [α, inv_pow, mul_pow]
    have h3 : (3 : ℝ) ^ (2 * n) = (9 : ℝ) ^ n := by rw [pow_mul]; norm_num
    have he : (Real.exp (1 / (n : ℝ))) ^ (2 * n) = Real.exp 2 := by
      rw [← Real.exp_nat_mul]
      congr 1; field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']; push_cast; ring
    rw [h3, he, mul_inv, Real.exp_neg]
  have hα4n : α ^ (4 * n) = ((81 : ℝ) ^ n)⁻¹ * Real.exp (-4) := by
    have hsq : α ^ (4 * n) = (α ^ (2 * n)) ^ 2 := by rw [← pow_mul]; congr 1; omega
    rw [hsq, hα2n, mul_pow, inv_pow, ← pow_mul, mul_comm n 2, pow_mul, show (9 : ℝ) ^ 2 = 81 by
      norm_num, ← Real.exp_nat_mul]
    norm_num
  have hv_sq : ‖v‖ ^ 2 =
      (1 + ((9 : ℝ) ^ n)⁻¹ * Real.exp (-2) + ((81 : ℝ) ^ n)⁻¹ * Real.exp (-4)) * Sn := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have h1 : ∑ k : Bool, ∑ q : Fin m × Fin (3 * n), ‖v.ofLp (k, q)‖ ^ 2 =
        ∑ c : Fin (3 * n), α ^ (2 * c.val) := by
      conv_lhs => enter [2, k]; rw [Fintype.sum_prod_type, sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      rw [Fintype.sum_bool]
      have hrow (k : Bool) : ∑ i : Fin m, ‖v.ofLp (k, i, c)‖ ^ 2 =
          if k = cayleyOrbitBit n m X c.val then α ^ (2 * c.val) else 0 := by
        by_cases hk : k = cayleyOrbitBit n m X c.val
        · simp only [hk, ↓reduceIte, v, norm_mul, mul_pow, norm_pow,
            Complex.norm_real, Real.norm_of_nonneg hα0.le]
          rw [← mul_sum, ← EuclideanSpace.norm_sq_eq, norm_uniformSuperposition hm, one_pow,
            mul_one, ← pow_mul, mul_comm]
        · simp [v, hk]
      simp_rw [hrow]
      cases cayleyOrbitBit n m X c.val <;> simp
    rw [h1, Fin.sum_univ_eq_sum_range (fun j => α ^ (2 * j)) (3 * n), show 3 * n = 2 * n + n by
      omega, sum_range_add, show 2 * n = n + n by omega, sum_range_add]
    have hS1 : ∑ j ∈ range n, α ^ (2 * (n + j)) = (((9 : ℝ) ^ n)⁻¹ * Real.exp (-2)) * Sn := by
      rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
      rw [show 2 * (n + j) = 2 * n + 2 * j by omega, pow_add, hα2n]
    have hS2 : ∑ j ∈ range n, α ^ (2 * (n + n + j)) = (((81 : ℝ) ^ n)⁻¹ * Real.exp (-4)) * Sn := by
      rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
      rw [show 2 * (n + n + j) = 4 * n + 2 * j by omega, pow_add, hα4n]
    rw [hS1, hS2]
    ring
  have hv_pos : 0 < ‖v‖ := by
    have hpos_sq : 0 < ‖v‖ ^ 2 := by rw [hv_sq]; positivity
    exact lt_of_le_of_ne (norm_nonneg v) (sq_pos_iff.mp hpos_sq).symm
  have hψ_eq : ψ = (((‖v‖⁻¹ : ℝ) : ℂ)) • v := by
    change qlsTargetState (origAMat hn X) b_vec = _
    rw [qlsTargetState_eq_of_applyMat hdet hsol, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr h1sub_pos.le), smul_smul]
    congr 1
    have hreal : ((1 - α ^ (3 * n))⁻¹ * ‖v‖)⁻¹ * (1 - α ^ (3 * n))⁻¹ = ‖v‖⁻¹ := by
      field_simp [h1sub_pos.ne', hv_pos.ne']
    exact_mod_cast hreal
  have hmid_v : ∑ q ∈ S_c, ‖v.ofLp (parityOrFun n m X, q)‖ ^ 2 =
      (((9 : ℝ) ^ n)⁻¹ * Real.exp (-2)) * Sn := by
    have hprod_filt : S_c = (univ : Finset (Fin m)) ×ˢ
        (univ.filter fun c : Fin (3 * n) => n ≤ c.val ∧ c.val < 2 * n) := by
      ext ⟨i, c⟩; simp [S_c]
    rw [hprod_filt, sum_product_right]
    have hcol (c : Fin (3 * n)) (hc : c ∈ univ.filter fun c : Fin (3 * n) =>
        n ≤ c.val ∧ c.val < 2 * n) :
        ∑ i : Fin m, ‖v.ofLp (parityOrFun n m X, i, c)‖ ^ 2 = α ^ (2 * c.val) := by
      obtain ⟨hge, hlt⟩ := (mem_filter.mp hc).2
      have hbit : cayleyOrbitBit n m X c.val = parityOrFun n m X :=
        cayleyOrbitBit_mid X hge hlt.le
      simp only [v, hbit, ↓reduceIte, norm_mul, mul_pow, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hα0.le]
      rw [← mul_sum, ← EuclideanSpace.norm_sq_eq, norm_uniformSuperposition hm, one_pow, mul_one,
        ← pow_mul, mul_comm]
    rw [sum_congr rfl hcol]
    have hbij : ∑ c ∈ univ.filter (fun c : Fin (3 * n) => n ≤ c.val ∧ c.val < 2 * n),
          α ^ (2 * c.val) = ∑ j ∈ range n, α ^ (2 * (n + j)) := by
      symm
      refine Finset.sum_bij
        (fun j hj => (⟨n + j, by rw [mem_range] at hj; omega⟩ : Fin (3 * n)))
        (fun j hj => mem_filter.mpr ⟨mem_univ _, by dsimp; omega,
          by rw [mem_range] at hj; dsimp; omega⟩)
        (fun j₁ _ j₂ _ h => by have := congrArg Fin.val h; dsimp at this; omega)
        (fun c hc => ⟨c.val - n, mem_range.mpr (by have := (mem_filter.mp hc).2; omega),
          Fin.ext (by have := (mem_filter.mp hc).2; dsimp; omega)⟩)
        (fun _ _ => rfl)
    rw [hbij, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [show 2 * (n + j) = 2 * n + 2 * j by omega, pow_add, hα2n]
  refine ⟨hdet, ?_, ?_⟩
  · rw [hψ_eq]
    have hscale : ∑ q ∈ S_c, ‖((((‖v‖⁻¹ : ℝ) : ℂ) • v).ofLp (parityOrFun n m X, q))‖ ^ 2 =
        (‖v‖ ^ 2)⁻¹ * ∑ q ∈ S_c, ‖v.ofLp (parityOrFun n m X, q)‖ ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun q _ => ?_
      rw [PiLp.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_pow]
    rw [hscale, hv_sq, hmid_v]
    simp only [p_orig]
    field_simp [hSn_pos.ne',
      show (1 + ((9 : ℝ) ^ n)⁻¹ * Real.exp (-2) + ((81 : ℝ) ^ n)⁻¹ * Real.exp (-4)) ≠ 0 by
        positivity]
  · -- Compare `p_orig < e^{-2} / (1 + e^{-2} + e^{-4})` using `9^n ≥ 9 > 1`!
    have h9 : (1 : ℝ) < (9 : ℝ) ^ n := one_lt_pow₀ (by norm_num) hn.ne'
    have hinv9 : ((9 : ℝ) ^ n)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h9
    have h81 : ((81 : ℝ) ^ n)⁻¹ = (((9 : ℝ) ^ n)⁻¹) ^ 2 := by
      rw [inv_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
    set q : ℝ := ((9 : ℝ) ^ n)⁻¹
    set e2 : ℝ := Real.exp (-2)
    have hq0 : 0 < q := by positivity
    have he2 : 0 < e2 := Real.exp_pos _
    have he4 : Real.exp (-4) = e2 ^ 2 := by
      simp only [e2, sq, ← Real.exp_add]; norm_num
    simp only [p_orig]
    rw [h81, he4]
    change q * e2 / (1 + q * e2 + q ^ 2 * e2 ^ 2) < e2 / (1 + e2 + e2 ^ 2)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hdiff : e2 * (1 + q * e2 + q ^ 2 * e2 ^ 2) - q * e2 * (1 + e2 + e2 ^ 2) =
        e2 * (1 - q) * (1 - q * e2 ^ 2) := by ring
    have he2_lt1 : e2 < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hpos_prod : 0 < e2 * (1 - q) * (1 - q * e2 ^ 2) := by
      have h1 : 0 < 1 - q := by linarith
      have h2 : 0 < 1 - q * e2 ^ 2 := by nlinarith
      positivity
    linarith

/-! ### Appendix B (`app:sparse_oracle`): Explicit 2-query circuit for `𝒫_{B_orig}^val` -/

/-- Index `τ` from Appendix B (corrected backward-leg formula `3n - t - 1` in 0-based indexing,
matching Eq. `B.2` line 605 and Eq. `4.2` line 371): `none` for `t ∈ [n, 2n)`, `some t` for
`t ∈ [0, n)`, and `some (3n - 1 - t)` for `t ∈ [2n, 3n)`. -/
def appendixBTau {n : ℕ} (t : Fin (3 * n)) : Option (Fin n) :=
  if h1 : t.val < n then some ⟨t.val, h1⟩
  else if h2 : t.val < 2 * n then none
  else some ⟨3 * n - 1 - t.val, by omega⟩

/-- Basis configuration of the Appendix B quantum circuit (Fig. `fig:circ_P_A`):
input registers `(k, i, t)`, `(k', j, t')`, output register `z : ℤ`, and four scratch registers
`(scrDiff, scrTau, scrCol, scrVal)` initialized to `(0, none, 0, 0)` and uncomputed at the end. -/
abbrev AppendixBBasis (n m : ℕ) :=
  (Bool × Fin m × Fin (3 * n)) × (Bool × Fin m × Fin (3 * n)) × ℤ ×
    (Fin (3 * n) × Option (Fin n) × Fin m × Bool)

/-- Controlled bit oracle `c-𝒪_X^{(2)}` acting on the scratch bit `scrVal`, conditioned on
`scrDiff = 0` (`t' = t + 1 mod 3n`) and `scrTau = some τ` (Fig. `fig:circ_P_A`, layer 2). -/
def appendixBCtrlOracle {n m : ℕ} (X : BitString (n * m)) :
    Equiv.Perm (AppendixBBasis n m) where
  toFun := fun (p, q, z, (d, τ, r, v)) =>
    let flip := match τ with
      | some t₀ => if d.val = 0 then X (finProdFinEquiv (t₀, r)) else false
      | none => false
    (p, q, z, (d, τ, r, v ^^ flip))
  invFun := fun (p, q, z, (d, τ, r, v)) =>
    let flip := match τ with
      | some t₀ => if d.val = 0 then X (finProdFinEquiv (t₀, r)) else false
      | none => false
    (p, q, z, (d, τ, r, v ^^ flip))
  left_inv := fun (p, q, z, (d, τ, r, v)) => by
    cases τ <;> simp
  right_inv := fun (p, q, z, (d, τ, r, v)) => by
    cases τ <;> simp

/-- Arithmetic gate `Arith` computing `(t - t' - 1 mod 3n, τ(t'), j - i mod m)` into the scratch
registers for row `(k, i, t)` and column `(k', j, t')` (Fig. `fig:circ_P_A`, layer 1; inverse
`Arith†` is layer 5). -/
def appendixBArith {n m : ℕ} (hn : 0 < n) :
    Equiv.Perm (AppendixBBasis n m) :=
  let step : Fin (3 * n) := ⟨1 % (3 * n), Nat.mod_lt _ (by omega)⟩
  let swapOpt (a b : Option (Fin n)) : Option (Fin n) :=
    if a = none then b else if a = b then none else a
  have hswapOpt (a b : Option (Fin n)) : swapOpt (swapOpt a b) b = a := by
    simp only [swapOpt]
    by_cases h1 : a = none
    · subst h1; by_cases h2 : b = none <;> simp [h2]
    · by_cases h2 : a = b
      · subst h2; simp [h1]
      · simp [h1, h2]
  { toFun := fun ((k, i, t), (k', j, t'), z, (d, τ, r, v)) =>
      let diff := finSubMod t (finAddMod t' step)
      ((k, i, t), (k', j, t'), z,
        (finAddMod d diff, swapOpt τ (appendixBTau t'), finAddMod r (finSubMod j i), v))
    invFun := fun ((k, i, t), (k', j, t'), z, (d, τ, r, v)) =>
      let diff := finSubMod t (finAddMod t' step)
      ((k, i, t), (k', j, t'), z,
        (finSubMod d diff, swapOpt τ (appendixBTau t'), finSubMod r (finSubMod j i), v))
    left_inv := fun ((k, i, t), (k', j, t'), z, (d, τ, r, v)) => by
      simp [finSubMod_finAddMod, hswapOpt]
    right_inv := fun ((k, i, t), (k', j, t'), z, (d, τ, r, v)) => by
      simp [finAddMod_finSubMod, hswapOpt] }

/-- Affine write-out gate `Aff_{(-1, δ_{i,j})}` writing
`(B_orig)_{(k, i, t), (k', j, t')} ∈ {-1, 0, 1}` additively into the target register `z`
(Fig. `fig:circ_P_A`, layer 3 + write-out). -/
def appendixBAffWriteOut {n m : ℕ} : Equiv.Perm (AppendixBBasis n m) where
  toFun := fun ((k, i, t), (k', j, t'), z, (d, τ, r, v)) =>
    let entry : ℤ :=
      if d.val = 0 then
        match τ with
        | some _ =>
          let xbit : ℤ := if v then 1 else 0
          if k = k' then (if i = j then 1 else 0) - xbit else xbit
        | none => if (k, i) = (k', j) then 1 else 0
      else 0
    ((k, i, t), (k', j, t'), z + entry, (d, τ, r, v))
  invFun := fun ((k, i, t), (k', j, t'), z, (d, τ, r, v)) =>
    let entry : ℤ :=
      if d.val = 0 then
        match τ with
        | some _ =>
          let xbit : ℤ := if v then 1 else 0
          if k = k' then (if i = j then 1 else 0) - xbit else xbit
        | none => if (k, i) = (k', j) then 1 else 0
      else 0
    ((k, i, t), (k', j, t'), z - entry, (d, τ, r, v))
  left_inv := fun ((k, i, t), (k', j, t'), z, (d, τ, r, v)) => by simp
  right_inv := fun ((k, i, t), (k', j, t'), z, (d, τ, r, v)) => by simp

/-- **Complete Appendix B circuit** implementing `𝒫_{B_orig}^val` (Fig. `fig:circ_P_A`, line 630)
using **2 calls** to controlled `𝒪_X^{(2)}`:
`Arith† ∘ c-𝒪_X^{(2)} ∘ AffWriteOut ∘ c-𝒪_X^{(2)} ∘ Arith`. -/
def appendixBOracleCircuit {n m : ℕ} (hn : 0 < n) (X : BitString (n * m)) :
    Equiv.Perm (AppendixBBasis n m) :=
  (appendixBArith hn).symm * appendixBCtrlOracle X * appendixBAffWriteOut *
    appendixBCtrlOracle X * appendixBArith hn

/-- **Correctness of Appendix B's 2-query oracle circuit** (`app:sparse_oracle`, Eq. `eq:P_B^val`,
line 630): starting with all scratch registers initialized to `(0, none, 0, false)`, the circuit
computes `z + (B_orig)_{(k, i, t), (k', j, t')}` (exact integer entry embedded in `ℂ`) and
uncomputes every scratch register cleanly back to `(0, none, 0, false)`. -/
theorem appendixBOracleCircuit_correct {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (X : BitString (n * m))
    (k k' : Bool) (i j : Fin m) (t t' : Fin (3 * n)) (z : ℤ) :
    let scr0 : Fin (3 * n) × Option (Fin n) × Fin m × Bool :=
      (⟨0, by omega⟩, none, ⟨0, hm⟩, false)
    let res := appendixBOracleCircuit hn X ((k, i, t), (k', j, t'), z, scr0)
    res.1 = (k, i, t) ∧ res.2.1 = (k', j, t') ∧ res.2.2.2 = scr0 ∧
      ((res.2.2.1 - z : ℤ) : ℂ) = origBMat hn X (k, i, t) (k', j, t') := by
  intro scr0 res
  let step : Fin (3 * n) := ⟨1 % (3 * n), Nat.mod_lt _ (by omega)⟩
  have h1 : appendixBArith hn ((k, i, t), (k', j, t'), z, scr0) =
      ((k, i, t), (k', j, t'), z,
        (finSubMod t (finAddMod t' step), appendixBTau t', finSubMod j i, false)) := by
    simp [appendixBArith, scr0, finAddMod_zero_left, step]
  have hdiff_zero : (finSubMod t (finAddMod t' step)).val = 0 ↔ t = finAddMod t' step := by
    constructor
    · intro h0
      have hEq : finSubMod t (finAddMod t' step) = ⟨0, by omega⟩ := Fin.ext h0
      have := congrArg (fun u => finAddMod u (finAddMod t' step)) hEq
      rw [finAddMod_finSubMod, finAddMod_zero_left] at this
      exact this
    · rintro rfl
      have : finSubMod (finAddMod t' step) (finAddMod t' step) = ⟨0, by omega⟩ := by
        have h := finSubMod_finAddMod (⟨0, by omega⟩ : Fin (3 * n)) (finAddMod t' step)
        simpa [finAddMod_zero_left] using h
      exact congrArg Fin.val this
  have hres : res = ((k, i, t), (k', j, t'),
      z + (if (finSubMod t (finAddMod t' step)).val = 0 then
        match appendixBTau t' with
        | some t₀ =>
          let xbit : ℤ := if X (finProdFinEquiv (t₀, finSubMod j i)) then 1 else 0
          if k = k' then (if i = j then 1 else 0) - xbit else xbit
        | none => if (k, i) = (k', j) then 1 else 0
      else 0), scr0) := by
    change (appendixBArith hn).symm (appendixBCtrlOracle X (appendixBAffWriteOut
      (appendixBCtrlOracle X (appendixBArith hn ((k, i, t), (k', j, t'), z, scr0))))) = _
    rw [h1]
    simp only [appendixBCtrlOracle, appendixBAffWriteOut, Equiv.coe_fn_mk, Bool.false_xor]
    have huncomp_v : ∀ f : Bool, (f ^^ f) = false := fun f => Bool.xor_self f
    cases hτ : appendixBTau t' with
    | none =>
      simp only [Bool.xor_false]
      have hsub1 : finSubMod (finSubMod t (finAddMod t' step))
          (finSubMod t (finAddMod t' step)) = ⟨0, by omega⟩ := by
        have := finSubMod_finAddMod (⟨0, by omega⟩ : Fin (3 * n)) (finSubMod t (finAddMod t' step))
        simpa [finAddMod_zero_left] using this
      have hsub2 : finSubMod (finSubMod j i) (finSubMod j i) = ⟨0, hm⟩ := by
        have := finSubMod_finAddMod (⟨0, hm⟩ : Fin m) (finSubMod j i)
        simpa [finAddMod_zero_left] using this
      simp [appendixBArith, scr0, hτ, hsub1, hsub2, step]
    | some t₀ =>
      simp only [huncomp_v]
      have hsub1 : finSubMod (finSubMod t (finAddMod t' step))
          (finSubMod t (finAddMod t' step)) = ⟨0, by omega⟩ := by
        have := finSubMod_finAddMod (⟨0, by omega⟩ : Fin (3 * n)) (finSubMod t (finAddMod t' step))
        simpa [finAddMod_zero_left] using this
      have hsub2 : finSubMod (finSubMod j i) (finSubMod j i) = ⟨0, hm⟩ := by
        have := finSubMod_finAddMod (⟨0, hm⟩ : Fin m) (finSubMod j i)
        simpa [finAddMod_zero_left] using this
      simp only [appendixBArith, Equiv.coe_fn_symm_mk, hτ, reduceCtorEq, ↓reduceIte, hsub1,
        hsub2, scr0, step]
      congr 2; congr 1
      split_ifs <;> simp
  refine ⟨by rw [hres], by rw [hres], by rw [hres], ?_⟩
  rw [hres]
  simp only [add_sub_cancel_left]
  have hstep_eq : (⟨1 % (3 * n), Nat.mod_lt _ (by omega)⟩ : Fin (3 * n)) = step := rfl
  by_cases hclk : t = finAddMod t' step
  · have hd0 : (finSubMod t (finAddMod t' step)).val = 0 := hdiff_zero.mpr hclk
    rw [hd0]
    simp only [↓reduceIte, origBMat, Matrix.of_apply, hstep_eq, hclk, appendixBTau]
    by_cases h1 : t'.val < n
    · simp only [h1, ↓reduceDIte, origHMat, Matrix.of_apply, circulantBlock_apply, blockOf_apply]
      by_cases hk : k = k'
      · simp only [hk, ↓reduceIte]
        by_cases hij : i = j <;> cases X (finProdFinEquiv (⟨t'.val, h1⟩, finSubMod j i)) <;>
          simp [hij]
      · simp only [hk, ↓reduceIte]
        cases X (finProdFinEquiv (⟨t'.val, h1⟩, finSubMod j i)) <;> simp
    · by_cases h2 : t'.val < 2 * n
      · simp only [h1, h2, ↓reduceDIte]
        by_cases hp : (k, i) = (k', j) <;> simp [hp]
      · simp only [h1, h2, ↓reduceDIte, origHMat, Matrix.of_apply, circulantBlock_apply,
          blockOf_apply]
        by_cases hk : k = k'
        · simp only [hk, ↓reduceIte]
          by_cases hij : i = j <;>
            cases X (finProdFinEquiv (⟨3 * n - 1 - t'.val, by omega⟩, finSubMod j i)) <;>
            simp [hij]
        · simp only [hk, ↓reduceIte]
          cases X (finProdFinEquiv (⟨3 * n - 1 - t'.val, by omega⟩, finSubMod j i)) <;> simp
  · have hd_ne : (finSubMod t (finAddMod t' step)).val ≠ 0 := fun h => hclk (hdiff_zero.mp h)
    simp only [hd_ne, ↓reduceIte, Int.cast_zero, origBMat, Matrix.of_apply, hstep_eq, hclk]

end Papers.arxiv_2601_16697
