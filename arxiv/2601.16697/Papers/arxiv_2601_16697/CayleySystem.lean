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

public import Papers.arxiv_2601_16697.PrecisionLowerBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cayley-Transform Clock Linear System for Sparsity Lower Bound

Formalization of Section 4 (`sec:sparsity`) and Theorem 2 (`lem:qls_bounded`) of Mori, Kikuchi,
Benedetti, and Rosenkranz, *"Sparsity-dependent Complexity Lower Bound of Quantum Linear System
Solvers"* (`arXiv:2601.16697`): for constant target error `0 < ε ≤ 1 / 5`, condition number
`κ ≥ 6`, and sparsity `s ≥ 4`, every quantum linear system solver in the sparse-matrix oracle
model requires `Ω(κ √s)` queries.

To avoid the exponential decay of clock success probability `9^{-n} e^{-2}` present in the
paper's explicit step `I - (3 e^{1/n})⁻¹ B` (verified in
`Papers.arxiv_2601_16697.SparseOracleConstruction`), we construct the Cayley-transform clock
system `A = D - e^{-1/n} E` built from the Hermitian `m`-sparse circulant blocks
`G_t = [[0, C_t], [C_t†, 0]]`. The implicit step `W = D⁻¹ E` is strictly unitary (`‖W‖ = 1`),
`A` is `(2m + 2)`-sparse with an input-independent position oracle and 1-bit-dependent entries,
`κ(A) ≤ 6n`, and the clock acceptance probability is bounded below by the universal constant
`1 / 9`. Reducing from bounded-error `PARITY_n ∘ OR_m` (`parityOr_bounded_lower_bound`) yields
Theorem 2 unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2601_16697.circulantBlock`: `m × m` circulant matrix `C_t` (Eq. `4.3`).
* `Papers.arxiv_2601_16697.uniformSuperposition`: uniform superposition `|u_m⟩`.
* `Papers.arxiv_2601_16697.hermitianCirculantBlock`: Hermitian block
  `G_t = [[0, C_t], [C_t†, 0]]`.
* `Papers.arxiv_2601_16697.cayleyDMat`, `cayleyEMat`, `cayleyAMat`, `cayleyAMatFin`,
  `cayleyPosOracle`: Cayley-transform QLS family on `2 m (3n + 1)` dimensions and its
  input-independent `(2m + 2)`-sparse position oracle.

## Main results

* `Papers.arxiv_2601_16697.cayleyAMatFin_invertible_and_cond`: `A` is invertible with
  `κ(A) ≤ 6 n`.
* `Papers.arxiv_2601_16697.cayleyAMatFin_sparse` and `cayleyAMatFin_oneBitDependent`: `A` is
  `(2m + 2)`-sparse with input-independent `cayleyPosOracle` and 1-bit-dependent entries.
* `Papers.arxiv_2601_16697.cayleyAMatFin_targetState_clock_probs`: exact solution state with
  clock acceptance probability `p ≥ 1 / 9`.
* `Papers.arxiv_2601_16697.qls_sparsity_lower_bound` (Theorem 2, `lem:qls_bounded`):
  `Ω(κ √s)` query lower bound for constant target error `0 < ε ≤ 1 / 5`.
-/

public section

namespace Papers.arxiv_2601_16697

open Finset Matrix Cslib Cslib.Quantum
open scoped Matrix.Norms.L2Operator

/-! ### Circulant matrix `C_t`, uniform state `|u_m⟩`, and Hermitian block `G_t` -/

/-- `m × m` circulant matrix `C_t` associated with `x : BitString m` (Eq. `4.3`, lines 377–382):
`(C_t)_{i, j} = x_{(j - i) mod m}`. -/
def circulantBlock {m : ℕ} (x : BitString m) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => if x (finSubMod j i) then 1 else 0

/-- Entrywise formula for `circulantBlock`. -/
@[simp] theorem circulantBlock_apply {m : ℕ} (x : BitString m) (i j : Fin m) :
    circulantBlock x i j = if x (finSubMod j i) then 1 else 0 := by
  rw [circulantBlock, Matrix.of_apply]

/-- Uniform superposition `|u_m⟩ = m^{-1/2} ∑_j |j⟩` (Section 4, line 393). -/
noncomputable def uniformSuperposition (m : ℕ) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 fun _ => ((Real.sqrt m : ℝ) : ℂ)⁻¹

/-- `|u_m⟩` has unit norm for `m ≥ 1`. -/
theorem norm_uniformSuperposition {m : ℕ} (hm : 0 < m) :
    ‖uniformSuperposition m‖ = 1 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hsq : ‖uniformSuperposition m‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [uniformSuperposition, WithLp.ofLp_toLp, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hmpos.le, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hmpos.ne'
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (uniformSuperposition m)])

/-- Under `orPromise m x`, `C_t |u_m⟩ = f_OR(x) |u_m⟩` (Eq. `4.5`, line 395). -/
theorem applyMat_circulantBlock_uniform {m : ℕ} {x : BitString m} (hx : orPromise m x) :
    applyMat (circulantBlock x) (uniformSuperposition m) =
      (if partialOrFun m x then (1 : ℂ) else 0) • uniformSuperposition m := by
  ext i
  rw [applyMat_ofLp, Matrix.mulVec, dotProduct]
  simp only [circulantBlock, Matrix.of_apply, uniformSuperposition, PiLp.smul_apply, smul_eq_mul,
    WithLp.ofLp_toLp, ← sum_mul]
  congr 1
  let e : Fin m ≃ Fin m :=
    { toFun := fun j => finSubMod j i
      invFun := fun r => finAddMod r i
      left_inv := fun j => finAddMod_finSubMod j i
      right_inv := fun r => finSubMod_finAddMod r i }
  rw [show (∑ j : Fin m, if x (finSubMod j i) then (1 : ℂ) else 0) =
      ∑ r : Fin m, if x r then (1 : ℂ) else 0 from
    Fintype.sum_equiv e _ _ fun _ => rfl]
  have hreal := bitVal_partialOrFun_eq_sum hx
  have hcast : (∑ r : Fin m, if x r then (1 : ℂ) else 0) =
      ((∑ r : Fin m, Cslib.BitString.bitVal ℝ (x r) : ℝ) : ℂ) := by
    push_cast
    refine sum_congr rfl fun r _ => by cases x r <;> simp [Cslib.BitString.bitVal]
  rw [hcast, ← hreal]
  cases partialOrFun m x <;> simp [Cslib.BitString.bitVal]

/-- Under `orPromise m x`, `C_t† |u_m⟩ = f_OR(x) |u_m⟩`. -/
theorem applyMat_circulantBlock_conjTranspose_uniform {m : ℕ} {x : BitString m}
    (hx : orPromise m x) :
    applyMat (circulantBlock x)ᴴ (uniformSuperposition m) =
      (if partialOrFun m x then (1 : ℂ) else 0) • uniformSuperposition m := by
  ext i
  rw [applyMat_ofLp, Matrix.mulVec, dotProduct]
  simp only [conjTranspose_apply, circulantBlock, Matrix.of_apply, uniformSuperposition,
    PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, ← sum_mul]
  congr 1
  have hconj (j : Fin m) : star (if x (finSubMod i j) then (1 : ℂ) else 0) =
      if x (finSubMod i j) then 1 else 0 := by split_ifs <;> simp
  simp_rw [hconj]
  let e : Fin m ≃ Fin m :=
    { toFun := fun j => finSubMod i j
      invFun := fun r => finSubMod i r
      left_inv := fun j => by
        ext
        rw [finSubMod_val, finSubMod_val]
        have hi := i.isLt; have hj := j.isLt
        by_cases h : i.val + (m - j.val) < m
        · rw [Nat.mod_eq_of_lt h]
          have heq : i.val + (m - (i.val + (m - j.val))) = j.val := by omega
          rw [heq, Nat.mod_eq_of_lt hj]
        · have hmod : (i.val + (m - j.val)) % m = i.val - j.val := by
            have : i.val + (m - j.val) = (i.val - j.val) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          have heq : i.val + (m - (i.val - j.val)) = j.val + m := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      right_inv := fun r => by
        ext
        rw [finSubMod_val, finSubMod_val]
        have hi := i.isLt; have hr := r.isLt
        by_cases h : i.val + (m - r.val) < m
        · rw [Nat.mod_eq_of_lt h]
          have heq : i.val + (m - (i.val + (m - r.val))) = r.val := by omega
          rw [heq, Nat.mod_eq_of_lt hr]
        · have hmod : (i.val + (m - r.val)) % m = i.val - r.val := by
            have : i.val + (m - r.val) = (i.val - r.val) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          have heq : i.val + (m - (i.val - r.val)) = r.val + m := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hr] }
  rw [show (∑ j : Fin m, if x (finSubMod i j) then (1 : ℂ) else 0) =
      ∑ r : Fin m, if x r then (1 : ℂ) else 0 from
    Fintype.sum_equiv e _ _ fun _ => rfl]
  have hreal := bitVal_partialOrFun_eq_sum hx
  have hcast : (∑ r : Fin m, if x r then (1 : ℂ) else 0) =
      ((∑ r : Fin m, Cslib.BitString.bitVal ℝ (x r) : ℝ) : ℂ) := by
    push_cast
    refine sum_congr rfl fun r _ => by cases x r <;> simp [Cslib.BitString.bitVal]
  rw [hcast, ← hreal]
  cases partialOrFun m x <;> simp [Cslib.BitString.bitVal]

/-- Under `orPromise m x`, `‖C_t v‖ ≤ ‖v‖` (it is either `0` or a cyclic permutation matrix). -/
theorem norm_applyMat_circulantBlock_le {m : ℕ} {x : BitString m} (hx : orPromise m x)
    (v : EuclideanSpace ℂ (Fin m)) :
    ‖applyMat (circulantBlock x) v‖ ≤ ‖v‖ := by
  by_cases hex : ∃ r : Fin m, x r = true
  · obtain ⟨r, hr⟩ := hex
    let e : Fin m ≃ Fin m :=
      { toFun := fun i => finAddMod i r
        invFun := fun j => finSubMod j r
        left_inv := fun i => finSubMod_finAddMod i r
        right_inv := fun j => finAddMod_finSubMod j r }
    have heq : applyMat (circulantBlock x) v =
        LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm v := by
      ext i
      rw [applyMat_ofLp, Matrix.mulVec, dotProduct, LinearIsometryEquiv.piLpCongrLeft_apply,
        Equiv.piCongrLeft'_apply, Equiv.symm_symm]
      simp only [circulantBlock, Matrix.of_apply, ite_mul, one_mul, zero_mul, e, Equiv.coe_fn_mk]
      rw [sum_eq_single (finAddMod i r)]
      · have hcomm : finAddMod i r = finAddMod r i := by
          ext; simp [finAddMod_val, Nat.add_comm]
        rw [hcomm, finSubMod_finAddMod]; simp only [hr, ↓reduceIte]
      · intro j _ hj
        exact ite_eq_right_iff.mpr fun hxj => by
          have hr' := orPromise_iff.mp hx (finSubMod j i) r hxj hr
          have := congrArg (fun u => finAddMod u i) hr'
          rw [finAddMod_finSubMod] at this
          have hcomm : finAddMod r i = finAddMod i r := by
            ext; simp [finAddMod_val, Nat.add_comm]
          exact absurd (this.trans hcomm) hj
      · intro h; exact absurd (mem_univ _) h
    rw [heq, LinearIsometryEquiv.norm_map]
  · push Not at hex
    have h0 : applyMat (circulantBlock x) v = 0 := by
      ext i
      rw [applyMat_ofLp, Matrix.mulVec, dotProduct]
      refine sum_eq_zero fun j _ => ?_
      have hfalse : x (finSubMod j i) = false := Bool.eq_false_iff.mpr (hex _)
      simp [circulantBlock, hfalse]
    rw [h0, norm_zero]
    exact norm_nonneg v

/-- Under `orPromise m x`, `‖C_t† v‖ ≤ ‖v‖`. -/
theorem norm_applyMat_circulantBlock_conjTranspose_le {m : ℕ} {x : BitString m}
    (hx : orPromise m x) (v : EuclideanSpace ℂ (Fin m)) :
    ‖applyMat (circulantBlock x)ᴴ v‖ ≤ ‖v‖ := by
  by_cases hex : ∃ r : Fin m, x r = true
  · obtain ⟨r, hr⟩ := hex
    let e : Fin m ≃ Fin m :=
      { toFun := fun j => finAddMod j r
        invFun := fun i => finSubMod i r
        left_inv := fun j => finSubMod_finAddMod j r
        right_inv := fun i => finAddMod_finSubMod i r }
    have heq : applyMat (circulantBlock x)ᴴ v =
        LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e v := by
      ext i
      rw [applyMat_ofLp, Matrix.mulVec, dotProduct, LinearIsometryEquiv.piLpCongrLeft_apply,
        Equiv.piCongrLeft'_apply]
      simp only [conjTranspose_apply, circulantBlock, Matrix.of_apply, e, Equiv.coe_fn_symm_mk]
      rw [sum_eq_single (finSubMod i r)]
      · have hsub : finSubMod i (finSubMod i r) = r := by
          ext
          rw [finSubMod_val, finSubMod_val]
          have hi := i.isLt; have hrlt := r.isLt
          by_cases h : i.val + (m - r.val) < m
          · rw [Nat.mod_eq_of_lt h]
            have h1 : i.val + (m - (i.val + (m - r.val))) = r.val := by omega
            rw [h1, Nat.mod_eq_of_lt hrlt]
          · have hmod : (i.val + (m - r.val)) % m = i.val - r.val := by
              have : i.val + (m - r.val) = (i.val - r.val) + m := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod]
            have h1 : i.val + (m - (i.val - r.val)) = r.val + m := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hrlt]
        rw [hsub]; simp [hr]
      · intro j _ hj
        have hfalse : x (finSubMod i j) = false := by
          cases hxj : x (finSubMod i j)
          · rfl
          · exfalso
            have hr' := orPromise_iff.mp hx (finSubMod i j) r hxj hr
            have hinv : j = finSubMod i r := by
              rw [← hr']
              ext
              rw [finSubMod_val, finSubMod_val]
              have hi := i.isLt; have hjlt := j.isLt
              by_cases h : i.val + (m - j.val) < m
              · rw [Nat.mod_eq_of_lt h]
                have h1 : i.val + (m - (i.val + (m - j.val))) = j.val := by omega
                rw [h1, Nat.mod_eq_of_lt hjlt]
              · have hmod : (i.val + (m - j.val)) % m = i.val - j.val := by
                  have : i.val + (m - j.val) = (i.val - j.val) + m := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hmod]
                have h1 : i.val + (m - (i.val - j.val)) = j.val + m := by omega
                rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
            exact hj hinv
        simp [hfalse]
      · intro h; exact absurd (mem_univ _) h
    rw [heq, LinearIsometryEquiv.norm_map]
  · push Not at hex
    have h0 : applyMat (circulantBlock x)ᴴ v = 0 := by
      ext i
      rw [applyMat_ofLp, Matrix.mulVec, dotProduct]
      refine sum_eq_zero fun j _ => ?_
      have hfalse : x (finSubMod i j) = false := Bool.eq_false_iff.mpr (hex _)
      simp [conjTranspose_apply, circulantBlock, hfalse]
    rw [h0, norm_zero]
    exact norm_nonneg v

/-- Hermitian off-diagonal block `G_t = [[0, C_t], [C_t†, 0]]` on `Bool × Fin m`. -/
def hermitianCirculantBlock {m : ℕ} (x : BitString m) :
    Matrix (Bool × Fin m) (Bool × Fin m) ℂ :=
  Matrix.of fun (k, i) (k', j) =>
    match k, k' with
    | false, true => circulantBlock x i j
    | true, false => (circulantBlock x)ᴴ i j
    | _, _ => 0

/-- `hermitianCirculantBlock x` is Hermitian (`G_t† = G_t`). -/
theorem isHermitian_hermitianCirculantBlock {m : ℕ} (x : BitString m) :
    (hermitianCirculantBlock x).IsHermitian := by
  ext ⟨k, i⟩ ⟨k', j⟩
  cases k <;> cases k' <;> simp [hermitianCirculantBlock, conjTranspose_apply]

/-- Under `orPromise m x`, `‖G_t v‖ ≤ ‖v‖`. -/
theorem norm_applyMat_hermitianCirculantBlock_le {m : ℕ} {x : BitString m} (hx : orPromise m x)
    (v : EuclideanSpace ℂ (Bool × Fin m)) :
    ‖applyMat (hermitianCirculantBlock x) v‖ ≤ ‖v‖ := by
  let v0 : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun i => v.ofLp (false, i)
  let v1 : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun i => v.ofLp (true, i)
  have hsq : ‖applyMat (hermitianCirculantBlock x) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have h0 (i : Fin m) : (applyMat (hermitianCirculantBlock x) v).ofLp (false, i) =
        (applyMat (circulantBlock x) v1).ofLp i := by
      rw [applyMat_ofLp, applyMat_ofLp, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
        Fintype.sum_prod_type, Fintype.sum_bool]
      simp [hermitianCirculantBlock, v1]
    have h1 (i : Fin m) : (applyMat (hermitianCirculantBlock x) v).ofLp (true, i) =
        (applyMat (circulantBlock x)ᴴ v0).ofLp i := by
      rw [applyMat_ofLp, applyMat_ofLp, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
        Fintype.sum_prod_type, Fintype.sum_bool]
      simp [hermitianCirculantBlock, v0]
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool]
    simp_rw [h0, h1, ← EuclideanSpace.norm_sq_eq]
    have hv : ‖v‖ ^ 2 = ‖v1‖ ^ 2 + ‖v0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool]
      simp [EuclideanSpace.norm_sq_eq, v0, v1]
    rw [hv]
    exact add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) (norm_applyMat_circulantBlock_conjTranspose_le hx v0) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (norm_applyMat_circulantBlock_le hx v1) 2)
      |> fun h => by linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Action of `G_t` on `|k⟩ ⊗ |u_m⟩`: `G_t (|k⟩ ⊗ |u_m⟩) = f_OR(x) • (|!k⟩ ⊗ |u_m⟩)`. -/
theorem applyMat_hermitianCirculantBlock_uniform {m : ℕ} {x : BitString m} (hx : orPromise m x)
    (k : Bool) :
    applyMat (hermitianCirculantBlock x) (tensorVec (ket k) (uniformSuperposition m)) =
      (if partialOrFun m x then (1 : ℂ) else 0) •
        tensorVec (ket (!k)) (uniformSuperposition m) := by
  ext ⟨k', i⟩
  rw [applyMat_ofLp, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
    PiLp.smul_apply, smul_eq_mul, tensorVec_ofLp, ket_apply]
  cases k <;> cases k'
  · simp [hermitianCirculantBlock, tensorVec_ofLp, ket_apply]
  · have h := congrFun (congrArg WithLp.ofLp
      (applyMat_circulantBlock_conjTranspose_uniform hx)) i
    rw [applyMat_ofLp, Matrix.mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul] at h
    simpa [hermitianCirculantBlock, tensorVec_ofLp, ket_apply] using h
  · have h := congrFun (congrArg WithLp.ofLp (applyMat_circulantBlock_uniform hx)) i
    rw [applyMat_ofLp, Matrix.mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul] at h
    simpa [hermitianCirculantBlock, tensorVec_ofLp, ket_apply] using h
  · simp [hermitianCirculantBlock, tensorVec_ofLp, ket_apply]

/-! ### Elementary Cayley-transform norm and unitarity lemmas -/

/-- For any Hermitian matrix `M`, `‖(I ± i M) v‖² = ‖v‖² + ‖M v‖²`. -/
private theorem norm_sq_one_sub_I_mul_hermitian {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℂ} (hM : M.IsHermitian) (s : ℝ) (v : EuclideanSpace ℂ κ) :
    ‖v + (s * Complex.I) • applyMat M v‖ ^ 2 = ‖v‖ ^ 2 + s ^ 2 * ‖applyMat M v‖ ^ 2 := by
  rw [@norm_add_sq ℂ, norm_smul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, mul_pow, sq_abs]
  have hinner_real : (inner ℂ v (applyMat M v)).im = 0 := by
    have hconj : (starRingEnd ℂ) (inner ℂ v (applyMat M v)) = inner ℂ v (applyMat M v) := by
      rw [inner_conj_symm, PiLp.inner_apply, PiLp.inner_apply]
      simp only [RCLike.inner_apply', applyMat_ofLp, Matrix.mulVec, dotProduct, map_sum,
        sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      have hMij : (starRingEnd ℂ) (M j i) = M i j := by
        have := congrFun (congrFun hM i) j
        simpa [conjTranspose_apply] using this
      rw [map_mul, hMij]
      ring
    have := congrArg Complex.im hconj
    simp only [Complex.conj_im] at this
    linarith
  have hre_zero : RCLike.re (inner ℂ v ((s * Complex.I) • applyMat M v)) = 0 := by
    rw [inner_smul_right]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul, hinner_real]
  rw [hre_zero]
  ring

/-- Three-line Cayley unitarity: if `M` is Hermitian and `(I - i M) u = (I + i M) v`, then
`‖u‖ = ‖v‖`. -/
private theorem cayley_norm_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℂ} (hM : M.IsHermitian) {u v : EuclideanSpace ℂ κ}
    (heq : u - Complex.I • applyMat M u = v + Complex.I • applyMat M v) :
    ‖u‖ = ‖v‖ := by
  have hsub : u - v = Complex.I • applyMat M (u + v) := by
    have h1 : u - v = Complex.I • (applyMat M u + applyMat M v) := by
      rw [smul_add]
      have h2 : u = v + Complex.I • applyMat M v + Complex.I • applyMat M u :=
        eq_add_of_sub_eq heq
      conv_lhs => rw [h2]
      abel
    have hadd : applyMat M (u + v) = applyMat M u + applyMat M v := by
      ext i; simp [applyMat_ofLp, Matrix.mulVec_add]
    rw [h1, hadd]
  have hinner_lhs : RCLike.re (inner ℂ (u + v) (u - v)) = ‖u‖ ^ 2 - ‖v‖ ^ 2 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, map_add, map_sub, map_sub, ← map_pow, ← map_pow,
      RCLike.ofReal_re, RCLike.ofReal_re]
    have hsym : RCLike.re (inner ℂ v u) = RCLike.re (inner ℂ u v) := by
      change (inner ℂ v u).re = (inner ℂ u v).re
      rw [← inner_conj_symm, Complex.conj_re]
    linarith
  have hinner_rhs : RCLike.re (inner ℂ (u + v) (Complex.I • applyMat M (u + v))) = 0 := by
    have hsq := norm_sq_one_sub_I_mul_hermitian hM 1 (u + v)
    rw [@norm_add_sq ℂ] at hsq
    simp only [Complex.ofReal_one, one_mul, one_pow, norm_smul, Complex.norm_I] at hsq
    linarith
  have hsq : ‖u‖ ^ 2 = ‖v‖ ^ 2 := by
    have h0 : ‖u‖ ^ 2 - ‖v‖ ^ 2 = 0 := by rw [← hinner_lhs, hsub, hinner_rhs]
    linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-! ### Cayley-transform clock matrix `A = D - e^{-1/n} E` on `Bool × Fin m × Fin (3n + 1)` -/

/-- Canonical equivalence `Bool ≃ Fin 2` mapping `false ↦ 0` and `true ↦ 1`. -/
private def boolEquivFin2' : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i.val = 1
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

/-- Index equivalence `Bool × (Fin m × Fin (3 * n + 1)) ≃ Fin (2 * (m * (3 * n + 1)))`. -/
def cayleyIndexEquiv (n m : ℕ) :
    Bool × (Fin m × Fin (3 * n + 1)) ≃ Fin (2 * (m * (3 * n + 1))) :=
  (Equiv.prodCongr boolEquivFin2' finProdFinEquiv).trans finProdFinEquiv

/-- Hermitian step operator `M_s` on `Bool × Fin m` for clock step `s ∈ {0, …, 3n}`:
`G_s` for `s < n`, `0` for `n ≤ s < 2n`, `-G_{3n - 1 - s}` for `2n ≤ s < 3n`, and `0` for
`s = 3n` (making the initial clock block `D_0 = I`). -/
def cayleyStepBlock {n m : ℕ} (X : BitString (n * m)) (s : Fin (3 * n + 1)) :
    Matrix (Bool × Fin m) (Bool × Fin m) ℂ :=
  if h1 : s.val < n then hermitianCirculantBlock (blockOf n m X ⟨s.val, h1⟩)
  else if h2 : s.val < 2 * n then 0
  else if h3 : s.val < 3 * n then
    -hermitianCirculantBlock (blockOf n m X ⟨3 * n - 1 - s.val, by omega⟩)
  else 0

/-- Every `cayleyStepBlock` is Hermitian. -/
theorem isHermitian_cayleyStepBlock {n m : ℕ} (X : BitString (n * m)) (s : Fin (3 * n + 1)) :
    (cayleyStepBlock X s).IsHermitian := by
  simp only [cayleyStepBlock]
  split_ifs
  · exact isHermitian_hermitianCirculantBlock _
  · exact Matrix.isHermitian_zero
  · exact (isHermitian_hermitianCirculantBlock _).neg
  · exact Matrix.isHermitian_zero

/-- Under `parityOrPromise n m X`, every `cayleyStepBlock` is a contraction `‖M_s v‖ ≤ ‖v‖`. -/
theorem norm_applyMat_cayleyStepBlock_le {n m : ℕ} {X : BitString (n * m)}
    (hX : parityOrPromise n m X) (s : Fin (3 * n + 1)) (v : EuclideanSpace ℂ (Bool × Fin m)) :
    ‖applyMat (cayleyStepBlock X s) v‖ ≤ ‖v‖ := by
  have hzero : applyMat (0 : Matrix (Bool × Fin m) (Bool × Fin m) ℂ) v = 0 := by
    ext p; simp [applyMat_ofLp]
  have hneg (M : Matrix (Bool × Fin m) (Bool × Fin m) ℂ) :
      applyMat (-M) v = -applyMat M v := by
    ext p; simp [applyMat_ofLp, Matrix.neg_mulVec]
  simp only [cayleyStepBlock]
  split_ifs
  · exact norm_applyMat_hermitianCirculantBlock_le (parityOrPromise_iff.mp hX _) v
  · rw [hzero, norm_zero]; exact norm_nonneg v
  · rw [hneg, norm_neg]
    exact norm_applyMat_hermitianCirculantBlock_le (parityOrPromise_iff.mp hX _) v
  · rw [hzero, norm_zero]; exact norm_nonneg v

/-- Predecessor clock step `(c - 1) mod (3n + 1)`. -/
def prevClock {n : ℕ} (c : Fin (3 * n + 1)) : Fin (3 * n + 1) :=
  finSubMod c ⟨1 % (3 * n + 1), Nat.mod_lt _ (by omega)⟩

/-- Successor clock step `(c + 1) mod (3n + 1)`. -/
def nextClock {n : ℕ} (c : Fin (3 * n + 1)) : Fin (3 * n + 1) :=
  finAddMod c ⟨1 % (3 * n + 1), Nat.mod_lt _ (by omega)⟩

/-- Value of `prevClock` at `0` for `n ≥ 1`. -/
theorem prevClock_zero {n : ℕ} (hn : 0 < n) :
    prevClock (⟨0, by omega⟩ : Fin (3 * n + 1)) = ⟨3 * n, by omega⟩ := by
  ext
  simp only [prevClock, finSubMod_val]
  have h1 : 1 % (3 * n + 1) = 1 := Nat.mod_eq_of_lt (by omega)
  simp only [h1, zero_add, Nat.mod_eq_of_lt (show 3 * n + 1 - 1 < 3 * n + 1 by omega)]
  omega

/-- Value of `prevClock c` when `c.val ≠ 0`. -/
theorem prevClock_of_ne_zero {n : ℕ} {c : Fin (3 * n + 1)} (hc : c.val ≠ 0) :
    prevClock c = ⟨c.val - 1, by omega⟩ := by
  ext
  simp only [prevClock, finSubMod_val]
  have h1 : 1 % (3 * n + 1) = 1 := Nat.mod_eq_of_lt (by omega)
  simp only [h1]
  have heq : c.val + (3 * n + 1 - 1) = (c.val - 1) + (3 * n + 1) := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `prevClock c ≠ c` for `n ≥ 1`. -/
theorem prevClock_ne_self {n : ℕ} (hn : 0 < n) (c : Fin (3 * n + 1)) : prevClock c ≠ c := by
  by_cases hc : c.val = 0
  · have hceq : c = ⟨0, by omega⟩ := Fin.ext hc
    rw [hceq, prevClock_zero hn]
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv; omega
  · rw [prevClock_of_ne_zero hc]
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv; omega

/-- Segment formulas for `cayleyStepBlock`. -/
theorem cayleyStepBlock_lt {n m : ℕ} (X : BitString (n * m)) {s : Fin (3 * n + 1)}
    (hs : s.val < n) :
    cayleyStepBlock X s = hermitianCirculantBlock (blockOf n m X ⟨s.val, hs⟩) := by
  simp [cayleyStepBlock, hs]

/-- Middle segment (`n ≤ s < 2n`) of `cayleyStepBlock` vanishes. -/
theorem cayleyStepBlock_mid {n m : ℕ} (X : BitString (n * m)) {s : Fin (3 * n + 1)}
    (h1 : ¬s.val < n) (h2 : s.val < 2 * n) :
    cayleyStepBlock X s = 0 := by
  simp [cayleyStepBlock, h1, h2]

/-- Reverse segment (`2n ≤ s < 3n`) of `cayleyStepBlock`. -/
theorem cayleyStepBlock_rev {n m : ℕ} (X : BitString (n * m)) {s : Fin (3 * n + 1)}
    (h1 : ¬s.val < n) (h2 : ¬s.val < 2 * n) (h3 : s.val < 3 * n) :
    cayleyStepBlock X s =
      -hermitianCirculantBlock (blockOf n m X ⟨3 * n - 1 - s.val, by omega⟩) := by
  simp [cayleyStepBlock, h1, h2, h3]

/-- Terminal clock step (`s = 3n`) of `cayleyStepBlock` vanishes. -/
theorem cayleyStepBlock_last {n m : ℕ} (X : BitString (n * m)) :
    cayleyStepBlock X ⟨3 * n, by omega⟩ = 0 := by
  simp [cayleyStepBlock, show ¬3 * n < n by omega, show ¬3 * n < 2 * n by omega]

/-- Every entry of `cayleyStepBlock` belongs to `{0, 1, -1}`. -/
theorem cayleyStepBlock_entry_values {n m : ℕ} (X : BitString (n * m)) (s : Fin (3 * n + 1))
    (p q : Bool × Fin m) :
    cayleyStepBlock X s p q = 0 ∨ cayleyStepBlock X s p q = 1 ∨ cayleyStepBlock X s p q = -1 := by
  rcases p with ⟨k, i⟩; rcases q with ⟨k', j⟩
  have hblk (x : BitString m) :
      hermitianCirculantBlock x (k, i) (k', j) = 0 ∨
        hermitianCirculantBlock x (k, i) (k', j) = 1 := by
    cases k <;> cases k' <;>
      simp only [hermitianCirculantBlock, Matrix.of_apply, circulantBlock_apply,
        conjTranspose_apply]
    · trivial
    · cases x (finSubMod j i) <;> simp
    · cases x (finSubMod i j) <;> simp
    · trivial
  simp only [cayleyStepBlock]
  split_ifs
  · rcases hblk _ with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
  · left; rfl
  · simp only [Matrix.neg_apply]
    rcases hblk _ with h0 | h1
    · exact Or.inl (by rw [h0, neg_zero])
    · exact Or.inr (Or.inr (by rw [h1]))
  · left; rfl

/-- Diagonal entries of `cayleyStepBlock` vanish. -/
theorem cayleyStepBlock_diag_zero {n m : ℕ} (X : BitString (n * m)) (s : Fin (3 * n + 1))
    (p : Bool × Fin m) : cayleyStepBlock X s p p = 0 := by
  rcases p with ⟨k, i⟩
  simp only [cayleyStepBlock]
  split_ifs <;> cases k <;> simp [hermitianCirculantBlock]

/-- Block-diagonal matrix `D` with clock-`c` block `I - i M_{prevClock c}` (`D_0 = I`). -/
def cayleyDMat {n m : ℕ} (X : BitString (n * m)) :
    Matrix (Bool × (Fin m × Fin (3 * n + 1))) (Bool × (Fin m × Fin (3 * n + 1))) ℂ :=
  Matrix.of fun (k, i, c) (k', j, c') =>
    if c = c' then
      (if (k, i) = (k', j) then (1 : ℂ) else 0) -
        Complex.I * cayleyStepBlock X (prevClock c) (k, i) (k', j)
    else 0

/-- Block-shift matrix `E` with `(nextClock s, s)` block `I + i M_s`. -/
def cayleyEMat {n m : ℕ} (X : BitString (n * m)) :
    Matrix (Bool × (Fin m × Fin (3 * n + 1))) (Bool × (Fin m × Fin (3 * n + 1))) ℂ :=
  Matrix.of fun (k, i, c) (k', j, c') =>
    if c' = prevClock c then
      (if (k, i) = (k', j) then (1 : ℂ) else 0) +
        Complex.I * cayleyStepBlock X (prevClock c) (k, i) (k', j)
    else 0

/-- Cayley-transform QLS system matrix `A = D - e^{-1/n} E` on `Bool × (Fin m × Fin (3n + 1))`. -/
noncomputable def cayleyAMat {n m : ℕ} (X : BitString (n * m)) :
    Matrix (Bool × (Fin m × Fin (3 * n + 1))) (Bool × (Fin m × Fin (3 * n + 1))) ℂ :=
  cayleyDMat X - ((Real.exp (-(1 / (n : ℝ))) : ℝ) : ℂ) • cayleyEMat X

/-- Reindexed Cayley-transform QLS matrix on `Fin (2 * (m * (3 * n + 1)))`. -/
noncomputable def cayleyAMatFin {n m : ℕ} (X : BitString (n * m)) :
    Matrix (Fin (2 * (m * (3 * n + 1)))) (Fin (2 * (m * (3 * n + 1)))) ℂ :=
  (cayleyAMat X).submatrix (cayleyIndexEquiv n m).symm (cayleyIndexEquiv n m).symm

/-- Clock-slice helper extracting the `Bool × Fin m` vector at clock `c`. -/
def clkSlice {n m : ℕ} (v : EuclideanSpace ℂ (Bool × (Fin m × Fin (3 * n + 1))))
    (c : Fin (3 * n + 1)) : EuclideanSpace ℂ (Bool × Fin m) :=
  WithLp.toLp 2 fun (k, i) => v.ofLp (k, i, c)

/-- Coordinate formula for `clkSlice`. -/
@[simp] theorem clkSlice_ofLp {n m : ℕ} (v : EuclideanSpace ℂ (Bool × (Fin m × Fin (3 * n + 1))))
    (c : Fin (3 * n + 1)) (k : Bool) (i : Fin m) :
    (clkSlice v c).ofLp (k, i) = v.ofLp (k, i, c) := by
  rw [clkSlice, WithLp.ofLp_toLp]

/-- Entrywise formula for `cayleyAMatFin`. -/
theorem cayleyAMatFin_apply {n m : ℕ} (X : BitString (n * m))
    (row col : Fin (2 * (m * (3 * n + 1)))) :
    let p := (cayleyIndexEquiv n m).symm row
    let q := (cayleyIndexEquiv n m).symm col
    let α : ℂ := ((Real.exp (-(1 / (n : ℝ))) : ℝ) : ℂ)
    cayleyAMatFin X row col =
      (if p.2.2 = q.2.2 then
        (if (p.1, p.2.1) = (q.1, q.2.1) then (1 : ℂ) else 0) -
          Complex.I * cayleyStepBlock X (prevClock p.2.2) (p.1, p.2.1) (q.1, q.2.1)
      else 0) -
      α * (if q.2.2 = prevClock p.2.2 then
        (if (p.1, p.2.1) = (q.1, q.2.1) then (1 : ℂ) else 0) +
          Complex.I * cayleyStepBlock X (prevClock p.2.2) (p.1, p.2.1) (q.1, q.2.1)
      else 0) := by
  simp only [cayleyAMatFin, Matrix.submatrix_apply, cayleyAMat, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, cayleyDMat, cayleyEMat, Matrix.of_apply]

/-- Clock-`c` slice of `cayleyAMat X` decomposes linearly into `D` and `E`. -/
theorem clkSlice_applyMat_A {n m : ℕ} (X : BitString (n * m))
    (v : EuclideanSpace ℂ (Bool × (Fin m × Fin (3 * n + 1)))) (c : Fin (3 * n + 1)) :
    clkSlice (applyMat (cayleyAMat X) v) c =
      clkSlice (applyMat (cayleyDMat X) v) c -
        ((Real.exp (-(1 / (n : ℝ))) : ℝ) : ℂ) • clkSlice (applyMat (cayleyEMat X) v) c := by
  ext ⟨k, i⟩
  simp [clkSlice_ofLp, cayleyAMat, applyMat_ofLp, Matrix.sub_mulVec, Matrix.smul_mulVec]

/-- Reindexing intertwines `applyMat (cayleyAMatFin X)` and `applyMat (cayleyAMat X)`. -/
theorem piLpCongrLeft_applyMat_cayleyAMatFin {n m : ℕ} (X : BitString (n * m))
    (v : EuclideanSpace ℂ (Fin (2 * (m * (3 * n + 1))))) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (cayleyIndexEquiv n m).symm
        (applyMat (cayleyAMatFin X) v) =
      applyMat (cayleyAMat X)
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (cayleyIndexEquiv n m).symm v) := by
  ext p
  simp only [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, Equiv.symm_symm,
    applyMat_ofLp, Matrix.mulVec, dotProduct, cayleyAMatFin, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp (cayleyIndexEquiv n m)]
  refine sum_congr rfl fun q _ => by simp

/-- Norm squared equals the sum of squared clock-slice norms. -/
theorem norm_sq_eq_sum_clkSlice {n m : ℕ}
    (v : EuclideanSpace ℂ (Bool × (Fin m × Fin (3 * n + 1)))) :
    ‖v‖ ^ 2 = ∑ c : Fin (3 * n + 1), ‖clkSlice v c‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have h1 : ∑ k : Bool, ∑ p : Fin m × Fin (3 * n + 1), ‖v.ofLp (k, p)‖ ^ 2 =
      ∑ c : Fin (3 * n + 1), ∑ k : Bool, ∑ i : Fin m, ‖v.ofLp (k, i, c)‖ ^ 2 := by
    conv_lhs => enter [2, k]; rw [Fintype.sum_prod_type, sum_comm]
    rw [sum_comm]
  rw [h1]
  refine sum_congr rfl fun c _ => ?_
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

/-- Clock-`c` slice of `D v` equals `(I - i M_{c-1}) v_c`. -/
theorem clkSlice_applyMat_D {n m : ℕ} (X : BitString (n * m))
    (v : EuclideanSpace ℂ (Bool × (Fin m × Fin (3 * n + 1)))) (c : Fin (3 * n + 1)) :
    clkSlice (applyMat (cayleyDMat X) v) c =
      clkSlice v c - Complex.I • applyMat (cayleyStepBlock X (prevClock c)) (clkSlice v c) := by
  ext ⟨k, i⟩
  simp only [clkSlice, WithLp.ofLp_toLp, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    applyMat_ofLp, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, cayleyDMat, Matrix.of_apply]
  -- Swap sums to isolate `c' = c`.
  have hswap : ∑ k' : Bool, ∑ i' : Fin m, ∑ c' : Fin (3 * n + 1),
        (if c = c' then (if (k, i) = (k', i') then (1 : ℂ) else 0) -
          Complex.I * cayleyStepBlock X (prevClock c) (k, i) (k', i') else 0) *
        v.ofLp (k', i', c') =
      ∑ k' : Bool, ∑ i' : Fin m,
        ((if (k, i) = (k', i') then (1 : ℂ) else 0) -
          Complex.I * cayleyStepBlock X (prevClock c) (k, i) (k', i')) *
        v.ofLp (k', i', c) := by
    refine sum_congr rfl fun k' _ => sum_congr rfl fun i' _ => ?_
    rw [sum_eq_single c]
    · simp
    · intro c' _ hc'; simp [hc'.symm]
    · intro h; exact absurd (mem_univ c) h
  rw [hswap]
  simp only [sub_mul, sum_sub_distrib, mul_sum]
  congr 1
  · rw [sum_eq_single k]
    · rw [sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [hi'.symm]
      · intro h; exact absurd (mem_univ i) h
    · intro k' _ hk'; exact sum_eq_zero fun i' _ => by simp [hk'.symm]
    · intro h; exact absurd (mem_univ k) h
  · refine sum_congr rfl fun k' _ => sum_congr rfl fun i' _ => by ring

/-- Clock-`c` slice of `E v` equals `(I + i M_{c-1}) v_{c-1}`. -/
theorem clkSlice_applyMat_E {n m : ℕ} (X : BitString (n * m))
    (v : EuclideanSpace ℂ (Bool × (Fin m × Fin (3 * n + 1)))) (c : Fin (3 * n + 1)) :
    clkSlice (applyMat (cayleyEMat X) v) c =
      clkSlice v (prevClock c) +
        Complex.I • applyMat (cayleyStepBlock X (prevClock c)) (clkSlice v (prevClock c)) := by
  ext ⟨k, i⟩
  simp only [clkSlice, WithLp.ofLp_toLp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    applyMat_ofLp, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, cayleyEMat, Matrix.of_apply]
  have hswap : ∑ k' : Bool, ∑ i' : Fin m, ∑ c' : Fin (3 * n + 1),
        (if c' = prevClock c then (if (k, i) = (k', i') then (1 : ℂ) else 0) +
          Complex.I * cayleyStepBlock X (prevClock c) (k, i) (k', i') else 0) *
        v.ofLp (k', i', c') =
      ∑ k' : Bool, ∑ i' : Fin m,
        ((if (k, i) = (k', i') then (1 : ℂ) else 0) +
          Complex.I * cayleyStepBlock X (prevClock c) (k, i) (k', i')) *
        v.ofLp (k', i', prevClock c) := by
    refine sum_congr rfl fun k' _ => sum_congr rfl fun i' _ => ?_
    rw [sum_eq_single (prevClock c)]
    · simp
    · intro c' _ hc'; simp [hc']
    · intro h; exact absurd (mem_univ _) h
  rw [hswap]
  simp only [add_mul, sum_add_distrib, mul_sum]
  congr 1
  · rw [sum_eq_single k]
    · rw [sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [hi'.symm]
      · intro h; exact absurd (mem_univ i) h
    · intro k' _ hk'; exact sum_eq_zero fun i' _ => by simp [hk'.symm]
    · intro h; exact absurd (mem_univ k) h
  · refine sum_congr rfl fun k' _ => sum_congr rfl fun i' _ => by ring

/-- **Invertibility and `κ(A) ≤ 6 n` condition-number bound** for `cayleyAMatFin`
(Section 4, line 460). -/
theorem cayleyAMatFin_invertible_and_cond {n m : ℕ} (hn : 0 < n) {X : BitString (n * m)}
    (hX : parityOrPromise n m X) :
    IsUnit (cayleyAMatFin X).det ∧ matrixConditionNumber (cayleyAMatFin X) ≤ 6 * (n : ℝ) := by
  let α : ℝ := Real.exp (-(1 / (n : ℝ)))
  have hα0 : 0 < α := Real.exp_pos _
  have hα1 : α < 1 := by
    rw [show α = Real.exp (-(1 / (n : ℝ))) by rfl, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (by positivity)
  -- Norm bounds for `cayleyDMat X` and `cayleyEMat X` on `Bool × (Fin m × Fin (3n+1))`.
  have hD_bounds (u : EuclideanSpace ℂ (Bool × (Fin m × Fin (3 * n + 1)))) :
      ‖u‖ ≤ ‖applyMat (cayleyDMat X) u‖ ∧
        ‖applyMat (cayleyDMat X) u‖ ≤ Real.sqrt 2 * ‖u‖ := by
    have hsq_lo : ‖u‖ ^ 2 ≤ ‖applyMat (cayleyDMat X) u‖ ^ 2 := by
      rw [norm_sq_eq_sum_clkSlice, norm_sq_eq_sum_clkSlice]
      refine sum_le_sum fun c _ => ?_
      rw [clkSlice_applyMat_D]
      have hsub := norm_sq_one_sub_I_mul_hermitian (isHermitian_cayleyStepBlock X (prevClock c))
        (-1) (clkSlice u c)
      have heq : clkSlice u c + ((-1 : ℝ) * Complex.I) •
          applyMat (cayleyStepBlock X (prevClock c)) (clkSlice u c) =
          clkSlice u c - Complex.I • applyMat (cayleyStepBlock X (prevClock c)) (clkSlice u c) := by
        simp [sub_eq_add_neg]
      rw [heq] at hsub
      nlinarith [sq_nonneg ‖applyMat (cayleyStepBlock X (prevClock c)) (clkSlice u c)‖]
    have hsq_hi : ‖applyMat (cayleyDMat X) u‖ ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), norm_sq_eq_sum_clkSlice, norm_sq_eq_sum_clkSlice,
        mul_sum]
      refine sum_le_sum fun c _ => ?_
      rw [clkSlice_applyMat_D]
      have hsub := norm_sq_one_sub_I_mul_hermitian (isHermitian_cayleyStepBlock X (prevClock c))
        (-1) (clkSlice u c)
      have heq : clkSlice u c + ((-1 : ℝ) * Complex.I) •
          applyMat (cayleyStepBlock X (prevClock c)) (clkSlice u c) =
          clkSlice u c - Complex.I • applyMat (cayleyStepBlock X (prevClock c)) (clkSlice u c) := by
        simp [sub_eq_add_neg]
      rw [heq] at hsub
      have hcon := pow_le_pow_left₀ (norm_nonneg _)
        (norm_applyMat_cayleyStepBlock_le hX (prevClock c) (clkSlice u c)) 2
      nlinarith
    exact ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_lo,
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_hi⟩
  -- `D` is invertible; define `W := D⁻¹ * E` and prove `‖W v‖ = ‖v‖` by Cayley unitarity!
  obtain ⟨hD_det, _⟩ := isUnit_det_and_l2_opNorm_inv_le zero_lt_one
    (fun u => by simpa using (hD_bounds u).1)
  let W := (cayleyDMat X)⁻¹ * cayleyEMat X
  have hW_iso (u : EuclideanSpace ℂ (Bool × (Fin m × Fin (3 * n + 1)))) :
      ‖applyMat W u‖ = ‖u‖ := by
    let w := applyMat W u
    have hDw : applyMat (cayleyDMat X) w = applyMat (cayleyEMat X) u := by
      rw [show w = applyMat W u by rfl, ← applyMat_mul]
      have hmul : cayleyDMat X * W = cayleyEMat X := by
        simp only [W, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hD_det, Matrix.one_mul]
      rw [hmul]
    have hsq : ‖w‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_sq_eq_sum_clkSlice, norm_sq_eq_sum_clkSlice]
      have hslice_eq (c : Fin (3 * n + 1)) : ‖clkSlice w c‖ = ‖clkSlice u (prevClock c)‖ := by
        have hc := congrArg (fun z => clkSlice z c) hDw
        rw [clkSlice_applyMat_D, clkSlice_applyMat_E] at hc
        exact cayley_norm_eq (isHermitian_cayleyStepBlock X (prevClock c)) hc
      simp_rw [hslice_eq]
      let eClk : Fin (3 * n + 1) ≃ Fin (3 * n + 1) :=
        { toFun := prevClock
          invFun := nextClock
          left_inv := fun c => finAddMod_finSubMod c _
          right_inv := fun c => finSubMod_finAddMod c _ }
      exact Fintype.sum_equiv eClk _ _ fun _ => rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  -- Factor `cayleyAMat X = cayleyDMat X * (1 - α • W)` and transfer across `cayleyIndexEquiv`.
  have hfac : cayleyAMat X = cayleyDMat X * (1 - (α : ℂ) • W) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, show cayleyDMat X * W = cayleyEMat X by
      simp only [W, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hD_det, Matrix.one_mul]]
    rfl
  let e := cayleyIndexEquiv n m
  let eIso : EuclideanSpace ℂ (Fin (2 * (m * (3 * n + 1)))) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Bool × (Fin m × Fin (3 * n + 1))) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm
  have happly_sub (v : EuclideanSpace ℂ (Fin (2 * (m * (3 * n + 1))))) :
      eIso (applyMat (cayleyAMatFin X) v) = applyMat (cayleyAMat X) (eIso v) :=
    piLpCongrLeft_applyMat_cayleyAMatFin X v
  have hnorm_upper (v : EuclideanSpace ℂ (Fin (2 * (m * (3 * n + 1))))) :
      ‖applyMat (cayleyAMatFin X) v‖ ≤ 2 * Real.sqrt 2 * ‖v‖ := by
    rw [← eIso.norm_map (applyMat (cayleyAMatFin X) v), happly_sub, hfac, applyMat_mul]
    have h1 := (hD_bounds (applyMat (1 - (α : ℂ) • W) (eIso v))).2
    have h2 : ‖applyMat (1 - (α : ℂ) • W) (eIso v)‖ ≤ 2 * ‖v‖ := by
      have hlin : applyMat (1 - (α : ℂ) • W) (eIso v) = eIso v - (α : ℂ) • applyMat W (eIso v) := by
        ext p; simp [applyMat_ofLp, Matrix.sub_mulVec, Matrix.smul_mulVec]
      rw [hlin]
      have htri := norm_sub_le (eIso v) ((α : ℂ) • applyMat W (eIso v))
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hα0.le, hW_iso, eIso.norm_map] at htri
      nlinarith [norm_nonneg v]
    nlinarith [Real.sqrt_nonneg 2]
  have hnorm_lower (v : EuclideanSpace ℂ (Fin (2 * (m * (3 * n + 1))))) :
      (1 - α) * ‖v‖ ≤ ‖applyMat (cayleyAMatFin X) v‖ := by
    rw [← eIso.norm_map (applyMat (cayleyAMatFin X) v), happly_sub, hfac, applyMat_mul]
    have h1 := (hD_bounds (applyMat (1 - (α : ℂ) • W) (eIso v))).1
    have hlin : applyMat (1 - (α : ℂ) • W) (eIso v) = eIso v - (α : ℂ) • applyMat W (eIso v) := by
      ext p; simp [applyMat_ofLp, Matrix.sub_mulVec, Matrix.smul_mulVec]
    rw [hlin] at h1 ⊢
    have htri := norm_sub_norm_le (eIso v) ((α : ℂ) • applyMat W (eIso v))
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hα0.le, hW_iso, eIso.norm_map] at htri
    linarith
  have hnormA : ‖cayleyAMatFin X‖ ≤ 2 * Real.sqrt 2 :=
    l2_opNorm_le_of_mulVec (by positivity) hnorm_upper
  obtain ⟨hdet, hnormInv⟩ := isUnit_det_and_l2_opNorm_inv_le (by linarith) hnorm_lower
  refine ⟨hdet, ?_⟩
  have hcond1 : matrixConditionNumber (cayleyAMatFin X) ≤ 2 * Real.sqrt 2 * (1 - α)⁻¹ :=
    matrixConditionNumber_le hnormA hnormInv
  -- Elementary bound: `1 - exp(-1/n) ≥ 1 / (n + 1)` and `2 √2 < 3`, so `κ ≤ 3(n + 1) ≤ 6 n`.
  have h1sub : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 - α := by
    have hexp := Real.add_one_le_exp (1 / (n : ℝ))
    have hle : α ≤ 1 / (1 + 1 / (n : ℝ)) := by
      rw [show α = Real.exp (-(1 / (n : ℝ))) by rfl, Real.exp_neg, one_div (1 + 1 / (n : ℝ))]
      have hden : (0 : ℝ) < 1 + 1 / (n : ℝ) := by positivity
      exact inv_anti₀ hden (by linarith)
    have hid : 1 - 1 / (1 + 1 / (n : ℝ)) = 1 / ((n : ℝ) + 1) := by
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn0, hn1]
      ring
    linarith
  have hinv : (1 - α)⁻¹ ≤ (n : ℝ) + 1 := by
    have h := inv_anti₀ (by positivity) h1sub
    simpa [one_div] using h
  have hsqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
    have hsq : (2 * Real.sqrt 2) ^ 2 ≤ 3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact (sq_le_sq₀ (by positivity) (by norm_num)).mp hsq
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hinv_nn : 0 ≤ (1 - α)⁻¹ := inv_nonneg.mpr (by linarith)
  have hprod : 2 * Real.sqrt 2 * (1 - α)⁻¹ ≤ 3 * ((n : ℝ) + 1) :=
    mul_le_mul hsqrt2 hinv hinv_nn (by norm_num)
  linarith

/-! ### Sparsity `2m + 2`, input-independent position oracle, and 1-bit dependence -/

/-- Input-independent `(2m + 2)`-sparse position oracle for `cayleyAMatFin`. -/
def cayleyPosOracle (n m : ℕ) :
    Fin (2 * (m * (3 * n + 1))) → Fin (2 * m + 2) → Fin (2 * (m * (3 * n + 1))) := fun row ν =>
  let p := (cayleyIndexEquiv n m).symm row
  let k := p.1
  let i := p.2.1
  let c := p.2.2
  if _h0 : ν.val = 0 then row
  else if _h1 : ν.val = 1 then cayleyIndexEquiv n m (k, i, prevClock c)
  else if _h2 : ν.val < m + 2 then
    cayleyIndexEquiv n m (!k, ⟨ν.val - 2, by omega⟩, c)
  else
    cayleyIndexEquiv n m (!k, ⟨ν.val - (m + 2), by omega⟩, prevClock c)

/-- `cayleyAMatFin X` is `(2m + 2)`-sparse with input-independent position oracle
`cayleyPosOracle n m`. -/
theorem cayleyAMatFin_sparse {n m : ℕ} (X : BitString (n * m)) :
    IsSparse (2 * m + 2) (cayleyAMatFin X) ∧
      IsSparsePosOracle (2 * m + 2) (cayleyAMatFin X) (cayleyPosOracle n m) := by
  have hpos : IsSparsePosOracle (2 * m + 2) (cayleyAMatFin X) (cayleyPosOracle n m) := by
    rw [isSparsePosOracle_iff]
    intro row col hne
    rcases hp : (cayleyIndexEquiv n m).symm row with ⟨k, i, c⟩
    rcases hq : (cayleyIndexEquiv n m).symm col with ⟨k', j, c'⟩
    have hrow_eq : cayleyIndexEquiv n m (k, i, c) = row := by
      rw [← hp, Equiv.apply_symm_apply]
    have hcol_eq : cayleyIndexEquiv n m (k', j, c') = col := by
      rw [← hq, Equiv.apply_symm_apply]
    have hclk : c' = c ∨ c' = prevClock c := by
      by_contra h
      push Not at h
      apply hne
      rw [cayleyAMatFin_apply]
      simp only [hp, hq, h.1.symm, h.2, ↓reduceIte, mul_zero, sub_self]
    have hblk_diag (s : Fin (3 * n + 1)) : cayleyStepBlock X s (k, i) (k, j) = 0 := by
      simp only [cayleyStepBlock]
      split_ifs <;> cases k <;> simp [hermitianCirculantBlock]
    rcases hclk with hc_eq | hc_prev
    · by_cases hk : k' = k
      · have hij : i = j := by
          by_contra hne_ij
          apply hne
          have hpair : (k, i) ≠ (k', j) := fun h => hne_ij (Prod.mk.inj h).2
          have hstep0 : cayleyStepBlock X (prevClock c) (k, i) (k', j) = 0 := by
            subst hk; exact hblk_diag _
          rw [cayleyAMatFin_apply]
          simp [hp, hq, hpair, hstep0]
        refine ⟨⟨0, by omega⟩, ?_⟩
        simp only [cayleyPosOracle, ↓reduceDIte]
        rw [← hrow_eq, ← hcol_eq, hk, hij, hc_eq]
      · have hk' : k' = !k := by cases k <;> cases k' <;> simp_all
        refine ⟨⟨j.val + 2, by omega⟩, ?_⟩
        simp only [cayleyPosOracle, hp, show j.val + 2 ≠ 0 by omega, show j.val + 2 ≠ 1 by omega,
          show j.val + 2 < m + 2 by omega, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
        rw [← hk', ← hc_eq, hcol_eq]
    · by_cases hk : k' = k
      · have hij : i = j := by
          by_contra hne_ij
          apply hne
          have hpair : (k, i) ≠ (k', j) := fun h => hne_ij (Prod.mk.inj h).2
          have hstep0 : cayleyStepBlock X (prevClock c) (k, i) (k', j) = 0 := by
            subst hk; exact hblk_diag _
          rw [cayleyAMatFin_apply]
          simp [hp, hq, hpair, hstep0]
        refine ⟨⟨1, by omega⟩, ?_⟩
        simp only [cayleyPosOracle, hp, show (1 : ℕ) ≠ 0 by omega, ↓reduceDIte]
        rw [← hk, hij, ← hc_prev, hcol_eq]
      · have hk' : k' = !k := by cases k <;> cases k' <;> simp_all
        refine ⟨⟨j.val + m + 2, by omega⟩, ?_⟩
        simp only [cayleyPosOracle, hp, show j.val + m + 2 ≠ 0 by omega,
          show j.val + m + 2 ≠ 1 by omega, show ¬j.val + m + 2 < m + 2 by omega, ↓reduceDIte]
        have hsub : j.val + m + 2 - (m + 2) = j.val := by omega
        simp only [hsub, Fin.eta]
        rw [← hk', ← hc_prev, hcol_eq]
  refine ⟨isSparse_iff_card.mpr ⟨fun row => ?_, fun col => ?_⟩, hpos⟩
  · have hsub : (univ.filter fun col => cayleyAMatFin X row col ≠ 0) ⊆
        (univ : Finset (Fin (2 * m + 2))).image (cayleyPosOracle n m row) := fun col hcol => by
      obtain ⟨ν, hν⟩ := isSparsePosOracle_iff.mp hpos row col (mem_filter.mp hcol).2
      exact mem_image.mpr ⟨ν, mem_univ ν, hν⟩
    exact (card_le_card hsub).trans
      (Finset.card_image_le.trans (by simp only [card_univ, Fintype.card_fin, le_refl]))
  · -- Column sparsity: enumerate the at most `2m + 2` possible rows for a fixed column `col`.
    let q := (cayleyIndexEquiv n m).symm col
    let colPos (ν : Fin (2 * m + 2)) : Fin (2 * (m * (3 * n + 1))) :=
      if _h0 : ν.val = 0 then col
      else if _h1 : ν.val = 1 then cayleyIndexEquiv n m (q.1, q.2.1, nextClock q.2.2)
      else if _h2 : ν.val < m + 2 then
        cayleyIndexEquiv n m (!q.1, ⟨ν.val - 2, by omega⟩, q.2.2)
      else
        cayleyIndexEquiv n m (!q.1, ⟨ν.val - (m + 2), by omega⟩, nextClock q.2.2)
    have hsub : (univ.filter fun row => cayleyAMatFin X row col ≠ 0) ⊆
        (univ : Finset (Fin (2 * m + 2))).image colPos := fun row hrow => by
      have hne : cayleyAMatFin X row col ≠ 0 := (mem_filter.mp hrow).2
      rcases hp : (cayleyIndexEquiv n m).symm row with ⟨k, i, c⟩
      rcases hq : (cayleyIndexEquiv n m).symm col with ⟨k', j, c'⟩
      have hrow_eq : cayleyIndexEquiv n m (k, i, c) = row := by
        rw [← hp, Equiv.apply_symm_apply]
      have hcol_eq : cayleyIndexEquiv n m (k', j, c') = col := by
        rw [← hq, Equiv.apply_symm_apply]
      have hclk : c = c' ∨ c = nextClock c' := by
        by_contra h
        push Not at h
        apply hne
        have hne1 : c ≠ c' := h.1
        have hne2 : c' ≠ prevClock c := fun hc => h.2 (by
          rw [hc]; simp only [nextClock, prevClock]; exact (finAddMod_finSubMod c _).symm)
        rw [cayleyAMatFin_apply]
        simp only [hp, hq, hne1, hne2, ↓reduceIte, mul_zero, sub_self]
      have hblk_diag (s : Fin (3 * n + 1)) : cayleyStepBlock X s (k, i) (k, j) = 0 := by
        simp only [cayleyStepBlock]
        split_ifs <;> cases k <;> simp [hermitianCirculantBlock]
      refine mem_image.mpr ?_
      rcases hclk with hc_eq | hc_next
      · by_cases hk : k = k'
        · have hij : i = j := by
            by_contra hne_ij
            apply hne
            have hpair : (k, i) ≠ (k', j) := fun h => hne_ij (Prod.mk.inj h).2
            have hstep0 : cayleyStepBlock X (prevClock c) (k, i) (k', j) = 0 := by
              subst hk; exact hblk_diag _
            rw [cayleyAMatFin_apply]
            simp [hp, hq, hpair, hstep0]
          refine ⟨⟨0, by omega⟩, mem_univ _, ?_⟩
          simp only [colPos, ↓reduceDIte]
          rw [← hcol_eq, ← hrow_eq, hk, hij, hc_eq]
        · have hk' : k = !k' := by cases k <;> cases k' <;> simp_all
          refine ⟨⟨i.val + 2, by omega⟩, mem_univ _, ?_⟩
          simp only [colPos, q, hq, show i.val + 2 ≠ 0 by omega, show i.val + 2 ≠ 1 by omega,
            show i.val + 2 < m + 2 by omega, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
          rw [← hk', ← hc_eq, hrow_eq]
      · by_cases hk : k = k'
        · have hij : i = j := by
            by_contra hne_ij
            apply hne
            have hpair : (k, i) ≠ (k', j) := fun h => hne_ij (Prod.mk.inj h).2
            have hstep0 : cayleyStepBlock X (prevClock c) (k, i) (k', j) = 0 := by
              subst hk; exact hblk_diag _
            rw [cayleyAMatFin_apply]
            simp [hp, hq, hpair, hstep0]
          refine ⟨⟨1, by omega⟩, mem_univ _, ?_⟩
          simp only [colPos, q, hq, show (1 : ℕ) ≠ 0 by omega, ↓reduceDIte]
          rw [← hk, ← hij, ← hc_next, hrow_eq]
        · have hk' : k = !k' := by cases k <;> cases k' <;> simp_all
          refine ⟨⟨i.val + m + 2, by omega⟩, mem_univ _, ?_⟩
          simp only [colPos, q, hq, show i.val + m + 2 ≠ 0 by omega,
            show i.val + m + 2 ≠ 1 by omega, show ¬i.val + m + 2 < m + 2 by omega, ↓reduceDIte]
          have hsub' : i.val + m + 2 - (m + 2) = i.val := by omega
          simp only [hsub', Fin.eta]
          rw [← hk', ← hc_next, hrow_eq]
    exact (card_le_card hsub).trans
      (Finset.card_image_le.trans (by simp only [card_univ, Fintype.card_fin, le_refl]))

/-- Every encoded entry of `cayleyAMatFin X` depends on at most one bit of `X`. -/
theorem cayleyAMatFin_oneBitDependent {n m b : ℕ} (hn : 0 < n) (enc : ℂ → BitString b) :
    ∃ (idx : Fin (2 * (m * (3 * n + 1))) → Fin (2 * (m * (3 * n + 1))) → Fin (n * m))
      (v₀ v₁ : Fin (2 * (m * (3 * n + 1))) → Fin (2 * (m * (3 * n + 1))) → BitString b),
      ∀ (X : BitString (n * m)) (row col : Fin (2 * (m * (3 * n + 1)))),
        enc (cayleyAMatFin X row col) = if X (idx row col) then v₁ row col else v₀ row col := by
  let e := cayleyIndexEquiv n m
  let α : ℂ := ((Real.exp (-(1 / (n : ℝ))) : ℝ) : ℂ)
  let blkIdx (s : Fin (3 * n + 1)) : Fin n :=
    if h1 : s.val < n then ⟨s.val, h1⟩
    else if _h2 : s.val < 2 * n then ⟨0, hn⟩
    else if _h3 : s.val < 3 * n then ⟨3 * n - 1 - s.val, by omega⟩
    else ⟨0, hn⟩
  let blkSign (s : Fin (3 * n + 1)) : ℂ :=
    if s.val < n then 1
    else if s.val < 2 * n then 0
    else if s.val < 3 * n then -1
    else 0
  let bitIdx (row col : Fin (2 * (m * (3 * n + 1)))) : Fin (n * m) :=
    let p := e.symm row
    let q := e.symm col
    let t := blkIdx (prevClock p.2.2)
    let r : Fin m := if p.1 then finSubMod p.2.1 q.2.1 else finSubMod q.2.1 p.2.1
    finProdFinEquiv (t, r)
  let stepEntry (p q : Bool × (Fin m × Fin (3 * n + 1))) (bit : Bool) : ℂ :=
    let s := prevClock p.2.2
    let raw : ℂ :=
      match p.1, q.1 with
      | false, true => if bit then 1 else 0
      | true, false => if bit then 1 else 0
      | _, _ => 0
    blkSign s * raw
  let matEntry (row col : Fin (2 * (m * (3 * n + 1)))) (bit : Bool) : ℂ :=
    let p := e.symm row
    let q := e.symm col
    let dVal : ℂ := if p.2.2 = q.2.2 then
      (if (p.1, p.2.1) = (q.1, q.2.1) then 1 else 0) - Complex.I * stepEntry p q bit else 0
    let eVal : ℂ := if q.2.2 = prevClock p.2.2 then
      (if (p.1, p.2.1) = (q.1, q.2.1) then 1 else 0) + Complex.I * stepEntry p q bit else 0
    dVal - α * eVal
  refine ⟨bitIdx, fun r c => enc (matEntry r c false), fun r c => enc (matEntry r c true),
    fun X row col => ?_⟩
  have hstar (bit : Bool) : star (if bit then (1 : ℂ) else 0) = if bit then 1 else 0 := by
    cases bit <;> simp
  have hstep_eq : cayleyStepBlock X (prevClock (e.symm row).2.2)
      ((e.symm row).1, (e.symm row).2.1) ((e.symm col).1, (e.symm col).2.1) =
      stepEntry (e.symm row) (e.symm col) (X (bitIdx row col)) := by
    rcases hp : e.symm row with ⟨k, i, c⟩
    rcases hq : e.symm col with ⟨k', j, c'⟩
    dsimp only [stepEntry, blkSign, blkIdx, bitIdx]
    simp only [hp, hq]
    by_cases h1 : (prevClock c).val < n
    · rw [cayleyStepBlock_lt X h1]
      simp only [h1, ↓reduceDIte, ↓reduceIte, one_mul]
      cases k <;> cases k' <;>
        simp [hermitianCirculantBlock, circulantBlock_apply, conjTranspose_apply, blockOf_apply,
          hstar]
    · by_cases h2 : (prevClock c).val < 2 * n
      · rw [cayleyStepBlock_mid X h1 h2]
        simp [h1, h2]
      · by_cases h3 : (prevClock c).val < 3 * n
        · rw [cayleyStepBlock_rev X h1 h2 h3]
          simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte, neg_mul, one_mul, Matrix.neg_apply]
          cases k <;> cases k' <;>
            simp [hermitianCirculantBlock, circulantBlock_apply, conjTranspose_apply,
              blockOf_apply, hstar]
        · simp [cayleyStepBlock, h1, h2, h3]
  have hmat_eq : cayleyAMatFin X row col = matEntry row col (X (bitIdx row col)) := by
    rw [cayleyAMatFin_apply]
    dsimp only [matEntry, e, α] at hstep_eq ⊢
    rw [hstep_eq]
  rw [hmat_eq]
  cases X (bitIdx row col) <;> rfl


end Papers.arxiv_2601_16697
