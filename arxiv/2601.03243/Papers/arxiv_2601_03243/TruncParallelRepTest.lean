module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, Kewen Wu,
   "$\mathsf{QAC}^0$ Contains $\mathsf{TC}^0$ (with Many Copies of the Input)",
   arXiv:2601.03243, https://arxiv.org/abs/2601.03243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03243.CopyCompose
public import Papers.arxiv_2601_03243.WStateTest
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel $W$-Test on $|\phi_x\rangle$ (Truncated Parallel Repetition, Part 1)

Defines the phase-weighted $|W_x\rangle$ state, column-major matrix encoding $A_a$, target state
$|\phi_x\rangle = |x\rangle \otimes |W_x\rangle^{\otimes m}$, truncated parity, and state
$|\rho_x\rangle$, and proves Claim `clm:thm:parallel_rep_trunc_1` of `arXiv:2601.03243` (§C.1).

## Main definitions

* `Papers.arxiv_2601_03243.wStatePhase`: phased `W` state `|W_x⟩`.
* `Papers.arxiv_2601_03243.matOfSeq`: `n × m` indicator matrix `A_a`.
* `Papers.arxiv_2601_03243.wPhaseTensor`: `m`-fold tensor product `|W_x⟩^{⊗ m}`.
* `Papers.arxiv_2601_03243.phiState`: target state `|φ_x⟩ = |x⟩ ⊗ |W_x⟩^{⊗ m}`.
* `Papers.arxiv_2601_03243.truncParity`: truncated parity `f(y) = Parity(y) · 1_{|y| ≤ t}`.
* `Papers.arxiv_2601_03243.rhoState`: truncated approximation `|ρ_x⟩`.

## Main results

* `Papers.arxiv_2601_03243.parallel_w_test_of_prep`: exact `(1 - ((n - 2|x|)/n)^2)^m` test.
* `Papers.arxiv_2601_03243.clm_parallel_rep_trunc_1`: Claim `clm:thm:parallel_rep_trunc_1`.
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.Quantum Cslib.BitString Finset

/-! ### Phase-Weighted $|W_x\rangle$, Matrix Encoding $A_a$, and Truncated State $|\rho_x\rangle$ -/

/-- The phased `n`-qubit $|W_x\rangle$ state:
`(|W_x⟩) = (1 / √n) ∑_{i : Fin n} (-1)^{x_i} |e_i⟩`. -/
@[expose] noncomputable def wStatePhase {n : ℕ} (x : BitString n) : Qubits n :=
  ((Real.sqrt (n : ℝ) : ℂ)⁻¹) •
    ∑ i : Fin n, (if x i then (-1 : ℂ) else 1) • ket (basisVec i)

/-- The `n × m` binary matrix `A_a ∈ {0, 1}^{m * n}` whose `j`-th column is the basis vector
`e_{a j}` (`arXiv:2601.03243`, §C.1). -/
@[expose] def matOfSeq {n m : ℕ} (a : Fin m → Fin n) : BitString (m * n) :=
  fun q => basisVec (a (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2

/-- The `i`-th row of an `m * n`-bit matrix (encoded column-major via `finProdFinEquiv`). -/
@[expose] def matRow {n m : ℕ} (z : BitString (m * n)) (i : Fin n) : BitString m :=
  fun j => z (finProdFinEquiv (j, i))

/-- The `j`-th column of an `m * n`-bit matrix (encoded column-major via `finProdFinEquiv`). -/
@[expose] def matCol {n m : ℕ} (z : BitString (m * n)) (j : Fin m) : BitString n :=
  fun i => z (finProdFinEquiv (j, i))

/-- The `m`-fold tensor power `|W_x⟩^{⊗ m}` represented on `m * n` qubits via `matOfSeq`. -/
@[expose] noncomputable def wPhaseTensor {n : ℕ} (m : ℕ) (x : BitString n) : Qubits (m * n) :=
  ((Real.sqrt ((n : ℝ) ^ m) : ℂ)⁻¹) •
    ∑ a : Fin m → Fin n, (∏ j : Fin m, if x (a j) then (-1 : ℂ) else 1) • ket (matOfSeq a)

/-- The target state `|φ_x⟩ = |x⟩ ⊗ |W_x⟩^{⊗ m}` (`arXiv:2601.03243`, Equation (16)). -/
@[expose] noncomputable def phiState {n : ℕ} (m : ℕ) (x : BitString n) : Qubits (n + m * n) :=
  tensorState (ket x) (wPhaseTensor m x)

/-- Truncated parity function `f(y) = Parity(y)` when `|y| ≤ t` and `false` otherwise. -/
@[expose] def truncParity (t m : ℕ) (y : BitString m) : Bool :=
  decide (weight y ≤ t) && Cslib.parity m y

/-- The truncated approximation `|ρ_x⟩` of `|W_x⟩^{⊗ m}` (`arXiv:2601.03243`, Equation (18)). -/
@[expose] noncomputable def rhoState {n : ℕ} (t m : ℕ) (x : BitString n) : Qubits (m * n) :=
  ((Real.sqrt ((n : ℝ) ^ m) : ℂ)⁻¹) •
    ∑ a : Fin m → Fin n,
      (∏ i : Fin n, if x i && truncParity t m (matRow (matOfSeq a) i) then (-1 : ℂ) else 1) •
        ket (matOfSeq a)

theorem wStatePhase_eq_smul_sum {n : ℕ} (x : BitString n) :
    wStatePhase x = ((Real.sqrt (n : ℝ) : ℂ)⁻¹) •
      ∑ i : Fin n, (if x i then (-1 : ℂ) else 1) • ket (basisVec i) :=
  rfl

theorem matCol_apply {n m : ℕ} (z : BitString (m * n)) (j : Fin m) (i : Fin n) :
    matCol z j i = z (finProdFinEquiv (j, i)) :=
  rfl

theorem wPhaseTensor_eq_smul_sum {n : ℕ} (m : ℕ) (x : BitString n) :
    wPhaseTensor m x = ((Real.sqrt ((n : ℝ) ^ m) : ℂ)⁻¹) •
      ∑ a : Fin m → Fin n,
        (∏ j : Fin m, if x (a j) then (-1 : ℂ) else 1) • ket (matOfSeq a) :=
  rfl

theorem phiState_eq_tensorState {n : ℕ} (m : ℕ) (x : BitString n) :
    phiState m x = tensorState (ket x) (wPhaseTensor m x) :=
  rfl

theorem truncParity_eq_and (t m : ℕ) (y : BitString m) :
    truncParity t m y = (decide (weight y ≤ t) && Cslib.parity m y) :=
  rfl

theorem rhoState_eq_smul_sum {n : ℕ} (t m : ℕ) (x : BitString n) :
    rhoState t m x = ((Real.sqrt ((n : ℝ) ^ m) : ℂ)⁻¹) •
      ∑ a : Fin m → Fin n,
        (∏ i : Fin n,
          if x i && truncParity t m (matRow (matOfSeq a) i) then (-1 : ℂ) else 1) •
          ket (matOfSeq a) :=
  rfl

/-- Linear index arithmetic bound `a * d + c < b * d` for `a < b` and `c < d`. -/
theorem tpr_mul_add_lt {a b c d : ℕ} (hab : a < b) (hcd : c < d) : a * d + c < b * d := by
  have h1 := Nat.mul_le_mul_right d (show a + 1 ≤ b by omega)
  rw [add_mul, one_mul] at h1; omega

/-- Entry `(j, i)` of `matOfSeq a` is `true` iff `a j = i`. -/
theorem matOfSeq_apply {n m : ℕ} (a : Fin m → Fin n) (j : Fin m) (i : Fin n) :
    matOfSeq a (finProdFinEquiv (j, i)) = decide (a j = i) := by
  simp [matOfSeq, Equiv.symm_apply_apply, basisVec_apply, eq_comm]

/-- Entry `j` of row `i` of `matOfSeq a` is `decide (a j = i)`. -/
theorem matRow_matOfSeq {n m : ℕ} (a : Fin m → Fin n) (i : Fin n) (j : Fin m) :
    matRow (matOfSeq a) i j = decide (a j = i) :=
  matOfSeq_apply a j i

/-- Column `j` of `matOfSeq a` is the basis vector `basisVec (a j)`. -/
theorem matCol_matOfSeq {n m : ℕ} (a : Fin m → Fin n) (j : Fin m) :
    matCol (matOfSeq a) j = basisVec (a j) := by
  funext i; simp [matCol, matOfSeq, Equiv.symm_apply_apply]

/-- The matrix encoding `matOfSeq` is injective on column index sequences `a : Fin m → Fin n`. -/
theorem matOfSeq_injective {n m : ℕ} : Function.Injective (matOfSeq (n := n) (m := m)) := by
  intro a₁ a₂ h
  funext j
  have hv := congrFun h (finProdFinEquiv (j, a₁ j))
  rw [matOfSeq_apply, matOfSeq_apply] at hv
  exact (by simpa using hv : a₂ j = a₁ j).symm

/-- Hamming weight of row `i` of `matOfSeq a` equals the multiplicity of `i` in `a`. -/
theorem weight_matRow_matOfSeq {n m : ℕ} (a : Fin m → Fin n) (i : Fin n) :
    weight (matRow (matOfSeq a) i) = #(Finset.univ.filter fun j : Fin m => a j = i) := by
  simp only [weight, matRow_matOfSeq, decide_eq_true_eq]

/-- Parity of a bit string equals `decide (Odd (weight y))`. -/
theorem parity_eq_odd_weight {m : ℕ} (y : BitString m) :
    Cslib.parity m y = decide (Odd (weight y)) := by
  have hgen : ∀ S : Finset (Fin m),
      Cslib.parityOn S y = decide (Odd #(S.filter fun j => y j = true)) := by
    intro S
    induction S using Finset.induction with
    | empty => simp [Cslib.parityOn_empty]
    | @insert a S ha ih =>
      rw [Cslib.parityOn_insert ha, ih, Finset.filter_insert]
      cases hya : y a with
      | false => simp
      | true =>
        have hnot : a ∉ S.filter fun j => y j = true := fun h => ha (Finset.mem_filter.mp h).1
        simp only [↓reduceIte, Finset.card_insert_of_notMem hnot, Bool.true_xor]
        by_cases hodd : Odd #(S.filter fun j => y j = true)
        · have hev : ¬Odd (#(S.filter fun j => y j = true) + 1) := by
            obtain ⟨k, hk⟩ := hodd; rw [Nat.not_odd_iff_even]; exact ⟨k + 1, by omega⟩
          simp [hodd, hev]
        · have hodd' : Odd (#(S.filter fun j => y j = true) + 1) := by
            rw [Nat.not_odd_iff_even] at hodd; obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
          simp [hodd, hodd']
  exact hgen Finset.univ

/-- Regroups the column phase product `∏_j (-1)^{x_{a_j}}` into the row parity product
`∏_i (-1)^{x_i · Parity(row_i(A_a))}`. -/
theorem prod_phase_eq_prod_rows {n m : ℕ} (x : BitString n) (a : Fin m → Fin n) :
    (∏ j : Fin m, if x (a j) then (-1 : ℂ) else 1) =
      ∏ i : Fin n, if x i && Cslib.parity m (matRow (matOfSeq a) i) then (-1 : ℂ) else 1 := by
  have hpart : (Finset.univ : Finset (Fin m)) =
      Finset.univ.biUnion (fun i : Fin n => Finset.univ.filter fun j : Fin m => a j = i) := by
    ext j; simp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n))
      (fun i => Finset.univ.filter fun j : Fin m => a j = i) := by
    intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro j h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  conv_lhs => rw [hpart, Finset.prod_biUnion hdisj]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hconst : (∏ j ∈ Finset.univ.filter (fun j : Fin m => a j = i),
      if x (a j) then (-1 : ℂ) else 1) =
      (if x i then (-1 : ℂ) else 1) ^ #(Finset.univ.filter fun j : Fin m => a j = i) := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  rw [hconst, ← weight_matRow_matOfSeq a i, parity_eq_odd_weight]
  cases x i with
  | false => simp
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    by_cases hodd : Odd (weight (matRow (matOfSeq a) i))
    · simp [hodd, hodd.neg_one_pow]
    · have hev : Even (weight (matRow (matOfSeq a) i)) := Nat.not_odd_iff_even.mp hodd
      simp [hodd, hev.neg_one_pow]

private lemma wStatePhase_apply {n : ℕ} (x : BitString n) (u : BitString n) :
    (wStatePhase x).ofLp u =
      if h : ∃ i : Fin n, u = basisVec i then
        ((Real.sqrt (n : ℝ) : ℂ)⁻¹) * (if x h.choose then (-1 : ℂ) else 1)
      else 0 := by
  dsimp only [wStatePhase]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    ket_apply]
  by_cases h : ∃ i : Fin n, u = basisVec i
  · obtain ⟨i₀, rfl⟩ := h
    have hch : (⟨i₀, rfl⟩ : ∃ i : Fin n, basisVec i₀ = basisVec i).choose = i₀ := by
      have hs := (⟨i₀, rfl⟩ : ∃ i : Fin n, basisVec i₀ = basisVec i).choose_spec
      have : i₀ = (⟨i₀, rfl⟩ : ∃ i : Fin n, basisVec i₀ = basisVec i).choose := by
        simpa [basisVec_apply] using congrFun hs i₀
      exact this.symm
    rw [dite_eq_left ⟨i₀, rfl⟩, hch, Finset.sum_eq_single i₀]
    · simp
    · intro j _ hji
      have hne : basisVec i₀ ≠ basisVec j := fun heq => by
        have : i₀ = j := by simpa [basisVec_apply] using congrFun heq i₀
        exact hji this.symm
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right h]
    have h0 : ∑ i : Fin n, (if x i = true then (-1 : ℂ) else 1) *
        (if u = basisVec i then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [show u ≠ basisVec i from fun heq => h ⟨i, heq⟩]
    rw [h0, mul_zero]

/-- Basis amplitude of `wPhaseTensor m x` factors as the product of `wStatePhase x` over columns. -/
theorem wPhaseTensor_apply {n m : ℕ} (x : BitString n) (z : BitString (m * n)) :
    (wPhaseTensor m x).ofLp z = ∏ j : Fin m, (wStatePhase x).ofLp (matCol z j) := by
  have hsqrt_pow : ((Real.sqrt ((n : ℝ) ^ m) : ℂ)⁻¹) =
      ∏ _j : Fin m, ((Real.sqrt (n : ℝ) : ℂ)⁻¹) := by
    have hrt : ∀ k : ℕ, Real.sqrt ((n : ℝ) ^ k) = (Real.sqrt (n : ℝ)) ^ k := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg n) k), ih]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hrt m, Complex.ofReal_pow, inv_pow]
  by_cases hmem : ∃ a : Fin m → Fin n, z = matOfSeq a
  · obtain ⟨a, rfl⟩ := hmem
    dsimp only [wPhaseTensor]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      ket_apply]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, mul_one, hsqrt_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [matCol_matOfSeq, wStatePhase_apply, dite_eq_left ⟨a j, rfl⟩]
      have hch : (⟨a j, rfl⟩ : ∃ i : Fin n, basisVec (a j) = basisVec i).choose = a j := by
        have hs := (⟨a j, rfl⟩ : ∃ i : Fin n, basisVec (a j) = basisVec i).choose_spec
        have : a j = (⟨a j, rfl⟩ : ∃ i : Fin n, basisVec (a j) = basisVec i).choose := by
          simpa [basisVec_apply] using congrFun hs (a j)
        exact this.symm
      rw [hch]
    · intro b _ hba
      have hne : matOfSeq a ≠ matOfSeq b := fun h => hba (matOfSeq_injective h).symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hlhs : (wPhaseTensor m x).ofLp z = 0 := by
      dsimp only [wPhaseTensor]
      simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        ket_apply]
      have h0 : ∑ a : Fin m → Fin n, (∏ j : Fin m, if x (a j) = true then (-1 : ℂ) else 1) *
          (if z = matOfSeq a then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => by simp [show z ≠ matOfSeq a from fun h => hmem ⟨a, h⟩]
      rw [h0, mul_zero]
    rw [hlhs]
    symm
    have hex : ∃ j : Fin m, ¬∃ i : Fin n, matCol z j = basisVec i := by
      by_contra hall; push Not at hall
      apply hmem
      refine ⟨fun j => (hall j).choose, funext fun q => ?_⟩
      let j := (finProdFinEquiv.symm q).1
      let i := (finProdFinEquiv.symm q).2
      have hq : q = finProdFinEquiv (j, i) := (Equiv.apply_symm_apply _ q).symm
      rw [hq]
      change (matCol z j) i = matOfSeq (fun j => (hall j).choose) (finProdFinEquiv (j, i))
      rw [(hall j).choose_spec, matOfSeq_apply, basisVec_apply]
      exact decide_eq_decide.mpr eq_comm
    obtain ⟨j₀, hj₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [wStatePhase_apply, dite_eq_right hj₀]

private lemma norm_wStatePhase {n : ℕ} (hn : 1 ≤ n) (x : BitString n) : ‖wStatePhase x‖ = 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : ‖wStatePhase x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hval : ∀ u : Fin n → Bool,
        ‖(wStatePhase x).ofLp u‖ ^ 2 = if ∃ i : Fin n, u = basisVec i then (n : ℝ)⁻¹ else 0 := by
      intro u
      rw [wStatePhase_apply]
      by_cases h : ∃ i : Fin n, u = basisVec i
      · rw [dite_eq_left h, ite_eq_left h, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have hpm : ‖if x h.choose = true then (-1 : ℂ) else 1‖ = 1 := by cases x h.choose <;> simp
        rw [hpm, mul_one, inv_pow, Real.sq_sqrt hn_pos.le]
      · simp [h]
    simp_rw [hval]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    have hcard : #(Finset.univ.filter fun u : Fin n → Bool => ∃ i : Fin n, u = basisVec i) = n := by
      refine (Finset.card_bij (fun u hu => (Finset.mem_filter.mp hu).2.choose)
        (fun _ _ => Finset.mem_univ _)
        (fun u₁ hu₁ u₂ hu₂ h => by
          rw [(Finset.mem_filter.mp hu₁).2.choose_spec,
            (Finset.mem_filter.mp hu₂).2.choose_spec, h])
        (fun i _ => by
          have hmem : basisVec i ∈ Finset.univ.filter (fun u : Fin n → Bool =>
              ∃ j : Fin n, u = basisVec j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, rfl⟩⟩
          refine ⟨basisVec i, hmem, ?_⟩
          have hs := (Finset.mem_filter.mp hmem).2.choose_spec
          have : i = (Finset.mem_filter.mp hmem).2.choose := by
            simpa [basisVec_apply] using congrFun hs i
          exact this.symm)).trans
        (Fintype.card_fin n)
    rw [hcard]
    exact mul_inv_cancel₀ hn_pos.ne'
  nlinarith [norm_nonneg (wStatePhase x)]

private lemma norm_sum_matOfSeq {n m : ℕ} (hn : 1 ≤ n) (sgn : (Fin m → Fin n) → ℂ)
    (hsgn : ∀ a, ‖sgn a‖ = 1) :
    ‖(((Real.sqrt ((n : ℝ) ^ m) : ℂ)⁻¹) •
      ∑ a : Fin m → Fin n, sgn a • ket (matOfSeq a) : Qubits (m * n))‖ = 1 := by
  have hnm : (0 : ℝ) < (n : ℝ) ^ m := by positivity
  have hsq : ‖(((Real.sqrt ((n : ℝ) ^ m) : ℂ)⁻¹) •
      ∑ a : Fin m → Fin n, sgn a • ket (matOfSeq a) : Qubits (m * n))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hval : ∀ z : Fin (m * n) → Bool,
        ‖(((Real.sqrt ((n : ℝ) ^ m) : ℂ)⁻¹) •
          ∑ a : Fin m → Fin n, sgn a • ket (matOfSeq a)).ofLp z‖ ^ 2 =
        if ∃ a : Fin m → Fin n, z = matOfSeq a then ((n : ℝ) ^ m)⁻¹ else 0 := by
      intro z
      simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        ket_apply]
      by_cases h : ∃ a : Fin m → Fin n, z = matOfSeq a
      · obtain ⟨a, rfl⟩ := h
        rw [ite_eq_left ⟨a, rfl⟩, Finset.sum_eq_single a]
        · simp only [↓reduceIte, mul_one, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), hsgn a, mul_one, inv_pow,
            Real.sq_sqrt hnm.le]
        · intro b _ hba
          simp [show matOfSeq a ≠ matOfSeq b from fun heq => hba (matOfSeq_injective heq).symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [ite_eq_right h]
        have h0 : ∑ a : Fin m → Fin n, sgn a * (if z = matOfSeq a then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun a _ => by simp [show z ≠ matOfSeq a from fun heq => h ⟨a, heq⟩]
        rw [h0, mul_zero, norm_zero, zero_pow two_ne_zero]
    simp_rw [hval]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    have hcard : #(Finset.univ.filter fun z : Fin (m * n) → Bool =>
        ∃ a : Fin m → Fin n, z = matOfSeq a) = n ^ m := by
      refine (Finset.card_bij (fun z hz => (Finset.mem_filter.mp hz).2.choose)
        (fun _ _ => Finset.mem_univ _)
        (fun z₁ hz₁ z₂ hz₂ h => by
          rw [(Finset.mem_filter.mp hz₁).2.choose_spec,
            (Finset.mem_filter.mp hz₂).2.choose_spec, h])
        (fun a _ => by
          have hmem : matOfSeq a ∈ Finset.univ.filter (fun z : Fin (m * n) → Bool =>
              ∃ b : Fin m → Fin n, z = matOfSeq b) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, rfl⟩⟩
          exact ⟨matOfSeq a, hmem,
            (matOfSeq_injective (Finset.mem_filter.mp hmem).2.choose_spec).symm⟩)).trans
        (by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])
    rw [hcard, Nat.cast_pow]
    exact mul_inv_cancel₀ hnm.ne'
  nlinarith [norm_nonneg (((Real.sqrt ((n : ℝ) ^ m) : ℂ)⁻¹) •
    ∑ a : Fin m → Fin n, sgn a • ket (matOfSeq a) : Qubits (m * n))]

/-- `wPhaseTensor m x` is a unit vector for `n ≥ 1`. -/
theorem norm_wPhaseTensor {n m : ℕ} (hn : 1 ≤ n) (x : BitString n) :
    ‖wPhaseTensor m x‖ = 1 :=
  norm_sum_matOfSeq hn _ fun a => by
    rw [norm_prod]
    exact Finset.prod_eq_one fun j _ => by cases x (a j) <;> simp

/-- `rhoState t m x` is a unit vector for `n ≥ 1`. -/
theorem norm_rhoState {n t m : ℕ} (hn : 1 ≤ n) (x : BitString n) :
    ‖rhoState t m x‖ = 1 :=
  norm_sum_matOfSeq hn _ fun a => by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => by
      cases x i && truncParity t m (matRow (matOfSeq a) i) <;> simp

private lemma inner_wState_wStatePhase {n : ℕ} (hn : 1 ≤ n) (x : BitString n) :
    inner ℂ (wState n) (wStatePhase x) =
      ((((n : ℝ) - 2 * (weight x : ℝ)) / (n : ℝ) : ℝ) : ℂ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hterm : ∀ z : Fin n → Bool,
      (wStatePhase x).ofLp z * star ((wState n).ofLp z) =
        if h : ∃ i : Fin n, z = basisVec i then
          ((n : ℂ)⁻¹) * (if x h.choose then (-1 : ℂ) else 1)
        else 0 := by
    intro z
    rw [wStatePhase_apply]
    by_cases hmem : ∃ i : Fin n, z = basisVec i
    · let i₀ := hmem.choose
      have hi₀ : z = basisVec i₀ := hmem.choose_spec
      rw [dite_eq_left hmem, dite_eq_left hmem]
      have hW_z : (wState n).ofLp z = ((Real.sqrt (n : ℝ) : ℂ)⁻¹) := by
        rw [wState_eq_smul_sum]
        simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
          smul_eq_mul, ket_apply]
        rw [Finset.sum_eq_single i₀]
        · simp [hi₀]
        · intro j _ hji
          have hne : z ≠ basisVec j := fun h => by
            have : j = i₀ := by simpa [basisVec_apply] using congrFun (hi₀.symm.trans h) j
            exact hji this
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hW_z]
      have hstar : star ((Real.sqrt (n : ℝ) : ℂ)⁻¹) = ((Real.sqrt (n : ℝ) : ℂ)⁻¹) := by
        rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      rw [hstar, mul_right_comm, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hn_pos.le]
      rfl
    · simp [hmem]
  simp_rw [Pi.star_apply, hterm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun z : Fin n → Bool => ∃ i : Fin n, z = basisVec i)]
  have hzero : ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => ¬∃ i : Fin n, z = basisVec i),
      (if h : ∃ i : Fin n, z = basisVec i then
        ((n : ℂ)⁻¹) * (if x h.choose then (-1 : ℂ) else 1) else 0) = 0 :=
    Finset.sum_eq_zero fun z hz => dite_eq_right (Finset.mem_filter.mp hz).2
  rw [hzero, add_zero]
  have hbij : ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => ∃ i : Fin n, z = basisVec i),
      (if h : ∃ i : Fin n, z = basisVec i then
        ((n : ℂ)⁻¹) * (if x h.choose then (-1 : ℂ) else 1) else 0) =
      ∑ i : Fin n, ((n : ℂ)⁻¹) * (if x i then (-1 : ℂ) else 1) := by
    refine Finset.sum_bij (fun z hz => (Finset.mem_filter.mp hz).2.choose)
      (fun _ _ => Finset.mem_univ _)
      (fun z₁ hz₁ z₂ hz₂ h => by
        rw [(Finset.mem_filter.mp hz₁).2.choose_spec,
          (Finset.mem_filter.mp hz₂).2.choose_spec, h])
      (fun i _ => by
        have hmem : basisVec i ∈ Finset.univ.filter (fun z : Fin n → Bool =>
            ∃ j : Fin n, z = basisVec j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, rfl⟩⟩
        refine ⟨basisVec i, hmem, ?_⟩
        have hs := (Finset.mem_filter.mp hmem).2.choose_spec
        have : i = (Finset.mem_filter.mp hmem).2.choose := by
          simpa [basisVec_apply] using congrFun hs i
        exact this.symm)
      (fun z hz => by simp [(Finset.mem_filter.mp hz).2])
  rw [hbij, ← Finset.mul_sum]
  have hsum_pm : (∑ i : Fin n, if x i = true then (-1 : ℂ) else 1) =
      ((n : ℂ) - 2 * (weight x : ℂ)) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h1 : #(Finset.univ.filter fun i : Fin n => x i = true) = weight x := rfl
    have h0 : #(Finset.univ.filter fun i : Fin n => ¬x i = true) = n - weight x := by
      have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun i : Fin n => x i = true)
      rw [Finset.card_univ, Fintype.card_fin] at htot
      omega
    rw [h1, h0, Nat.cast_sub (weight_le_length x)]
    ring
  rw [hsum_pm, mul_comm, ← div_eq_mul_inv]
  push_cast; rfl

/-! ### Claim `clm:thm:parallel_rep_trunc_1`: Parallel $W$-Test on $|\phi_x\rangle$ -/

private def tprBlkEmb (n m aU : ℕ) (j : Fin m) :
    Fin ((n + aU) + 1) ↪ Fin ((n + m * n) + m * (aU + 1) + 1) :=
  ⟨fun s =>
    if h1 : s.1 < n then ⟨n + j.1 * n + s.1, by
      have := tpr_mul_add_lt j.2 h1; omega⟩
    else if h2 : s.1 < n + aU then ⟨n + m * n + j.1 * aU + (s.1 - n), by
      have : m * (aU + 1) = m * aU + m := by ring
      have := tpr_mul_add_lt j.2 (by omega : s.1 - n < aU); omega⟩
    else ⟨n + m * n + m * aU + j.1, by
      have : m * (aU + 1) = m * aU + m := by ring
      omega⟩,
   fun a b h => by
    have hv := congrArg Fin.val h; dsimp only at hv
    by_cases ha1 : a.1 < n <;> by_cases hb1 : b.1 < n
    · simp only [ha1, hb1, ↓reduceDIte] at hv; exact Fin.ext (by omega)
    · simp only [ha1, hb1, ↓reduceDIte] at hv
      have := tpr_mul_add_lt j.2 ha1
      by_cases hb2 : b.1 < n + aU <;> simp only [hb2, ↓reduceDIte] at hv <;> omega
    · simp only [ha1, hb1, ↓reduceDIte] at hv
      have := tpr_mul_add_lt j.2 hb1
      by_cases ha2 : a.1 < n + aU <;> simp only [ha2, ↓reduceDIte] at hv <;> omega
    · simp only [ha1, hb1, ↓reduceDIte] at hv
      by_cases ha2 : a.1 < n + aU <;> by_cases hb2 : b.1 < n + aU <;>
        simp only [ha2, hb2, ↓reduceDIte] at hv
      · exact Fin.ext (by omega)
      · have := tpr_mul_add_lt j.2 (by omega : a.1 - n < aU); omega
      · have := tpr_mul_add_lt j.2 (by omega : b.1 - n < aU); omega
      · exact Fin.ext (by omega)⟩

private theorem tprBlkEmb_apply (n m aU : ℕ) (j : Fin m) (s : Fin ((n + aU) + 1)) :
    tprBlkEmb n m aU j s =
      if h1 : s.1 < n then ⟨n + j.1 * n + s.1, by
        have := tpr_mul_add_lt j.2 h1; omega⟩
      else if h2 : s.1 < n + aU then ⟨n + m * n + j.1 * aU + (s.1 - n), by
        have : m * (aU + 1) = m * aU + m := by ring
        have := tpr_mul_add_lt j.2 (by omega : s.1 - n < aU); omega⟩
      else ⟨n + m * n + m * aU + j.1, by
        have : m * (aU + 1) = m * aU + m := by ring
        omega⟩ := rfl

private theorem tprBlkEmb_disj (n m aU : ℕ) {j₁ j₂ : Fin m} (hj : j₁ ≠ j₂)
    (a b : Fin ((n + aU) + 1)) : tprBlkEmb n m aU j₁ a ≠ tprBlkEmb n m aU j₂ b := by
  intro heq
  have hv := congrArg Fin.val heq
  rw [tprBlkEmb_apply, tprBlkEmb_apply] at hv
  by_cases ha1 : a.1 < n <;> by_cases hb1 : b.1 < n
  · simp only [ha1, hb1, ↓reduceDIte] at hv
    have hn : 0 < n := by omega
    have h0 : j₁.1 * n + a.1 = j₂.1 * n + b.1 := by omega
    rw [mul_comm j₁.1 n, mul_comm j₂.1 n] at h0
    have hq := congrArg (· / n) h0
    rw [Nat.mul_add_div hn, Nat.mul_add_div hn, Nat.div_eq_of_lt ha1, Nat.div_eq_of_lt hb1] at hq
    exact hj (Fin.ext hq)
  · simp only [ha1, hb1, ↓reduceDIte] at hv
    have := tpr_mul_add_lt j₁.2 ha1
    by_cases hb2 : b.1 < n + aU <;> simp only [hb2, ↓reduceDIte] at hv <;> omega
  · simp only [ha1, hb1, ↓reduceDIte] at hv
    have := tpr_mul_add_lt j₂.2 hb1
    by_cases ha2 : a.1 < n + aU <;> simp only [ha2, ↓reduceDIte] at hv <;> omega
  · simp only [ha1, hb1, ↓reduceDIte] at hv
    by_cases ha2 : a.1 < n + aU <;> by_cases hb2 : b.1 < n + aU <;>
      simp only [ha2, hb2, ↓reduceDIte] at hv
    · have ha' : a.1 - n < aU := by omega
      have hb' : b.1 - n < aU := by omega
      have h0 : j₁.1 * aU + (a.1 - n) = j₂.1 * aU + (b.1 - n) := by omega
      rw [mul_comm j₁.1 aU, mul_comm j₂.1 aU] at h0
      have hq := congrArg (· / aU) h0
      rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt ha', Nat.div_eq_of_lt hb'] at hq
      exact hj (Fin.ext hq)
    · have := tpr_mul_add_lt j₁.2 (by omega : a.1 - n < aU); omega
    · have := tpr_mul_add_lt j₂.2 (by omega : b.1 - n < aU); omega
    · exact hj (Fin.ext (by omega))

/-- Concrete parallel $W$-test circuit (`arXiv:2601.03243`, Claim `clm:thm:parallel_rep_trunc_1`):
given any `QAC` circuit `U` preparing `wState n`, builds a `QAC` circuit `C` on
`(n + m * n) + m * (aU + 1) + 1` qubits of depth `≤ U.depth + 4` and gate count
`≤ m * (U.gateCount + 2 * (n + aU) + 3) + 1` whose acceptance probability on `|φ_x⟩ ⊗ |0⟩` is
identically `(1 - ((n - 2|x|) / n)^2)^m`. -/
theorem parallel_w_test_of_prep {n m aU : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (U : LayeredCircuit (n + aU)) (hUB : U.IsOver QACGateSet)
    (hUprep : PreparesState U (wState n)) :
    ∃ C : LayeredCircuit ((n + m * n) + m * (aU + 1) + 1),
      C.IsOver QACGateSet ∧
      C.depth ≤ U.depth + 4 ∧
      C.gateCount ≤ m * (U.gateCount + 2 * (n + aU) + 3) + 1 ∧
      ∀ x : BitString n,
        measureProb
          (C.eval (tensorState (n := n + m * n) (m := m * (aU + 1) + 1)
            (phiState m x) (ket (zeroStr (m * (aU + 1) + 1)))))
          (lastQubitEvent (n + m * n) (m * (aU + 1)) true) =
        (1 - (((n : ℝ) - 2 * (weight x : ℝ)) / (n : ℝ)) ^ 2) ^ m := by
  let aTot : ℕ := m * (aU + 1)
  have haTot_eq : aTot = m * aU + m := by dsimp only [aTot]; ring
  let N : ℕ := (n + m * n) + aTot + 1
  -- Single-copy test `V₁ = (U^† ⊗ I_1) ; OR_{n + aU}` on `(n + aU) + 1` qubits:
  let eU : Fin (n + aU) ↪ Fin ((n + aU) + 1) := Fin.castAddEmb 1
  let V₁ : LayeredCircuit ((n + aU) + 1) := (U.dagger.mapWires eU).comp (orCircuit (n + aU))
  have hV₁B : V₁.IsOver QACGateSet :=
    LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_mapWires eU (LayeredCircuit.isOver_dagger gateSetInvClosed_QAC hUB))
      (orCircuit_isOver subset_rfl (n + aU))
  have hV₁d : V₁.depth ≤ U.depth + 3 := by
    simp only [V₁, LayeredCircuit.depth_comp, LayeredCircuit.depth_mapWires,
      LayeredCircuit.depth_dagger]
    linarith [orCircuit_depth_le (n + aU)]
  have hV₁g : V₁.gateCount ≤ U.gateCount + 2 * (n + aU) + 3 := by
    simp only [V₁, LayeredCircuit.gateCount_comp, LayeredCircuit.gateCount_mapWires,
      LayeredCircuit.gateCount_dagger]
    linarith [orCircuit_gateCount_le (n + aU)]
  -- Parallel copies of `V₁` on `eBlk j = tprBlkEmb n m aU j`:
  let eBlk (j : Fin m) : Fin ((n + aU) + 1) ↪ Fin N := tprBlkEmb n m aU j
  have hBlk_disj : ((List.finRange m).map fun j => V₁.mapWires (eBlk j)).Pairwise
      (fun A B => ∀ g₁ ∈ A.toCircuit, ∀ g₂ ∈ B.toCircuit, PlacedGateDisjoint g₁ g₂) := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange m).imp fun {j₁ j₂} hj =>
      LayeredCircuit.disjoint_mapWires_of_disjoint (tprBlkEmb_disj n m aU hj) _ _
  let ParV : LayeredCircuit N :=
    LayeredCircuit.parallel ((List.finRange m).map fun j => V₁.mapWires (eBlk j)) hBlk_disj
  -- Final `AND_m` gate from the `m` flag wires to `Fin.last`:
  let eAnd : Fin (m + 1) ↪ Fin N :=
    ⟨fun s =>
      if hs : s.1 < m then ⟨n + m * n + m * aU + s.1, by dsimp only [N]; omega⟩
      else Fin.last ((n + m * n) + aTot),
     fun a b h => by
      have hv := congrArg Fin.val h
      by_cases ha : a.1 < m <;> by_cases hb : b.1 < m <;>
        simp only [ha, hb, ↓reduceDIte, Fin.val_last] at hv
      · exact Fin.ext (by omega)
      · omega
      · omega
      · exact Fin.ext (by omega)⟩
  have heAnd_apply : ∀ s : Fin (m + 1), eAnd s =
      if hs : s.1 < m then ⟨n + m * n + m * aU + s.1, by omega⟩
      else Fin.last ((n + m * n) + aTot) := fun _ => rfl
  let gAnd : LayeredCircuit N := LayeredCircuit.ofGate (placedGenToffoli eAnd)
  let C : LayeredCircuit N := ParV.comp gAnd
  have hCB : C.IsOver QACGateSet :=
    LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_parallel _ hBlk_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨j, _, rfl⟩
        exact LayeredCircuit.isOver_mapWires _ hV₁B)
      (LayeredCircuit.isOver_ofGate (placedGenToffoli_mem_QACGateSet hm eAnd))
  have hCd : C.depth ≤ U.depth + 4 := by
    have hPd : ParV.depth ≤ U.depth + 3 :=
      LayeredCircuit.depth_parallel_le _ hBlk_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨j, _, rfl⟩
        rw [LayeredCircuit.depth_mapWires]; exact hV₁d
    simp only [C, gAnd, LayeredCircuit.depth_comp, LayeredCircuit.depth_ofGate]
    omega
  have hCg : C.gateCount ≤ m * (U.gateCount + 2 * (n + aU) + 3) + 1 := by
    have hPg : ParV.gateCount ≤ m * (U.gateCount + 2 * (n + aU) + 3) := by
      dsimp only [ParV]
      rw [LayeredCircuit.gateCount_parallel, List.map_map]
      calc ((List.finRange m).map (LayeredCircuit.gateCount ∘ fun j =>
              V₁.mapWires (eBlk j))).sum
          ≤ ((List.finRange m).map fun _ => U.gateCount + 2 * (n + aU) + 3).sum :=
            List.sum_le_sum fun j _ => by
              simp only [Function.comp_apply, LayeredCircuit.gateCount_mapWires]; exact hV₁g
        _ = m * (U.gateCount + 2 * (n + aU) + 3) := by simp
    simp only [C, gAnd, LayeredCircuit.gateCount_comp, LayeredCircuit.gateCount_ofGate]
    omega
  refine ⟨C, hCB, hCd, hCg, fun x => ?_⟩
  -- Analyze single-copy state `ψ₁ = V₁.eval (|W_x⟩ ⊗ |0^{aU}⟩ ⊗ |0⟩)`:
  let ψIn : Qubits ((n + aU) + 1) :=
    tensorState (tensorState (wStatePhase x) (ket (zeroStr aU))) (ket (zeroStr 1))
  let ψOut : Qubits ((n + aU) + 1) := V₁.eval ψIn
  have hψOut_true :
      ∑ u : BitString (n + aU), ‖ψOut.ofLp (joinBits u (oneStr 1))‖ ^ 2 =
        1 - (((n : ℝ) - 2 * (weight x : ℝ)) / (n : ℝ)) ^ 2 := by
    let φ : Qubits (n + aU) := U.dagger.eval (tensorState (wStatePhase x) (ket (zeroStr aU)))
    have hφ_norm : ‖φ‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, norm_tensorState, norm_wStatePhase hn x, norm_ket, mul_one]
    have hφ_zero : φ.ofLp (zeroStr (n + aU)) =
        ((((n : ℝ) - 2 * (weight x : ℝ)) / (n : ℝ) : ℝ) : ℂ) := by
      have hinner1 : inner ℂ (ket (zeroStr (n + aU))) φ = φ.ofLp (zeroStr (n + aU)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Finset.sum_eq_single (zeroStr (n + aU))]
        · simp [ket_apply]
        · intro b _ hb; simp [ket_apply, hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hinner2 : inner ℂ (ket (zeroStr (n + aU))) φ =
          inner ℂ (U.eval (ket (zeroStr (n + aU))))
            (tensorState (wStatePhase x) (ket (zeroStr aU))) := by
        dsimp only [φ]
        have := U.eval.inner_map_map (ket (zeroStr (n + aU)))
          (U.dagger.eval (tensorState (wStatePhase x) (ket (zeroStr aU))))
        rw [LayeredCircuit.eval_eval_dagger] at this
        exact this.symm
      rw [← hinner1, hinner2, ← LayeredCircuit.run_eq_eval_ket, preparesState_iff.mp hUprep]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      have hterm : ∀ z : Fin (n + aU) → Bool,
          (tensorState (wStatePhase x) (ket (zeroStr aU))).ofLp z *
            star ((tensorState (wState n) (ket (zeroStr aU))).ofLp z) =
          if (splitBits (n := n) (m := aU) z).2 = zeroStr aU then
            (wStatePhase x).ofLp (splitBits z).1 * star ((wState n).ofLp (splitBits z).1)
          else 0 := fun z => by
        simp only [tensorState_apply, ket_apply]
        by_cases h2 : (splitBits (n := n) (m := aU) z).2 = zeroStr aU
        · simp [h2]
        · simp [h2]
      simp_rw [Pi.star_apply, hterm, ← Finset.sum_filter]
      have hbij : ∑ z ∈ Finset.univ.filter (fun z : Fin (n + aU) → Bool =>
            (splitBits (n := n) (m := aU) z).2 = zeroStr aU),
            (wStatePhase x).ofLp (splitBits z).1 * star ((wState n).ofLp (splitBits z).1) =
          ∑ u : Fin n → Bool, (wStatePhase x).ofLp u * star ((wState n).ofLp u) := by
        refine Finset.sum_bij (fun z _ => (splitBits z).1)
          (fun _ _ => Finset.mem_univ _)
          (fun z₁ hz₁ z₂ hz₂ h => by
            rw [← joinBits_splitBits z₁, ← joinBits_splitBits z₂, h,
              ((Finset.mem_filter.mp hz₁).2).trans ((Finset.mem_filter.mp hz₂).2).symm])
          (fun u _ => ⟨joinBits u (zeroStr aU),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [splitBits_joinBits]⟩, by
            simp [splitBits_joinBits]⟩)
          (fun _ _ => rfl)
      rw [hbij]
      have hinner_w := inner_wState_wStatePhase hn x
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hinner_w
      simpa only [Pi.star_apply] using hinner_w
    have hV₁_eval : ψOut = (orCircuit (n + aU)).eval (tensorState φ (ket (zeroStr 1))) := by
      dsimp only [ψOut, V₁, ψIn]
      rw [LayeredCircuit.eval_comp]
      congr 1
      have hfac : tensorState (tensorState (wStatePhase x) (ket (zeroStr aU))) (ket (zeroStr 1)) =
          WithLp.toLp 2 fun z : Fin ((n + aU) + 1) → Bool =>
            (if z (Fin.last (n + aU)) = false then (1 : ℂ) else 0) *
              (tensorState (wStatePhase x) (ket (zeroStr aU))).ofLp (z ∘ eU) := by
        ext z
        simp only [tensorState_apply, ket_apply]
        have h1 : (splitBits (n := n + aU) (m := 1) z).1 = z ∘ eU := funext fun i => by
          simp [splitBits_fst, eU]
        have h2 : ((splitBits (n := n + aU) (m := 1) z).2 = zeroStr 1) ↔
            z (Fin.last (n + aU)) = false := by
          constructor
          · intro h; have := congrFun h 0
            rw [splitBits_snd, zeroStr_apply] at this
            convert this using 2; exact Fin.ext rfl
          · intro h; funext i; fin_cases i
            rw [splitBits_snd, zeroStr_apply]
            convert h using 2; exact Fin.ext rfl
        rw [h1, if_congr h2 rfl rfl]; ring
      rw [hfac, eval_mapWires_factor eU U.dagger _ _ (fun z₁ z₂ hag => by
        have hnot : ∀ s : Fin (n + aU), eU s ≠ Fin.last (n + aU) := fun s h => by
          have := congrArg Fin.val h; simp [eU] at this; omega
        rw [hag (Fin.last (n + aU)) hnot])]
      ext z
      simp only [tensorState_apply, ket_apply]
      have h1 : (splitBits (n := n + aU) (m := 1) z).1 = z ∘ eU := funext fun i => by
        simp [splitBits_fst, eU]
      have h2 : ((splitBits (n := n + aU) (m := 1) z).2 = zeroStr 1) ↔
          z (Fin.last (n + aU)) = false := by
        constructor
        · intro h; have := congrFun h 0
          rw [splitBits_snd, zeroStr_apply] at this
          convert this using 2; exact Fin.ext rfl
        · intro h; funext i; fin_cases i
          rw [splitBits_snd, zeroStr_apply]
          convert h using 2; exact Fin.ext rfl
      rw [h1, if_congr h2 rfl rfl]; ring
    have hOr_apply : ∀ u : BitString (n + aU),
        ψOut.ofLp (joinBits u (oneStr 1)) = if u = zeroStr (n + aU) then 0 else φ.ofLp u := by
      intro u
      rw [hV₁_eval]
      have hdecomp : tensorState φ (ket (zeroStr 1)) =
          ∑ v : BitString (n + aU), φ.ofLp v • ket (joinBits v (zeroStr 1)) := by
        ext z
        simp only [tensorState_apply, ket_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hz2 : (splitBits (n := n + aU) (m := 1) z).2 = zeroStr 1
        · rw [ite_eq_left hz2, mul_one, Finset.sum_eq_single (splitBits z).1]
          · have hre : z = joinBits (splitBits z).1 (zeroStr 1) := by
              rw [← hz2]; exact (joinBits_splitBits z).symm
            rw [← hre]; simp
          · intro v _ hv
            have hne : z ≠ joinBits v (zeroStr 1) := fun h =>
              hv (by rw [h, splitBits_joinBits])
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right hz2, mul_zero]
          refine (Finset.sum_eq_zero fun v _ => ?_).symm
          have hne : z ≠ joinBits v (zeroStr 1) := fun h =>
            hz2 (by rw [h, splitBits_joinBits])
          simp [hne]
      rw [hdecomp, map_sum]
      simp only [map_smul, orCircuit_eval_ket, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ket_apply]
      have hterm : ∀ v : BitString (n + aU),
          φ.ofLp v * (if joinBits u (oneStr 1) = Function.update (joinBits v (zeroStr 1))
            (Fin.last (n + aU)) ((joinBits v (zeroStr 1)) (Fin.last (n + aU)) ^^
              decide (∃ i : Fin (n + aU), joinBits v (zeroStr 1) i.castSucc = true))
            then 1 else 0) =
          if v = u ∧ u ≠ zeroStr (n + aU) then φ.ofLp u else 0 := fun v => by
        have hlast : joinBits v (zeroStr 1) (Fin.last (n + aU)) = false := by
          have : Fin.last (n + aU) = Fin.natAdd (n + aU) 0 := Fin.ext (by simp)
          rw [this, joinBits_natAdd, zeroStr_apply]
        have hcast : ∀ i : Fin (n + aU), joinBits v (zeroStr 1) i.castSucc = v i := fun i => by
          change joinBits v (zeroStr 1) (Fin.castAdd 1 i) = v i
          rw [joinBits_castAdd]
        rw [hlast, Bool.false_xor]
        simp_rw [hcast]
        have hiff : (joinBits u (oneStr 1) = Function.update (joinBits v (zeroStr 1))
              (Fin.last (n + aU)) (decide (∃ i : Fin (n + aU), v i = true))) ↔
            (v = u ∧ u ≠ zeroStr (n + aU)) := by
          constructor
          · intro heq
            have hvu : v = u := funext fun i => by
              have hi := congrFun heq (Fin.castAdd 1 i)
              have hne : Fin.castAdd 1 i ≠ Fin.last (n + aU) := fun h => by
                have := congrArg Fin.val h; simp at this; omega
              rw [joinBits_castAdd, Function.update_of_ne hne, joinBits_castAdd] at hi
              exact hi.symm
            subst hvu
            refine ⟨rfl, ?_⟩
            have hl := congrFun heq (Fin.last (n + aU))
            have hfl : Fin.last (n + aU) = Fin.natAdd (n + aU) 0 := Fin.ext (by simp)
            rw [hfl, joinBits_natAdd, oneStr_apply, ← hfl, Function.update_self] at hl
            intro h0; subst h0
            simp [zeroStr_apply] at hl
          · rintro ⟨rfl, hne0⟩
            funext q
            by_cases hq : q = Fin.last (n + aU)
            · subst hq
              have hfl : Fin.last (n + aU) = Fin.natAdd (n + aU) 0 := Fin.ext (by simp)
              rw [hfl, joinBits_natAdd, oneStr_apply, ← hfl, Function.update_self]
              have hex : ∃ i : Fin (n + aU), v i = true := by
                by_contra h; push Not at h; apply hne0; funext i
                rw [zeroStr_apply]; exact Bool.eq_false_iff.mpr (h i)
              simp [hex]
            · have hlt : q.1 < n + aU := by
                have := q.2; have : q.1 ≠ n + aU := fun h => hq (Fin.ext h); omega
              have hq' : q = Fin.castAdd 1 ⟨q.1, hlt⟩ := Fin.ext rfl
              rw [Function.update_of_ne hq, hq', joinBits_castAdd, joinBits_castAdd]
        rw [if_congr hiff rfl rfl]
        by_cases h : v = u ∧ u ≠ zeroStr (n + aU)
        · simp [h]
        · simp [h]
      simp_rw [hterm]
      by_cases hu0 : u = zeroStr (n + aU)
      · simp [hu0]
      · rw [Finset.sum_eq_single u]
        · simp [hu0]
        · intro v _ hv; simp [hv]
        · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hOr_apply]
    have hnorm_sq : ∑ u : BitString (n + aU), ‖φ.ofLp u‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hφ_norm, one_pow]
    have hsplit : ∑ u : BitString (n + aU),
        ‖if u = zeroStr (n + aU) then (0 : ℂ) else φ.ofLp u‖ ^ 2 =
        (∑ u : BitString (n + aU), ‖φ.ofLp u‖ ^ 2) - ‖φ.ofLp (zeroStr (n + aU))‖ ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (zeroStr (n + aU)))]
      rw [← Finset.add_sum_erase _ (fun u => ‖φ.ofLp u‖ ^ 2) (Finset.mem_univ (zeroStr (n + aU)))]
      simp only [↓reduceIte, norm_zero, zero_pow two_ne_zero, zero_add]
      have hcongr : ∑ u ∈ Finset.univ.erase (zeroStr (n + aU)),
            ‖if u = zeroStr (n + aU) then (0 : ℂ) else φ.ofLp u‖ ^ 2 =
          ∑ u ∈ Finset.univ.erase (zeroStr (n + aU)), ‖φ.ofLp u‖ ^ 2 :=
        Finset.sum_congr rfl fun u hu => by simp [Finset.ne_of_mem_erase hu]
      rw [hcongr]; ring
    rw [hsplit, hnorm_sq, hφ_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  -- Evaluate `ParV` on `|φ_x⟩ ⊗ |0^{aTot + 1}⟩` via `eval_mapWires_factor`:
  let initState : Qubits N :=
    tensorState (n := n + m * n) (m := aTot + 1) (phiState m x) (ket (zeroStr (aTot + 1)))
  have hinit_fac : initState = WithLp.toLp 2 fun z : Fin N → Bool =>
      (if (∀ i : Fin n, z ⟨i.1, by dsimp only [N]; omega⟩ = x i) ∧
          z (Fin.last ((n + m * n) + aTot)) = false
        then (1 : ℂ) else 0) *
      ∏ j : Fin m, ψIn.ofLp (z ∘ eBlk j) := by
    ext z
    simp only [initState, phiState, tensorState_apply, ket_apply, wPhaseTensor_apply]
    -- Split `z` into `x`-part, `m` blocks, and `Fin.last`:
    have hx_iff : ((splitBits (n := n) (m := m * n)
        (splitBits (n := n + m * n) (m := aTot + 1) z).1).1 = x) ↔
        (∀ i : Fin n, z ⟨i.1, by dsimp only [N]; omega⟩ = x i) := by
      constructor
      · intro h i; have := congrFun h i
        rw [splitBits_fst, splitBits_fst] at this
        convert this using 2; exact Fin.ext rfl
      · intro h; funext i; rw [splitBits_fst, splitBits_fst]
        convert h i using 2; exact Fin.ext rfl
    have hanc_eq : ((splitBits (n := n + m * n) (m := aTot + 1) z).2 = zeroStr (aTot + 1)) ↔
        (z (Fin.last ((n + m * n) + aTot)) = false ∧
          ∀ j : Fin m,
            (∀ t : Fin aU, z (eBlk j ⟨n + t.1, by omega⟩) = false) ∧
            z (eBlk j (Fin.last (n + aU))) = false) := by
      constructor
      · intro h
        refine ⟨?_, fun j => ⟨fun t => ?_, ?_⟩⟩
        · have hv := congrFun h (Fin.last aTot)
          rw [splitBits_snd, zeroStr_apply] at hv
          convert hv using 2; exact Fin.ext rfl
        · have hv := congrFun h ⟨j.1 * aU + t.1, by
            have := tpr_mul_add_lt j.2 t.2; omega⟩
          rw [splitBits_snd, zeroStr_apply] at hv
          rw [show eBlk j ⟨n + t.1, by omega⟩ =
            Fin.natAdd (n + m * n) (⟨j.1 * aU + t.1, by
              have := tpr_mul_add_lt j.2 t.2; omega⟩ : Fin (aTot + 1)) from by
            apply Fin.ext; dsimp only [eBlk]; rw [tprBlkEmb_apply]
            rw [dite_eq_right (by dsimp only; omega), dite_eq_left (by dsimp only; omega)]
            simp; omega]
          exact hv
        · have hv := congrFun h ⟨m * aU + j.1, by omega⟩
          rw [splitBits_snd, zeroStr_apply] at hv
          rw [show eBlk j (Fin.last (n + aU)) =
            Fin.natAdd (n + m * n) (⟨m * aU + j.1, by omega⟩ : Fin (aTot + 1)) from by
            apply Fin.ext; dsimp only [eBlk]; rw [tprBlkEmb_apply]
            rw [dite_eq_right (by simp), dite_eq_right (by simp)]
            simp; omega]
          exact hv
      · rintro ⟨hL, hblk⟩
        funext t
        rw [splitBits_snd, zeroStr_apply]
        by_cases ht1 : t.1 < m * aU
        · have haU_pos : 0 < aU := Nat.pos_of_ne_zero fun h0 => by
            rw [h0, mul_zero] at ht1; exact Nat.not_lt_zero _ ht1
          let j : Fin m := ⟨t.1 / aU, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht1)⟩
          let r : Fin aU := ⟨t.1 % aU, Nat.mod_lt _ haU_pos⟩
          have hdm : j.1 * aU + r.1 = t.1 := by
            dsimp only [j, r]; rw [mul_comm]; exact Nat.div_add_mod t.1 aU
          have heq : Fin.natAdd (n + m * n) t = eBlk j ⟨n + r.1, by omega⟩ := by
            apply Fin.ext; dsimp only [eBlk]; rw [tprBlkEmb_apply]
            rw [dite_eq_right (by dsimp only; omega), dite_eq_left (by dsimp only; omega)]
            simp; omega
          rw [heq]; exact (hblk j).1 r
        · by_cases ht2 : t.1 < m * aU + m
          · let j : Fin m := ⟨t.1 - m * aU, by omega⟩
            have heq : Fin.natAdd (n + m * n) t = eBlk j (Fin.last (n + aU)) := by
              apply Fin.ext; dsimp only [eBlk]; rw [tprBlkEmb_apply]
              rw [dite_eq_right (by simp), dite_eq_right (by simp)]
              simp [j]; omega
            rw [heq]; exact (hblk j).2
          · have htL : Fin.natAdd (n + m * n) t = Fin.last ((n + m * n) + aTot) := by
              apply Fin.ext; dsimp only [Fin.natAdd, Fin.last] at t ⊢; omega
            rw [htL]; exact hL
    have hψIn_eq : ∀ j : Fin m, ψIn.ofLp (z ∘ eBlk j) =
        (wStatePhase x).ofLp (matCol (splitBits (n := n) (m := m * n)
          (splitBits (n := n + m * n) (m := aTot + 1) z).1).2 j) *
        (if (∀ t : Fin aU, z (eBlk j ⟨n + t.1, by omega⟩) = false) ∧
            z (eBlk j (Fin.last (n + aU))) = false then 1 else 0) := fun j => by
      dsimp only [ψIn]
      simp only [tensorState_apply, ket_apply]
      have hcol : (splitBits (n := n) (m := aU)
          (splitBits (n := n + aU) (m := 1) (z ∘ eBlk j)).1).1 =
          matCol (splitBits (n := n) (m := m * n)
            (splitBits (n := n + m * n) (m := aTot + 1) z).1).2 j := funext fun i => by
        simp only [splitBits_fst, splitBits_snd, matCol, Function.comp_apply]
        congr 1; apply Fin.ext
        dsimp only [eBlk]
        rw [tprBlkEmb_apply,
          dite_eq_left (show (Fin.castAdd 1 (Fin.castAdd aU i) : ℕ) < n from i.2)]
        simp [finProdFinEquiv]; ring
      have h2_iff : ((splitBits (n := n) (m := aU)
          (splitBits (n := n + aU) (m := 1) (z ∘ eBlk j)).1).2 = zeroStr aU) ↔
          (∀ t : Fin aU, z (eBlk j ⟨n + t.1, by omega⟩) = false) := by
        constructor
        · intro h t; have := congrFun h t
          rw [splitBits_snd, splitBits_fst, zeroStr_apply, Function.comp_apply] at this
          convert this using 3; exact Fin.ext rfl
        · intro h; funext t
          rw [splitBits_snd, splitBits_fst, zeroStr_apply, Function.comp_apply]
          convert h t using 3; exact Fin.ext rfl
      have h3_iff : ((splitBits (n := n + aU) (m := 1) (z ∘ eBlk j)).2 = zeroStr 1) ↔
          z (eBlk j (Fin.last (n + aU))) = false := by
        constructor
        · intro h; have := congrFun h 0
          rw [splitBits_snd, zeroStr_apply, Function.comp_apply] at this
          convert this using 3; exact Fin.ext rfl
        · intro h; funext i; fin_cases i
          rw [splitBits_snd, zeroStr_apply, Function.comp_apply]
          convert h using 3; exact Fin.ext rfl
      rw [hcol, if_congr h2_iff rfl rfl, if_congr h3_iff rfl rfl]
      by_cases ha : ∀ t : Fin aU, z (eBlk j ⟨n + t.1, by omega⟩) = false <;>
        by_cases hb : z (eBlk j (Fin.last (n + aU))) = false <;> simp [ha, hb]
    simp_rw [hψIn_eq, Finset.prod_mul_distrib]
    rw [if_congr hx_iff rfl rfl, if_congr hanc_eq rfl rfl]
    have hprod_ite : (∏ j : Fin m, if (∀ t : Fin aU, z (eBlk j ⟨n + t.1, by omega⟩) = false) ∧
        z (eBlk j (Fin.last (n + aU))) = false then (1 : ℂ) else 0) =
        if ∀ j : Fin m, (∀ t : Fin aU, z (eBlk j ⟨n + t.1, by omega⟩) = false) ∧
          z (eBlk j (Fin.last (n + aU))) = false then 1 else 0 := by
      by_cases hall : ∀ j : Fin m, (∀ t : Fin aU, z (eBlk j ⟨n + t.1, by omega⟩) = false) ∧
          z (eBlk j (Fin.last (n + aU))) = false
      · rw [ite_eq_left hall]; exact Finset.prod_eq_one fun j _ => by simp [hall j]
      · rw [ite_eq_right hall]; push Not at hall; obtain ⟨j₀, hj₀⟩ := hall
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        have hnot : ¬((∀ t : Fin aU, z (eBlk j₀ ⟨n + t.1, by omega⟩) = false) ∧
            z (eBlk j₀ (Fin.last (n + aU))) = false) := fun h => by
          have := hj₀ h.1; exact this h.2
        simp [hnot]
    rw [hprod_ite]
    by_cases h1 : ∀ i : Fin n, z ⟨i.1, by dsimp only [N]; omega⟩ = x i <;>
      by_cases h2 : z (Fin.last ((n + m * n) + aTot)) = false <;>
      by_cases h3 : ∀ j : Fin m, (∀ t : Fin aU, z (eBlk j ⟨n + t.1, by omega⟩) = false) ∧
        z (eBlk j (Fin.last (n + aU))) = false <;>
      simp [h1, h2, h3]
  -- Evaluate `ParV` step by step using `eval_mapWires_factor`:
  have hParV_eval : ParV.eval initState = WithLp.toLp 2 fun z : Fin N → Bool =>
      (if (∀ i : Fin n, z ⟨i.1, by dsimp only [N]; omega⟩ = x i) ∧
          z (Fin.last ((n + m * n) + aTot)) = false
        then (1 : ℂ) else 0) *
      ∏ j : Fin m, ψOut.ofLp (z ∘ eBlk j) := by
    dsimp only [ParV]
    rw [LayeredCircuit.eval_parallel, hinit_fac]
    have hstep : ∀ (l : ℕ) (hl : l ≤ m),
        (LayeredCircuit.concat (((List.finRange m).take l).map fun j => V₁.mapWires (eBlk j))).eval
          (WithLp.toLp 2 fun z : Fin N → Bool =>
            (if (∀ i : Fin n, z ⟨i.1, by dsimp only [N]; omega⟩ = x i) ∧
                z (Fin.last ((n + m * n) + aTot)) = false then (1 : ℂ) else 0) *
            ∏ j : Fin m, ψIn.ofLp (z ∘ eBlk j)) =
        WithLp.toLp 2 fun z : Fin N → Bool =>
          (if (∀ i : Fin n, z ⟨i.1, by dsimp only [N]; omega⟩ = x i) ∧
              z (Fin.last ((n + m * n) + aTot)) = false then (1 : ℂ) else 0) *
          ∏ j : Fin m, (if j.1 < l then ψOut else ψIn).ofLp (z ∘ eBlk j) := by
      intro l hl
      induction l with
      | zero =>
        simp only [List.take_zero, List.map_nil, LayeredCircuit.concat_nil,
          LayeredCircuit.eval_empty, Nat.not_lt_zero, ↓reduceIte]
      | succ l ihl =>
        have hlt : l < (List.finRange m).length := by simp; omega
        let j₀ : Fin m := ⟨l, hl⟩
        have hget : (List.finRange m)[l]'hlt = j₀ := by simp [j₀]
        rw [List.take_succ_eq_append_getElem hlt, hget, List.map_append, List.map_singleton,
          LayeredCircuit.eval_concat_append, ihl (by omega)]
        simp only [LayeredCircuit.concat_cons, LayeredCircuit.concat_nil,
          LayeredCircuit.eval_comp, LayeredCircuit.eval_empty]
        let extAmp : (Fin N → Bool) → ℂ := fun z =>
          (if (∀ i : Fin n, z ⟨i.1, by dsimp only [N]; omega⟩ = x i) ∧
              z (Fin.last ((n + m * n) + aTot)) = false then (1 : ℂ) else 0) *
          ∏ j ∈ Finset.univ.erase j₀, (if j.1 < l then ψOut else ψIn).ofLp (z ∘ eBlk j)
        have hext_off : ∀ z₁ z₂ : Fin N → Bool, AgreeOff (eBlk j₀) z₁ z₂ →
            extAmp z₁ = extAmp z₂ := by
          intro z₁ z₂ hag
          dsimp only [extAmp]
          have h1 : ∀ i : Fin n, z₁ ⟨i.1, by dsimp only [N]; omega⟩ =
              z₂ ⟨i.1, by dsimp only [N]; omega⟩ := fun i => hag _ fun s hs => by
            have hv := congrArg Fin.val hs; dsimp only [eBlk] at hv; rw [tprBlkEmb_apply] at hv
            by_cases h1' : s.1 < n
            · rw [dite_eq_left h1'] at hv; dsimp at hv; omega
            · rw [dite_eq_right h1'] at hv
              by_cases h2' : s.1 < n + aU
              · rw [dite_eq_left h2'] at hv; dsimp at hv; omega
              · rw [dite_eq_right h2'] at hv; dsimp at hv; omega
          have h2 : z₁ (Fin.last ((n + m * n) + aTot)) = z₂ (Fin.last ((n + m * n) + aTot)) :=
            hag _ fun s hs => by
              have hv := congrArg Fin.val hs; dsimp only [eBlk] at hv; rw [tprBlkEmb_apply] at hv
              simp only [Fin.val_last] at hv
              by_cases h1' : s.1 < n
              · rw [dite_eq_left h1'] at hv; dsimp at hv
                have := tpr_mul_add_lt j₀.2 h1'; omega
              · rw [dite_eq_right h1'] at hv
                by_cases h2' : s.1 < n + aU
                · rw [dite_eq_left h2'] at hv; dsimp at hv
                  have := tpr_mul_add_lt j₀.2 (by omega : s.1 - n < aU); omega
                · rw [dite_eq_right h2'] at hv; dsimp at hv; omega
          have h3 : ∀ j ∈ Finset.univ.erase j₀, z₁ ∘ eBlk j = z₂ ∘ eBlk j := fun j hj =>
            funext fun s => hag _ fun s' hs' =>
              tprBlkEmb_disj n m aU (Finset.ne_of_mem_erase hj).symm s' s hs'
          simp_rw [h1, h2]
          congr 1
          exact Finset.prod_congr rfl fun j hj => by rw [h3 j hj]
        have hrew : (WithLp.toLp 2 fun z : Fin N → Bool =>
            (if (∀ i : Fin n, z ⟨i.1, by dsimp only [N]; omega⟩ = x i) ∧
                z (Fin.last ((n + m * n) + aTot)) = false then (1 : ℂ) else 0) *
            ∏ j : Fin m, (if j.1 < l then ψOut else ψIn).ofLp (z ∘ eBlk j)) =
            WithLp.toLp 2 fun z : Fin N → Bool => extAmp z * ψIn.ofLp (z ∘ eBlk j₀) := by
          ext z; simp only [extAmp]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
          have hnot : ¬(j₀.1 < l) := by simp [j₀]
          rw [ite_eq_right hnot]; ring
        rw [hrew]
        change (V₁.mapWires (eBlk j₀)).eval _ = _
        rw [eval_mapWires_factor (eBlk j₀) V₁ ψIn extAmp hext_off]
        ext z; simp only [extAmp]
        rw [← Finset.mul_prod_erase Finset.univ
          (fun j : Fin m => (if j.1 < l + 1 then ψOut else ψIn).ofLp (z ∘ eBlk j))
          (Finset.mem_univ j₀)]
        have hlt0 : j₀.1 < l + 1 := by simp [j₀]
        rw [ite_eq_left hlt0]
        have hcong : ∏ j ∈ Finset.univ.erase j₀, (if j.1 < l then ψOut else ψIn).ofLp (z ∘ eBlk j) =
            ∏ j ∈ Finset.univ.erase j₀, (if j.1 < l + 1 then ψOut else ψIn).ofLp (z ∘ eBlk j) :=
          Finset.prod_congr rfl fun j hj => by
            have hne : j.1 ≠ l := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
            have hiff : j.1 < l ↔ j.1 < l + 1 := by omega
            rw [if_congr hiff rfl rfl]
        rw [hcong]; change _ * ψOut.ofLp _ = _; ring
    have h := hstep m le_rfl
    rw [List.take_of_length_le (by simp)] at h
    rw [h]; ext z; change _ * _ = _ * _; congr 1
    exact Finset.prod_congr rfl fun j _ => by simp [j.2]
  -- Apply `gAnd` (`placedGenToffoli eAnd`) and compute `measureProb` of `last = true`:
  let φMid : Qubits N := ParV.eval initState
  have hAnd_apply : ∀ z : Fin N → Bool,
      (gAnd.eval φMid).ofLp z =
        φMid.ofLp (Function.update z (Fin.last ((n + m * n) + aTot))
          (z (Fin.last ((n + m * n) + aTot)) ^^
            decide (∀ j : Fin m, z ⟨n + m * n + m * aU + j.1, by dsimp only [N]; omega⟩ =
              true))) := by
    intro z
    have hdecomp : φMid = ∑ v : Fin N → Bool, φMid.ofLp v • ket v := by
      ext y; simp [ket_apply]
    have hlast_e : eAnd (Fin.last m) = Fin.last ((n + m * n) + aTot) := by
      rw [heAnd_apply, dite_eq_right (by simp)]
    have hcast_e : ∀ j : Fin m, eAnd j.castSucc =
        ⟨n + m * n + m * aU + j.1, by dsimp only [N]; omega⟩ := fun j => by
      rw [heAnd_apply, dite_eq_left (show (j.castSucc : ℕ) < m from j.2)]; rfl
    let z' : Fin N → Bool := Function.update z (Fin.last ((n + m * n) + aTot))
      (z (Fin.last ((n + m * n) + aTot)) ^^
        decide (∀ j : Fin m, z ⟨n + m * n + m * aU + j.1, by dsimp only [N]; omega⟩ = true))
    have hinv : Function.update z' (eAnd (Fin.last m))
        (z' (eAnd (Fin.last m)) ^^ decide (∀ j : Fin m, z' (eAnd j.castSucc) = true)) = z := by
      funext q
      rw [hlast_e]
      have hcast_z' : ∀ j : Fin m, z' (eAnd j.castSucc) =
          z ⟨n + m * n + m * aU + j.1, by dsimp only [N]; omega⟩ := fun j => by
        rw [hcast_e j]
        have hne : (⟨n + m * n + m * aU + j.1, by dsimp only [N]; omega⟩ : Fin N) ≠
            Fin.last ((n + m * n) + aTot) := fun h => by
          have := congrArg Fin.val h; simp only [Fin.val_last] at this; omega
        exact Function.update_of_ne hne _ _
      simp_rw [hcast_z']
      by_cases hq : q = Fin.last ((n + m * n) + aTot)
      · subst hq; simp [z']
      · simp [z', Function.update_of_ne hq]
    conv_lhs => rw [hdecomp, map_sum]
    simp only [gAnd, LayeredCircuit.eval_ofGate, map_smul, placedGenToffoli_eval_ket,
      WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ket_apply]
    rw [Finset.sum_eq_single z']
    · rw [ite_eq_left hinv.symm, mul_one]
    · intro v _ hv
      have hne : z ≠ Function.update v (eAnd (Fin.last m))
          (v (eAnd (Fin.last m)) ^^ decide (∀ j : Fin m, v (eAnd j.castSucc) = true)) := by
        intro heq; apply hv
        funext q
        have hcast_v : ∀ j : Fin m, v (eAnd j.castSucc) =
            z ⟨n + m * n + m * aU + j.1, by dsimp only [N]; omega⟩ := fun j => by
          have hneL : eAnd j.castSucc ≠ eAnd (Fin.last m) := fun h =>
            Fin.castSucc_ne_last j (eAnd.injective h)
          have hq' := congrFun heq (eAnd j.castSucc)
          rw [Function.update_of_ne hneL] at hq'
          rw [← hcast_e j, hq']
        by_cases hq : q = Fin.last ((n + m * n) + aTot)
        · subst hq
          have hql := congrFun heq (Fin.last ((n + m * n) + aTot))
          rw [hlast_e, Function.update_self] at hql
          simp_rw [hcast_v] at hql
          simp only [z', Function.update_self, hql, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
        · have hneL : q ≠ eAnd (Fin.last m) := by rwa [hlast_e]
          have hqq := congrFun heq q
          rw [Function.update_of_ne hneL] at hqq
          simp [z', Function.update_of_ne hq, hqq]
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Compute `measureProb` on `lastQubitEvent ... true`:
  dsimp only [C]
  rw [LayeredCircuit.eval_comp, measureProb]
  change ∑ z ∈ lastQubitEvent (n + m * n) aTot true, ‖(gAnd.eval φMid).ofLp z‖ ^ 2 = _
  -- Biject the surviving basis states in `lastQubitEvent ... true` with `(j : Fin m) → BitString (n
  -- + aU)`:
  let mkZ (Ubits : Fin m → BitString (n + aU)) : Fin N → Bool := fun q =>
    if h1 : q.1 < n then x ⟨q.1, h1⟩
    else if h2 : q.1 < n + m * n then
      let j := (q.1 - n) / n
      let i := (q.1 - n) % n
      Ubits ⟨j, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩ ⟨i, by
        have := Nat.mod_lt (q.1 - n) hn; omega⟩
    else if h3 : q.1 < n + m * n + m * aU then
      let aU_pos : 0 < aU := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at h3; omega
      let j := (q.1 - (n + m * n)) / aU
      let t := (q.1 - (n + m * n)) % aU
      Ubits ⟨j, Nat.div_lt_of_lt_mul (by rw [mul_comm m aU] at h3; omega)⟩ ⟨n + t, by
        have := Nat.mod_lt (q.1 - (n + m * n)) aU_pos; omega⟩
    else true
  have hmkZ_comp : ∀ (Ubits : Fin m → BitString (n + aU)) (j : Fin m),
      mkZ Ubits ∘ eBlk j = joinBits (Ubits j) (oneStr 1) := fun Ubits j => by
    funext s
    rw [Function.comp_apply]; dsimp only [eBlk]; rw [tprBlkEmb_apply]
    by_cases hs1 : s.1 < n
    · rw [dite_eq_left hs1]
      have hs' : s = Fin.castAdd 1 ⟨s.1, by omega⟩ := Fin.ext rfl
      conv_rhs => rw [hs', joinBits_castAdd]
      dsimp only [mkZ]
      have h1 : ¬(n + j.1 * n + s.1 < n) := by omega
      have h2 : n + j.1 * n + s.1 < n + m * n := by
        have := tpr_mul_add_lt j.2 hs1; omega
      rw [dite_eq_right h1, dite_eq_left h2]
      have hsub : n + j.1 * n + s.1 - n = n * j.1 + s.1 := by rw [mul_comm]; omega
      have hdiv : (n + j.1 * n + s.1 - n) / n = j.1 := by
        rw [hsub, Nat.mul_add_div hn, Nat.div_eq_of_lt hs1, add_zero]
      have hmod : (n + j.1 * n + s.1 - n) % n = s.1 := by
        rw [hsub, mul_comm n j.1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs1]
      congr 1
      · exact Fin.ext hdiv
      · exact Fin.ext hmod
    · rw [dite_eq_right hs1]
      by_cases hs2 : s.1 < n + aU
      · rw [dite_eq_left hs2]
        have hs' : s = Fin.castAdd 1 ⟨s.1, by omega⟩ := Fin.ext rfl
        conv_rhs => rw [hs', joinBits_castAdd]
        dsimp only [mkZ]
        have h1 : ¬(n + m * n + j.1 * aU + (s.1 - n) < n) := by omega
        have h2 : ¬(n + m * n + j.1 * aU + (s.1 - n) < n + m * n) := by omega
        have haU_pos : 0 < aU := by omega
        have hs_lt : s.1 - n < aU := by omega
        have h3 : n + m * n + j.1 * aU + (s.1 - n) < n + m * n + m * aU := by
          have := tpr_mul_add_lt j.2 hs_lt; omega
        rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
        have hsub : n + m * n + j.1 * aU + (s.1 - n) - (n + m * n) = aU * j.1 + (s.1 - n) := by
          rw [mul_comm j.1 aU]; omega
        have hdiv : (n + m * n + j.1 * aU + (s.1 - n) - (n + m * n)) / aU = j.1 := by
          rw [hsub, Nat.mul_add_div haU_pos, Nat.div_eq_of_lt hs_lt, add_zero]
        have hmod : (n + m * n + j.1 * aU + (s.1 - n) - (n + m * n)) % aU = s.1 - n := by
          rw [hsub, mul_comm aU j.1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs_lt]
        congr 1
        · exact Fin.ext hdiv
        · exact Fin.ext (by dsimp only; omega)
      · rw [dite_eq_right hs2]
        have hs' : s = Fin.natAdd (n + aU) 0 := Fin.ext (by simp; omega)
        conv_rhs => rw [hs', joinBits_natAdd, oneStr_apply]
        dsimp only [mkZ]
        have h1 : ¬(n + m * n + m * aU + j.1 < n) := by omega
        have h2 : ¬(n + m * n + m * aU + j.1 < n + m * n) := by omega
        have h3 : ¬(n + m * n + m * aU + j.1 < n + m * n + m * aU) := by omega
        rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
  have hnorm_z : ∀ z ∈ lastQubitEvent (n + m * n) aTot true,
      ‖(gAnd.eval φMid).ofLp z‖ ^ 2 =
        if (∀ i : Fin n, z ⟨i.1, by omega⟩ = x i) ∧
            (∀ j : Fin m, z ⟨n + m * n + m * aU + j.1, by omega⟩ = true)
        then ∏ j : Fin m, ‖ψOut.ofLp (z ∘ eBlk j)‖ ^ 2
        else 0 := by
    intro z hz
    have hzL : z (Fin.last ((n + m * n) + aTot)) = true := (Finset.mem_filter.mp hz).2
    rw [hAnd_apply z]
    dsimp only [φMid]
    rw [hParV_eval, WithLp.ofLp_toLp]
    set z' := Function.update z (Fin.last ((n + m * n) + aTot))
      (z (Fin.last ((n + m * n) + aTot)) ^^
        decide (∀ j : Fin m, z ⟨n + m * n + m * aU + j.1, by omega⟩ = true))
    have hz'L : z' (Fin.last ((n + m * n) + aTot)) = false ↔
        ∀ j : Fin m, z ⟨n + m * n + m * aU + j.1, by omega⟩ = true := by
      simp only [z', Function.update_self, hzL, Bool.true_xor, Bool.not_eq_false',
        decide_eq_true_eq]
    have hz'x : ∀ i : Fin n, z' ⟨i.1, by omega⟩ =
        z ⟨i.1, by omega⟩ := fun i => by
      have hne : (⟨i.1, by dsimp only [N]; omega⟩ : Fin N) ≠ Fin.last ((n + m * n) + aTot) :=
        fun h => by have := congrArg Fin.val h; simp at this; omega
      exact Function.update_of_ne hne _ _
    have hz'blk : ∀ j : Fin m, z' ∘ eBlk j = z ∘ eBlk j := fun j => funext fun s => by
      have hne : eBlk j s ≠ Fin.last ((n + m * n) + aTot) := fun h => by
        have hv := congrArg Fin.val h; dsimp only [eBlk] at hv; rw [tprBlkEmb_apply] at hv
        simp only [Fin.val_last] at hv
        by_cases h1' : s.1 < n
        · rw [dite_eq_left h1'] at hv; dsimp at hv
          have := tpr_mul_add_lt j.2 h1'; omega
        · rw [dite_eq_right h1'] at hv
          by_cases h2' : s.1 < n + aU
          · rw [dite_eq_left h2'] at hv; dsimp at hv
            have := tpr_mul_add_lt j.2 (by omega : s.1 - n < aU); omega
          · rw [dite_eq_right h2'] at hv; dsimp at hv; omega
      exact Function.update_of_ne hne _ _
    simp_rw [hz'x, hz'blk, hz'L]
    by_cases hc : (∀ i : Fin n, z ⟨i.1, by omega⟩ = x i) ∧
        (∀ j : Fin m, z ⟨n + m * n + m * aU + j.1, by omega⟩ = true)
    · rw [ite_eq_left hc, ite_eq_left hc, one_mul, norm_prod, Finset.prod_pow]
    · rw [ite_eq_right hc, ite_eq_right hc, zero_mul, norm_zero, zero_pow two_ne_zero]
  rw [Finset.sum_congr rfl hnorm_z, ← Finset.sum_filter]
  -- Biject the filtered set with `Fin m → BitString (n + aU)` via `mkZ`:
  have hsum_eq : ∑ z ∈ (lastQubitEvent (n + m * n) aTot true).filter (fun z =>
      (∀ i : Fin n, z ⟨i.1, by omega⟩ = x i) ∧
      (∀ j : Fin m, z ⟨n + m * n + m * aU + j.1, by omega⟩ = true)),
        ∏ j : Fin m, ‖ψOut.ofLp (z ∘ eBlk j)‖ ^ 2 =
      ∑ Ubits : Fin m → BitString (n + aU),
        ∏ j : Fin m, ‖ψOut.ofLp (joinBits (Ubits j) (oneStr 1))‖ ^ 2 := by
    symm
    refine Finset.sum_bij (fun Ubits _ => mkZ Ubits)
      (fun Ubits _ => by
        rw [Finset.mem_filter, mem_lastQubitEvent_iff]
        refine ⟨?_, fun i => ?_, fun j => ?_⟩
        · dsimp only [mkZ]
          have h1 : ¬((Fin.last ((n + m * n) + aTot) : ℕ) < n) := by simp; omega
          have h2 : ¬((Fin.last ((n + m * n) + aTot) : ℕ) < n + m * n) := by simp
          have h3 : ¬((Fin.last ((n + m * n) + aTot) : ℕ) < n + m * n + m * aU) := by
            simp only [Fin.val_last]; omega
          rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
        · dsimp only [mkZ]; rw [dite_eq_left i.2]
        · dsimp only [mkZ]
          have h1 : ¬(n + m * n + m * aU + j.1 < n) := by omega
          have h2 : ¬(n + m * n + m * aU + j.1 < n + m * n) := by omega
          have h3 : ¬(n + m * n + m * aU + j.1 < n + m * n + m * aU) := by omega
          rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3])
      (fun U₁ _ U₂ _ h => funext fun j => funext fun s => by
        have hv := congrFun (congrArg (· ∘ eBlk j) h) (Fin.castAdd 1 s)
        rw [hmkZ_comp U₁ j, hmkZ_comp U₂ j, joinBits_castAdd, joinBits_castAdd] at hv
        exact hv)
      (fun z hz => by
        rcases Finset.mem_filter.mp hz with ⟨hzE, hzx, hzflg⟩
        have hzL : z (Fin.last ((n + m * n) + aTot)) = true := (Finset.mem_filter.mp hzE).2
        refine ⟨fun j s => z (eBlk j (Fin.castAdd 1 s)), Finset.mem_univ _, funext fun q => ?_⟩
        dsimp only [mkZ]
        by_cases h1 : q.1 < n
        · rw [dite_eq_left h1]; exact (hzx ⟨q.1, h1⟩).symm
        · rw [dite_eq_right h1]
          by_cases h2 : q.1 < n + m * n
          · rw [dite_eq_left h2]
            congr 1; apply Fin.ext
            dsimp only [eBlk]
            rw [tprBlkEmb_apply,
              dite_eq_left (show (Fin.castAdd 1 ⟨(q.1 - n) % n, _⟩ : ℕ) < n from Nat.mod_lt _ hn)]
            simp only [Fin.val_castAdd]
            have hdm := Nat.div_add_mod (q.1 - n) n
            rw [mul_comm] at hdm; omega
          · rw [dite_eq_right h2]
            by_cases h3 : q.1 < n + m * n + m * aU
            · rw [dite_eq_left h3]
              have haU_pos : 0 < aU := Nat.pos_of_ne_zero fun h0 => by
                rw [h0, mul_zero] at h3; omega
              congr 1; apply Fin.ext
              dsimp only [eBlk]; rw [tprBlkEmb_apply]
              have hmod_lt := Nat.mod_lt (q.1 - (n + m * n)) haU_pos
              rw [dite_eq_right (by simp only [Fin.val_castAdd]; omega),
                dite_eq_left (by simp only [Fin.val_castAdd]; omega)]
              simp only [Fin.val_castAdd]
              have hdm := Nat.div_add_mod (q.1 - (n + m * n)) aU
              rw [mul_comm] at hdm; omega
            · rw [dite_eq_right h3]
              by_cases h4 : q.1 < n + m * n + m * aU + m
              · exact (hzflg ⟨q.1 - (n + m * n + m * aU), by omega⟩).symm.trans (by
                  congr 1; exact Fin.ext (by dsimp; omega))
              · have hqL : q = Fin.last ((n + m * n) + aTot) := Fin.ext (by
                  dsimp only [Fin.last, N] at q ⊢; omega)
                rw [hqL, hzL])
      (fun Ubits _ => Finset.prod_congr rfl fun j _ => by rw [hmkZ_comp])
  rw [hsum_eq]
  trans (∏ _j : Fin m, ∑ u : BitString (n + aU), ‖ψOut.ofLp (joinBits u (oneStr 1))‖ ^ 2)
  · exact (Fintype.prod_sum fun (_j : Fin m) (u : BitString (n + aU)) =>
      ‖ψOut.ofLp (joinBits u (oneStr 1))‖ ^ 2).symm
  · simp_rw [hψOut_true]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Claim `clm:thm:parallel_rep_trunc_1`** (`arXiv:2601.03243`, §C.1):
for every `c ≥ 1`, there exist a constant depth `D` and a polynomially bounded size function `s(n)`
such that for every `n ≥ 1` and `m = n * (Nat.log 2 n + 1) ^ c`, there is a `QAC` circuit `C` of
depth `≤ D` and size `≤ s n` that, on input `|φ_x⟩ = |x⟩ ⊗ |W_x⟩^{⊗ m}` (plus ancillas), outputs
`1` with probability `1` when `2 * weight x = n`, and outputs `0` with probability at least
`1 - (1 - 1 / n^2)^m` when `2 * weight x ≠ n`. -/
theorem clm_parallel_rep_trunc_1 (c : ℕ) :
    ∃ (D : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
      ∀ n : ℕ, 1 ≤ n →
        let m := n * (Nat.log 2 n + 1) ^ c
        ∃ (a : ℕ) (C : LayeredCircuit ((n + m * n) + a + 1)),
          C.IsOver QACGateSet ∧ C.depth ≤ D ∧ C.size ≤ s n ∧
          ∀ x : BitString n,
            (2 * weight x = n →
              measureProb (C.eval (tensorState (n := n + m * n) (m := a + 1)
                (phiState m x) (ket (zeroStr (a + 1)))))
                (lastQubitEvent (n + m * n) a true) = 1) ∧
            (2 * weight x ≠ n →
              1 - (1 - 1 / (n : ℝ) ^ 2) ^ m ≤
                measureProb (C.eval (tensorState (n := n + m * n) (m := a + 1)
                  (phiState m x) (ket (zeroStr (a + 1)))))
                  (lastQubitEvent (n + m * n) a false)) := by
  obtain ⟨dW, sW, hsW_poly, hW⟩ := thm_exact_w_1
  have hlog_poly : PolynomiallyBounded (fun n => Nat.log 2 n + 1) :=
    polynomiallyBounded_iff_le.mpr ⟨1, 1, fun n => by
      simp only [one_mul, pow_one]; exact Nat.succ_le_succ (Nat.log_le_self 2 n)⟩
  let mFn (n : ℕ) : ℕ := n * (Nat.log 2 n + 1) ^ c
  have hm_poly : PolynomiallyBounded mFn :=
    PolynomiallyBounded.id.mul (hlog_poly.pow c)
  let sTop (n : ℕ) : ℕ := n + mFn n * n + mFn n * (3 * sW n + 2 * n + 4) + 2
  have hsTop_poly : PolynomiallyBounded sTop :=
    ((PolynomiallyBounded.id.add (hm_poly.mul PolynomiallyBounded.id)).add
      (hm_poly.mul (((PolynomiallyBounded.const 3).mul hsW_poly).add
        ((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id) |>.add
        (PolynomiallyBounded.const 4)))).add (PolynomiallyBounded.const 2)
  refine ⟨dW + 4, sTop, hsTop_poly, fun n hn => ?_⟩
  dsimp only
  let m := n * (Nat.log 2 n + 1) ^ c
  have hm_pos : 1 ≤ m := Nat.mul_pos hn (Nat.pow_pos (Nat.succ_pos _))
  obtain ⟨aU, U, hUB, hUd, hUs, hUprep⟩ := hW n hn
  obtain ⟨C, hCB, hCd, hCg, hCprob⟩ := parallel_w_test_of_prep hn hm_pos U hUB hUprep
  refine ⟨m * (aU + 1), C, hCB, by omega, ?_, fun x => ⟨fun hEq => ?_, fun hNe => ?_⟩⟩
  · have hUs' : U.gateCount + (n + aU) ≤ sW n := by
      rwa [LayeredCircuit.size_eq_gateCount_add] at hUs
    have hmul : m * (aU + 1 + (U.gateCount + 2 * (n + aU) + 3)) ≤
        m * (3 * sW n + 2 * n + 4) := Nat.mul_le_mul_left m (by omega)
    have hexp : m * (aU + 1 + (U.gateCount + 2 * (n + aU) + 3)) =
        m * (aU + 1) + m * (U.gateCount + 2 * (n + aU) + 3) := by ring
    rw [LayeredCircuit.size_eq_gateCount_add]
    dsimp only [sTop, mFn, m] at hmul hexp hCg ⊢
    omega
  · rw [hCprob x]
    have h0 : ((n : ℝ) - 2 * (weight x : ℝ)) / (n : ℝ) = 0 := by
      have : (n : ℝ) = 2 * (weight x : ℝ) := by exact_mod_cast hEq.symm
      rw [this, sub_self, zero_div]
    rw [h0, zero_pow two_ne_zero, sub_zero, one_pow]
  · have htot : measureProb (C.eval (tensorState (n := n + m * n) (m := m * (aU + 1) + 1)
          (phiState m x) (ket (zeroStr (m * (aU + 1) + 1)))))
        (lastQubitEvent (n + m * n) (m * (aU + 1)) true) +
        measureProb (C.eval (tensorState (n := n + m * n) (m := m * (aU + 1) + 1)
          (phiState m x) (ket (zeroStr (m * (aU + 1) + 1)))))
          (lastQubitEvent (n + m * n) (m * (aU + 1)) false) = 1 := by
      have hdisj : Disjoint (lastQubitEvent (n + m * n) (m * (aU + 1)) true)
          (lastQubitEvent (n + m * n) (m * (aU + 1)) false) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        have hb1 := (Finset.mem_filter.mp h1).2
        have hb2 := (Finset.mem_filter.mp h2).2
        rw [hb1] at hb2; cases hb2
      have hun : lastQubitEvent (n + m * n) (m * (aU + 1)) true ∪
          lastQubitEvent (n + m * n) (m * (aU + 1)) false = Finset.univ := by
        ext z; simp only [Finset.mem_union, mem_lastQubitEvent_iff, Finset.mem_univ]
        cases z (Fin.last ((n + m * n) + m * (aU + 1))) <;> simp
      rw [measureProb, measureProb, ← Finset.sum_union hdisj, hun, ← measureProb,
        measureProb_univ, LinearIsometryEquiv.norm_map,
        norm_tensorState, phiState, norm_tensorState, norm_ket, norm_wPhaseTensor hn x, norm_ket]
      norm_num
    have hge : 1 / (n : ℝ) ^ 2 ≤ (((n : ℝ) - 2 * (weight x : ℝ)) / (n : ℝ)) ^ 2 := by
      have hdiff_ne : ((n : ℤ) - 2 * (weight x : ℤ)) ≠ 0 := by omega
      have habs : (1 : ℝ) ≤ |(n : ℝ) - 2 * (weight x : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |(n : ℤ) - 2 * (weight x : ℤ)| := Int.one_le_abs hdiff_ne
        have h2 : (1 : ℝ) ≤ ((|(n : ℤ) - 2 * (weight x : ℤ)| : ℤ) : ℝ) := by exact_mod_cast h1
        simpa [Int.cast_abs] using h2
      have hsq : (1 : ℝ) ≤ ((n : ℝ) - 2 * (weight x : ℝ)) ^ 2 := by
        nlinarith [sq_abs ((n : ℝ) - 2 * (weight x : ℝ))]
      rw [div_pow]
      exact div_le_div_of_nonneg_right hsq (by positivity)
    have hle_pow : (1 - (((n : ℝ) - 2 * (weight x : ℝ)) / (n : ℝ)) ^ 2) ^ m ≤
        (1 - 1 / (n : ℝ) ^ 2) ^ m := by
      have hnn : 0 ≤ 1 - (((n : ℝ) - 2 * (weight x : ℝ)) / (n : ℝ)) ^ 2 := by
        have hw : (weight x : ℝ) ≤ (n : ℝ) := by exact_mod_cast weight_le_length x
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        have habs : |((n : ℝ) - 2 * (weight x : ℝ)) / (n : ℝ)| ≤ 1 := by
          rw [abs_div, abs_of_pos hn_pos, div_le_one hn_pos, abs_le]
          constructor <;> linarith
        have h0 : 0 ≤ |((n : ℝ) - 2 * (weight x : ℝ)) / (n : ℝ)| := abs_nonneg _
        nlinarith [sq_abs (((n : ℝ) - 2 * (weight x : ℝ)) / (n : ℝ))]
      exact pow_le_pow_left₀ hnn (by linarith) m
    rw [hCprob x] at htot
    linarith


end Papers.arxiv_2601_03243
