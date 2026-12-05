module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syed Asad Shah, A. Yavuz Oruc, "On the
   Reachability Problem in Quantum Petri Nets", arXiv:2608.21428,
   https://arxiv.org/abs/2608.21428. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Papers.arxiv_2608_21428.TransitionOperator
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase I of Algorithm 1: Coherent Superposition over Reachable Markings

Formalizes Phase I (Steps 1–6) of Algorithm 1 (`main.tex:151-204`) of Shah and Oruc, *On the
Reachability Problem in Quantum Petri Nets* (`arXiv:2608.21428`).

## Main definitions

* `Papers.arxiv_2608_21428.AlgoBasis` and `Papers.arxiv_2608_21428.AlgoState`: full quantum
  register state space of Algorithm 1 (marking register `M`, `p` ancillary transition registers
  `α₁, ..., α_p`, and `p` firing registers `h₁, ..., h_p`).
* `Papers.arxiv_2608_21428.walshHadamardMatrix` and `Papers.arxiv_2608_21428.hadamardStepOp`:
  Walsh–Hadamard transform $H^{\otimes w_T}$ built directly from `Cslib.Quantum.Gate.hadamardMatrix`
  (Algorithm 1, Step 4).
* `Papers.arxiv_2608_21428.encodeInitOp`, `Papers.arxiv_2608_21428.transitionStepOp`,
  `Papers.arxiv_2608_21428.phaseIOp` ($A$), and `Papers.arxiv_2608_21428.phaseIState`
  ($\lvert\Psi_p\rangle = A\lvert 0\rangle$): Phase I of Algorithm 1 (Steps 3–6).
* `Papers.arxiv_2608_21428.traceMarking`, `Papers.arxiv_2608_21428.traceFired`, and
  `Papers.arxiv_2608_21428.solutionCount`: exact deterministic branch traces and solution counts.

## Main results

* `Papers.arxiv_2608_21428.card_algoBasis`: exact Hilbert-space dimension
  $2^{m\lceil\log_2(n+1)\rceil + p\lceil\log_2(k+1)\rceil + p}$.
* `Papers.arxiv_2608_21428.phaseIState_eq_sum_ket`: exact closed form of the Phase-I
  superposition over all $(2^{\lceil\log_2(k+1)\rceil})^p$ transition-register branches.
* `Papers.arxiv_2608_21428.card_phaseI_support`: exact Phase-I computational search-space size
  $N_{\mathrm{Phase\,I}} = (2^{\lceil\log_2(k+1)\rceil})^p$.
* `Papers.arxiv_2608_21428.reachableWithin_iff_zero_lt_solutionCount`: Phase-I exact
  reachability support equivalence.
-/

public section

namespace Papers.arxiv_2608_21428

open Finset Cslib.Quantum

universe u v

private theorem sum_ofLp_apply {ι κ : Type*} (s : Finset κ) (f : κ → EuclideanSpace ℂ ι)
    (x : ι) : (∑ k ∈ s, f k).ofLp x = ∑ k ∈ s, (f k).ofLp x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

section WalshHadamard

/-- Equivalence between `Fin 2` and `Bool` sending `0 ↦ false`, `1 ↦ true`. -/
private def finTwoEquivBool : Fin 2 ≃ Bool where
  toFun i := decide (i.val = 1)
  invFun b := if b then 1 else 0
  left_inv i := by fin_cases i <;> rfl
  right_inv b := by cases b <;> rfl

/-- Binary-string equivalence `Fin (2 ^ w) ≃ (Fin w → Bool)` sending `0 ↦ fun _ ↦ false`. -/
def finTwoPowEquivBits : (w : ℕ) → Fin (2 ^ w) ≃ (Fin w → Bool)
  | 0 =>
    { toFun := fun _ ↦ Fin.elim0
      invFun := fun _ ↦ ⟨0, by norm_num⟩
      left_inv := fun x ↦ Fin.ext (by have h := x.isLt; simp only [pow_zero] at h; omega)
      right_inv := fun f ↦ funext fun i ↦ Fin.elim0 i }
  | w + 1 =>
    (finCongr (by ring : 2 ^ (w + 1) = 2 * 2 ^ w)).trans <|
      finProdFinEquiv.symm.trans <|
        (Equiv.prodCongr finTwoEquivBool (finTwoPowEquivBits w)).trans <|
          (Fin.consEquiv (fun _ : Fin (w + 1) ↦ Bool))

/-- `finTwoPowEquivBits w` maps `0 : Fin (2 ^ w)` to the all-`false` bitstring. -/
theorem finTwoPowEquivBits_zero (w : ℕ) :
    finTwoPowEquivBits w ⟨0, by positivity⟩ = fun _ ↦ false := by
  induction w with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ w ih =>
    have hprod : finProdFinEquiv.symm (finCongr (by ring : 2 ^ (w + 1) = 2 * 2 ^ w)
        ⟨0, by positivity⟩) = (⟨0, by norm_num⟩, ⟨0, by positivity⟩) := by
      apply finProdFinEquiv.injective
      simp [finProdFinEquiv]
    change (Fin.consEquiv (fun _ ↦ Bool))
        (Equiv.prodCongr finTwoEquivBool (finTwoPowEquivBits w)
          (finProdFinEquiv.symm (finCongr (by ring : 2 ^ (w + 1) = 2 * 2 ^ w)
            ⟨0, by positivity⟩))) = fun _ ↦ false
    rw [hprod]
    simp only [Equiv.prodCongr_apply, Prod.map_apply, finTwoEquivBool, Equiv.coe_fn_mk,
      Nat.zero_ne_one, decide_false, ih, Fin.consEquiv_apply]
    funext i
    refine Fin.cases rfl (fun _ ↦ rfl) i

/-- `w`-qubit Walsh–Hadamard matrix $H^{\otimes w}$ on bitstrings `Fin w → Bool`, defined directly
from `Cslib.Quantum.Gate.hadamardMatrix`. -/
noncomputable def walshHadamardMatrixBits (w : ℕ) : Matrix (Fin w → Bool) (Fin w → Bool) ℂ :=
  Matrix.of fun y x ↦ ∏ i : Fin w, Gate.hadamardMatrix (y i) (x i)

private theorem hadamardMatrix_mul_self_apply (a c : Bool) :
    ∑ b : Bool, Gate.hadamardMatrix a b * Gate.hadamardMatrix b c =
      if a = c then (1 : ℂ) else 0 := by
  have hmul : Gate.hadamardMatrix * Gate.hadamardMatrix = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp Gate.hadamardMatrix_mem_unitaryGroup
    rwa [Gate.star_hadamardMatrix] at h
  have hentry := congrArg (fun M : Matrix Bool Bool ℂ ↦ M a c) hmul
  simpa [Matrix.mul_apply, Matrix.one_apply] using hentry

private theorem star_hadamardMatrix_apply (a b : Bool) :
    star (Gate.hadamardMatrix b a) = Gate.hadamardMatrix a b := by
  have hstar : Gate.hadamardMatrix.conjTranspose = Gate.hadamardMatrix := by
    simpa [Matrix.star_eq_conjTranspose] using Gate.star_hadamardMatrix
  have hentry := congrArg (fun M : Matrix Bool Bool ℂ ↦ M a b) hstar
  simpa [Matrix.conjTranspose_apply] using hentry

/-- The bitstring Walsh–Hadamard matrix is Hermitian. -/
theorem walshHadamardMatrixBits_conjTranspose (w : ℕ) :
    (walshHadamardMatrixBits w).conjTranspose = walshHadamardMatrixBits w := by
  ext y x
  simp only [Matrix.conjTranspose_apply, walshHadamardMatrixBits, Matrix.of_apply, star_prod]
  exact Finset.prod_congr rfl fun i _ ↦ star_hadamardMatrix_apply (y i) (x i)

/-- The bitstring Walsh–Hadamard matrix is involutive ($H^{\otimes w} H^{\otimes w} = I$). -/
theorem walshHadamardMatrixBits_mul_self (w : ℕ) :
    walshHadamardMatrixBits w * walshHadamardMatrixBits w = 1 := by
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [walshHadamardMatrixBits, Matrix.of_apply]
  calc
    ∑ z : Fin w → Bool,
        (∏ i : Fin w, Gate.hadamardMatrix (y i) (z i)) *
          (∏ i : Fin w, Gate.hadamardMatrix (z i) (x i))
      = ∑ z : Fin w → Bool, ∏ i : Fin w,
          Gate.hadamardMatrix (y i) (z i) * Gate.hadamardMatrix (z i) (x i) :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.prod_mul_distrib).symm
    _ = ∏ i : Fin w, ∑ b : Bool, Gate.hadamardMatrix (y i) b * Gate.hadamardMatrix b (x i) :=
        (Fintype.prod_sum fun i b ↦
          Gate.hadamardMatrix (y i) b * Gate.hadamardMatrix b (x i)).symm
    _ = ∏ i : Fin w, (if y i = x i then (1 : ℂ) else 0) :=
        Finset.prod_congr rfl fun i _ ↦ hadamardMatrix_mul_self_apply (y i) (x i)
    _ = if y = x then 1 else 0 := by
        by_cases h : y = x
        · subst h; simp
        · simp only [h, ite_false]
          have hex : ∃ i : Fin w, y i ≠ x i := by
            by_contra hall
            push Not at hall
            exact h (funext hall)
          obtain ⟨i, hi⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Every entry in the all-`false` column of $H^{\otimes w}$ equals $(2^w)^{-1/2}$. -/
theorem walshHadamardMatrixBits_apply_false (w : ℕ) (y : Fin w → Bool) :
    walshHadamardMatrixBits w y (fun _ ↦ false) = (((Real.sqrt (2 ^ w : ℕ) : ℝ) : ℂ))⁻¹ := by
  have hcol : ∀ b : Bool, Gate.hadamardMatrix b false = (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ := by
    intro b
    have h0 : Gate.hadamardMatrix b false =
        (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ false) := by
      simp [Gate.hadamard, Gate.hadamardMatrix]
    rw [h0, Gate.hadamard_apply]
    simp
  have hsqrt_pow : (Real.sqrt 2) ^ w = Real.sqrt ((2 ^ w : ℕ) : ℝ) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [← pow_mul, mul_comm w 2, pow_mul, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by positivity)]
    norm_cast
  simp only [walshHadamardMatrixBits, Matrix.of_apply]
  calc
    ∏ i : Fin w, Gate.hadamardMatrix (y i) false
      = ∏ _i : Fin w, (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ := Finset.prod_congr rfl fun i _ ↦ hcol (y i)
    _ = ((((Real.sqrt 2 : ℝ) : ℂ))⁻¹) ^ w := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (((Real.sqrt (2 ^ w : ℕ) : ℝ) : ℂ))⁻¹ := by
        rw [inv_pow, ← Complex.ofReal_pow, hsqrt_pow]

/-- Walsh–Hadamard matrix on `Fin (2 ^ w)` transported from `Fin w → Bool` via
`finTwoPowEquivBits`. -/
noncomputable def walshHadamardMatrix (w : ℕ) : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ :=
  Matrix.of fun y x ↦ walshHadamardMatrixBits w (finTwoPowEquivBits w y) (finTwoPowEquivBits w x)

/-- `walshHadamardMatrix w` is Hermitian. -/
theorem walshHadamardMatrix_conjTranspose (w : ℕ) :
    (walshHadamardMatrix w).conjTranspose = walshHadamardMatrix w := by
  ext y x
  have h := congrArg (fun M : Matrix (Fin w → Bool) (Fin w → Bool) ℂ ↦
    M (finTwoPowEquivBits w y) (finTwoPowEquivBits w x)) (walshHadamardMatrixBits_conjTranspose w)
  simpa [walshHadamardMatrix, Matrix.conjTranspose_apply] using h

/-- `walshHadamardMatrix w` is involutive ($H^{\otimes w} H^{\otimes w} = I$). -/
theorem walshHadamardMatrix_mul_self (w : ℕ) :
    walshHadamardMatrix w * walshHadamardMatrix w = 1 := by
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      ∑ z : Fin (2 ^ w), walshHadamardMatrix w y z * walshHadamardMatrix w z x =
        ∑ b : Fin w → Bool,
          walshHadamardMatrixBits w (finTwoPowEquivBits w y) b *
            walshHadamardMatrixBits w b (finTwoPowEquivBits w x) :=
    Fintype.sum_equiv (finTwoPowEquivBits w) _ _ fun _ ↦ rfl
  rw [hsum]
  have hentry := congrArg (fun M : Matrix (Fin w → Bool) (Fin w → Bool) ℂ ↦
    M (finTwoPowEquivBits w y) (finTwoPowEquivBits w x)) (walshHadamardMatrixBits_mul_self w)
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry
  rw [hentry]
  simp [(finTwoPowEquivBits w).injective.eq_iff]

/-- Applying `walshHadamardMatrix w` to `0` yields uniform amplitude $(2^w)^{-1/2}$ on every
basis state `y : Fin (2 ^ w)`. -/
theorem walshHadamardMatrix_apply_zero (w : ℕ) (y : Fin (2 ^ w)) :
    walshHadamardMatrix w y ⟨0, by positivity⟩ = (((Real.sqrt (2 ^ w : ℕ) : ℝ) : ℂ))⁻¹ := by
  simp only [walshHadamardMatrix, Matrix.of_apply, finTwoPowEquivBits_zero]
  exact walshHadamardMatrixBits_apply_false w (finTwoPowEquivBits w y)

/-- `walshHadamardMatrix w` preserves the $\ell^2$ norm of any vector `v : Fin (2 ^ w) → ℂ`. -/
private theorem sum_norm_sq_walshHadamard (w : ℕ) (v : Fin (2 ^ w) → ℂ) :
    ∑ y : Fin (2 ^ w), ‖∑ x : Fin (2 ^ w), walshHadamardMatrix w y x * v x‖ ^ 2 =
      ∑ x : Fin (2 ^ w), ‖v x‖ ^ 2 := by
  have hre : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := fun z ↦ by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hmul : ∀ x₁ x₂ : Fin (2 ^ w),
      ∑ y : Fin (2 ^ w), star (walshHadamardMatrix w y x₁) * walshHadamardMatrix w y x₂ =
        if x₁ = x₂ then (1 : ℂ) else 0 := by
    intro x₁ x₂
    have h1 := congrArg (fun M : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ ↦ M x₁ x₂)
      (walshHadamardMatrix_mul_self w)
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    refine (Finset.sum_congr rfl fun y _ ↦ ?_).trans h1
    have hct := congrArg (fun M : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ ↦ M x₁ y)
      (walshHadamardMatrix_conjTranspose w)
    simp only [Matrix.conjTranspose_apply] at hct
    rw [hct]
  have hcomplex :
      ∑ y : Fin (2 ^ w),
          star (∑ x : Fin (2 ^ w), walshHadamardMatrix w y x * v x) *
            (∑ x : Fin (2 ^ w), walshHadamardMatrix w y x * v x) =
        ∑ x : Fin (2 ^ w), star (v x) * v x := by
    calc
      ∑ y : Fin (2 ^ w),
          star (∑ x : Fin (2 ^ w), walshHadamardMatrix w y x * v x) *
            (∑ x : Fin (2 ^ w), walshHadamardMatrix w y x * v x)
        = ∑ y : Fin (2 ^ w), ∑ x₁ : Fin (2 ^ w), ∑ x₂ : Fin (2 ^ w),
            (star (walshHadamardMatrix w y x₁) * walshHadamardMatrix w y x₂) *
              (star (v x₁) * v x₂) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
          rw [star_mul']
          ring
      _ = ∑ x₁ : Fin (2 ^ w), ∑ x₂ : Fin (2 ^ w),
            (∑ y : Fin (2 ^ w),
              star (walshHadamardMatrix w y x₁) * walshHadamardMatrix w y x₂) *
              (star (v x₁) * v x₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
          rw [Finset.sum_mul]
      _ = ∑ x₁ : Fin (2 ^ w), ∑ x₂ : Fin (2 ^ w),
            (if x₁ = x₂ then (1 : ℂ) else 0) * (star (v x₁) * v x₂) := by
          refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
          rw [hmul x₁ x₂]
      _ = ∑ x₁ : Fin (2 ^ w), star (v x₁) * v x₁ := by
          refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
          rw [Finset.sum_eq_single x₁]
          · simp
          · intro x₂ _ hx; simp [Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ x₁) h
  calc
    ∑ y : Fin (2 ^ w), ‖∑ x : Fin (2 ^ w), walshHadamardMatrix w y x * v x‖ ^ 2
      = ∑ y : Fin (2 ^ w),
          (star (∑ x : Fin (2 ^ w), walshHadamardMatrix w y x * v x) *
            (∑ x : Fin (2 ^ w), walshHadamardMatrix w y x * v x)).re :=
        Finset.sum_congr rfl fun y _ ↦ hre _
    _ = (∑ y : Fin (2 ^ w),
          star (∑ x : Fin (2 ^ w), walshHadamardMatrix w y x * v x) *
            (∑ x : Fin (2 ^ w), walshHadamardMatrix w y x * v x)).re := by
        rw [Complex.re_sum]
    _ = (∑ x : Fin (2 ^ w), star (v x) * v x).re := by rw [hcomplex]
    _ = ∑ x : Fin (2 ^ w), (star (v x) * v x).re := by rw [Complex.re_sum]
    _ = ∑ x : Fin (2 ^ w), ‖v x‖ ^ 2 := Finset.sum_congr rfl fun x _ ↦ (hre _).symm

end WalshHadamard

section AlgorithmState

/-- Full computational basis of Algorithm 1 (`main.tex:153-175`):
`(M, α, h)` comprising the marking register `M`, `p` ancillary transition registers `α₁, ..., α_p`,
and `p` firing qubits `h₁, ..., h_p`. -/
abbrev AlgoBasis (P : Type u) (T : Type v) [Fintype T] (n p : ℕ) :=
  MarkingReg P n × (Fin p → Fin (2 ^ transWidth (Fintype.card T))) × (Fin p → Bool)

/-- Full quantum state space `ℂ^{AlgoBasis P T n p}` of Algorithm 1. -/
abbrev AlgoState (P : Type u) (T : Type v) [Fintype T] (n p : ℕ) :=
  EuclideanSpace ℂ (AlgoBasis P T n p)

/-- The all-zero computational basis state $|0\rangle_M |0\rangle_{\vec\alpha} |0\rangle_{\vec h}$
of the entire Algorithm 1 quantum register (`main.tex:232-234`). -/
def zeroBasis (P : Type u) (T : Type v) [Fintype T] (n p : ℕ) : AlgoBasis P T n p :=
  (fun _ ↦ ⟨0, by positivity⟩, fun _ ↦ idleTrans (Fintype.card T), fun _ ↦ false)

/-- The dimension of the Algorithm 1 Hilbert space is exactly
$2^{m \lceil \log_2(n + 1) \rceil + p \lceil \log_2(k + 1) \rceil + p}$, matching the total
Phase-I qubit count (`main.tex:914-915`). -/
theorem card_algoBasis (P : Type u) (T : Type v) [Fintype P] [Fintype T] [DecidableEq P]
    (n p : ℕ) :
    Fintype.card (AlgoBasis P T n p) = 2 ^ totalQubits (Fintype.card P) n (Fintype.card T) p := by
  simp only [Fintype.card_prod, card_markingReg, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, totalQubits_eq]
  rw [← pow_mul, mul_comm (transWidth (Fintype.card T)) p, ← pow_add, ← pow_add, add_assoc]

variable {P : Type u} {T : Type v} [Fintype P] [Fintype T] [DecidableEq P]

/-- Step 3 permutation (`main.tex:171-175`): reversibly shifts the marking register by `μ₀` modulo
`2 ^ placeWidth n`, mapping `|0⟩_M |0⟩_α |0⟩_h ↦ |μ₀⟩_M |0⟩_α |0⟩_h`. -/
def encodeInitEquiv (n p : ℕ) (μ₀ : MarkingReg P n) : Equiv.Perm (AlgoBasis P T n p) where
  toFun x := (fun q ↦ finModAdd (2 ^ placeWidth n) (by positivity) (x.1 q) (μ₀ q).val, x.2)
  invFun x := (fun q ↦ finModAdd (2 ^ placeWidth n) (by positivity) (x.1 q) (-(μ₀ q).val), x.2)
  left_inv x := by
    rcases x with ⟨r, α, h⟩
    refine Prod.ext ?_ rfl
    funext q
    dsimp only
    rw [finModAdd_add, add_neg_cancel, finModAdd_zero]
  right_inv x := by
    rcases x with ⟨r, α, h⟩
    refine Prod.ext ?_ rfl
    funext q
    dsimp only
    rw [finModAdd_add, neg_add_cancel, finModAdd_zero]

/-- Step 3 unitary operator (`main.tex:171-175`) encoding `μ₀` into the marking register `M`. -/
noncomputable def encodeInitOp (n p : ℕ) (μ₀ : MarkingReg P n) :
    AlgoState P T n p ≃ₗᵢ[ℂ] AlgoState P T n p :=
  permLinearIsometryEquiv (encodeInitEquiv n p μ₀)

/-- `encodeInitOp` prepares `|μ₀⟩|0⟩|0⟩` from the all-zero state `|0⟩`. -/
theorem encodeInitOp_ket_zero (n p : ℕ) (μ₀ : MarkingReg P n) :
    encodeInitOp (T := T) n p μ₀ (ket (zeroBasis P T n p)) =
      ket (μ₀, fun _ ↦ idleTrans (Fintype.card T), fun _ ↦ false) := by
  rw [encodeInitOp, permLinearIsometryEquiv_ket]
  congr 1
  refine Prod.ext ?_ rfl
  funext q
  apply Fin.ext
  dsimp only [encodeInitEquiv, Equiv.coe_fn_mk, zeroBasis]
  have hlt : ((μ₀ q).val : ℤ) < ((2 ^ placeWidth n : ℕ) : ℤ) := Nat.cast_lt.mpr (μ₀ q).isLt
  have hval := finModAdd_val_of_bounds (2 ^ placeWidth n) (by positivity)
    ⟨0, by positivity⟩ ((μ₀ q).val : ℤ) (by simp) (by simpa using hlt)
  simpa using Int.ofNat.inj hval

/-- Step 4 unitary operator (`main.tex:180-182`): applies the Walsh–Hadamard transform
$H^{\otimes w_T}$ to the `i`-th ancillary transition register `α_i`, leaving the marking register,
other transition registers, and firing registers untouched. -/
noncomputable def hadamardStepOp (n p : ℕ) (i : Fin p) :
    AlgoState P T n p ≃ₗᵢ[ℂ] AlgoState P T n p where
  toFun ψ := WithLp.toLp 2 fun x ↦
    ∑ a' : Fin (2 ^ transWidth (Fintype.card T)),
      walshHadamardMatrix (transWidth (Fintype.card T)) (x.2.1 i) a' *
        ψ.ofLp (x.1, Function.update x.2.1 i a', x.2.2)
  map_add' ψ φ := by
    ext x
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext x
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ ↦ by ring
  invFun ψ := WithLp.toLp 2 fun x ↦
    ∑ a' : Fin (2 ^ transWidth (Fintype.card T)),
      walshHadamardMatrix (transWidth (Fintype.card T)) (x.2.1 i) a' *
        ψ.ofLp (x.1, Function.update x.2.1 i a', x.2.2)
  left_inv ψ := by
    ext x
    calc
      ∑ a' : Fin (2 ^ transWidth (Fintype.card T)),
          walshHadamardMatrix (transWidth (Fintype.card T)) (x.2.1 i) a' *
            ∑ a'' : Fin (2 ^ transWidth (Fintype.card T)),
              walshHadamardMatrix (transWidth (Fintype.card T))
                (Function.update x.2.1 i a' i) a'' *
                ψ.ofLp (x.1, Function.update (Function.update x.2.1 i a') i a'', x.2.2)
        = ∑ a'' : Fin (2 ^ transWidth (Fintype.card T)),
            (∑ a' : Fin (2 ^ transWidth (Fintype.card T)),
              walshHadamardMatrix (transWidth (Fintype.card T)) (x.2.1 i) a' *
                walshHadamardMatrix (transWidth (Fintype.card T)) a' a'') *
              ψ.ofLp (x.1, Function.update x.2.1 i a'', x.2.2) := by
          simp_rw [Function.update_self, Function.update_idem, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a'' _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a' _ ↦ by ring
      _ = ∑ a'' : Fin (2 ^ transWidth (Fintype.card T)),
            (if x.2.1 i = a'' then (1 : ℂ) else 0) *
              ψ.ofLp (x.1, Function.update x.2.1 i a'', x.2.2) := by
          refine Finset.sum_congr rfl fun a'' _ ↦ ?_
          have h := congrArg (fun M : Matrix _ _ ℂ ↦ M (x.2.1 i) a'')
            (walshHadamardMatrix_mul_self (transWidth (Fintype.card T)))
          rw [Matrix.mul_apply, Matrix.one_apply] at h
          rw [h]
      _ = ψ.ofLp x := by
          rw [Finset.sum_eq_single (x.2.1 i)]
          · simp [Function.update_eq_self]
          · intro a'' _ ha; simp [Ne.symm ha]
          · intro h; exact absurd (Finset.mem_univ (x.2.1 i)) h
  right_inv ψ := by
    ext x
    calc
      ∑ a' : Fin (2 ^ transWidth (Fintype.card T)),
          walshHadamardMatrix (transWidth (Fintype.card T)) (x.2.1 i) a' *
            ∑ a'' : Fin (2 ^ transWidth (Fintype.card T)),
              walshHadamardMatrix (transWidth (Fintype.card T))
                (Function.update x.2.1 i a' i) a'' *
                ψ.ofLp (x.1, Function.update (Function.update x.2.1 i a') i a'', x.2.2)
        = ∑ a'' : Fin (2 ^ transWidth (Fintype.card T)),
            (∑ a' : Fin (2 ^ transWidth (Fintype.card T)),
              walshHadamardMatrix (transWidth (Fintype.card T)) (x.2.1 i) a' *
                walshHadamardMatrix (transWidth (Fintype.card T)) a' a'') *
              ψ.ofLp (x.1, Function.update x.2.1 i a'', x.2.2) := by
          simp_rw [Function.update_self, Function.update_idem, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a'' _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a' _ ↦ by ring
      _ = ∑ a'' : Fin (2 ^ transWidth (Fintype.card T)),
            (if x.2.1 i = a'' then (1 : ℂ) else 0) *
              ψ.ofLp (x.1, Function.update x.2.1 i a'', x.2.2) := by
          refine Finset.sum_congr rfl fun a'' _ ↦ ?_
          have h := congrArg (fun M : Matrix _ _ ℂ ↦ M (x.2.1 i) a'')
            (walshHadamardMatrix_mul_self (transWidth (Fintype.card T)))
          rw [Matrix.mul_apply, Matrix.one_apply] at h
          rw [h]
      _ = ψ.ofLp x := by
          rw [Finset.sum_eq_single (x.2.1 i)]
          · simp [Function.update_eq_self]
          · intro a'' _ ha; simp [Ne.symm ha]
          · intro h; exact absurd (Finset.mem_univ (x.2.1 i)) h
  norm_map' ψ := by
    set wT := transWidth (Fintype.card T)
    let eSplit := Equiv.piSplitAt i (fun _ : Fin p ↦ Fin (2 ^ wT))
    have hsq :
        ‖WithLp.toLp 2 (fun x : AlgoBasis P T n p ↦
          ∑ a' : Fin (2 ^ wT), walshHadamardMatrix wT (x.2.1 i) a' *
            ψ.ofLp (x.1, Function.update x.2.1 i a', x.2.2))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      have hL := Fintype.sum_equiv eSplit.symm
        (fun pair : Fin (2 ^ wT) × (∀ j : {j : Fin p // j ≠ i}, Fin (2 ^ wT)) ↦
          ‖∑ a' : Fin (2 ^ wT), walshHadamardMatrix wT ((eSplit.symm pair) i) a' *
            ψ.ofLp (r, Function.update (eSplit.symm pair) i a', h)‖ ^ 2)
        (fun α : Fin p → Fin (2 ^ wT) ↦
          ‖∑ a' : Fin (2 ^ wT), walshHadamardMatrix wT (α i) a' *
            ψ.ofLp (r, Function.update α i a', h)‖ ^ 2)
        (fun _ ↦ rfl)
      have hR := Fintype.sum_equiv eSplit.symm
        (fun pair : Fin (2 ^ wT) × (∀ j : {j : Fin p // j ≠ i}, Fin (2 ^ wT)) ↦
          ‖ψ.ofLp (r, eSplit.symm pair, h)‖ ^ 2)
        (fun α : Fin p → Fin (2 ^ wT) ↦ ‖ψ.ofLp (r, α, h)‖ ^ 2)
        (fun _ ↦ rfl)
      rw [← hL, ← hR, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun rest _ ↦ ?_
      have hupd : ∀ a a' : Fin (2 ^ wT),
          Function.update (eSplit.symm (a, rest)) i a' = eSplit.symm (a', rest) := by
        intro a a'
        apply eSplit.injective
        apply Prod.ext
        · simp [eSplit]
        · funext j
          have h1 : (eSplit.symm (a, rest)) j.1 = rest j :=
            congrFun (congrArg Prod.snd (eSplit.apply_symm_apply (a, rest))) j
          have h2 : (eSplit.symm (a', rest)) j.1 = rest j :=
            congrFun (congrArg Prod.snd (eSplit.apply_symm_apply (a', rest))) j
          simp only [eSplit, Equiv.piSplitAt_apply, Function.update_of_ne j.2]
          exact h1.trans h2.symm
      have hfirst : ∀ a : Fin (2 ^ wT), (eSplit.symm (a, rest)) i = a := fun a ↦ by
        simp [eSplit]
      simp_rw [hfirst, hupd]
      exact sum_norm_sq_walshHadamard wT fun a' ↦ ψ.ofLp (r, eSplit.symm (a', rest), h)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Applying `hadamardStepOp n p i` to a basis state whose `i`-th transition register is `|0⟩`
prepares the uniform superposition over all `2 ^ transWidth |T|` values of `α_i`. -/
theorem hadamardStepOp_ket_idle (n p : ℕ) (i : Fin p) (r : MarkingReg P n)
    (α : Fin p → Fin (2 ^ transWidth (Fintype.card T))) (h : Fin p → Bool)
    (hαi : α i = idleTrans (Fintype.card T)) :
    hadamardStepOp (P := P) (T := T) n p i (ket (r, α, h)) =
      (((Real.sqrt (2 ^ transWidth (Fintype.card T) : ℕ) : ℝ) : ℂ)⁻¹) •
        ∑ a : Fin (2 ^ transWidth (Fintype.card T)), ket (r, Function.update α i a, h) := by
  ext y
  rcases y with ⟨ry, αy, hy⟩
  rw [PiLp.smul_apply, smul_eq_mul, sum_ofLp_apply]
  change ∑ a' : Fin (2 ^ transWidth (Fintype.card T)),
      walshHadamardMatrix (transWidth (Fintype.card T)) (αy i) a' *
        (ket (r, α, h)).ofLp (ry, Function.update αy i a', hy) =
    (((Real.sqrt (2 ^ transWidth (Fintype.card T) : ℕ) : ℝ) : ℂ)⁻¹) *
      ∑ a : Fin (2 ^ transWidth (Fintype.card T)),
        (ket (r, Function.update α i a, h)).ofLp (ry, αy, hy)
  by_cases hmatch : ry = r ∧ hy = h ∧ ∀ j : Fin p, j ≠ i → αy j = α j
  · rcases hmatch with ⟨rfl, rfl, hrest⟩
    have hαeq : Function.update αy i (idleTrans (Fintype.card T)) = α := by
      funext j
      by_cases hji : j = i
      · subst hji; simp [hαi]
      · simp [Function.update_of_ne hji, hrest j hji]
    have hαeq2 : Function.update α i (αy i) = αy := by
      funext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji, hrest j hji]
    have hL : ∑ a' : Fin (2 ^ transWidth (Fintype.card T)),
        walshHadamardMatrix (transWidth (Fintype.card T)) (αy i) a' *
          (ket (ry, α, hy)).ofLp (ry, Function.update αy i a', hy) =
        walshHadamardMatrix (transWidth (Fintype.card T)) (αy i) (idleTrans (Fintype.card T)) := by
      rw [Finset.sum_eq_single (idleTrans (Fintype.card T))]
      · simp [ket_apply, hαeq]
      · intro a' _ ha'
        have hne : Function.update αy i a' ≠ α := fun hc ↦ by
          have hv := congrFun hc i
          simp only [Function.update_self, hαi] at hv
          exact ha' hv
        simp [ket_apply, hne]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    have hR : ∑ a : Fin (2 ^ transWidth (Fintype.card T)),
        (ket (ry, Function.update α i a, hy)).ofLp (ry, αy, hy) = 1 := by
      rw [Finset.sum_eq_single (αy i)]
      · simp [ket_apply, hαeq2]
      · intro a _ ha
        have hne : αy ≠ Function.update α i a := fun hc ↦ by
          have hv := congrFun hc i
          simp only [Function.update_self] at hv
          exact ha hv.symm
        simp [ket_apply, hne]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    rw [hL, hR, mul_one]
    have hidle : idleTrans (Fintype.card T) = ⟨0, by positivity⟩ :=
      Fin.ext (idleTrans_val (Fintype.card T))
    rw [hidle]
    exact walshHadamardMatrix_apply_zero (transWidth (Fintype.card T)) (αy i)
  · have hL : ∀ a', (ket (r, α, h)).ofLp (ry, Function.update αy i a', hy) = 0 := by
      intro a'
      rw [ket_apply]
      have hne : (ry, Function.update αy i a', hy) ≠ (r, α, h) := by
        intro hc
        rcases Prod.mk.inj hc with ⟨hr, h2⟩
        rcases Prod.mk.inj h2 with ⟨hα, hh⟩
        apply hmatch
        refine ⟨hr, hh, fun j hj ↦ ?_⟩
        have := congrFun hα j
        simpa [Function.update_of_ne hj] using this
      simp [hne]
    have hR : ∀ a, (ket (r, Function.update α i a, h)).ofLp (ry, αy, hy) = 0 := by
      intro a
      rw [ket_apply]
      have hne : (ry, αy, hy) ≠ (r, Function.update α i a, h) := by
        intro hc
        rcases Prod.mk.inj hc with ⟨hr, h2⟩
        rcases Prod.mk.inj h2 with ⟨hα, hh⟩
        apply hmatch
        refine ⟨hr, hh, fun j hj ↦ ?_⟩
        have := congrFun hα j
        simpa [Function.update_of_ne hj] using this
      simp [hne]
    simp_rw [hL, hR]
    simp

variable [DecidableEq T]

/-- Step 5 basis permutation (`main.tex:186-199`): applies `transitionStepEquiv N eT n` to
`(M, α_i, h_i)` while fixing all other transition and firing registers. -/
def transitionStepFullEquiv (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) (n p : ℕ)
    (i : Fin p) : Equiv.Perm (AlgoBasis P T n p) where
  toFun x :=
    let res := transitionStepEquiv N eT n (x.1, x.2.1 i, x.2.2 i)
    (res.1, x.2.1, Function.update x.2.2 i res.2.2)
  invFun x :=
    let res := (transitionStepEquiv N eT n).symm (x.1, x.2.1 i, x.2.2 i)
    (res.1, x.2.1, Function.update x.2.2 i res.2.2)
  left_inv x := by
    rcases x with ⟨r, α, h⟩
    have hmid : (transitionStepEquiv N eT n (r, α i, h i)).2.1 = α i :=
      transitionStepEquiv_snd_fst N eT n (r, α i, h i)
    have htriple :
        ((transitionStepEquiv N eT n (r, α i, h i)).1, α i,
          (transitionStepEquiv N eT n (r, α i, h i)).2.2) =
          transitionStepEquiv N eT n (r, α i, h i) :=
      Prod.ext rfl (Prod.ext hmid.symm rfl)
    dsimp only
    rw [Function.update_self, htriple, (transitionStepEquiv N eT n).symm_apply_apply]
    simp [Function.update_eq_self]
  right_inv x := by
    rcases x with ⟨r, α, h⟩
    have hmid : ((transitionStepEquiv N eT n).symm (r, α i, h i)).2.1 = α i :=
      transitionStepEquiv_symm_snd_fst N eT n (r, α i, h i)
    have htriple :
        (((transitionStepEquiv N eT n).symm (r, α i, h i)).1, α i,
          ((transitionStepEquiv N eT n).symm (r, α i, h i)).2.2) =
          (transitionStepEquiv N eT n).symm (r, α i, h i) :=
      Prod.ext rfl (Prod.ext hmid.symm rfl)
    dsimp only
    rw [Function.update_self, htriple, (transitionStepEquiv N eT n).apply_symm_apply]
    simp [Function.update_eq_self]

/-- Step 5 unitary operator (`main.tex:186-199`) applying $U_T$ to `(M, α_i, h_i)`. -/
noncomputable def transitionStepOp (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) (n p : ℕ)
    (i : Fin p) : AlgoState P T n p ≃ₗᵢ[ℂ] AlgoState P T n p :=
  permLinearIsometryEquiv (transitionStepFullEquiv N eT n p i)

/-- Unitary composition of the first `m ≤ p` iterations of Steps 4–5 of Algorithm 1. -/
noncomputable def phaseILoop (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) (n p : ℕ) :
    (m : ℕ) → m ≤ p → AlgoState P T n p ≃ₗᵢ[ℂ] AlgoState P T n p
  | 0, _ => LinearIsometryEquiv.refl ℂ _
  | m + 1, hm =>
    (phaseILoop N eT n p m (Nat.le_of_succ_le hm)).trans
      ((hadamardStepOp n p ⟨m, hm⟩).trans (transitionStepOp N eT n p ⟨m, hm⟩))

/-- **Step 6 (`main.tex:202-204`)**: the reversible Phase-I state-preparation operator $A$,
composing Step 3 (`encodeInitOp`) with `p` iterations of Steps 4–5 (`phaseILoop`). -/
noncomputable def phaseIOp (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) (n p : ℕ)
    (μ₀ : MarkingReg P n) : AlgoState P T n p ≃ₗᵢ[ℂ] AlgoState P T n p :=
  (encodeInitOp n p μ₀).trans (phaseILoop N eT n p p le_rfl)

/-- The Phase-I quantum state $\lvert\Psi_p\rangle = A \lvert 0\rangle$. -/
noncomputable def phaseIState (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) (n p : ℕ)
    (μ₀ : MarkingReg P n) : AlgoState P T n p :=
  phaseIOp N eT n p μ₀ (ket (zeroBasis P T n p))

/-- `phaseIState` is the image of the all-zero state under `phaseIOp`. -/
theorem phaseIState_eq_phaseIOp_ket_zero (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T))
    (n p : ℕ) (μ₀ : MarkingReg P n) :
    phaseIState N eT n p μ₀ = phaseIOp N eT n p μ₀ (ket (zeroBasis P T n p)) := by rfl

/-- The Phase-I state is a unit vector (`‖A |0⟩‖ = 1`). -/
theorem norm_phaseIState (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) (n p : ℕ)
    (μ₀ : MarkingReg P n) : ‖phaseIState N eT n p μ₀‖ = 1 := by
  rw [phaseIState, LinearIsometryEquiv.norm_map, norm_ket]

end AlgorithmState

section PhaseIAnalysis

variable {P : Type u} {T : Type v} [Fintype P] [Fintype T] [DecidableEq P] [DecidableEq T]

/-- Deterministic marking after simulating the first `m ≤ p` transition codes of `α` from `μ₀`. -/
def traceMarkingSteps (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) {p : ℕ}
    (μ₀ : P → ℕ) (α : Fin p → Fin (2 ^ transWidth (Fintype.card T))) :
    (m : ℕ) → m ≤ p → P → ℕ
  | 0, _ => μ₀
  | m + 1, hm => stepMarking N eT (α ⟨m, hm⟩) (traceMarkingSteps N eT μ₀ α m (Nat.le_of_succ_le hm))

/-- Deterministic firing-register bits after simulating the first `m ≤ p` transition codes of `α`
from `μ₀`. -/
def traceFiredSteps (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) {p : ℕ}
    (μ₀ : P → ℕ) (α : Fin p → Fin (2 ^ transWidth (Fintype.card T))) :
    (m : ℕ) → m ≤ p → Fin p → Bool
  | 0, _ => fun _ ↦ false
  | m + 1, hm =>
    let prevM := traceMarkingSteps N eT μ₀ α m (Nat.le_of_succ_le hm)
    let prevH := traceFiredSteps N eT μ₀ α m (Nat.le_of_succ_le hm)
    Function.update prevH ⟨m, hm⟩ (stepFired N eT (α ⟨m, hm⟩) prevM)

/-- Final marking reached along branch `α : Fin p → Fin K` after all `p` iterations of Phase I. -/
def traceMarking (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) {p : ℕ}
    (μ₀ : P → ℕ) (α : Fin p → Fin (2 ^ transWidth (Fintype.card T))) : P → ℕ :=
  traceMarkingSteps N eT μ₀ α p le_rfl

/-- Base case of `traceMarkingSteps`: `0` steps leaves `μ₀` unchanged. -/
theorem traceMarkingSteps_zero (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) {p : ℕ}
    (μ₀ : P → ℕ) (α : Fin p → Fin (2 ^ transWidth (Fintype.card T))) (h0 : 0 ≤ p) :
    traceMarkingSteps N eT μ₀ α 0 h0 = μ₀ := by rfl

/-- Step recurrence for `traceMarkingSteps`. -/
theorem traceMarkingSteps_succ (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) {p : ℕ}
    (μ₀ : P → ℕ) (α : Fin p → Fin (2 ^ transWidth (Fintype.card T))) (m : ℕ) (hm : m + 1 ≤ p) :
    traceMarkingSteps N eT μ₀ α (m + 1) hm =
      stepMarking N eT (α ⟨m, hm⟩) (traceMarkingSteps N eT μ₀ α m (Nat.le_of_succ_le hm)) := by rfl

/-- `traceMarking` evaluates `traceMarkingSteps` at full depth `p`. -/
theorem traceMarking_eq_steps (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) {p : ℕ}
    (μ₀ : P → ℕ) (α : Fin p → Fin (2 ^ transWidth (Fintype.card T))) :
    traceMarking N eT μ₀ α = traceMarkingSteps N eT μ₀ α p le_rfl := by rfl

/-- Final firing-register bitvector along branch `α` after all `p` iterations of Phase I. -/
def traceFired (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) {p : ℕ}
    (μ₀ : P → ℕ) (α : Fin p → Fin (2 ^ transWidth (Fintype.card T))) : Fin p → Bool :=
  traceFiredSteps N eT μ₀ α p le_rfl

/-- Number of Phase-I branches `α : Fin p → Fin (2 ^ transWidth |T|)` whose final marking equals
target marking `μ_d` ($M$ in Footnote 5, `main.tex:220-221`). -/
def solutionCount (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) (p : ℕ)
    (μ₀ μ_d : P → ℕ) : ℕ :=
  (Finset.univ.filter fun α : Fin p → Fin (2 ^ transWidth (Fintype.card T)) ↦
    traceMarking N eT μ₀ α = μ_d).card

/-- Card characterization of `solutionCount`. -/
theorem solutionCount_eq (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) (p : ℕ)
    (μ₀ μ_d : P → ℕ) :
    solutionCount N eT p μ₀ μ_d =
      (Finset.univ.filter fun α : Fin p → Fin (2 ^ transWidth (Fintype.card T)) ↦
        traceMarking N eT μ₀ α = μ_d).card := by rfl

/-- `solutionCount` is bounded above by the total number of Phase-I branches
`(2 ^ transWidth |T|) ^ p`. -/
theorem solutionCount_le (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) (p : ℕ)
    (μ₀ μ_d : P → ℕ) :
    solutionCount N eT p μ₀ μ_d ≤ (2 ^ transWidth (Fintype.card T)) ^ p := by
  calc
    solutionCount N eT p μ₀ μ_d ≤ (Finset.univ : Finset (Fin p → _)).card :=
      Finset.card_filter_le _ _
    _ = (2 ^ transWidth (Fintype.card T)) ^ p := by
      simp [Fintype.card_fin]

private theorem sum_traceMarkingSteps_eq (N : QPNNet P T) (hcons : N.IsConservative)
    (eT : T ≃ Fin (Fintype.card T)) {p : ℕ} (μ₀ : P → ℕ)
    (α : Fin p → Fin (2 ^ transWidth (Fintype.card T))) (m : ℕ) (hm : m ≤ p) :
    ∑ q : P, traceMarkingSteps N eT μ₀ α m hm q = ∑ q : P, μ₀ q := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [traceMarkingSteps, sum_stepMarking_eq N hcons eT, ih (Nat.le_of_succ_le hm)]

private theorem traceMarkingSteps_le (N : QPNNet P T) (hcons : N.IsConservative)
    (eT : T ≃ Fin (Fintype.card T)) {n p : ℕ} {μ₀ : P → ℕ} (hsum : ∑ q : P, μ₀ q ≤ n)
    (α : Fin p → Fin (2 ^ transWidth (Fintype.card T))) (m : ℕ) (hm : m ≤ p) (q : P) :
    traceMarkingSteps N eT μ₀ α m hm q ≤ n := by
  have h1 : traceMarkingSteps N eT μ₀ α m hm q ≤
      ∑ r : P, traceMarkingSteps N eT μ₀ α m hm r :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)
  rw [sum_traceMarkingSteps_eq N hcons eT μ₀ α m hm] at h1
  exact h1.trans hsum

/-- In a conservative QPN with `∑ q, μ₀ q ≤ n`, every place count in `traceMarking N eT μ₀ α` is
bounded by `n`. -/
theorem traceMarking_le (N : QPNNet P T) (hcons : N.IsConservative)
    (eT : T ≃ Fin (Fintype.card T)) {n p : ℕ} {μ₀ : P → ℕ} (hsum : ∑ q : P, μ₀ q ≤ n)
    (α : Fin p → Fin (2 ^ transWidth (Fintype.card T))) (q : P) :
    traceMarking N eT μ₀ α q ≤ n :=
  traceMarkingSteps_le N hcons eT hsum α p le_rfl q

private theorem traceMarkingSteps_congr (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) {p : ℕ}
    (μ₀ : P → ℕ) {α β : Fin p → Fin (2 ^ transWidth (Fintype.card T))} (m : ℕ) (hm : m ≤ p)
    (hagree : ∀ j : Fin p, j.val < m → α j = β j) :
    traceMarkingSteps N eT μ₀ α m hm = traceMarkingSteps N eT μ₀ β m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [traceMarkingSteps]
    rw [hagree ⟨m, hm⟩ (Nat.lt_succ_self m),
      ih (Nat.le_of_succ_le hm) (fun j hj ↦ hagree j (Nat.lt_succ_of_lt hj))]

private theorem traceFiredSteps_congr (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) {p : ℕ}
    (μ₀ : P → ℕ) {α β : Fin p → Fin (2 ^ transWidth (Fintype.card T))} (m : ℕ) (hm : m ≤ p)
    (hagree : ∀ j : Fin p, j.val < m → α j = β j) :
    traceFiredSteps N eT μ₀ α m hm = traceFiredSteps N eT μ₀ β m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [traceFiredSteps]
    rw [hagree ⟨m, hm⟩ (Nat.lt_succ_self m),
      traceMarkingSteps_congr N eT μ₀ m (Nat.le_of_succ_le hm)
        (fun j hj ↦ hagree j (Nat.lt_succ_of_lt hj)),
      ih (Nat.le_of_succ_le hm) (fun j hj ↦ hagree j (Nat.lt_succ_of_lt hj))]

private theorem traceFiredSteps_of_ge (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) {p : ℕ}
    (μ₀ : P → ℕ) (α : Fin p → Fin (2 ^ transWidth (Fintype.card T))) (m : ℕ) (hm : m ≤ p)
    (j : Fin p) (hj : m ≤ j.val) :
    traceFiredSteps N eT μ₀ α m hm j = false := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hne : j ≠ ⟨m, hm⟩ := fun hc ↦ by
      have hv : j.val = m := congrArg Fin.val hc
      omega
    simp only [traceFiredSteps, Function.update_of_ne hne]
    exact ih (Nat.le_of_succ_le hm) (by omega)

private theorem phaseILoop_ket_init (N : QPNNet P T) (hcons : N.IsConservative)
    (eT : T ≃ Fin (Fintype.card T)) {n p : ℕ} {μ₀ : P → ℕ}
    (hsum : ∑ q : P, μ₀ q ≤ n) (hμ₀ : ∀ q, μ₀ q ≤ n) (m : ℕ) (hm : m ≤ p) :
    phaseILoop N eT n p m hm
        (ket (encodeMarking n μ₀ hμ₀, fun _ ↦ idleTrans (Fintype.card T), fun _ ↦ false)) =
      (((Real.sqrt ((2 ^ transWidth (Fintype.card T)) ^ m : ℕ) : ℝ) : ℂ)⁻¹) •
        ∑ α ∈ Finset.univ.filter (fun α : Fin p → Fin (2 ^ transWidth (Fintype.card T)) ↦
            ∀ j : Fin p, m ≤ j.val → α j = idleTrans (Fintype.card T)),
          ket (encodeMarking n (traceMarkingSteps N eT μ₀ α m hm)
              (traceMarkingSteps_le N hcons eT hsum α m hm),
            α, traceFiredSteps N eT μ₀ α m hm) := by
  set K := 2 ^ transWidth (Fintype.card T)
  induction m with
  | zero =>
    have hfilt : Finset.univ.filter (fun α : Fin p → Fin K ↦
        ∀ j : Fin p, 0 ≤ j.val → α j = idleTrans (Fintype.card T)) =
        {fun _ ↦ idleTrans (Fintype.card T)} := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Nat.zero_le, forall_const]
      exact ⟨fun h ↦ funext h, fun h j ↦ congrFun h j⟩
    rw [hfilt]
    simp [phaseILoop, traceMarkingSteps, traceFiredSteps]
  | succ m ih =>
    have hm' : m ≤ p := Nat.le_of_succ_le hm
    simp only [phaseILoop, LinearIsometryEquiv.trans_apply]
    rw [ih hm', map_smul, map_smul, map_sum, map_sum]
    have hterm :
        ∀ α ∈ Finset.univ.filter (fun α : Fin p → Fin K ↦
            ∀ j : Fin p, m ≤ j.val → α j = idleTrans (Fintype.card T)),
          transitionStepOp N eT n p ⟨m, hm⟩
            (hadamardStepOp n p ⟨m, hm⟩
              (ket (encodeMarking n (traceMarkingSteps N eT μ₀ α m hm')
                  (traceMarkingSteps_le N hcons eT hsum α m hm'),
                α, traceFiredSteps N eT μ₀ α m hm'))) =
            (((Real.sqrt (K : ℕ) : ℝ) : ℂ)⁻¹) •
              ∑ a : Fin K,
                ket (encodeMarking n
                    (traceMarkingSteps N eT μ₀ (Function.update α ⟨m, hm⟩ a) (m + 1) hm)
                    (traceMarkingSteps_le N hcons eT hsum (Function.update α ⟨m, hm⟩ a)
                      (m + 1) hm),
                  Function.update α ⟨m, hm⟩ a,
                  traceFiredSteps N eT μ₀ (Function.update α ⟨m, hm⟩ a) (m + 1) hm) := by
      intro α hα
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
      rw [hadamardStepOp_ket_idle n p ⟨m, hm⟩ _ α _ (hα ⟨m, hm⟩ le_rfl), map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [transitionStepOp, permLinearIsometryEquiv_ket]
      congr 1
      have hagree : ∀ j : Fin p, j.val < m → Function.update α ⟨m, hm⟩ a j = α j := by
        intro j hj
        have hne : j ≠ ⟨m, hm⟩ := fun hc ↦ by
          have hv : j.val = m := congrArg Fin.val hc
          omega
        exact Function.update_of_ne hne a α
      have hM_eq : traceMarkingSteps N eT μ₀ (Function.update α ⟨m, hm⟩ a) m hm' =
          traceMarkingSteps N eT μ₀ α m hm' :=
        traceMarkingSteps_congr N eT μ₀ m hm' hagree
      have hH_eq : traceFiredSteps N eT μ₀ (Function.update α ⟨m, hm⟩ a) m hm' =
          traceFiredSteps N eT μ₀ α m hm' :=
        traceFiredSteps_congr N eT μ₀ m hm' hagree
      have hfired0 : traceFiredSteps N eT μ₀ α m hm' ⟨m, hm⟩ = false :=
        traceFiredSteps_of_ge N eT μ₀ α m hm' ⟨m, hm⟩ le_rfl
      have hsum_m : ∑ q : P, traceMarkingSteps N eT μ₀ α m hm' q ≤ n := by
        rw [sum_traceMarkingSteps_eq N hcons eT μ₀ α m hm']
        exact hsum
      have hstep := transitionStepEquiv_encode_false N hcons eT a hsum_m
        (traceMarkingSteps_le N hcons eT hsum α m hm')
      dsimp only [transitionStepFullEquiv, Equiv.coe_fn_mk]
      rw [Function.update_self, hfired0, hstep]
      refine Prod.ext ?_ (Prod.ext rfl ?_)
      · exact encodeMarking_congr n _ _ (by simp only [traceMarkingSteps, Function.update_self,
          hM_eq])
      · simp only [traceFiredSteps, Function.update_self, hM_eq, hH_eq]
    rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, smul_smul]
    have hcoeff :
        (((Real.sqrt (K ^ m : ℕ) : ℝ) : ℂ)⁻¹) * (((Real.sqrt (K : ℕ) : ℝ) : ℂ)⁻¹) =
          (((Real.sqrt (K ^ (m + 1) : ℕ) : ℝ) : ℂ)⁻¹) := by
      rw [← mul_inv, ← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _), pow_succ]
      norm_cast
    rw [hcoeff]
    congr 1
    rw [← Finset.sum_product']
    refine Finset.sum_nbij (fun pair : (Fin p → Fin K) × Fin K ↦
        Function.update pair.1 ⟨m, hm⟩ pair.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro ⟨α, a⟩ hmem
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        and_true] at hmem ⊢
      intro j hj
      have hne : j ≠ ⟨m, hm⟩ := fun hc ↦ by
        have hv : j.val = m := congrArg Fin.val hc
        omega
      rw [Function.update_of_ne hne]
      exact hmem j (by omega)
    · intro ⟨α₁, a₁⟩ h₁ ⟨α₂, a₂⟩ h₂ heq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        and_true] at h₁ h₂
      have ha : a₁ = a₂ := by
        have := congrFun heq ⟨m, hm⟩
        simpa using this
      have hα : α₁ = α₂ := by
        funext j
        by_cases hj : j = ⟨m, hm⟩
        · subst hj
          rw [h₁ ⟨m, hm⟩ le_rfl, h₂ ⟨m, hm⟩ le_rfl]
        · have := congrFun heq j
          simpa [Function.update_of_ne hj] using this
      exact Prod.ext hα ha
    · intro β hβ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hβ
      refine ⟨(Function.update β ⟨m, hm⟩ (idleTrans (Fintype.card T)), β ⟨m, hm⟩), ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and, and_true]
        intro j hj
        by_cases hjm : j = ⟨m, hm⟩
        · subst hjm; simp
        · have hj' : m + 1 ≤ j.val := by
            have : j.val ≠ m := fun hc ↦ hjm (Fin.ext hc)
            omega
          rw [Function.update_of_ne hjm]
          exact hβ j hj'
      · simp [Function.update_idem, Function.update_eq_self]

/-- **Exact Phase-I State Formula**: on a conservative QPN with initial marking `μ₀` satisfying
`∑ q, μ₀ q ≤ n`, Phase I prepares the uniform superposition over all
$K^p = (2^{\lceil\log_2(k+1)\rceil})^p$ branches `(traceMarking μ₀ α, α, traceFired μ₀ α)`. -/
theorem phaseIState_eq_sum_ket (N : QPNNet P T) (hcons : N.IsConservative)
    (eT : T ≃ Fin (Fintype.card T)) {n p : ℕ} {μ₀ : P → ℕ}
    (hsum : ∑ q : P, μ₀ q ≤ n) (hμ₀ : ∀ q, μ₀ q ≤ n) :
    phaseIState N eT n p (encodeMarking n μ₀ hμ₀) =
      (((Real.sqrt ((2 ^ transWidth (Fintype.card T)) ^ p : ℕ) : ℝ) : ℂ)⁻¹) •
        ∑ α : Fin p → Fin (2 ^ transWidth (Fintype.card T)),
          ket (encodeMarking n (traceMarking N eT μ₀ α)
              (traceMarking_le N hcons eT hsum α),
            α, traceFired N eT μ₀ α) := by
  rw [phaseIState, phaseIOp, LinearIsometryEquiv.trans_apply, encodeInitOp_ket_zero,
    phaseILoop_ket_init N hcons eT hsum hμ₀ p le_rfl]
  have hfilt : Finset.univ.filter (fun α : Fin p → Fin (2 ^ transWidth (Fintype.card T)) ↦
      ∀ j : Fin p, p ≤ j.val → α j = idleTrans (Fintype.card T)) = Finset.univ := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro j hj
    exact absurd j.isLt (not_lt.mpr hj)
  rw [hfilt]
  rfl

/-- Coordinatewise amplitude of the Phase-I state `|Ψ_p⟩`. -/
theorem phaseIState_apply (N : QPNNet P T) (hcons : N.IsConservative)
    (eT : T ≃ Fin (Fintype.card T)) {n p : ℕ} {μ₀ : P → ℕ}
    (hsum : ∑ q : P, μ₀ q ≤ n) (hμ₀ : ∀ q, μ₀ q ≤ n) (x : AlgoBasis P T n p) :
    (phaseIState N eT n p (encodeMarking n μ₀ hμ₀)).ofLp x =
      if x.1 = encodeMarking n (traceMarking N eT μ₀ x.2.1)
            (traceMarking_le N hcons eT hsum x.2.1) ∧
          x.2.2 = traceFired N eT μ₀ x.2.1 then
        (((Real.sqrt ((2 ^ transWidth (Fintype.card T)) ^ p : ℕ) : ℝ) : ℂ)⁻¹)
      else 0 := by
  rw [phaseIState_eq_sum_ket N hcons eT hsum hμ₀]
  simp only [PiLp.smul_apply, smul_eq_mul, sum_ofLp_apply]
  rw [Finset.sum_eq_single x.2.1]
  · rcases x with ⟨r, α, h⟩
    simp only [ket_apply, Prod.mk.injEq, true_and]
    split_ifs <;> simp
  · intro α _ hα
    rw [ket_apply]
    have hne : x ≠ (encodeMarking n (traceMarking N eT μ₀ α)
        (traceMarking_le N hcons eT hsum α), α, traceFired N eT μ₀ α) := fun hc ↦
      hα (congrArg (fun b : AlgoBasis P T n p ↦ b.2.1) hc).symm
    simp [hne]
  · intro hc; exact absurd (Finset.mem_univ _) hc

/-- **Exact Phase-I Computational Search-Space Size**: because the ancillary transition registers
`α₁, ..., α_p` remain entangled with the marking register, the support of the Phase-I state
`|Ψ_p⟩` contains **exactly** `(2 ^ transWidth |T|) ^ p` computational basis states. -/
theorem card_phaseI_support (N : QPNNet P T) (hcons : N.IsConservative)
    (eT : T ≃ Fin (Fintype.card T)) {n p : ℕ} {μ₀ : P → ℕ}
    (hsum : ∑ q : P, μ₀ q ≤ n) (hμ₀ : ∀ q, μ₀ q ≤ n) :
    (Finset.univ.filter fun x : AlgoBasis P T n p ↦
        (phaseIState N eT n p (encodeMarking n μ₀ hμ₀)).ofLp x ≠ 0).card =
      (2 ^ transWidth (Fintype.card T)) ^ p := by
  have hKpos : (0 : ℝ) < ((2 ^ transWidth (Fintype.card T)) ^ p : ℕ) := by positivity
  have hamp_ne : (((Real.sqrt ((2 ^ transWidth (Fintype.card T)) ^ p : ℕ) : ℝ) : ℂ)⁻¹) ≠ 0 := by
    have hsqrt : (Real.sqrt ((2 ^ transWidth (Fintype.card T)) ^ p : ℕ) : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr hKpos).ne'
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hsqrt)
  let f : (Fin p → Fin (2 ^ transWidth (Fintype.card T))) → AlgoBasis P T n p := fun α ↦
    (encodeMarking n (traceMarking N eT μ₀ α) (traceMarking_le N hcons eT hsum α),
      α, traceFired N eT μ₀ α)
  have hfinj : Function.Injective f := fun α₁ α₂ h ↦ congrArg (fun b ↦ b.2.1) h
  have hset : (Finset.univ.filter fun x : AlgoBasis P T n p ↦
      (phaseIState N eT n p (encodeMarking n μ₀ hμ₀)).ofLp x ≠ 0) = Finset.univ.image f := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      phaseIState_apply N hcons eT hsum hμ₀]
    constructor
    · intro hne
      by_cases hcond : x.1 = encodeMarking n (traceMarking N eT μ₀ x.2.1)
            (traceMarking_le N hcons eT hsum x.2.1) ∧ x.2.2 = traceFired N eT μ₀ x.2.1
      · refine ⟨x.2.1, ?_⟩
        rcases x with ⟨r, α, h⟩
        rcases hcond with ⟨hr, hh⟩
        exact Prod.ext hr.symm (Prod.ext rfl hh.symm)
      · simp only [hcond, ite_false, ne_eq, not_true_eq_false] at hne
    · rintro ⟨α, rfl⟩
      simp only [f, and_self, ite_true]
      exact hamp_ne
  rw [hset, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

/-- Extract the valid firing sequence executed along the first `m ≤ p` steps of branch `α`. -/
private def extractSeqSteps (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) {p : ℕ}
    (μ₀ : P → ℕ) (α : Fin p → Fin (2 ^ transWidth (Fintype.card T))) :
    (m : ℕ) → m ≤ p → List T
  | 0, _ => []
  | m + 1, hm =>
    let prevM := traceMarkingSteps N eT μ₀ α m (Nat.le_of_succ_le hm)
    let prevSeq := extractSeqSteps N eT μ₀ α m (Nat.le_of_succ_le hm)
    match decodeTrans eT (α ⟨m, hm⟩) with
    | some t => if N.IsEnabled t prevM then prevSeq ++ [t] else prevSeq
    | none => prevSeq

private theorem extractSeqSteps_spec (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) {p : ℕ}
    (μ₀ : P → ℕ) (α : Fin p → Fin (2 ^ transWidth (Fintype.card T))) (m : ℕ) (hm : m ≤ p) :
    (extractSeqSteps N eT μ₀ α m hm).length ≤ m ∧
      N.FiresSeq μ₀ (extractSeqSteps N eT μ₀ α m hm) (traceMarkingSteps N eT μ₀ α m hm) := by
  induction m with
  | zero => exact ⟨le_rfl, .nil μ₀⟩
  | succ m ih =>
    have hm' : m ≤ p := Nat.le_of_succ_le hm
    obtain ⟨hlen, hseq⟩ := ih hm'
    simp only [extractSeqSteps, traceMarkingSteps]
    cases hdec : decodeTrans eT (α ⟨m, hm⟩) with
    | none =>
      rw [stepMarking_of_decodeTrans_none N eT hdec]
      exact ⟨Nat.le_succ_of_le hlen, hseq⟩
    | some t =>
      by_cases hen : N.IsEnabled t (traceMarkingSteps N eT μ₀ α m hm')
      · simp only [hen, ite_true]
        rw [stepMarking_of_decodeTrans_some_enabled N eT hdec hen]
        have hstep : N.FiresStep t (traceMarkingSteps N eT μ₀ α m hm')
            (N.fire t (traceMarkingSteps N eT μ₀ α m hm')) :=
          (N.firesStep_iff _ _ _).mpr ⟨hen, rfl⟩
        refine ⟨?_, hseq.append (.singleton hstep)⟩
        rw [List.length_append, List.length_singleton]
        omega
      · simp only [hen, ite_false]
        rw [stepMarking_of_decodeTrans_some_not_enabled N eT hdec hen]
        exact ⟨Nat.le_succ_of_le hlen, hseq⟩

/-- Pad a firing sequence `σ` of length `≤ p` with trailing idle codes `|0⟩` to produce a Phase-I
transition-register assignment `Fin p → Fin K`. -/
private def padSeqToBranch (eT : T ≃ Fin (Fintype.card T)) (p : ℕ) (σ : List T) :
    Fin p → Fin (2 ^ transWidth (Fintype.card T)) :=
  fun i ↦
    if hi : i.val < σ.length then encodeTrans eT (σ[i.val]'hi)
    else idleTrans (Fintype.card T)

private theorem traceMarkingSteps_padSeq (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) {p : ℕ}
    {μ₀ μ_d : P → ℕ} {σ : List T} (hseq : N.FiresSeq μ₀ σ μ_d) :
    ∀ (m : ℕ) (hm : m ≤ p), σ.length ≤ m →
      traceMarkingSteps N eT μ₀ (padSeqToBranch eT p σ) m hm = μ_d := by
  have hprefix : ∀ (k : ℕ) (σ₁ : List T) (μ₁ μ₂ : P → ℕ) (hk : σ₁.length = k),
      N.FiresSeq μ₁ σ₁ μ₂ →
      ∀ (m : ℕ) (hm : m ≤ p) (α : Fin p → Fin (2 ^ transWidth (Fintype.card T))),
        (∀ (j : Fin p) (hj : j.val < k), α j = encodeTrans eT (σ₁[j.val]'(hk.symm ▸ hj))) →
        (∀ j : Fin p, k ≤ j.val → j.val < m → α j = idleTrans (Fintype.card T)) →
        k ≤ m → traceMarkingSteps N eT μ₁ α m hm = μ₂ := by
    intro k
    induction k with
    | zero =>
      intro σ₁ μ₁ μ₂ hlen0 hseq0
      cases hseq0 with
      | nil _ =>
        intro m hm α _ hidle _
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [traceMarkingSteps]
          have h0 : α ⟨m, hm⟩ = idleTrans (Fintype.card T) :=
            hidle ⟨m, hm⟩ (Nat.zero_le _) (Nat.lt_succ_self m)
          rw [h0, stepMarking_of_decodeTrans_none N eT (decodeTrans_idleTrans eT)]
          exact ihm (Nat.le_of_succ_le hm)
            (fun j h1 h2 ↦ hidle j h1 (Nat.lt_succ_of_lt h2)) (Nat.zero_le _)
      | cons _ _ => simp at hlen0
    | succ k ihk =>
      intro σ₁ μ₁ μ₂ hlenk hseqk
      have hne : σ₁ ≠ [] := by intro hc; simp [hc] at hlenk
      have hdrop : σ₁ = σ₁.dropLast ++ [σ₁.getLast hne] := (List.dropLast_append_getLast hne).symm
      have hlen_dl : σ₁.dropLast.length = k := by
        rw [List.length_dropLast, hlenk]
        omega
      have hsplit : ∀ (l : List T) (t : T) (a c : P → ℕ),
          N.FiresSeq a (l ++ [t]) c → ∃ b, N.FiresSeq a l b ∧ N.FiresStep t b c := by
        intro l t a c hs
        induction l generalizing a with
        | nil =>
          cases hs with
          | cons hst hrest =>
            cases hrest with
            | nil _ => exact ⟨a, .nil a, hst⟩
        | cons x xs ihx =>
          cases hs with
          | cons hst hrest =>
            obtain ⟨b, hb1, hb2⟩ := ihx _ hrest
            exact ⟨b, .cons hst hb1, hb2⟩
      have hseq_split : N.FiresSeq μ₁ (σ₁.dropLast ++ [σ₁.getLast hne]) μ₂ := hdrop ▸ hseqk
      obtain ⟨μ_mid, hseq_dl, hlast_step⟩ :=
        hsplit σ₁.dropLast (σ₁.getLast hne) μ₁ μ₂ hseq_split
      obtain ⟨hlast_en, hlast_eq_fire⟩ := (N.firesStep_iff _ _ _).mp hlast_step
      intro m hm α hα_enc hidle hkm
      induction m with
      | zero => omega
      | succ m ihm =>
        by_cases hkm' : k + 1 ≤ m
        · simp only [traceMarkingSteps]
          have h0 : α ⟨m, hm⟩ = idleTrans (Fintype.card T) :=
            hidle ⟨m, hm⟩ hkm' (Nat.lt_succ_self m)
          rw [h0, stepMarking_of_decodeTrans_none N eT (decodeTrans_idleTrans eT)]
          exact ihm (Nat.le_of_succ_le hm)
            (fun j h1 h2 ↦ hidle j h1 (Nat.lt_succ_of_lt h2)) hkm'
        · have hm_eq : m = k := by omega
          subst hm_eq
          simp only [traceMarkingSteps]
          have hmid_eq : traceMarkingSteps N eT μ₁ α m (Nat.le_of_succ_le hm) = μ_mid := by
            refine ihk σ₁.dropLast μ₁ μ_mid hlen_dl hseq_dl m (Nat.le_of_succ_le hm) α ?_
              (fun j h1 h2 ↦ absurd h2 (not_lt.mpr h1)) le_rfl
            intro j hj
            have hj1 : j.val < m + 1 := Nat.lt_succ_of_lt hj
            have hget : σ₁[j.val]'(hlenk.symm ▸ hj1) = σ₁.dropLast[j.val]'(hlen_dl.symm ▸ hj) := by
              rw [List.getElem_dropLast]
            rw [← hget]
            exact hα_enc j hj1
          rw [hmid_eq]
          have hlast_eq : α ⟨m, hm⟩ = encodeTrans eT (σ₁.getLast hne) := by
            have hget : σ₁[m]'(hlenk.symm ▸ Nat.lt_succ_self m) = σ₁.getLast hne := by
              rw [List.getLast_eq_getElem]
              congr 1
              omega
            rw [← hget]
            exact hα_enc ⟨m, hm⟩ (Nat.lt_succ_self m)
          rw [hlast_eq, stepMarking_of_decodeTrans_some_enabled N eT
            (decodeTrans_encodeTrans eT _) hlast_en]
          exact hlast_eq_fire.symm
  intro m hm hlm
  refine hprefix σ.length σ μ₀ μ_d rfl hseq m hm (padSeqToBranch eT p σ) ?_ ?_ hlm
  · intro j hj
    simp [padSeqToBranch, hj]
  · intro j hj _
    have hnot : ¬ j.val < σ.length := not_lt.mpr hj
    simp [padSeqToBranch, hnot]

/-- **Phase-I Exact Reachability Equivalence** (`main.tex:301-305`): a target marking `μ_d` is
reachable from `μ₀` within `p` iterations iff at least one Phase-I branch ends at `μ_d`
(`0 < solutionCount N eT p μ₀ μ_d`). -/
theorem reachableWithin_iff_zero_lt_solutionCount (N : QPNNet P T)
    (eT : T ≃ Fin (Fintype.card T)) (p : ℕ) (μ₀ μ_d : P → ℕ) :
    N.ReachableWithin p μ₀ μ_d ↔ 0 < solutionCount N eT p μ₀ μ_d := by
  rw [N.reachableWithin_iff]
  unfold solutionCount
  rw [Finset.card_pos]
  constructor
  · rintro ⟨σ, hlen, hseq⟩
    refine ⟨padSeqToBranch eT p σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact traceMarkingSteps_padSeq N eT hseq p le_rfl hlen
  · rintro ⟨α, hα⟩
    have htr : traceMarking N eT μ₀ α = μ_d := (Finset.mem_filter.mp hα).2
    obtain ⟨hlen, hseq⟩ := extractSeqSteps_spec N eT μ₀ α p le_rfl
    exact ⟨extractSeqSteps N eT μ₀ α p le_rfl, hlen, htr ▸ hseq⟩

end PhaseIAnalysis

end Papers.arxiv_2608_21428
