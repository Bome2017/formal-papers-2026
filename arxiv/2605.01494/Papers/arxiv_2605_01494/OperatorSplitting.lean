module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter DelMastro, Daniel Appelö, Yingda
   Cheng, "Completely Positive and Trace Preserving Schemes with Tensor Train Compression for
   the Lindblad Equation", arXiv:2605.01494 (v1), https://arxiv.org/abs/2605.01494v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.FinitePauliGroup
public import PaperLib.NumericalAnalysis.LinearAlgebra.ExpTail
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Iterative Taylor Propagators and Symmetric Multi-Term Operator Splitting

Formalizes the effective Hamiltonian flow approximations and operator-splitting schemes from
`arXiv:2605.01494v1` under standard Lean axioms on complete complex Banach algebras and
finite-dimensional complex matrix algebras $\mathbb{C}^{n \times n}$:

1. **Effective Schrödinger Propagator and Iterative / Compressed Taylor Series**:
   `schrodingerFlow`, `taylorTermIter`, `taylorSumIter`, `compressedTaylorIter`, convergence to
   $\exp(B)$, $O(|h|^{K+1})$ truncation bounds, and MPO-compression perturbation stability.
2. **Commuting-Subset Exponential Factorization and Kronecker Locality**:
   `schrodingerFlow_sum_fin_of_commute` and Kronecker identity locality on matrix algebras.
3. **Symmetric Multi-Term Second-Order Operator Splitting**:
   `symmetricSplittingFlow`, exact time-reversibility, two-term Strang specialization, commuting
   exactness, and explicit global $O(|h|^3)$ local splitting error bounds without commutativity.
4. **Two-Term and Nested Three-Term Strang Splitting and Qubit Witnesses**:
   `strangFlow`, `nestedStrangFlow`, exact reductions to `symmetricSplittingFlow` at $P = 2, 3$,
   $O(|h|^3)$ error bounds, compressed device-flow stability, and non-commuting $2 \times 2$ Pauli
   witnesses (`QuantumInformation.{pauliXMatC, pauliYMat, pauliZMatC}`) with strict non-zero
   defect at $h = \pi / 2 > 0$.

## Main declarations

- `Papers.arxiv_2605_01494.schrodingerFlow`, `Papers.arxiv_2605_01494.schrodingerFlow_add`,
  `Papers.arxiv_2605_01494.schrodingerFlow_neg_mul`,
  `Papers.arxiv_2605_01494.hasDerivAt_schrodingerFlow`.
- `Papers.arxiv_2605_01494.taylorTermIter`, `Papers.arxiv_2605_01494.taylorSumIter`,
  `Papers.arxiv_2605_01494.taylorTermIter_eq`, `Papers.arxiv_2605_01494.taylorSumIter_eq_sum`,
  `Papers.arxiv_2605_01494.tendsto_taylorSumIter`,
  `Papers.arxiv_2605_01494.norm_schrodingerFlow_sub_taylorSumIter_le`.
- `Papers.arxiv_2605_01494.compressedTaylorIter`,
  `Papers.arxiv_2605_01494.compressedTaylorIter_zero_err`,
  `Papers.arxiv_2605_01494.norm_compressedTaylorIter_fst_sub_taylorSumIter_le`,
  `Papers.arxiv_2605_01494.norm_compressedTaylorIter_fst_sub_schrodingerFlow_le`.
- `Papers.arxiv_2605_01494.schrodingerFlow_sum_fin_of_commute`,
  `Papers.arxiv_2605_01494.matrix_schrodingerFlow_one_kronecker_one`.
- `Papers.arxiv_2605_01494.symmetricSplittingFlow`,
  `Papers.arxiv_2605_01494.symmetricSplittingFlow_mul_neg`,
  `Papers.arxiv_2605_01494.symmetricSplittingFlow_fin_two`,
  `Papers.arxiv_2605_01494.symmetricSplittingFlow_of_commute`,
  `Papers.arxiv_2605_01494.norm_symmetricSplittingFlow_sub_schrodingerFlow_le`,
  `Papers.arxiv_2605_01494.exists_norm_symmetricSplittingFlow_sub_le_cube`.
- `Papers.arxiv_2605_01494.strangFlow`, `Papers.arxiv_2605_01494.nestedStrangFlow`,
  `Papers.arxiv_2605_01494.strangFlow_eq_symmetricSplittingFlow`,
  `Papers.arxiv_2605_01494.nestedStrangFlow_eq_symmetricSplittingFlow`,
  `Papers.arxiv_2605_01494.norm_strangFlow_sub_schrodingerFlow_le`,
  `Papers.arxiv_2605_01494.norm_nestedStrangFlow_sub_schrodingerFlow_le`.
- `Papers.arxiv_2605_01494.not_commute_pauliX_pauliZ`,
  `Papers.arxiv_2605_01494.strangFlow_pauliX_pauliZ_pi_div_two_ne`,
  `Papers.arxiv_2605_01494.nestedStrangFlow_pauli_pi_div_two_ne`.

## Source correspondence

- `main.tex`, Section 4.5 (lines 575–596, Eqs. (4.15)–(4.16)).
- `supplement.tex`, Appendix B (lines 101–172, Eqs. (B.1)–(B.9)).
- `supplement.tex`, Appendix E (lines 289–312, Eqs. (E.10)–(E.14)).

## Formalization Notes

None. Note a minor index-order typographical swap $H^{(m,p)}$ for $H^{(p,m)}$ on the right-hand
side of Eq. (B.2) (`supplement.tex`, line 116), whose intended meaning $H^{(p,m)}$ is unambiguous
from Eq. (B.1) (`supplement.tex`, line 110).
-/

@[expose] public section
noncomputable section

open scoped Matrix Kronecker Topology

namespace Papers.arxiv_2605_01494

/-! ### 1. Algebraic and Topological Propagator Definitions -/

section AlgebraOnly

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Iterative stage term $\delta U^{(k)}$ of the exact Taylor series of $\exp(B)$, initialized at
$\delta U^{(0)} = 1$ with $\delta U^{(k+1)} = ((k + 1)^{-1} B)\, \delta U^{(k)}$. -/
def taylorTermIter (B : A) : ℕ → A
  | 0 => 1
  | k + 1 => ((k + 1 : ℂ)⁻¹ • B) * taylorTermIter B k

/-- Zeroth iterative Taylor term $\delta U^{(0)} = 1$. -/
@[simp, grind =] theorem taylorTermIter_zero (B : A) : taylorTermIter B 0 = 1 := rfl

/-- Step recurrence $\delta U^{(k+1)} = ((k + 1)^{-1} B)\, \delta U^{(k)}$ for `taylorTermIter`. -/
@[simp, grind =] theorem taylorTermIter_succ (B : A) (k : ℕ) :
    taylorTermIter B (k + 1) = ((k + 1 : ℂ)⁻¹ • B) * taylorTermIter B k := rfl

/-- Iterative partial sum $U^{(K)} = \sum_{k=0}^K \delta U^{(k)}$ of the Taylor series of
$\exp(B)$, initialized at $U^{(0)} = 1$ with $U^{(k+1)} = U^{(k)} + \delta U^{(k+1)}$. -/
def taylorSumIter (B : A) : ℕ → A
  | 0 => 1
  | k + 1 => taylorSumIter B k + taylorTermIter B (k + 1)

/-- Zeroth iterative Taylor partial sum $U^{(0)} = 1$. -/
@[simp, grind =] theorem taylorSumIter_zero (B : A) : taylorSumIter B 0 = 1 := rfl

/-- Step recurrence $U^{(k+1)} = U^{(k)} + \delta U^{(k+1)}$ for `taylorSumIter`. -/
@[simp, grind =] theorem taylorSumIter_succ (B : A) (k : ℕ) :
    taylorSumIter B (k + 1) = taylorSumIter B k + taylorTermIter B (k + 1) := rfl

/-- Compressed iterative Taylor state $(U^{(k)}, \delta U^{(k)})$ with additive stage
perturbations `errTerm` and `errSum`. -/
def compressedTaylorIter (B : A) (errTerm errSum : ℕ → A) : ℕ → A × A
  | 0 => (1, 1)
  | k + 1 =>
      let prev := compressedTaylorIter B errTerm errSum k
      let dU := ((k + 1 : ℂ)⁻¹ • B) * prev.2 + errTerm k
      (prev.1 + dU + errSum k, dU)

/-- Initial state $(1, 1)$ of `compressedTaylorIter`. -/
@[simp, grind =] theorem compressedTaylorIter_zero (B : A) (errTerm errSum : ℕ → A) :
    compressedTaylorIter B errTerm errSum 0 = (1, 1) := rfl

/-- Step recurrence for `compressedTaylorIter`. -/
@[simp, grind =] theorem compressedTaylorIter_succ (B : A) (errTerm errSum : ℕ → A) (k : ℕ) :
    compressedTaylorIter B errTerm errSum (k + 1) =
      let prev := compressedTaylorIter B errTerm errSum k
      let dU := ((k + 1 : ℂ)⁻¹ • B) * prev.2 + errTerm k
      (prev.1 + dU + errSum k, dU) := rfl

/-- Closed-form monomial identity $\delta U^{(k)} = (k!)^{-1} B^k$ for `taylorTermIter`. -/
theorem taylorTermIter_eq (B : A) (k : ℕ) :
    taylorTermIter B k = ((k.factorial : ℂ)⁻¹) • (B ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [taylorTermIter_succ, ih, smul_mul_smul_comm, ← pow_succ', Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv]

/-- Closed-form polynomial identity $U^{(K)} = \sum_{k=0}^K (k!)^{-1} B^k$ for `taylorSumIter`. -/
theorem taylorSumIter_eq_sum (B : A) (K : ℕ) :
    taylorSumIter B K = ∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹) • (B ^ k) := by
  induction K with
  | zero => simp
  | succ K ih => rw [taylorSumIter_succ, ih, taylorTermIter_eq, Finset.sum_range_succ _ (K + 1)]

/-- When all stagewise compression perturbations up to step $K$ vanish, `compressedTaylorIter`
coincides with `(taylorSumIter B K, taylorTermIter B K)`. -/
theorem compressedTaylorIter_eq_of_err_eq_zero (B : A) {errTerm errSum : ℕ → A} {K : ℕ}
    (herr : ∀ k < K, errTerm k = 0 ∧ errSum k = 0) :
    compressedTaylorIter B errTerm errSum K = (taylorSumIter B K, taylorTermIter B K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    obtain ⟨hT, hS⟩ := herr K (Nat.lt_succ_self K)
    simp [compressedTaylorIter_succ, ih fun k hk ↦ herr k (Nat.lt_succ_of_lt hk), hT, hS]

/-- Zero compression perturbations recover the exact iterative Taylor partial sum and stage term. -/
@[simp, grind =] theorem compressedTaylorIter_zero_err (B : A) (K : ℕ) :
    compressedTaylorIter B 0 0 K = (taylorSumIter B K, taylorTermIter B K) :=
  compressedTaylorIter_eq_of_err_eq_zero B fun _ _ ↦ ⟨rfl, rfl⟩

end AlgebraOnly

section TopologicalRing

variable {A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A] [IsTopologicalRing A]

/-- Effective Schrödinger propagator $U_h = \exp(-i h H_{\mathrm{eff}})$. -/
def schrodingerFlow (h : ℝ) (Heff : A) : A := NormedSpace.exp ((-Complex.I * (h : ℂ)) • Heff)

/-- Definitional unfolding of `schrodingerFlow`. -/
theorem schrodingerFlow_def (h : ℝ) (Heff : A) :
    schrodingerFlow h Heff = NormedSpace.exp ((-Complex.I * (h : ℂ)) • Heff) := rfl

/-- At zero step size $h = 0$, `schrodingerFlow` equals $1$. -/
@[simp, grind =] theorem schrodingerFlow_zero (Heff : A) : schrodingerFlow 0 Heff = 1 := by
  simp [schrodingerFlow]

/-- For zero generator $H_{\mathrm{eff}} = 0$, `schrodingerFlow` equals $1$. -/
@[simp, grind =] theorem schrodingerFlow_zero_right (h : ℝ) : schrodingerFlow h (0 : A) = 1 := by
  simp [schrodingerFlow]

/-- Symmetric $P$-term second-order operator-splitting propagator
$(\prod_{p=0}^{P-1} \exp(-i \frac{h}{2} H_p)) (\prod_{p=0}^{P-1} \exp(-i \frac{h}{2} H_{P-1-p}))$.
-/
def symmetricSplittingFlow {P : ℕ} (h : ℝ) (Hp : Fin P → A) : A :=
  ((List.finRange P).map (fun p ↦ schrodingerFlow (h / 2) (Hp p))).prod *
    (((List.finRange P).reverse).map (fun p ↦ schrodingerFlow (h / 2) (Hp p))).prod

/-- Definitional unfolding of `symmetricSplittingFlow`. -/
theorem symmetricSplittingFlow_def {P : ℕ} (h : ℝ) (Hp : Fin P → A) :
    symmetricSplittingFlow h Hp =
      ((List.finRange P).map (fun p ↦ schrodingerFlow (h / 2) (Hp p))).prod *
        (((List.finRange P).reverse).map (fun p ↦ schrodingerFlow (h / 2) (Hp p))).prod := rfl

/-- At zero step size $h = 0$, `symmetricSplittingFlow` equals $1$. -/
@[simp, grind =] theorem symmetricSplittingFlow_zero {P : ℕ} (Hp : Fin P → A) :
    symmetricSplittingFlow 0 Hp = 1 := by simp [symmetricSplittingFlow]

/-- On an empty family $P = 0$, `symmetricSplittingFlow` equals $1$. -/
@[simp] theorem symmetricSplittingFlow_fin_zero (h : ℝ) (Hp : Fin 0 → A) :
    symmetricSplittingFlow h Hp = 1 := by simp [symmetricSplittingFlow]

/-- Two-term Strang splitting propagator
$\exp(-i \frac{h}{2} H_1)\, \exp(-i h H_2)\, \exp(-i \frac{h}{2} H_1)$. -/
def strangFlow (h : ℝ) (H₁ H₂ : A) : A :=
  schrodingerFlow (h / 2) H₁ * schrodingerFlow h H₂ * schrodingerFlow (h / 2) H₁

/-- Definitional unfolding of `strangFlow`. -/
theorem strangFlow_def (h : ℝ) (H₁ H₂ : A) :
    strangFlow h H₁ H₂ =
      schrodingerFlow (h / 2) H₁ * schrodingerFlow h H₂ * schrodingerFlow (h / 2) H₁ := rfl

/-- At zero step size $h = 0$, `strangFlow` equals $1$. -/
@[simp, grind =] theorem strangFlow_zero (H₁ H₂ : A) : strangFlow 0 H₁ H₂ = 1 := by
  simp [strangFlow]

/-- Nested three-term Strang splitting propagator
$\exp(-i \frac{h}{2} H_3)\, \mathrm{strangFlow}(h, H_1, H_2)\, \exp(-i \frac{h}{2} H_3)$. -/
def nestedStrangFlow (h : ℝ) (H₁ H₂ H₃ : A) : A :=
  schrodingerFlow (h / 2) H₃ * strangFlow h H₁ H₂ * schrodingerFlow (h / 2) H₃

/-- Definitional unfolding of `nestedStrangFlow`. -/
theorem nestedStrangFlow_def (h : ℝ) (H₁ H₂ H₃ : A) :
    nestedStrangFlow h H₁ H₂ H₃ =
      schrodingerFlow (h / 2) H₃ * strangFlow h H₁ H₂ * schrodingerFlow (h / 2) H₃ := rfl

/-- At zero step size $h = 0$, `nestedStrangFlow` equals $1$. -/
@[simp, grind =]
theorem nestedStrangFlow_zero (H₁ H₂ H₃ : A) : nestedStrangFlow 0 H₁ H₂ H₃ = 1 := by
  simp [nestedStrangFlow]

/-- Exact remainder relation $\exp(B) - \mathrm{taylorSumIter}(B, K) = \mathrm{expTail}_{K+1}(B)$.
-/
theorem exp_sub_taylorSumIter_eq_expTail (B : A) (K : ℕ) :
    NormedSpace.exp B - taylorSumIter B K = NormedSpace.expTail (K + 1) B := by
  rw [taylorSumIter_eq_sum, NormedSpace.expTail_eq_sub_sum ℂ (K + 1) B]

end TopologicalRing

/-! ### 2. Banach-Algebra Schrödinger Flow and Iterative / Compressed Taylor Bounds -/

private lemma sum_pow_div_factorial_le_exp {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    (∑ m ∈ Finset.range k, r ^ m / (m.factorial : ℝ)) ≤ Real.exp r := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (Real.summable_pow_div_factorial r).sum_le_tsum (Finset.range k)
    fun m _ ↦ div_nonneg (pow_nonneg hr m) (Nat.cast_nonneg _)

private lemma list_map_norm_sum_nonneg {E : Type*} [SeminormedAddCommGroup E] (L : List E) :
    0 ≤ (L.map norm).sum := by
  induction L with
  | nil => simp
  | cons C L' ih => exact add_nonneg (norm_nonneg C) ih

private lemma prod_reverse_map_eq_of_commute {M α : Type*} [Monoid M] (L : List α) (g : α → M)
    (hcomm : ∀ x ∈ L, ∀ y ∈ L, Commute (g x) (g y)) :
    (L.reverse.map g).prod = (L.map g).prod := by
  induction L with
  | nil => rfl
  | cons x L' ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, List.map_cons, List.prod_cons,
      ih (fun a ha b hb ↦ hcomm a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))]
    refine (Commute.list_prod_left _ _ fun z hz ↦ ?_).eq
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    exact hcomm y (List.mem_cons_of_mem x hy) x List.mem_cons_self

section NormedAlgebraProps

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

private lemma norm_neg_I_mul_ofReal_smul (h : ℝ) (X : A) :
    ‖(-Complex.I * (h : ℂ)) • X‖ = |h| * ‖X‖ := by
  rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_exp_le_max_one_mul_exp (x : A) :
    ‖NormedSpace.exp x‖ ≤ max ‖(1 : A)‖ 1 * Real.exp ‖x‖ := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  refine TauCeti.norm_exp_le_mul_exp_of_norm_pow_le fun n ↦ ?_
  cases n with
  | zero => simpa only [pow_zero, mul_one] using le_max_left ‖(1 : A)‖ 1
  | succ m =>
    exact (norm_pow_le' x m.succ_pos).trans
      (le_mul_of_one_le_left (pow_nonneg (norm_nonneg x) _) (le_max_right ‖(1 : A)‖ 1))

/-- Every generator $H_{\mathrm{eff}}$ commutes with its own propagator `schrodingerFlow h Heff`. -/
theorem commute_schrodingerFlow_self (h : ℝ) (Heff : A) :
    Commute (schrodingerFlow h Heff) Heff :=
  ((Commute.refl Heff).smul_left (-Complex.I * (h : ℂ))).exp_left

/-- If two generators $H_1, H_2$ commute, their Schrödinger propagators commute at all step sizes.
-/
theorem commute_schrodingerFlow_of_commute {H₁ H₂ : A} (hcomm : Commute H₁ H₂) (h₁ h₂ : ℝ) :
    Commute (schrodingerFlow h₁ H₁) (schrodingerFlow h₂ H₂) :=
  ((hcomm.smul_left (-Complex.I * (h₁ : ℂ))).smul_right (-Complex.I * (h₂ : ℂ))).exp

/-- Norm growth bound $\Vert U_h \Vert \le \max(\Vert 1 \Vert, 1)\, \exp(|h|\, \Vert H \Vert)$. -/
theorem norm_schrodingerFlow_le (h : ℝ) (Heff : A) :
    ‖schrodingerFlow h Heff‖ ≤ max ‖(1 : A)‖ 1 * Real.exp (|h| * ‖Heff‖) := by
  simpa only [schrodingerFlow_def, norm_neg_I_mul_ofReal_smul] using
    norm_exp_le_max_one_mul_exp ((-Complex.I * (h : ℂ)) • Heff)

/-- When $\Vert 1 \Vert \le 1$, $\Vert U_h \Vert \le \exp(|h|\, \Vert H_{\mathrm{eff}} \Vert)$. -/
theorem norm_schrodingerFlow_le_of_norm_one_le (h_one : ‖(1 : A)‖ ≤ 1) (h : ℝ) (Heff : A) :
    ‖schrodingerFlow h Heff‖ ≤ Real.exp (|h| * ‖Heff‖) := by
  simpa only [max_eq_right h_one, one_mul] using norm_schrodingerFlow_le h Heff

/-- Stagewise perturbation bound for the term component $\delta U^{(K)}$ of `compressedTaylorIter`
when $\Vert \mathrm{errTerm}(k) \Vert \le \tau$ for all $k < K$ ($\tau \ge 0$). -/
theorem norm_compressedTaylorIter_snd_sub_taylorTermIter_le (B : A)
    {errTerm : ℕ → A} (errSum : ℕ → A) {τ : ℝ} (hτ : 0 ≤ τ) {K : ℕ}
    (herr : ∀ k < K, ‖errTerm k‖ ≤ τ) :
    ‖(compressedTaylorIter B errTerm errSum K).2 - taylorTermIter B K‖ ≤
      τ * ∑ m ∈ Finset.range K, ‖B‖ ^ m / (m.factorial : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hprev := ih fun k hk ↦ herr k (Nat.lt_succ_of_lt hk)
    have hK := herr K (Nat.lt_succ_self K)
    let eK := (compressedTaylorIter B errTerm errSum K).2 - taylorTermIter B K
    have hdiff : (compressedTaylorIter B errTerm errSum (K + 1)).2 - taylorTermIter B (K + 1) =
        ((K + 1 : ℂ)⁻¹ • B) * eK + errTerm K := by
      simp only [compressedTaylorIter_succ, taylorTermIter_succ, eK, mul_sub]; abel
    have hcoeff : ‖((K + 1 : ℂ)⁻¹ • B)‖ = ‖B‖ / (K + 1 : ℝ) := by
      rw [norm_smul, norm_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
        ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        inv_mul_eq_div]
    have hstep1 : ‖((K + 1 : ℂ)⁻¹ • B) * eK + errTerm K‖ ≤
        (‖B‖ / (K + 1 : ℝ)) * (τ * ∑ m ∈ Finset.range K, ‖B‖ ^ m / (m.factorial : ℝ)) + τ :=
      (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
        (hcoeff ▸ mul_le_mul_of_nonneg_left hprev (by positivity))) hK)
    have hsum_step : (‖B‖ / (K + 1 : ℝ)) * ∑ m ∈ Finset.range K, ‖B‖ ^ m / (m.factorial : ℝ) + 1 ≤
        ∑ m ∈ Finset.range (K + 1), ‖B‖ ^ m / (m.factorial : ℝ) := by
      rw [Finset.mul_sum, Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      refine add_le_add_left (Finset.sum_le_sum fun m hm ↦ ?_) 1
      have hm_le : (m + 1 : ℝ) ≤ (K + 1 : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Finset.mem_range.mp hm).le
      refine (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (norm_nonneg B) (by positivity) hm_le)
        (by positivity)).trans_eq ?_
      rw [div_mul_div_comm, pow_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [hdiff]
    exact hstep1.trans ((by ring : (‖B‖ / (K + 1 : ℝ)) *
      (τ * ∑ m ∈ Finset.range K, ‖B‖ ^ m / (m.factorial : ℝ)) + τ =
        τ * ((‖B‖ / (K + 1 : ℝ)) * ∑ m ∈ Finset.range K, ‖B‖ ^ m / (m.factorial : ℝ) + 1)) ▸
          mul_le_mul_of_nonneg_left hsum_step hτ)

/-- Perturbation bound $\Vert U^{(K)} - \mathrm{taylorSumIter}(B, K) \Vert \le
K \tau (1 + \exp(\Vert B \Vert))$ under stagewise compression tolerance $\tau \ge 0$. -/
theorem norm_compressedTaylorIter_fst_sub_taylorSumIter_le (B : A)
    {errTerm errSum : ℕ → A} {τ : ℝ} (hτ : 0 ≤ τ) {K : ℕ}
    (herr : ∀ k < K, ‖errTerm k‖ ≤ τ ∧ ‖errSum k‖ ≤ τ) :
    ‖(compressedTaylorIter B errTerm errSum K).1 - taylorSumIter B K‖ ≤
      (K : ℝ) * τ * (1 + Real.exp ‖B‖) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hprev := ih fun k hk ↦ herr k (Nat.lt_succ_of_lt hk)
    have hdU_exp :
        ‖(compressedTaylorIter B errTerm errSum (K + 1)).2 - taylorTermIter B (K + 1)‖ ≤
          τ * Real.exp ‖B‖ :=
      (norm_compressedTaylorIter_snd_sub_taylorTermIter_le B errSum hτ
        (K := K + 1) fun k hk ↦ (herr k hk).1).trans
        (mul_le_mul_of_nonneg_left (sum_pow_div_factorial_le_exp (norm_nonneg B) (K + 1)) hτ)
    have hdiff : (compressedTaylorIter B errTerm errSum (K + 1)).1 - taylorSumIter B (K + 1) =
        ((compressedTaylorIter B errTerm errSum K).1 - taylorSumIter B K) +
          ((compressedTaylorIter B errTerm errSum (K + 1)).2 - taylorTermIter B (K + 1)) +
          errSum K := by
      simp only [compressedTaylorIter_succ, taylorSumIter_succ]; abel
    rw [hdiff]
    exact (((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans
      (add_le_add (add_le_add hprev hdU_exp) (herr K (Nat.lt_succ_self K)).2)).trans_eq
      (by push_cast; ring)

private lemma isBoundedBilinearMap_mul_real :
    IsBoundedBilinearMap ℝ (fun p : A × A ↦ p.1 * p.2) where
  add_left x₁ x₂ y := add_mul x₁ x₂ y
  smul_left r x y := smul_mul_assoc (r : ℂ) x y
  add_right x y₁ y₂ := mul_add x y₁ y₂
  smul_right r x y := mul_smul_comm (r : ℂ) x y
  bound := ⟨1, zero_lt_one, fun x y ↦ by simpa only [one_mul] using norm_mul_le x y⟩

private lemma hasDerivAt_mul_real {c d : ℝ → A} {c' d' : A} {t : ℝ}
    (hc : HasDerivAt c c' t) (hd : HasDerivAt d d' t) :
    HasDerivAt (fun s ↦ c s * d s) (c' * d t + c t * d') t := by
  have h := (isBoundedBilinearMap_mul_real.hasFDerivAt (c t, d t)).comp_hasDerivAt t (hc.prodMk hd)
  rw [hasDerivAt_iff_tendsto] at h ⊢
  simpa [isBoundedBilinearMap_mul_real, add_comm] using h

private lemma hasDerivAt_comp_neg {f : ℝ → A} {f' : A} {t : ℝ} (hf : HasDerivAt f f' (-t)) :
    HasDerivAt (fun s : ℝ ↦ f (-s)) (-f') t := by
  rw [hasDerivAt_iff_tendsto] at hf ⊢
  let +nondep : NormedAlgebra ℝ A := .restrictScalars ℝ ℂ A
  have h := hasDerivAt_iff_tendsto.mp
    (((hasDerivAt_iff_tendsto.mpr hf).scomp t (hasDerivAt_id t).neg).congr_deriv
      (neg_one_smul ℝ f'))
  exact h

private lemma hasDerivAt_complex_smul_const {c : ℝ → ℂ} {c' : ℂ} {t : ℝ}
    (hc : HasDerivAt c c' t) (x : A) :
    HasDerivAt (fun s : ℝ ↦ c s • x) (c' • x) t := by
  let L : ℂ →L[ℝ] A := ((ContinuousLinearMap.id ℂ ℂ).smulRight x).restrictScalars ℝ
  have h := L.hasFDerivAt.comp_hasDerivAt t hc
  rw [hasDerivAt_iff_tendsto] at h ⊢
  simpa [L] using h

private lemma second_deriv_zero_of_mul_neg_eq_one {f₀ f₁ f₂ : ℝ → A}
    (hinv : ∀ t : ℝ, f₀ t * f₀ (-t) = 1) (hf₀_zero : f₀ 0 = 1)
    (hd₀ : ∀ t : ℝ, HasDerivAt f₀ (f₁ t) t) (hd₁ : ∀ t : ℝ, HasDerivAt f₁ (f₂ t) t) :
    f₂ 0 = f₁ 0 ^ 2 := by
  have hd₀_neg : ∀ t : ℝ, HasDerivAt (fun s ↦ f₀ (-s)) (-f₁ (-t)) t :=
    fun t ↦ hasDerivAt_comp_neg (hd₀ (-t))
  have hd₁_neg : HasDerivAt (fun s ↦ f₁ (-s)) (-f₂ 0) 0 := by
    simpa only [neg_zero] using hasDerivAt_comp_neg (hd₁ (-0))
  have hk_zero : ∀ t : ℝ, f₁ t * f₀ (-t) - f₀ t * f₁ (-t) = 0 := fun t ↦ by
    have hconst : HasDerivAt (fun s ↦ f₀ s * f₀ (-s)) 0 t :=
      (hasDerivAt_const t (1 : A)).congr_of_eventuallyEq (Filter.Eventually.of_forall hinv)
    have h0 := (hasDerivAt_mul_real (hd₀ t) (hd₀_neg t)).unique hconst
    rwa [mul_neg, ← sub_eq_add_neg] at h0
  have hk_deriv : HasDerivAt (fun t : ℝ ↦ f₁ t * f₀ (-t) - f₀ t * f₁ (-t))
      ((f₂ 0 * f₀ (-0) + f₁ 0 * (-f₁ (-0))) - (f₁ 0 * f₁ (-0) + f₀ 0 * (-f₂ 0))) 0 :=
    (hasDerivAt_mul_real (hd₁ 0) (hd₀_neg 0)).sub (hasDerivAt_mul_real (hd₀ 0) hd₁_neg)
  have hk_const : HasDerivAt (fun t : ℝ ↦ f₁ t * f₀ (-t) - f₀ t * f₁ (-t)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : A)).congr_of_eventuallyEq (Filter.Eventually.of_forall hk_zero)
  have hk_eq := hk_deriv.unique hk_const
  simp only [neg_zero, hf₀_zero, mul_one, one_mul, mul_neg, ← sq] at hk_eq
  have htwo : (2 : ℝ) • f₂ 0 = (2 : ℝ) • (f₁ 0 ^ 2) := by
    rw [two_smul, two_smul]; exact sub_eq_zero.mp (by rw [← hk_eq]; abel)
  simpa only [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul] using
    congrArg ((2⁻¹ : ℝ) • ·) htwo

private lemma norm_cubic_taylor_zero_nonneg {E₀ E₁ E₂ E₃ : ℝ → A} {M₃ r : ℝ}
    (hr : 0 ≤ r) (h0 : E₀ 0 = 0) (h1 : E₁ 0 = 0) (h2 : E₂ 0 = 0)
    (hd0 : ∀ t : ℝ, HasDerivAt E₀ (E₁ t) t) (hd1 : ∀ t : ℝ, HasDerivAt E₁ (E₂ t) t)
    (hd2 : ∀ t : ℝ, HasDerivAt E₂ (E₃ t) t) (hb : ∀ t ∈ Set.Icc 0 r, ‖E₃ t‖ ≤ M₃) :
    ‖E₀ r‖ ≤ M₃ / 6 * r ^ 3 := by
  have hE₂ : ∀ t ∈ Set.Icc 0 r, ‖E₂ t‖ ≤ M₃ * t :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun t _ ↦ (hd2 t).continuousAt.continuousWithinAt) (fun t _ ↦ (hd2 t).hasDerivWithinAt)
      (by simp [h2]) (fun t ↦ by simpa using (hasDerivAt_id t).const_mul M₃)
      (fun t ht ↦ hb t (Set.Ico_subset_Icc_self ht))
  have hE₁ : ∀ t ∈ Set.Icc 0 r, ‖E₁ t‖ ≤ M₃ / 2 * t ^ 2 :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun t _ ↦ (hd1 t).continuousAt.continuousWithinAt) (fun t _ ↦ (hd1 t).hasDerivWithinAt)
      (by simp [h1])
      (fun t ↦ ((hasDerivAt_pow 2 t).const_mul (M₃ / 2)).congr_deriv (by push_cast; ring))
      (fun t ht ↦ hE₂ t (Set.Ico_subset_Icc_self ht))
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun t _ ↦ (hd0 t).continuousAt.continuousWithinAt) (fun t _ ↦ (hd0 t).hasDerivWithinAt)
      (by simp [h0])
      (fun t ↦ ((hasDerivAt_pow 3 t).const_mul (M₃ / 6)).congr_deriv (by push_cast; ring))
      (fun t ht ↦ hE₁ t (Set.Ico_subset_Icc_self ht)) ⟨hr, le_rfl⟩

private lemma norm_cubic_taylor_zero {E₀ E₁ E₂ E₃ : ℝ → A} {M₃ : ℝ} (h : ℝ)
    (h0 : E₀ 0 = 0) (h1 : E₁ 0 = 0) (h2 : E₂ 0 = 0)
    (hd0 : ∀ t : ℝ, HasDerivAt E₀ (E₁ t) t) (hd1 : ∀ t : ℝ, HasDerivAt E₁ (E₂ t) t)
    (hd2 : ∀ t : ℝ, HasDerivAt E₂ (E₃ t) t) (hb : ∀ t : ℝ, |t| ≤ |h| → ‖E₃ t‖ ≤ M₃) :
    ‖E₀ h‖ ≤ M₃ / 6 * |h| ^ 3 := by
  rcases le_or_gt 0 h with hh | hh
  · rw [abs_of_nonneg hh]
    exact norm_cubic_taylor_zero_nonneg hh h0 h1 h2 hd0 hd1 hd2
      fun t ht ↦ hb t ((abs_of_nonneg ht.1).trans_le (ht.2.trans_eq (abs_of_nonneg hh).symm))
  · rw [abs_of_neg hh]
    have hd1' : ∀ t : ℝ, HasDerivAt (fun s ↦ -E₁ (-s)) (E₂ (-t)) t := fun t ↦ by
      simpa only [Pi.neg_apply, neg_neg] using hasDerivAt_comp_neg (hd1 (-t)).neg
    simpa only [neg_neg] using norm_cubic_taylor_zero_nonneg (neg_nonneg.mpr hh.le)
      (by simp [h0]) (by simp [h1]) (by simp [h2])
      (fun t ↦ hasDerivAt_comp_neg (hd0 (-t))) hd1' (fun t ↦ hasDerivAt_comp_neg (hd2 (-t)))
      (fun t ht ↦ (norm_neg _).trans_le
        (hb (-t) (by rw [abs_neg, abs_of_nonneg ht.1, abs_of_neg hh]; exact ht.2)))

end NormedAlgebraProps

section CompleteBanachProps

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- One-parameter group law $U_{h_1 + h_2} = U_{h_1} U_{h_2}$ for `schrodingerFlow`. -/
theorem schrodingerFlow_add (h₁ h₂ : ℝ) (Heff : A) :
    schrodingerFlow (h₁ + h₂) Heff = schrodingerFlow h₁ Heff * schrodingerFlow h₂ Heff := by
  rw [schrodingerFlow_def, schrodingerFlow_def, schrodingerFlow_def, Complex.ofReal_add, mul_add,
    NormedSpace.exp_add_smul]

/-- Right inverse cancellation $U_h U_{-h} = 1$ for `schrodingerFlow`. -/
theorem schrodingerFlow_neg_mul (h : ℝ) (Heff : A) :
    schrodingerFlow h Heff * schrodingerFlow (-h) Heff = 1 := by
  rw [← schrodingerFlow_add, add_neg_cancel, schrodingerFlow_zero]

/-- Left inverse cancellation $U_{-h} U_h = 1$ for `schrodingerFlow`. -/
theorem schrodingerFlow_mul_neg (h : ℝ) (Heff : A) :
    schrodingerFlow (-h) Heff * schrodingerFlow h Heff = 1 := by
  rw [← schrodingerFlow_add, neg_add_cancel, schrodingerFlow_zero]

private lemma hasDerivAt_exp_ofReal_smul (C : A) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • C))
      (C * NormedSpace.exp ((t : ℂ) • C)) t := by
  have hofr := (Complex.ofRealCLM.hasFDerivAt (x := t)).comp_hasDerivAt t (hasDerivAt_id t)
  have h := ((hasDerivAt_exp_smul_const' C (t : ℂ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
    t hofr
  rw [hasDerivAt_iff_tendsto] at h ⊢
  simpa using h

/-- Left-factor time derivative $\frac{d}{dt} \exp(-i t H_{\mathrm{eff}}) =
(-i H_{\mathrm{eff}})\, \exp(-i t H_{\mathrm{eff}})$ of `schrodingerFlow`. -/
theorem hasDerivAt_schrodingerFlow (Heff : A) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ schrodingerFlow s Heff)
      ((-Complex.I) • Heff * schrodingerFlow t Heff) t := by
  have hrew : ∀ s : ℝ, schrodingerFlow s Heff = NormedSpace.exp ((s : ℂ) • ((-Complex.I) • Heff)) :=
    fun s ↦ by rw [schrodingerFlow_def, smul_smul, mul_comm]
  simpa only [← hrew] using hasDerivAt_exp_ofReal_smul ((-Complex.I) • Heff) t

/-- Right-factor time derivative $\frac{d}{dt} \exp(-i t H_{\mathrm{eff}}) =
\exp(-i t H_{\mathrm{eff}})\, (-i H_{\mathrm{eff}})$ of `schrodingerFlow`. -/
theorem hasDerivAt_schrodingerFlow_right (Heff : A) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ schrodingerFlow s Heff)
      (schrodingerFlow t Heff * ((-Complex.I) • Heff)) t :=
  (hasDerivAt_schrodingerFlow Heff t).congr_deriv
    ((commute_schrodingerFlow_self t Heff).smul_right (-Complex.I)).symm.eq

/-- As $K \to \infty$, `taylorSumIter B K` converges in norm to `NormedSpace.exp B`. -/
theorem tendsto_taylorSumIter (B : A) :
    Filter.Tendsto (taylorSumIter B) Filter.atTop (nhds (NormedSpace.exp B)) :=
  (((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).tendsto_sum_nat).comp
    (Filter.tendsto_add_atTop_nat 1)).congr fun K ↦ (taylorSumIter_eq_sum B K).symm

/-- Explicit Banach-algebra truncation bound for `taylorSumIter`. -/
theorem norm_exp_sub_taylorSumIter_le (B : A) (K : ℕ) :
    ‖NormedSpace.exp B - taylorSumIter B K‖ ≤
      ‖B‖ ^ (K + 1) / ((K + 1).factorial : ℝ) * Real.exp ‖B‖ := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [exp_sub_taylorSumIter_eq_expTail, mul_comm]
  exact NormedSpace.norm_expTail_succ_le K B

/-- Explicit $O(|h|^{K+1})$ truncation error bound for the degree-$K$ iterative Taylor propagator
of $U_h = \exp(-i h H_{\mathrm{eff}})$. -/
theorem norm_schrodingerFlow_sub_taylorSumIter_le (h : ℝ) (Heff : A) (K : ℕ) :
    ‖schrodingerFlow h Heff - taylorSumIter ((-Complex.I * (h : ℂ)) • Heff) K‖ ≤
      (|h| * ‖Heff‖) ^ (K + 1) / ((K + 1).factorial : ℝ) * Real.exp (|h| * ‖Heff‖) := by
  simpa only [schrodingerFlow_def, norm_neg_I_mul_ofReal_smul] using
    norm_exp_sub_taylorSumIter_le ((-Complex.I * (h : ℂ)) • Heff) K

/-- Total approximation error bound for the compressed iterative MPO-Taylor propagator $U^{(K)}$
against $U_h = \exp(-i h H_{\mathrm{eff}})$ under MPO tolerance $\tau \ge 0$. -/
theorem norm_compressedTaylorIter_fst_sub_schrodingerFlow_le (h : ℝ) (Heff : A)
    {errTerm errSum : ℕ → A} {τ : ℝ} (hτ : 0 ≤ τ) {K : ℕ}
    (herr : ∀ k < K, ‖errTerm k‖ ≤ τ ∧ ‖errSum k‖ ≤ τ) :
    ‖(compressedTaylorIter ((-Complex.I * (h : ℂ)) • Heff) errTerm errSum K).1 -
        schrodingerFlow h Heff‖ ≤
      (K : ℝ) * τ * (1 + Real.exp (|h| * ‖Heff‖)) +
        (|h| * ‖Heff‖) ^ (K + 1) / ((K + 1).factorial : ℝ) * Real.exp (|h| * ‖Heff‖) := by
  let B := (-Complex.I * (h : ℂ)) • Heff
  have h1 := norm_compressedTaylorIter_fst_sub_taylorSumIter_le B hτ herr
  rw [norm_neg_I_mul_ofReal_smul] at h1
  have h2 := norm_sub_rev (taylorSumIter B K) (schrodingerFlow h Heff) ▸
    norm_schrodingerFlow_sub_taylorSumIter_le h Heff K
  exact (norm_sub_le_norm_sub_add_norm_sub _ (taylorSumIter B K) _).trans (add_le_add h1 h2)

/-! ### 3. Commuting-Subset Partition Exponential Factorization -/

/-- Two-term exponential factorization $\exp(-i h (H_1 + H_2)) = \exp(-i h H_1)\, \exp(-i h H_2)$
for commuting generators $H_1, H_2$. -/
theorem schrodingerFlow_add_of_commute (h : ℝ) {H₁ H₂ : A} (hcomm : Commute H₁ H₂) :
    schrodingerFlow h (H₁ + H₂) = schrodingerFlow h H₁ * schrodingerFlow h H₂ := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [schrodingerFlow_def, schrodingerFlow_def, schrodingerFlow_def, smul_add]
  exact NormedSpace.exp_add_of_commute
    ((hcomm.smul_left (-Complex.I * (h : ℂ))).smul_right (-Complex.I * (h : ℂ)))

/-- Commuting-subset partition factorization: for any pairwise commuting family `Hsub : Fin M → A`,
$\exp(-i h \sum_{m=0}^{M-1} H_m) = \prod_{m=0}^{M-1} \exp(-i h H_m)$. -/
theorem schrodingerFlow_sum_fin_of_commute {M : ℕ} (h : ℝ) (Hsub : Fin M → A)
    (hcomm : ∀ m m' : Fin M, Commute (Hsub m) (Hsub m')) :
    schrodingerFlow h (∑ m : Fin M, Hsub m) =
      (List.ofFn fun m : Fin M ↦ schrodingerFlow h (Hsub m)).prod := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.prod_cons,
      schrodingerFlow_add_of_commute h (Commute.sum_right _ _ _ fun m _ ↦ hcomm 0 m.succ),
      ih (fun m ↦ Hsub m.succ) (fun m m' ↦ hcomm m.succ m'.succ)]

/-- Equivalent `List.finRange` formulation of `schrodingerFlow_sum_fin_of_commute`. -/
theorem schrodingerFlow_sum_finRange_of_commute {M : ℕ} (h : ℝ) (Hsub : Fin M → A)
    (hcomm : ∀ m m' : Fin M, Commute (Hsub m) (Hsub m')) :
    schrodingerFlow h (∑ m : Fin M, Hsub m) =
      ((List.finRange M).map fun m ↦ schrodingerFlow h (Hsub m)).prod := by
  rw [schrodingerFlow_sum_fin_of_commute h Hsub hcomm, List.ofFn_eq_map]

/-- Commutative Banach-algebra `Finset.prod` factorization of `schrodingerFlow` over finite sums.
-/
theorem schrodingerFlow_sum_eq_prod {B ι : Type*} [NormedCommRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (s : Finset ι) (h : ℝ) (Hsub : ι → B) :
    schrodingerFlow h (∑ i ∈ s, Hsub i) = ∏ i ∈ s, schrodingerFlow h (Hsub i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      schrodingerFlow_add_of_commute h (Commute.all _ _), ih]

/-! ### 4. Symmetric Multi-Term Second-Order Operator Splitting -/

private lemma prod_map_mul_reverse_neg {α : Type*} (L : List α) (f : α → A) (t : ℝ) :
    (L.map fun x ↦ schrodingerFlow t (f x)).prod *
      (L.reverse.map fun x ↦ schrodingerFlow (-t) (f x)).prod = 1 := by
  induction L with
  | nil => simp
  | cons x L' ih =>
    rw [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton]
    calc (schrodingerFlow t (f x) * (L'.map fun y ↦ schrodingerFlow t (f y)).prod) *
            ((L'.reverse.map fun y ↦ schrodingerFlow (-t) (f y)).prod *
              schrodingerFlow (-t) (f x))
        = schrodingerFlow t (f x) *
            ((L'.map fun y ↦ schrodingerFlow t (f y)).prod *
              (L'.reverse.map fun y ↦ schrodingerFlow (-t) (f y)).prod) *
            schrodingerFlow (-t) (f x) := by simp only [mul_assoc]
      _ = 1 := by rw [ih, mul_one, schrodingerFlow_neg_mul]

/-- Exact right time-reversibility $S_h S_{-h} = 1$ of `symmetricSplittingFlow`. -/
theorem symmetricSplittingFlow_mul_neg {P : ℕ} (h : ℝ) (Hp : Fin P → A) :
    symmetricSplittingFlow h Hp * symmetricSplittingFlow (-h) Hp = 1 := by
  rw [symmetricSplittingFlow_def, symmetricSplittingFlow_def, neg_div]
  have hmid : (((List.finRange P).reverse).map fun p ↦ schrodingerFlow (h / 2) (Hp p)).prod *
      ((List.finRange P).map fun p ↦ schrodingerFlow (-(h / 2)) (Hp p)).prod = 1 := by
    simpa only [List.reverse_reverse] using
      prod_map_mul_reverse_neg (List.finRange P).reverse Hp (h / 2)
  have hout := prod_map_mul_reverse_neg (List.finRange P) Hp (h / 2)
  calc (((List.finRange P).map fun p ↦ schrodingerFlow (h / 2) (Hp p)).prod *
          (((List.finRange P).reverse).map fun p ↦ schrodingerFlow (h / 2) (Hp p)).prod) *
        (((List.finRange P).map fun p ↦ schrodingerFlow (-(h / 2)) (Hp p)).prod *
          (((List.finRange P).reverse).map fun p ↦ schrodingerFlow (-(h / 2)) (Hp p)).prod)
      = ((List.finRange P).map fun p ↦ schrodingerFlow (h / 2) (Hp p)).prod *
          ((((List.finRange P).reverse).map fun p ↦ schrodingerFlow (h / 2) (Hp p)).prod *
            ((List.finRange P).map fun p ↦ schrodingerFlow (-(h / 2)) (Hp p)).prod) *
          (((List.finRange P).reverse).map fun p ↦ schrodingerFlow (-(h / 2)) (Hp p)).prod := by
        simp only [mul_assoc]
    _ = 1 := by rw [hmid, mul_one, hout]

/-- Exact left time-reversibility $S_{-h} S_h = 1$ of `symmetricSplittingFlow`. -/
theorem symmetricSplittingFlow_neg_mul {P : ℕ} (h : ℝ) (Hp : Fin P → A) :
    symmetricSplittingFlow (-h) Hp * symmetricSplittingFlow h Hp = 1 := by
  simpa only [neg_neg] using symmetricSplittingFlow_mul_neg (-h) Hp

/-- Two-term Strang specialization ($P = 2$) of `symmetricSplittingFlow`. -/
theorem symmetricSplittingFlow_fin_two (h : ℝ) (Hp : Fin 2 → A) :
    symmetricSplittingFlow h Hp =
      schrodingerFlow (h / 2) (Hp 0) * schrodingerFlow h (Hp 1) *
        schrodingerFlow (h / 2) (Hp 0) := by
  have hfin : List.finRange 2 = [(0 : Fin 2), 1] := by decide
  rw [symmetricSplittingFlow_def, hfin]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have hH1 : schrodingerFlow h (Hp 1) =
      schrodingerFlow (h / 2) (Hp 1) * schrodingerFlow (h / 2) (Hp 1) := by
    rw [← schrodingerFlow_add, add_halves]
  rw [hH1]; simp only [mul_assoc]

/-- Exactness in the commuting case: if `Hp` pairwise commute, `symmetricSplittingFlow h Hp` equals
`schrodingerFlow h (∑ p, Hp p)` for all $h \in \mathbb{R}$. -/
theorem symmetricSplittingFlow_of_commute {P : ℕ} (h : ℝ) (Hp : Fin P → A)
    (hcomm : ∀ p q : Fin P, Commute (Hp p) (Hp q)) :
    symmetricSplittingFlow h Hp = schrodingerFlow h (∑ p : Fin P, Hp p) := by
  rw [symmetricSplittingFlow_def,
    prod_reverse_map_eq_of_commute (List.finRange P) _
      (fun p _ q _ ↦ commute_schrodingerFlow_of_commute (hcomm p q) (h / 2) (h / 2)),
    ← schrodingerFlow_sum_finRange_of_commute (h / 2) Hp hcomm, ← schrodingerFlow_add, add_halves]

end CompleteBanachProps

section SplittingCalculus

variable {A : Type*}

section TopologicalExpList

variable [NormedRing A] [NormedAlgebra ℂ A]

private def realExpSmul (C : A) (t : ℝ) : A := NormedSpace.exp ((t : ℂ) • C)

private lemma realExpSmul_zero (C : A) : realExpSmul C 0 = 1 := by simp [realExpSmul]

private lemma norm_realExpSmul_le (C : A) (t : ℝ) :
    ‖realExpSmul C t‖ ≤ max ‖(1 : A)‖ 1 * Real.exp (|t| * ‖C‖) := by
  simpa only [realExpSmul, norm_smul, Complex.norm_real, Real.norm_eq_abs] using
    norm_exp_le_max_one_mul_exp ((t : ℂ) • C)

private def expListProd : List A → ℝ → A
  | [], _ => 1
  | C :: L', t => realExpSmul C t * expListProd L' t

private def expListD1 : List A → ℝ → A
  | [], _ => 0
  | C :: L', t => realExpSmul C t * (C * expListProd L' t + expListD1 L' t)

private def expListD2 : List A → ℝ → A
  | [], _ => 0
  | C :: L', t =>
      realExpSmul C t *
        (C * (C * expListProd L' t + expListD1 L' t) + (C * expListD1 L' t + expListD2 L' t))

private def expListD3 : List A → ℝ → A
  | [], _ => 0
  | C :: L', t =>
      let w1 := C * expListProd L' t + expListD1 L' t
      let w2 := C * w1 + (C * expListD1 L' t + expListD2 L' t)
      let w2' := C * (C * expListD1 L' t + expListD2 L' t) + (C * expListD2 L' t + expListD3 L' t)
      realExpSmul C t * (C * w2 + w2')

private lemma expListProd_eq_prod_map (L : List A) (t : ℝ) :
    expListProd L t = (L.map fun C ↦ realExpSmul C t).prod := by
  induction L with | nil => rfl | cons _ _ ih => simp [expListProd, ih]

private lemma expListProd_zero (L : List A) : expListProd L 0 = 1 := by
  induction L with | nil => rfl | cons _ _ ih => simp [expListProd, realExpSmul_zero, ih]

private lemma expListD1_zero (L : List A) : expListD1 L 0 = L.sum := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp [expListD1, realExpSmul_zero, expListProd_zero, ih]

omit [NormedAlgebra ℂ A] in
private lemma norm_mul_add_le (C X Y : A) {bx by_ : ℝ} (hx : ‖X‖ ≤ bx) (hy : ‖Y‖ ≤ by_) :
    ‖C * X + Y‖ ≤ ‖C‖ * bx + by_ :=
  ((norm_add_le _ _).trans (add_le_add_left (norm_mul_le _ _) _)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hx (norm_nonneg C)) hy)

private lemma norm_expList_bounds (L : List A) (t : ℝ) :
    let R := (L.map norm).sum
    let Q := max ‖(1 : A)‖ 1 ^ (L.length + 1) * Real.exp (|t| * R)
    ‖expListProd L t‖ ≤ Q ∧ ‖expListD1 L t‖ ≤ Q * R ∧
      ‖expListD2 L t‖ ≤ Q * R ^ 2 ∧ ‖expListD3 L t‖ ≤ Q * R ^ 3 := by
  have hcap_pos : 0 < max ‖(1 : A)‖ 1 := zero_lt_one.trans_le (le_max_right _ _)
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.length_nil, zero_add, pow_one, mul_zero,
      Real.exp_zero, mul_one, expListProd, expListD1, expListD2, expListD3, norm_zero]
    exact ⟨le_max_left ‖(1 : A)‖ 1, le_rfl, by norm_num, by norm_num⟩
  | cons C L' ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    set r := ‖C‖; set R' := (L'.map norm).sum
    set Q' := max ‖(1 : A)‖ 1 ^ (L'.length + 1) * Real.exp (|t| * R')
    set EC := max ‖(1 : A)‖ 1 * Real.exp (|t| * r)
    have hEC_nn : 0 ≤ EC := by positivity
    have hEC : ‖realExpSmul C t‖ ≤ EC := norm_realExpSmul_le C t
    have hQ_eq : EC * Q' =
        max ‖(1 : A)‖ 1 ^ ((C :: L').length + 1) * Real.exp (|t| * ((C :: L').map norm).sum) := by
      simp only [EC, Q', List.length_cons, List.map_cons, List.sum_cons, r, R']
      rw [mul_add, Real.exp_add]; ring
    have hw1 := (norm_mul_add_le C _ _ h0 h1).trans_eq (by ring : r * Q' + Q' * R' = Q' * (r + R'))
    have hw1' := (norm_mul_add_le C _ _ h1 h2).trans_eq
      (by ring : r * (Q' * R') + Q' * R' ^ 2 = Q' * (r * R' + R' ^ 2))
    have hw2 := (norm_mul_add_le C _ _ hw1 hw1').trans_eq
      (by ring : r * (Q' * (r + R')) + Q' * (r * R' + R' ^ 2) = Q' * (r + R') ^ 2)
    have hw1'' := (norm_mul_add_le C _ _ h2 h3).trans_eq
      (by ring : r * (Q' * R' ^ 2) + Q' * R' ^ 3 = Q' * (r * R' ^ 2 + R' ^ 3))
    have hw2' := (norm_mul_add_le C _ _ hw1' hw1'').trans_eq
      (by ring : r * (Q' * (r * R' + R' ^ 2)) + Q' * (r * R' ^ 2 + R' ^ 3) = Q' * R' * (r + R') ^ 2)
    have hw3 := (norm_mul_add_le C _ _ hw2 hw2').trans_eq
      (by ring : r * (Q' * (r + R') ^ 2) + Q' * R' * (r + R') ^ 2 = Q' * (r + R') ^ 3)
    dsimp only
    rw [← hQ_eq, show ((C :: L').map norm).sum = r + R' by simp [r, R']]
    exact ⟨(norm_mul_le _ _).trans (mul_le_mul hEC h0 (norm_nonneg _) hEC_nn),
      ((norm_mul_le _ _).trans (mul_le_mul hEC hw1 (norm_nonneg _) hEC_nn)).trans_eq (by ring),
      ((norm_mul_le _ _).trans (mul_le_mul hEC hw2 (norm_nonneg _) hEC_nn)).trans_eq (by ring),
      ((norm_mul_le _ _).trans (mul_le_mul hEC hw3 (norm_nonneg _) hEC_nn)).trans_eq (by ring)⟩

end TopologicalExpList

section CompleteSplittingBound

variable [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

omit [CompleteSpace A] in
private lemma hasDerivAt_const_mul_real (C : A) {w : ℝ → A} {w' : A} {t : ℝ}
    (hw : HasDerivAt w w' t) : HasDerivAt (fun s ↦ C * w s) (C * w') t := by
  simpa only [zero_mul, zero_add] using hasDerivAt_mul_real (hasDerivAt_const t C) hw

private lemma hasDerivAt_realExpSmul_mul (C : A) {w : ℝ → A} {w' : A} {t : ℝ}
    (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s ↦ realExpSmul C s * w s) (realExpSmul C t * (C * w t + w')) t := by
  have he : HasDerivAt (realExpSmul C) (realExpSmul C t * C) t :=
    (hasDerivAt_exp_ofReal_smul C t).congr_deriv
      (((Commute.refl C).smul_right (t : ℂ)).exp_right.eq)
  exact (hasDerivAt_mul_real he hw).congr_deriv (by rw [mul_assoc, mul_add])

private lemma hasDerivAt_expListProd (L : List A) (t : ℝ) :
    HasDerivAt (expListProd L) (expListD1 L t) t := by
  induction L with
  | nil => exact hasDerivAt_const t 1
  | cons C _ ih => exact hasDerivAt_realExpSmul_mul C ih

private lemma hasDerivAt_expListD1 (L : List A) (t : ℝ) :
    HasDerivAt (expListD1 L) (expListD2 L t) t := by
  induction L with
  | nil => exact hasDerivAt_const t 0
  | cons C L' ih =>
    exact hasDerivAt_realExpSmul_mul C
      ((hasDerivAt_const_mul_real C (hasDerivAt_expListProd L' t)).add ih)

private lemma hasDerivAt_expListD2 (L : List A) (t : ℝ) :
    HasDerivAt (expListD2 L) (expListD3 L t) t := by
  induction L with
  | nil => exact hasDerivAt_const t 0
  | cons C L' ih =>
    have hw1 := (hasDerivAt_const_mul_real C (hasDerivAt_expListProd L' t)).add
      (hasDerivAt_expListD1 L' t)
    have hw1' := (hasDerivAt_const_mul_real C (hasDerivAt_expListD1 L' t)).add ih
    exact hasDerivAt_realExpSmul_mul C ((hasDerivAt_const_mul_real C hw1).add hw1')

/-- **Explicit Third-Order Local Operator-Splitting Error Bound**: for every $P \in \mathbb{N}$,
any family `Hp : Fin P → A` (without assuming commutativity), and every $h \in \mathbb{R}$,
$\Vert \mathrm{symmetricSplittingFlow}(h, H_p) - \exp(-i h \sum_p H_p) \Vert \le
\frac{1}{3} \max(\Vert 1 \Vert, 1)^{2 P + 1} (\sum_p \Vert H_p \Vert)^3 |h|^3
\exp(|h| \sum_p \Vert H_p \Vert)$. -/
theorem norm_symmetricSplittingFlow_sub_schrodingerFlow_le {P : ℕ} (h : ℝ) (Hp : Fin P → A) :
    ‖symmetricSplittingFlow h Hp - schrodingerFlow h (∑ p : Fin P, Hp p)‖ ≤
      (1 / 3 : ℝ) * max ‖(1 : A)‖ 1 ^ (2 * P + 1) * (∑ p : Fin P, ‖Hp p‖) ^ 3 *
        |h| ^ 3 * Real.exp (|h| * ∑ p : Fin P, ‖Hp p‖) := by
  have hcap_pos : 0 < max ‖(1 : A)‖ 1 := zero_lt_one.trans_le (le_max_right _ _)
  let halfGen : Fin P → A := fun p ↦ (-Complex.I * (2⁻¹ : ℂ)) • Hp p
  let Bs : List A := (List.finRange P).map halfGen ++ ((List.finRange P).reverse).map halfGen
  let S : A := (-Complex.I) • ∑ p : Fin P, Hp p
  set R : ℝ := ∑ p : Fin P, ‖Hp p‖
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun p _ ↦ norm_nonneg (Hp p)
  have hhalf_exp : ∀ (p : Fin P) (t : ℝ),
      schrodingerFlow (t / 2) (Hp p) = realExpSmul (halfGen p) t := fun p t ↦ by
    simp only [schrodingerFlow_def, realExpSmul, halfGen, smul_smul, Complex.ofReal_div,
      Complex.ofReal_ofNat]; congr 2; ring
  have hsplit_eq : ∀ t : ℝ, symmetricSplittingFlow t Hp = expListProd Bs t := fun t ↦ by
    rw [symmetricSplittingFlow_def, expListProd_eq_prod_map, List.map_append, List.prod_append,
      List.map_map, List.map_map]
    congr 1 <;> exact congrArg List.prod (List.map_congr_left fun p _ ↦ hhalf_exp p t)
  have hexact_eq : ∀ t : ℝ, schrodingerFlow t (∑ p : Fin P, Hp p) = realExpSmul S t := fun t ↦ by
    simp only [schrodingerFlow_def, realExpSmul, S, smul_smul, mul_comm]
  have hBs_len : Bs.length = 2 * P := by simp [Bs, two_mul]
  have hBs_sum : Bs.sum = S := by
    have hmap_sum : ((List.finRange P).map halfGen).sum =
        (-Complex.I * (2⁻¹ : ℂ)) • ∑ p : Fin P, Hp p := by
      rw [← List.ofFn_eq_map, Fin.sum_ofFn, Finset.smul_sum]
    rw [List.sum_append, List.map_reverse, List.sum_reverse, hmap_sum, ← add_smul]
    simp only [S]; congr 1; ring
  have hBs_norm_sum : (Bs.map norm).sum = R := by
    have hmap_nsum : (((List.finRange P).map halfGen).map norm).sum = (2⁻¹ : ℝ) * R := by
      rw [List.map_map, ← List.ofFn_eq_map, Fin.sum_ofFn, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [Function.comp_def, halfGen]
      rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_inv, Complex.norm_ofNat]
    rw [List.map_append, List.sum_append, List.map_reverse, List.map_reverse, List.sum_reverse,
      hmap_nsum]; ring
  have hf_inv : ∀ t : ℝ, expListProd Bs t * expListProd Bs (-t) = 1 := fun t ↦ by
    rw [← hsplit_eq t, ← hsplit_eq (-t)]; exact symmetricSplittingFlow_mul_neg t Hp
  have hf2_zero : expListD2 Bs 0 = S ^ 2 := by
    rw [second_deriv_zero_of_mul_neg_eq_one hf_inv (expListProd_zero Bs)
      (hasDerivAt_expListProd Bs) (hasDerivAt_expListD1 Bs), expListD1_zero, hBs_sum]
  have hg0 : ∀ t : ℝ, HasDerivAt (realExpSmul S) (S * realExpSmul S t) t :=
    hasDerivAt_exp_ofReal_smul S
  have hg1 : ∀ t : ℝ, HasDerivAt (fun s ↦ S * realExpSmul S s) (S ^ 2 * realExpSmul S t) t :=
    fun t ↦ (hasDerivAt_const_mul_real S (hg0 t)).congr_deriv (by rw [← mul_assoc, ← sq])
  have hg2 : ∀ t : ℝ, HasDerivAt (fun s ↦ S ^ 2 * realExpSmul S s) (S ^ 3 * realExpSmul S t) t :=
    fun t ↦ (hasDerivAt_const_mul_real (S ^ 2) (hg0 t)).congr_deriv
      (by rw [← mul_assoc, ← pow_succ])
  set M₃ : ℝ := 2 * max ‖(1 : A)‖ 1 ^ (2 * P + 1) * R ^ 3 * Real.exp (|h| * R)
  have hS_norm : ‖S‖ ≤ R := by
    dsimp only [S]; rw [norm_smul, norm_neg, Complex.norm_I, one_mul]; exact norm_sum_le _ _
  have hbE₃ : ∀ t : ℝ, |t| ≤ |h| → ‖expListD3 Bs t - S ^ 3 * realExpSmul S t‖ ≤ M₃ := fun t ht ↦ by
    have hf3 : ‖expListD3 Bs t‖ ≤ max ‖(1 : A)‖ 1 ^ (2 * P + 1) * R ^ 3 * Real.exp (|h| * R) := by
      have h4 := (norm_expList_bounds Bs t).2.2.2
      rw [hBs_len, hBs_norm_sum] at h4
      refine h4.trans ((by ring : max ‖(1 : A)‖ 1 ^ (2 * P + 1) * Real.exp (|t| * R) * R ^ 3 =
        max ‖(1 : A)‖ 1 ^ (2 * P + 1) * R ^ 3 * Real.exp (|t| * R)) ▸ ?_)
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht hR_nn)) (by positivity)
    have hg3 : ‖S ^ 3 * realExpSmul S t‖ ≤
        max ‖(1 : A)‖ 1 ^ (2 * P + 1) * R ^ 3 * Real.exp (|h| * R) := by
      have hS3 := (norm_pow_le' S (by decide)).trans (pow_le_pow_left₀ (norm_nonneg S) hS_norm 3)
      have hre : ‖realExpSmul S t‖ ≤ max ‖(1 : A)‖ 1 ^ (2 * P + 1) * Real.exp (|h| * R) :=
        (norm_realExpSmul_le S t).trans (mul_le_mul
          (le_self_pow₀ (le_max_right _ _) (Nat.succ_ne_zero (2 * P)))
          (Real.exp_le_exp.mpr (mul_le_mul ht hS_norm (norm_nonneg S) (abs_nonneg h)))
          (Real.exp_nonneg _) (by positivity))
      exact ((norm_mul_le _ _).trans
        (mul_le_mul hS3 hre (norm_nonneg _) (pow_nonneg hR_nn 3))).trans_eq (by ring)
    exact ((norm_sub_le _ _).trans (add_le_add hf3 hg3)).trans_eq (by dsimp only [M₃]; ring)
  rw [hsplit_eq h, hexact_eq h]
  exact (norm_cubic_taylor_zero
    (E₀ := fun t ↦ expListProd Bs t - realExpSmul S t)
    (E₁ := fun t ↦ expListD1 Bs t - S * realExpSmul S t)
    (E₂ := fun t ↦ expListD2 Bs t - S ^ 2 * realExpSmul S t)
    (E₃ := fun t ↦ expListD3 Bs t - S ^ 3 * realExpSmul S t) h
    (by simp [expListProd_zero, realExpSmul_zero])
    (by simp [expListD1_zero, hBs_sum, realExpSmul_zero])
    (by simp [hf2_zero, realExpSmul_zero])
    (fun t ↦ (hasDerivAt_expListProd Bs t).sub (hg0 t))
    (fun t ↦ (hasDerivAt_expListD1 Bs t).sub (hg1 t))
    (fun t ↦ (hasDerivAt_expListD2 Bs t).sub (hg2 t)) hbE₃).trans_eq (by dsimp only [M₃, R]; ring)

/-- Simplified $O(|h|^3)$ local operator-splitting error bound when $\Vert 1 \Vert \le 1$. -/
theorem norm_symmetricSplittingFlow_sub_schrodingerFlow_le_of_norm_one_le
    (h_one : ‖(1 : A)‖ ≤ 1) {P : ℕ} (h : ℝ) (Hp : Fin P → A) :
    ‖symmetricSplittingFlow h Hp - schrodingerFlow h (∑ p : Fin P, Hp p)‖ ≤
      (1 / 3 : ℝ) * (∑ p : Fin P, ‖Hp p‖) ^ 3 * |h| ^ 3 *
        Real.exp (|h| * ∑ p : Fin P, ‖Hp p‖) := by
  simpa only [max_eq_right h_one, one_pow, mul_one] using
    norm_symmetricSplittingFlow_sub_schrodingerFlow_le h Hp

/-- Uniform cubic local error bound on $[-h_0, h_0]$: for any $h_0 \in \mathbb{R}$, there exists
$C \ge 0$ such that $\Vert \mathrm{symmetricSplittingFlow}(h, H_p) - \exp(-i h \sum_p H_p) \Vert
\le C |h|^3$ whenever $|h| \le h_0$. -/
theorem exists_norm_symmetricSplittingFlow_sub_le_cube {P : ℕ} (Hp : Fin P → A) (h₀ : ℝ) :
    ∃ C ≥ 0, ∀ h : ℝ, |h| ≤ h₀ →
      ‖symmetricSplittingFlow h Hp - schrodingerFlow h (∑ p : Fin P, Hp p)‖ ≤ C * |h| ^ 3 := by
  have hcap_pos : 0 < max ‖(1 : A)‖ 1 := zero_lt_one.trans_le (le_max_right _ _)
  let R := ∑ p : Fin P, ‖Hp p‖
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun p _ ↦ norm_nonneg (Hp p)
  refine ⟨(1 / 3 : ℝ) * max ‖(1 : A)‖ 1 ^ (2 * P + 1) * R ^ 3 * Real.exp (h₀ * R),
    by positivity, fun h hh ↦ (norm_symmetricSplittingFlow_sub_schrodingerFlow_le h Hp).trans ?_⟩
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hh hR_nn)
  exact ((by ring : (1 / 3 : ℝ) * max ‖(1 : A)‖ 1 ^ (2 * P + 1) * R ^ 3 * |h| ^ 3 *
      Real.exp (|h| * R) =
    (1 / 3 : ℝ) * max ‖(1 : A)‖ 1 ^ (2 * P + 1) * R ^ 3 * Real.exp (|h| * R) * |h| ^ 3) ▸
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity))

/-- Asymptotic $O(|h|^3)$ local consistency of `symmetricSplittingFlow` as $h \to 0$. -/
theorem isBigO_symmetricSplittingFlow_sub_schrodingerFlow {P : ℕ} (Hp : Fin P → A) :
    (fun h : ℝ ↦ symmetricSplittingFlow h Hp - schrodingerFlow h (∑ p : Fin P, Hp p)) =O[nhds 0]
      fun h : ℝ ↦ h ^ 3 := by
  obtain ⟨C, _, hC⟩ := exists_norm_symmetricSplittingFlow_sub_le_cube Hp 1
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with h hh
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hh
  simpa only [Real.norm_eq_abs, abs_pow] using hC h hh

end CompleteSplittingBound

end SplittingCalculus

/-! ### 5. Two-Term and Nested Three-Term Strang Splitting -/

section NestedStrangSplitting

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- Two-term `strangFlow` coincides identically with `symmetricSplittingFlow` on `![H₁, H₂]`. -/
theorem strangFlow_eq_symmetricSplittingFlow (h : ℝ) (H₁ H₂ : A) :
    strangFlow h H₁ H₂ = symmetricSplittingFlow h ![H₁, H₂] :=
  (symmetricSplittingFlow_fin_two h ![H₁, H₂]).symm

/-- Exact right time-reversibility of `strangFlow`. -/
theorem strangFlow_mul_neg (h : ℝ) (H₁ H₂ : A) :
    strangFlow h H₁ H₂ * strangFlow (-h) H₁ H₂ = 1 := by
  rw [strangFlow_eq_symmetricSplittingFlow, strangFlow_eq_symmetricSplittingFlow]
  exact symmetricSplittingFlow_mul_neg h ![H₁, H₂]

/-- Exact left time-reversibility of `strangFlow`. -/
theorem strangFlow_neg_mul (h : ℝ) (H₁ H₂ : A) :
    strangFlow (-h) H₁ H₂ * strangFlow h H₁ H₂ = 1 := by
  rw [strangFlow_eq_symmetricSplittingFlow, strangFlow_eq_symmetricSplittingFlow]
  exact symmetricSplittingFlow_neg_mul h ![H₁, H₂]

/-- Explicit global $O(|h|^3)$ local error bound for two-term `strangFlow`. -/
theorem norm_strangFlow_sub_schrodingerFlow_le (h : ℝ) (H₁ H₂ : A) :
    ‖strangFlow h H₁ H₂ - schrodingerFlow h (H₁ + H₂)‖ ≤
      (1 / 3 : ℝ) * max ‖(1 : A)‖ 1 ^ 5 * (‖H₁‖ + ‖H₂‖) ^ 3 *
        |h| ^ 3 * Real.exp (|h| * (‖H₁‖ + ‖H₂‖)) := by
  have hsum : (∑ p : Fin 2, (![H₁, H₂] : Fin 2 → A) p) = H₁ + H₂ := by simp [Fin.sum_univ_two]
  have hnsum : (∑ p : Fin 2, ‖(![H₁, H₂] : Fin 2 → A) p‖) = ‖H₁‖ + ‖H₂‖ := by
    simp [Fin.sum_univ_two]
  rw [strangFlow_eq_symmetricSplittingFlow, ← hsum, ← hnsum]
  exact norm_symmetricSplittingFlow_sub_schrodingerFlow_le h ![H₁, H₂]

/-- Simplified $O(|h|^3)$ local error bound for `strangFlow` when $\Vert 1 \Vert \le 1$. -/
theorem norm_strangFlow_sub_schrodingerFlow_le_of_norm_one_le (h_one : ‖(1 : A)‖ ≤ 1)
    (h : ℝ) (H₁ H₂ : A) :
    ‖strangFlow h H₁ H₂ - schrodingerFlow h (H₁ + H₂)‖ ≤
      (1 / 3 : ℝ) * (‖H₁‖ + ‖H₂‖) ^ 3 * |h| ^ 3 * Real.exp (|h| * (‖H₁‖ + ‖H₂‖)) := by
  simpa only [max_eq_right h_one, one_pow, mul_one] using
    norm_strangFlow_sub_schrodingerFlow_le h H₁ H₂

/-- Asymptotic $O(|h|^3)$ local consistency of two-term `strangFlow` as $h \to 0$. -/
theorem isBigO_strangFlow_sub_schrodingerFlow (H₁ H₂ : A) :
    (fun h : ℝ ↦ strangFlow h H₁ H₂ - schrodingerFlow h (H₁ + H₂)) =O[nhds 0]
      fun h : ℝ ↦ h ^ 3 := by
  have hsum : (∑ p : Fin 2, (![H₁, H₂] : Fin 2 → A) p) = H₁ + H₂ := by simp [Fin.sum_univ_two]
  simpa only [← strangFlow_eq_symmetricSplittingFlow, hsum] using
    isBigO_symmetricSplittingFlow_sub_schrodingerFlow ![H₁, H₂]

/-- Nested three-term `nestedStrangFlow h H₁ H₂ H₃` coincides identically with the $P = 3$
symmetric splitting propagator `symmetricSplittingFlow h ![H₃, H₁, H₂]`. -/
theorem nestedStrangFlow_eq_symmetricSplittingFlow (h : ℝ) (H₁ H₂ H₃ : A) :
    nestedStrangFlow h H₁ H₂ H₃ = symmetricSplittingFlow h ![H₃, H₁, H₂] := by
  have hfin : List.finRange 3 = [(0 : Fin 3), 1, 2] := by decide
  rw [symmetricSplittingFlow_def, hfin, nestedStrangFlow_def, strangFlow_def]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hH2 : schrodingerFlow h H₂ = schrodingerFlow (h / 2) H₂ * schrodingerFlow (h / 2) H₂ := by
    rw [← schrodingerFlow_add, add_halves]
  rw [hH2]; simp only [mul_assoc]

/-- Exact right time-reversibility of `nestedStrangFlow`. -/
theorem nestedStrangFlow_mul_neg (h : ℝ) (H₁ H₂ H₃ : A) :
    nestedStrangFlow h H₁ H₂ H₃ * nestedStrangFlow (-h) H₁ H₂ H₃ = 1 := by
  rw [nestedStrangFlow_eq_symmetricSplittingFlow, nestedStrangFlow_eq_symmetricSplittingFlow]
  exact symmetricSplittingFlow_mul_neg h ![H₃, H₁, H₂]

/-- Exact left time-reversibility of `nestedStrangFlow`. -/
theorem nestedStrangFlow_neg_mul (h : ℝ) (H₁ H₂ H₃ : A) :
    nestedStrangFlow (-h) H₁ H₂ H₃ * nestedStrangFlow h H₁ H₂ H₃ = 1 := by
  rw [nestedStrangFlow_eq_symmetricSplittingFlow, nestedStrangFlow_eq_symmetricSplittingFlow]
  exact symmetricSplittingFlow_neg_mul h ![H₃, H₁, H₂]

/-- Explicit global $O(|h|^3)$ local error bound for nested three-term `nestedStrangFlow`. -/
theorem norm_nestedStrangFlow_sub_schrodingerFlow_le (h : ℝ) (H₁ H₂ H₃ : A) :
    ‖nestedStrangFlow h H₁ H₂ H₃ - schrodingerFlow h (H₁ + H₂ + H₃)‖ ≤
      (1 / 3 : ℝ) * max ‖(1 : A)‖ 1 ^ 7 * (‖H₁‖ + ‖H₂‖ + ‖H₃‖) ^ 3 *
        |h| ^ 3 * Real.exp (|h| * (‖H₁‖ + ‖H₂‖ + ‖H₃‖)) := by
  have hsum : (∑ p : Fin 3, (![H₃, H₁, H₂] : Fin 3 → A) p) = H₁ + H₂ + H₃ := by
    rw [Fin.sum_univ_three]; simp; abel
  have hnsum : (∑ p : Fin 3, ‖(![H₃, H₁, H₂] : Fin 3 → A) p‖) = ‖H₁‖ + ‖H₂‖ + ‖H₃‖ := by
    rw [Fin.sum_univ_three]; simp; ring
  rw [nestedStrangFlow_eq_symmetricSplittingFlow, ← hsum, ← hnsum]
  exact norm_symmetricSplittingFlow_sub_schrodingerFlow_le h ![H₃, H₁, H₂]

/-- Simplified $O(|h|^3)$ local error bound for `nestedStrangFlow` when $\Vert 1 \Vert \le 1$. -/
theorem norm_nestedStrangFlow_sub_schrodingerFlow_le_of_norm_one_le (h_one : ‖(1 : A)‖ ≤ 1)
    (h : ℝ) (H₁ H₂ H₃ : A) :
    ‖nestedStrangFlow h H₁ H₂ H₃ - schrodingerFlow h (H₁ + H₂ + H₃)‖ ≤
      (1 / 3 : ℝ) * (‖H₁‖ + ‖H₂‖ + ‖H₃‖) ^ 3 * |h| ^ 3 *
        Real.exp (|h| * (‖H₁‖ + ‖H₂‖ + ‖H₃‖)) := by
  simpa only [max_eq_right h_one, one_pow, mul_one] using
    norm_nestedStrangFlow_sub_schrodingerFlow_le h H₁ H₂ H₃

/-- Asymptotic $O(|h|^3)$ local consistency of `nestedStrangFlow` as $h \to 0$. -/
theorem isBigO_nestedStrangFlow_sub_schrodingerFlow (H₁ H₂ H₃ : A) :
    (fun h : ℝ ↦ nestedStrangFlow h H₁ H₂ H₃ - schrodingerFlow h (H₁ + H₂ + H₃)) =O[nhds 0]
      fun h : ℝ ↦ h ^ 3 := by
  have hsum : (∑ p : Fin 3, (![H₃, H₁, H₂] : Fin 3 → A) p) = H₁ + H₂ + H₃ := by
    rw [Fin.sum_univ_three]; simp; abel
  simpa only [← nestedStrangFlow_eq_symmetricSplittingFlow, hsum] using
    isBigO_symmetricSplittingFlow_sub_schrodingerFlow ![H₃, H₁, H₂]

/-- Total error bound when a pre-compressed device propagator `Ud_comp` approximates
`strangFlow h H₁ H₂` within tolerance $\Vert U_{d,\mathrm{comp}} - \mathrm{strangFlow}(h, H_1, H_2)
\Vert \le \tau_d$ and is sandwiched by exact rank-$1$ control exponentials. -/
theorem norm_compressedDeviceStrang_sub_schrodingerFlow_le (h : ℝ) (H₁ H₂ H₃ Ud_comp : A)
    {τ_d : ℝ} (hτ : ‖Ud_comp - strangFlow h H₁ H₂‖ ≤ τ_d) :
    ‖schrodingerFlow (h / 2) H₃ * Ud_comp * schrodingerFlow (h / 2) H₃ -
        schrodingerFlow h (H₁ + H₂ + H₃)‖ ≤
      max ‖(1 : A)‖ 1 ^ 2 * Real.exp (|h| * ‖H₃‖) * τ_d +
        (1 / 3 : ℝ) * max ‖(1 : A)‖ 1 ^ 7 * (‖H₁‖ + ‖H₂‖ + ‖H₃‖) ^ 3 *
          |h| ^ 3 * Real.exp (|h| * (‖H₁‖ + ‖H₂‖ + ‖H₃‖)) := by
  have hsand : ‖schrodingerFlow (h / 2) H₃ * Ud_comp * schrodingerFlow (h / 2) H₃ -
      nestedStrangFlow h H₁ H₂ H₃‖ ≤ max ‖(1 : A)‖ 1 ^ 2 * Real.exp (|h| * ‖H₃‖) * τ_d := by
    rw [nestedStrangFlow_def, ← sub_mul, ← mul_sub]
    have hU := norm_schrodingerFlow_le (h / 2) H₃
    refine (((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans
      (mul_le_mul (mul_le_mul hU hτ (norm_nonneg _) (by positivity)) hU (norm_nonneg _)
        (mul_nonneg (by positivity) ((norm_nonneg _).trans hτ)))).trans_eq ?_
    calc (max ‖(1 : A)‖ 1 * Real.exp (|h / 2| * ‖H₃‖)) * τ_d *
            (max ‖(1 : A)‖ 1 * Real.exp (|h / 2| * ‖H₃‖))
        = max ‖(1 : A)‖ 1 ^ 2 *
            (Real.exp (|h / 2| * ‖H₃‖) * Real.exp (|h / 2| * ‖H₃‖)) * τ_d := by ring
      _ = max ‖(1 : A)‖ 1 ^ 2 * Real.exp (|h| * ‖H₃‖) * τ_d := by
          rw [← Real.exp_add]; congr 2; rw [abs_div, abs_two, ← add_mul, add_halves]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (nestedStrangFlow h H₁ H₂ H₃) _).trans
    (add_le_add hsand (norm_nestedStrangFlow_sub_schrodingerFlow_le h H₁ H₂ H₃))

end NestedStrangSplitting

/-! ### 6. Matrix Algebra Specializations, Kronecker Locality & Non-Commuting Pauli Witnesses -/

section MatrixSpecializations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Norm-instance-free matrix specialization of commuting-subset exponential factorization. -/
theorem matrix_schrodingerFlow_sum_fin_of_commute {M : ℕ} (h : ℝ) (Hsub : Fin M → Matrix ι ι ℂ)
    (hcomm : ∀ m m' : Fin M, Commute (Hsub m) (Hsub m')) :
    schrodingerFlow h (∑ m : Fin M, Hsub m) =
      (List.ofFn fun m : Fin M ↦ schrodingerFlow h (Hsub m)).prod :=
  open scoped Matrix.Norms.Operator in schrodingerFlow_sum_fin_of_commute h Hsub hcomm

/-- Norm-instance-free matrix specialization of symmetric splitting time-reversibility. -/
theorem matrix_symmetricSplittingFlow_mul_neg {P : ℕ} (h : ℝ) (Hp : Fin P → Matrix ι ι ℂ) :
    symmetricSplittingFlow h Hp * symmetricSplittingFlow (-h) Hp = 1 :=
  open scoped Matrix.Norms.Operator in symmetricSplittingFlow_mul_neg h Hp

/-- Norm-instance-free matrix specialization of two-term Strang identification. -/
theorem matrix_strangFlow_eq_symmetricSplittingFlow (h : ℝ) (H₁ H₂ : Matrix ι ι ℂ) :
    strangFlow h H₁ H₂ = symmetricSplittingFlow h ![H₁, H₂] :=
  open scoped Matrix.Norms.Operator in strangFlow_eq_symmetricSplittingFlow h H₁ H₂

/-- Norm-instance-free matrix specialization of nested three-term Strang identification. -/
theorem matrix_nestedStrangFlow_eq_symmetricSplittingFlow (h : ℝ) (H₁ H₂ H₃ : Matrix ι ι ℂ) :
    nestedStrangFlow h H₁ H₂ H₃ = symmetricSplittingFlow h ![H₃, H₁, H₂] :=
  open scoped Matrix.Norms.Operator in nestedStrangFlow_eq_symmetricSplittingFlow h H₁ H₂ H₃

open scoped Matrix.Norms.Operator in
private lemma matrix_linfty_opNorm_one_le : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [Subsingleton.elim (1 : Matrix ι ι ℂ) 0, norm_zero]; exact zero_le_one
  · rw [norm_one]

open scoped Matrix.Norms.Operator in
/-- Matrix `ℓ^∞`-operator-norm $O(|h|^{K+1})$ truncation error bound for `taylorSumIter`. -/
theorem matrix_norm_schrodingerFlow_sub_taylorSumIter_le (h : ℝ) (Heff : Matrix ι ι ℂ) (K : ℕ) :
    ‖schrodingerFlow h Heff - taylorSumIter ((-Complex.I * (h : ℂ)) • Heff) K‖ ≤
      (|h| * ‖Heff‖) ^ (K + 1) / ((K + 1).factorial : ℝ) * Real.exp (|h| * ‖Heff‖) :=
  norm_schrodingerFlow_sub_taylorSumIter_le h Heff K

open scoped Matrix.Norms.Operator in
/-- Matrix `ℓ^∞`-operator-norm $O(|h|^3)$ local error bound for `symmetricSplittingFlow`. -/
theorem matrix_norm_symmetricSplittingFlow_sub_schrodingerFlow_le {P : ℕ} (h : ℝ)
    (Hp : Fin P → Matrix ι ι ℂ) :
    ‖symmetricSplittingFlow h Hp - schrodingerFlow h (∑ p : Fin P, Hp p)‖ ≤
      (1 / 3 : ℝ) * (∑ p : Fin P, ‖Hp p‖) ^ 3 * |h| ^ 3 *
        Real.exp (|h| * ∑ p : Fin P, ‖Hp p‖) :=
  norm_symmetricSplittingFlow_sub_schrodingerFlow_le_of_norm_one_le matrix_linfty_opNorm_one_le h Hp

open scoped Matrix.Norms.Operator in
/-- Matrix `ℓ^∞`-operator-norm $O(|h|^3)$ local error bound for `nestedStrangFlow`. -/
theorem matrix_norm_nestedStrangFlow_sub_schrodingerFlow_le (h : ℝ)
    (H₁ H₂ H₃ : Matrix ι ι ℂ) :
    ‖nestedStrangFlow h H₁ H₂ H₃ - schrodingerFlow h (H₁ + H₂ + H₃)‖ ≤
      (1 / 3 : ℝ) * (‖H₁‖ + ‖H₂‖ + ‖H₃‖) ^ 3 * |h| ^ 3 *
        Real.exp (|h| * (‖H₁‖ + ‖H₂‖ + ‖H₃‖)) :=
  norm_nestedStrangFlow_sub_schrodingerFlow_le_of_norm_one_le matrix_linfty_opNorm_one_le h H₁ H₂ H₃

end MatrixSpecializations

section KroneckerLocality

variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype p] [DecidableEq p]

private lemma matrix_schrodingerFlow_map_alg {q r : Type*} [Fintype q] [DecidableEq q]
    [Fintype r] [DecidableEq r] (Φ : Matrix q q ℂ →ₗ[ℂ] Matrix r r ℂ) (hcont : Continuous Φ)
    (hpow : ∀ (X : Matrix q q ℂ) (k : ℕ), Φ X ^ k = Φ (X ^ k)) (h : ℝ) (C : Matrix q q ℂ) :
    schrodingerFlow h (Φ C) = Φ (schrodingerFlow h C) := by
  open scoped Matrix.Norms.Operator in
  let S := (-Complex.I * (h : ℂ)) • C
  let L : Matrix q q ℂ →L[ℂ] Matrix r r ℂ := ⟨Φ, hcont⟩
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Φ S)
  have h2 : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • (Φ S ^ k)) (Φ (NormedSpace.exp S)) :=
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) S).mapL L).congr_fun fun k ↦ by
      change ((k.factorial : ℂ)⁻¹) • (Φ S ^ k) = Φ (((k.factorial : ℂ)⁻¹) • S ^ k)
      rw [Φ.map_smul ((k.factorial : ℂ)⁻¹) (S ^ k), hpow]
  have hexp : NormedSpace.exp (Φ S) = Φ (NormedSpace.exp S) := h1.unique h2
  change NormedSpace.exp ((-Complex.I * (h : ℂ)) • Φ C) = Φ (NormedSpace.exp S)
  rw [← Φ.map_smul]
  exact hexp

/-- Right-identity Kronecker exponential locality:
$\exp(-i h (C \otimes I)) = \exp(-i h C) \otimes I$. -/
theorem matrix_schrodingerFlow_kronecker_one (h : ℝ) (C : Matrix m m ℂ) :
    schrodingerFlow h (C ⊗ₖ (1 : Matrix n n ℂ)) =
      schrodingerFlow h C ⊗ₖ (1 : Matrix n n ℂ) := by
  let Φ : Matrix m m ℂ →ₗ[ℂ] Matrix (m × n) (m × n) ℂ :=
    { toFun := fun X ↦ X ⊗ₖ (1 : Matrix n n ℂ)
      map_add' := fun X Y ↦ Matrix.add_kronecker X Y 1
      map_smul' := fun c X ↦ Matrix.smul_kronecker c X 1 }
  have hcont : Continuous Φ := continuous_pi fun ij ↦ continuous_pi fun kl ↦
    (continuous_apply_apply ij.1 kl.1).mul continuous_const
  have hpow : ∀ (X : Matrix m m ℂ) (k : ℕ), Φ X ^ k = Φ (X ^ k) := fun X k ↦ by
    induction k with
    | zero => simp [Φ]
    | succ k ih => rw [pow_succ, ih, pow_succ]; simp [Φ, ← Matrix.mul_kronecker_mul]
  exact matrix_schrodingerFlow_map_alg Φ hcont hpow h C

/-- Left-identity Kronecker exponential locality:
$\exp(-i h (I \otimes C)) = I \otimes \exp(-i h C)$. -/
theorem matrix_schrodingerFlow_one_kronecker (h : ℝ) (C : Matrix n n ℂ) :
    schrodingerFlow h ((1 : Matrix m m ℂ) ⊗ₖ C) =
      (1 : Matrix m m ℂ) ⊗ₖ schrodingerFlow h C := by
  let Φ : Matrix n n ℂ →ₗ[ℂ] Matrix (m × n) (m × n) ℂ :=
    { toFun := fun X ↦ (1 : Matrix m m ℂ) ⊗ₖ X
      map_add' := fun X Y ↦ Matrix.kronecker_add 1 X Y
      map_smul' := fun c X ↦ Matrix.kronecker_smul c 1 X }
  have hcont : Continuous Φ := continuous_pi fun ij ↦ continuous_pi fun kl ↦
    continuous_const.mul (continuous_apply_apply ij.2 kl.2)
  have hpow : ∀ (X : Matrix n n ℂ) (k : ℕ), Φ X ^ k = Φ (X ^ k) := fun X k ↦ by
    induction k with
    | zero => simp [Φ]
    | succ k ih => rw [pow_succ, ih, pow_succ]; simp [Φ, ← Matrix.mul_kronecker_mul]
  exact matrix_schrodingerFlow_map_alg Φ hcont hpow h C

/-- Three-factor nearest-neighbor Kronecker exponential locality
$\exp(-i h ((I \otimes C) \otimes I)) = (I \otimes \exp(-i h C)) \otimes I$. -/
theorem matrix_schrodingerFlow_one_kronecker_one (h : ℝ) (C : Matrix n n ℂ) :
    schrodingerFlow h (((1 : Matrix m m ℂ) ⊗ₖ C) ⊗ₖ (1 : Matrix p p ℂ)) =
      ((1 : Matrix m m ℂ) ⊗ₖ schrodingerFlow h C) ⊗ₖ (1 : Matrix p p ℂ) := by
  rw [matrix_schrodingerFlow_kronecker_one, matrix_schrodingerFlow_one_kronecker]

/-- Disjoint-subsystem Hamiltonians $A_1 \otimes I$ and $I \otimes A_2$ commute, and their sum
exponentiates to $\exp(-i h A_1) \otimes \exp(-i h A_2)$. -/
theorem matrix_schrodingerFlow_kronecker_sum (h : ℝ) (A₁ : Matrix m m ℂ) (A₂ : Matrix n n ℂ) :
    schrodingerFlow h (A₁ ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ A₂) =
      schrodingerFlow h A₁ ⊗ₖ schrodingerFlow h A₂ := by
  have hcomm : Commute (A₁ ⊗ₖ (1 : Matrix n n ℂ)) ((1 : Matrix m m ℂ) ⊗ₖ A₂) := by
    rw [commute_iff_eq, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
      one_mul, mul_one]
  have hadd : schrodingerFlow h (A₁ ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ A₂) =
      schrodingerFlow h (A₁ ⊗ₖ (1 : Matrix n n ℂ)) *
        schrodingerFlow h ((1 : Matrix m m ℂ) ⊗ₖ A₂) :=
    open scoped Matrix.Norms.Operator in schrodingerFlow_add_of_commute h hcomm
  rw [hadd, matrix_schrodingerFlow_kronecker_one, matrix_schrodingerFlow_one_kronecker,
    ← Matrix.mul_kronecker_mul, mul_one, one_mul]

end KroneckerLocality

section PauliWitnesses

/-- Involutive-generator Euler formula: if $P^2 = 1$ in a complete complex Banach algebra, then
$\exp(-i t P) = (\cos t) \cdot 1 - i (\sin t) \cdot P$ for all $t \in \mathbb{R}$. -/
theorem schrodingerFlow_eq_cos_sub_I_sin_of_sq_eq_one {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {P : A} (hP : P ^ 2 = 1) (t : ℝ) :
    schrodingerFlow t P =
      (Real.cos t : ℂ) • (1 : A) - (Complex.I * (Real.sin t : ℂ)) • P := by
  let φ : ℝ → A := fun s ↦ (Real.cos s : ℂ) • (1 : A) - (Complex.I * (Real.sin s : ℂ)) • P
  let ψ : ℝ → A := fun s ↦ φ s * schrodingerFlow (-s) P
  have hP_mul : P * P = 1 := by rwa [sq] at hP
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (φ s * ((-Complex.I) • P)) s := fun s ↦ by
    have hc_cos : HasDerivAt (fun u : ℝ ↦ (Real.cos u : ℂ)) ((-Real.sin s : ℝ) : ℂ) s := by
      have h := (Complex.ofRealCLM.hasFDerivAt (x := Real.cos s)).comp_hasDerivAt s
        (Real.hasDerivAt_cos s)
      rw [hasDerivAt_iff_tendsto] at h ⊢; simpa using h
    have hc_sin : HasDerivAt (fun u : ℝ ↦ Complex.I * (Real.sin u : ℂ))
        (Complex.I * (Real.cos s : ℂ)) s := by
      let mulI : ℂ →L[ℝ] ℂ :=
        (ContinuousLinearMap.mulLeftRight ℂ ℂ Complex.I 1).restrictScalars ℝ
      have hsin0 := (Complex.ofRealCLM.hasFDerivAt (x := Real.sin s)).comp_hasDerivAt s
        (Real.hasDerivAt_sin s)
      have h := mulI.hasFDerivAt.comp_hasDerivAt s hsin0
      rw [hasDerivAt_iff_tendsto] at h ⊢; simpa [mulI] using h
    refine ((hasDerivAt_complex_smul_const hc_cos (1 : A)).sub
      (hasDerivAt_complex_smul_const hc_sin P)).congr_deriv ?_
    dsimp only [φ]
    rw [sub_mul, smul_mul_smul_comm, smul_mul_smul_comm, one_mul, hP_mul]
    have hI : (Complex.I * (Real.sin s : ℂ)) * (-Complex.I) = (Real.sin s : ℂ) := by
      calc (Complex.I * (Real.sin s : ℂ)) * (-Complex.I)
          = -(Complex.I * Complex.I) * (Real.sin s : ℂ) := by ring
        _ = (Real.sin s : ℂ) := by rw [Complex.I_mul_I, neg_neg, one_mul]
    rw [hI, mul_comm (Real.cos s : ℂ) (-Complex.I), neg_mul, neg_smul, Complex.ofReal_neg,
      neg_smul]
    abel
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ 0 s := fun s ↦
    (hasDerivAt_mul_real (hφ_deriv s) (hasDerivAt_comp_neg (hasDerivAt_schrodingerFlow P (-s))))
      |>.congr_deriv (by rw [mul_neg, mul_assoc, add_neg_cancel])
  have hconst : ∀ a b : ℝ, a ≤ b → ψ b = ψ a := fun a b hab ↦
    constant_of_has_deriv_right_zero (fun s _ ↦ (hψ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hψ_deriv s).hasDerivWithinAt) b ⟨hab, le_rfl⟩
  have hψ_eq_one : ψ t = 1 := by
    rw [(le_total 0 t).elim (hconst 0 t) fun ht ↦ (hconst t 0 ht).symm]; simp [ψ, φ]
  symm
  calc φ t = (φ t * schrodingerFlow (-t) P) * schrodingerFlow t P := by
        rw [mul_assoc, schrodingerFlow_mul_neg, mul_one]
    _ = schrodingerFlow t P := by
        rw [show φ t * schrodingerFlow (-t) P = ψ t from rfl, hψ_eq_one, one_mul]

private lemma matrix_schrodingerFlow_eq_cos_sub_I_sin {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P ^ 2 = 1) (t : ℝ) :
    schrodingerFlow t P =
      (Real.cos t : ℂ) • (1 : Matrix n n ℂ) - (Complex.I * (Real.sin t : ℂ)) • P :=
  open scoped Matrix.Norms.Operator in schrodingerFlow_eq_cos_sub_I_sin_of_sq_eq_one hP t

private lemma matrix_schrodingerFlow_of_sq_eq_nat_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} {k : ℝ} (hk : 0 < k)
    (hH : H ^ 2 = (k : ℂ) • (1 : Matrix n n ℂ)) (t : ℝ) :
    schrodingerFlow t H =
      (Real.cos (Real.sqrt k * t) : ℂ) • (1 : Matrix n n ℂ) -
        (Complex.I * (Real.sin (Real.sqrt k * t) : ℂ) * (Real.sqrt k : ℂ)⁻¹) • H := by
  let Q : Matrix n n ℂ := ((Real.sqrt k : ℂ)⁻¹) • H
  have hsq_ne : (Real.sqrt k : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hk).ne'
  have hQ : Q ^ 2 = 1 := by
    dsimp only [Q]
    rw [smul_pow, hH, smul_smul, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt hk.le,
      inv_mul_cancel₀ (by exact_mod_cast hk.ne'), one_smul]
  have hrew : schrodingerFlow t H = schrodingerFlow (Real.sqrt k * t) Q := by
    simp only [schrodingerFlow_def, Q, smul_smul, Complex.ofReal_mul]
    congr 2; field_simp [hsq_ne]
  rw [hrew, matrix_schrodingerFlow_eq_cos_sub_I_sin hQ]
  simp only [Q, smul_smul]

open QuantumInformation

private lemma pauliXMatC_sq : pauliXMatC ^ 2 = 1 := by
  rw [sq, pauliXMatC_mul_self]

private lemma pauliYMat_sq : pauliYMat ^ 2 = 1 := by
  rw [sq, ← pauliBitMat_true_true, pauliBitMat_mul_self]

private lemma pauliZMatC_sq : pauliZMatC ^ 2 = 1 := by
  rw [sq, pauliZMatC_mul_self]

/-- Non-commutativity of canonical Pauli matrices `pauliXMatC` and `pauliZMatC`. -/
theorem not_commute_pauliX_pauliZ : ¬ Commute pauliXMatC pauliZMatC := by
  rw [commute_iff_eq]; intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, pauliXMatC_apply, pauliZMatC_apply,
    pauliXMat_apply_zero_zero, pauliXMat_apply_zero_one, pauliZMat_apply_zero_one,
    pauliZMat_apply_one_one, pauliZMat_apply_zero_zero, pauliXMat_apply_one_one] at h01
  norm_num at h01

/-- Non-vacuity and strict splitting-defect witness for two-term Strang splitting: at $h = \pi / 2$,
`strangFlow (π / 2) pauliXMatC pauliZMatC` differs strictly from
`schrodingerFlow (π / 2) (pauliXMatC + pauliZMatC)` while decaying globally as $O(|h|^3)$. -/
theorem strangFlow_pauliX_pauliZ_pi_div_two_ne :
    strangFlow (Real.pi / 2) pauliXMatC pauliZMatC ≠
      schrodingerFlow (Real.pi / 2) (pauliXMatC + pauliZMatC) := by
  have hX : schrodingerFlow (Real.pi / 2 / 2) pauliXMatC =
      (Real.cos (Real.pi / 4) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.sin (Real.pi / 4) : ℂ)) • pauliXMatC := by
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring]
    exact matrix_schrodingerFlow_eq_cos_sub_I_sin pauliXMatC_sq (Real.pi / 4)
  have hZ : schrodingerFlow (Real.pi / 2) pauliZMatC = -Complex.I • pauliZMatC := by
    rw [matrix_schrodingerFlow_eq_cos_sub_I_sin pauliZMatC_sq (Real.pi / 2),
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp [neg_smul]
  have hstrang_01 : (strangFlow (Real.pi / 2) pauliXMatC pauliZMatC) 0 1 = 0 := by
    rw [strangFlow_def, hX, hZ, Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, pauliXMatC_apply, pauliZMatC_apply,
      pauliXMat_apply_zero_zero, pauliXMat_apply_zero_one, pauliXMat_apply_one_one,
      pauliZMat_apply_zero_zero, pauliZMat_apply_zero_one, pauliZMat_apply_one_zero,
      pauliZMat_apply_one_one, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg]
    ring
  have hsum_sq : (pauliXMatC + pauliZMatC) ^ 2 =
      ((2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two, pauliXMatC_apply, pauliZMatC_apply] <;> ring
  have hexact_01 : (schrodingerFlow (Real.pi / 2) (pauliXMatC + pauliZMatC)) 0 1 =
      -(Complex.I * (Real.sin (Real.sqrt 2 * (Real.pi / 2)) : ℂ) * (Real.sqrt 2 : ℂ)⁻¹) := by
    rw [matrix_schrodingerFlow_of_sq_eq_nat_smul_one two_pos hsum_sq]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.zero_ne_one, ↓reduceIte, smul_eq_mul, pauliXMatC_apply, pauliZMatC_apply,
      pauliXMat_apply_zero_one, pauliZMat_apply_zero_one, Complex.ofReal_zero, Complex.ofReal_one]
    ring
  have hsin_ne : (Real.sin (Real.sqrt 2 * (Real.pi / 2)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi (by positivity [Real.pi_pos])
      (by nlinarith [Real.pi_pos, (Real.sqrt_lt' two_pos).mpr (by norm_num : (2 : ℝ) < 2 ^ 2)])).ne'
  have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'
  intro heq
  have h01 := congr_fun (congr_fun heq 0) 1
  rw [hstrang_01, hexact_01] at h01
  exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero hsin_ne) (inv_ne_zero hsq2_ne)
    (neg_eq_zero.mp h01.symm)

/-- Non-vacuity and strict splitting-defect witness for nested three-term Strang splitting on the
non-commuting Pauli triple `(pauliXMatC, pauliZMatC, pauliYMat)` at $h = \pi / 2 > 0$. -/
theorem nestedStrangFlow_pauli_pi_div_two_ne :
    nestedStrangFlow (Real.pi / 2) pauliXMatC pauliZMatC pauliYMat ≠
      schrodingerFlow (Real.pi / 2) (pauliXMatC + pauliZMatC + pauliYMat) := by
  have hX : schrodingerFlow (Real.pi / 2 / 2) pauliXMatC =
      (Real.cos (Real.pi / 4) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.sin (Real.pi / 4) : ℂ)) • pauliXMatC := by
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring]
    exact matrix_schrodingerFlow_eq_cos_sub_I_sin pauliXMatC_sq (Real.pi / 4)
  have hY : schrodingerFlow (Real.pi / 2 / 2) pauliYMat =
      (Real.cos (Real.pi / 4) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.sin (Real.pi / 4) : ℂ)) • pauliYMat := by
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring]
    exact matrix_schrodingerFlow_eq_cos_sub_I_sin pauliYMat_sq (Real.pi / 4)
  have hZ : schrodingerFlow (Real.pi / 2) pauliZMatC = -Complex.I • pauliZMatC := by
    rw [matrix_schrodingerFlow_eq_cos_sub_I_sin pauliZMatC_sq (Real.pi / 2),
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp [neg_smul]
  have hnested_01 : (nestedStrangFlow (Real.pi / 2) pauliXMatC pauliZMatC pauliYMat) 0 1 = 0 := by
    rw [nestedStrangFlow_def, strangFlow_def, hX, hY, hZ, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, pauliXMatC_apply, pauliZMatC_apply,
      pauliXMat_apply_zero_zero, pauliXMat_apply_zero_one, pauliXMat_apply_one_zero,
      pauliXMat_apply_one_one, pauliZMat_apply_zero_zero, pauliZMat_apply_zero_one,
      pauliZMat_apply_one_zero, pauliZMat_apply_one_one, pauliYMat_apply_zero_zero,
      pauliYMat_apply_zero_one, pauliYMat_apply_one_one, Complex.ofReal_zero, Complex.ofReal_one,
      Complex.ofReal_neg]
    ring
  have hsum_sq : (pauliXMatC + pauliZMatC + pauliYMat) ^ 2 =
      ((3 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two, pauliXMatC_apply, pauliZMatC_apply] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num
  have hexact_01 : (schrodingerFlow (Real.pi / 2) (pauliXMatC + pauliZMatC + pauliYMat)) 0 1 =
      -(Complex.I * (Real.sin (Real.sqrt 3 * (Real.pi / 2)) : ℂ) * (Real.sqrt 3 : ℂ)⁻¹ *
        (1 - Complex.I)) := by
    rw [matrix_schrodingerFlow_of_sq_eq_nat_smul_one (by norm_num : (0 : ℝ) < 3) hsum_sq]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.zero_ne_one, ↓reduceIte, smul_eq_mul, pauliXMatC_apply, pauliZMatC_apply,
      pauliXMat_apply_zero_one, pauliZMat_apply_zero_one, pauliYMat_apply_zero_one,
      Complex.ofReal_zero, Complex.ofReal_one]
    ring
  have hsin_ne : (Real.sin (Real.sqrt 3 * (Real.pi / 2)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi (by positivity [Real.pi_pos])
      (by nlinarith [Real.pi_pos, (Real.sqrt_lt' two_pos).mpr (by norm_num : (3 : ℝ) < 2 ^ 2)])).ne'
  have hsq3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have h1I_ne : (1 - Complex.I : ℂ) ≠ 0 := fun h0 ↦ by simpa using congrArg Complex.im h0
  intro heq
  have h01 := congr_fun (congr_fun heq 0) 1
  rw [hnested_01, hexact_01] at h01
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hsin_ne) (inv_ne_zero hsq3_ne)) h1I_ne
    (neg_eq_zero.mp h01.symm)

end PauliWitnesses

end Papers.arxiv_2605_01494

end
