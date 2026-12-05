module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ram Massas, Michael Margaliot, "On the gain
   of entrainment in stable linear control systems with a nonlinear output", arXiv:2606.23149,
   https://arxiv.org/abs/2606.23149. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23149.Defs
public import Papers.arxiv_2606_23149.QuadraticAndFrequency
public import Papers.arxiv_2606_23149.FourierParseval
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Proposition 11 Counterexample, Hermitian Repair, and Proposition 13 (`arXiv:2606.23149`)

This module formalizes:
1. A concrete 4-state, 2-input Hurwitz controllable counterexample (`prop_11_general_counterexample`
   and `not_prop_11_general_periodic`) to the literal general-periodic-control wording of
   **Proposition 11** (`\label{prop:iff_for_quad}`, `main.tex`, lines 1224–1234) for MISO systems
   with $m \ge 2$: the real-part frequency gain matrix
   $H(s) = \mathrm{Re}(G^*(\mathrm{i}s) Q G(\mathrm{i}s))$ is strictly positive definite for all
   $s > 0$, yet the smooth $2\pi$-periodic phase-shifted control $v(t) = [\cos t, \sin t]^\top$
   yields $\mathrm{GOE}(v) = -1/8 < 0$.
2. The sharp general-phase repairs of Proposition 11 via Hermitian positive semidefiniteness of the
   full complex matrix $G^*(\mathrm{i}s) Q G(\mathrm{i}s)$ for all $s > 0$:
   * `gainOfEntrainment_generalHarmonicControl` and
     `prop_11_repaired_general_iff_posSemidef_hermFreqGainMatrix` for arbitrary finite
     phase-asynchronous multi-harmonic periodic controls
     $v(t) = \bar v + \sum_{k \in K}(a^k \cos(k\omega t) + b^k \sin(k\omega t))$ (`K : Finset ℕ`);
   * `prop_11_repaired_general_periodic_iff_posSemidef_hermFreqGainMatrix` for **all** continuous
     $T$-periodic controls $v$, proved via the Parseval identity in `FourierParseval.lean`.
   For SISO systems ($m = 1$), this coincides with positive semidefiniteness of
   $\mathrm{Re}(G^*(\mathrm{i}s) Q G(\mathrm{i}s))$
   (`posSemidef_hermFreqGainMatrix_iff_freqGainMatrix_fin_one` in `FourierParseval.lean`).
3. A combined eigenvalue-maximizer statement (`prop_13_optimal_of_isMaxOn_eigenvalues`) for
   **Proposition 13** (`\label{prop:maxi}`, `main.tex`, lines 1277–1295).

All results are proved under standard Lean axioms.
-/

public section

open scoped Matrix Real Topology ComplexOrder
open MeasureTheory Set Filter

namespace Papers.arxiv_2606_23149

variable {ι κ : Type*}

/-! ### Part 1: Counterexample to the General-Periodic Wording of Proposition 11 ($m \ge 2$) -/

section Prop11Counterexample

/-- State matrix $A \in \mathbb R^{4 \times 4}$ for the Proposition 11 MISO counterexample:
lower triangular with all eigenvalues equal to $-1$. -/
def prop11CounterA : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1, 0, 0, 0; -1, -1, 0, 0; 0, 0, -1, 0; 0, 0, 1, -1]

theorem prop11CounterA_def :
    prop11CounterA = !![-1, 0, 0, 0; -1, -1, 0, 0; 0, 0, -1, 0; 0, 0, 1, -1] := by
  rfl

/-- Input matrix $B \in \mathbb R^{4 \times 2}$ for the Proposition 11 MISO counterexample. -/
def prop11CounterB : Matrix (Fin 4) (Fin 2) ℝ :=
  !![1, 0; 1, 0; 0, 1; 0, 0]

theorem prop11CounterB_def :
    prop11CounterB = !![1, 0; 1, 0; 0, 1; 0, 0] := by
  rfl

/-- Symmetric output weight matrix $Q \in \mathbb R^{4 \times 4}$ for the Proposition 11 MISO
counterexample, defining $h(x) = x_0^2 + x_3^2 + 4 x_1 x_3$. -/
def prop11CounterQ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 0, 0, 2; 0, 0, 0, 0; 0, 2, 0, 1]

theorem prop11CounterQ_def :
    prop11CounterQ = !![1, 0, 0, 0; 0, 0, 0, 2; 0, 0, 0, 0; 0, 2, 0, 1] := by
  rfl

/-- Smooth, nonconstant, $2\pi$-periodic control $v(t) = [\cos t, \sin t]^\top$ with zero time
average and distinct phases on the two input channels. -/
noncomputable def prop11CounterControl (t : ℝ) : Fin 2 → ℝ :=
  ![Real.cos t, Real.sin t]

theorem prop11CounterControl_def (t : ℝ) :
    prop11CounterControl t = ![Real.cos t, Real.sin t] := by
  rfl

/-- Exact entrained $2\pi$-periodic orbit for `prop11CounterControl`:
$\gamma(t) = \frac{1}{2}[\cos t + \sin t,\; \cos t,\; -\cos t + \sin t,\; -\cos t]^\top$. -/
noncomputable def prop11CounterOrbit (t : ℝ) : Fin 4 → ℝ :=
  ![(Real.cos t + Real.sin t) / 2, Real.cos t / 2,
    (-Real.cos t + Real.sin t) / 2, -Real.cos t / 2]

theorem prop11CounterOrbit_def (t : ℝ) :
    prop11CounterOrbit t =
      ![(Real.cos t + Real.sin t) / 2, Real.cos t / 2,
        (-Real.cos t + Real.sin t) / 2, -Real.cos t / 2] := by
  rfl

/-- The weight matrix `prop11CounterQ` is symmetric. -/
theorem isSymm_prop11CounterQ : prop11CounterQ.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [prop11CounterQ_def]

/-- The state matrix `prop11CounterA` is lower triangular. -/
theorem blockTriangular_prop11CounterA :
    Matrix.BlockTriangular prop11CounterA OrderDual.toDual := by
  intro i j hij
  have hlt : i < j := hij
  fin_cases i <;> fin_cases j <;> simp_all [prop11CounterA_def]

/-- Characteristic polynomial of `prop11CounterA` is $(X + 1)^4$. -/
theorem charpoly_prop11CounterA :
    prop11CounterA.charpoly = (Polynomial.X + Polynomial.C (1 : ℝ)) ^ 4 := by
  have htri : Matrix.BlockTriangular prop11CounterA.charmatrix OrderDual.toDual := by
    intro i j hij
    have hlt : i < j := hij
    fin_cases i <;> fin_cases j <;> simp_all [Matrix.charmatrix, prop11CounterA_def]
  rw [Matrix.charpoly, htri.det_eq_prod_diag OrderDual.toDual.injective]
  have hdiag :
      ∀ i : Fin 4, prop11CounterA.charmatrix i i = Polynomial.X + Polynomial.C (1 : ℝ) := by
    intro i
    fin_cases i <;> simp [Matrix.charmatrix, prop11CounterA_def, sub_eq_add_neg]
  simp_rw [hdiag]
  simp [Finset.prod_const, Finset.card_univ]

/-- The state matrix `prop11CounterA` is Hurwitz stable (all four eigenvalues equal $-1$). -/
theorem isHurwitzStable_prop11CounterA : prop11CounterA.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff, charpoly_prop11CounterA]
  intro z hz
  simp only [map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
    Complex.coe_algebraMap, pow_eq_zero_iff (by norm_num : 4 ≠ 0)] at hz
  have hz_eq : z = -1 := eq_neg_of_add_eq_zero_left hz
  rw [hz_eq]
  norm_num

/-- The counterexample pair `(prop11CounterA, prop11CounterB)` is controllable:
$\mathcal C = \mathbb R^4$. -/
theorem isControllable_prop11Counter :
    prop11CounterA.IsControllable prop11CounterB := by
  rw [Matrix.isControllable_iff, eq_top_iff]
  intro x _
  have h1 : prop11CounterB.mulVec ![1, 0] ∈
      Matrix.reachableSubmodule prop11CounterA prop11CounterB :=
    Matrix.mulVec_mem_reachableSubmodule prop11CounterA prop11CounterB ![1, 0]
  have h2 : prop11CounterB.mulVec ![0, 1] ∈
      Matrix.reachableSubmodule prop11CounterA prop11CounterB :=
    Matrix.mulVec_mem_reachableSubmodule prop11CounterA prop11CounterB ![0, 1]
  have h3 : (prop11CounterA ^ 1 * prop11CounterB).mulVec ![1, 0] ∈
      Matrix.reachableSubmodule prop11CounterA prop11CounterB :=
    Matrix.pow_mul_mulVec_mem_reachableSubmodule prop11CounterA prop11CounterB 1 ![1, 0]
  have h4 : (prop11CounterA ^ 1 * prop11CounterB).mulVec ![0, 1] ∈
      Matrix.reachableSubmodule prop11CounterA prop11CounterB :=
    Matrix.pow_mul_mulVec_mem_reachableSubmodule prop11CounterA prop11CounterB 1 ![0, 1]
  have hx : x = (2 * x 0 - x 1) • prop11CounterB.mulVec ![1, 0] +
      (x 2 + x 3) • prop11CounterB.mulVec ![0, 1] +
      (x 0 - x 1) • (prop11CounterA ^ 1 * prop11CounterB).mulVec ![1, 0] +
      x 3 • (prop11CounterA ^ 1 * prop11CounterB).mulVec ![0, 1] := by
    ext i
    fin_cases i <;> simp [prop11CounterA_def, prop11CounterB_def] <;> ring
  rw [hx]
  exact Submodule.add_mem _
    (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2))
      (Submodule.smul_mem _ _ h3))
    (Submodule.smul_mem _ _ h4)

/-- Explicit transfer matrix of the Proposition 11 counterexample for $s + 1 \ne 0$:
$$G(s) = \begin{bmatrix} \frac{1}{s+1} & 0 \\ \frac{s}{(s+1)^2} & 0 \\
0 & \frac{1}{s+1} \\ 0 & \frac{1}{(s+1)^2} \end{bmatrix}.$$ -/
theorem transferMatrix_prop11Counter {s : ℂ} (hs : s + 1 ≠ 0) :
    transferMatrix prop11CounterA prop11CounterB s =
      !![1 / (s + 1), 0; s / (s + 1) ^ 2, 0; 0, 1 / (s + 1); 0, 1 / (s + 1) ^ 2] := by
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    s • (1 : Matrix (Fin 4) (Fin 4) ℂ) - prop11CounterA.map Complex.ofRealHom
  let G : Matrix (Fin 4) (Fin 2) ℂ :=
    !![1 / (s + 1), 0; s / (s + 1) ^ 2, 0; 0, 1 / (s + 1); 0, 1 / (s + 1) ^ 2]
  let Minv : Matrix (Fin 4) (Fin 4) ℂ :=
    !![1 / (s + 1), 0, 0, 0; -1 / (s + 1) ^ 2, 1 / (s + 1), 0, 0;
       0, 0, 1 / (s + 1), 0; 0, 0, 1 / (s + 1) ^ 2, 1 / (s + 1)]
  have hs' : 1 + s ≠ 0 := by rw [add_comm]; exact hs
  have hMMinv : M * Minv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Minv, prop11CounterA_def, Matrix.mul_apply, Fin.sum_univ_four,
        Complex.ofRealHom_eq_coe] <;>
      field_simp [hs, hs'] <;>
      ring
  have hinv : M⁻¹ = Minv := Matrix.inv_eq_right_inv hMMinv
  rw [transferMatrix_def]
  change M⁻¹ * prop11CounterB.map Complex.ofRealHom = G
  rw [hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Minv, G, prop11CounterB_def, Matrix.mul_apply, Fin.sum_univ_four,
      Complex.ofRealHom_eq_coe]
  field_simp [hs, hs']
  ring

/-- Explicit complex Hermitian frequency-gain matrix $G^*(\mathrm{i}s) Q G(\mathrm{i}s)$ of the
Proposition 11 counterexample: its off-diagonal entries are purely imaginary
$\mp \frac{2\mathrm{i}s}{(1+s^2)^2}$. -/
theorem hermFreqGain_prop11Counter (s : ℝ) :
    let G := transferMatrix prop11CounterA prop11CounterB (Complex.I * (s : ℂ))
    Gᴴ * prop11CounterQ.map Complex.ofRealHom * G =
      !![(((1 + s ^ 2)⁻¹ : ℝ) : ℂ), -(2 * Complex.I * (s : ℂ)) / (((1 + s ^ 2) ^ 2 : ℝ) : ℂ);
         (2 * Complex.I * (s : ℂ)) / (((1 + s ^ 2) ^ 2 : ℝ) : ℂ),
           ((((1 + s ^ 2) ^ 2)⁻¹ : ℝ) : ℂ)] := by
  intro G
  have hs1 : Complex.I * (s : ℂ) + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hG : G =
      !![1 / (Complex.I * (s : ℂ) + 1), 0;
         Complex.I * (s : ℂ) / (Complex.I * (s : ℂ) + 1) ^ 2, 0;
         0, 1 / (Complex.I * (s : ℂ) + 1);
         0, 1 / (Complex.I * (s : ℂ) + 1) ^ 2] :=
    transferMatrix_prop11Counter hs1
  have hprod : (starRingEnd ℂ) (Complex.I * (s : ℂ) + 1) * (Complex.I * (s : ℂ) + 1) =
      ((1 + s ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [sq]
  have hstar_s1 : (starRingEnd ℂ) (Complex.I * (s : ℂ) + 1) = 1 - Complex.I * (s : ℂ) := by
    apply Complex.ext <;> simp
  have hinv_eq :
      (starRingEnd ℂ) (1 / (Complex.I * (s : ℂ) + 1)) * (1 / (Complex.I * (s : ℂ) + 1)) =
        (((1 + s ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [one_div, map_inv₀, ← mul_inv, hprod, Complex.ofReal_inv]
  have hinv_sq :
      (starRingEnd ℂ) (1 / (Complex.I * (s : ℂ) + 1) ^ 2) *
          (1 / (Complex.I * (s : ℂ) + 1) ^ 2) =
        ((((1 + s ^ 2) ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [one_div, map_inv₀, map_pow, ← mul_inv, ← mul_pow, hprod, ← Complex.ofReal_pow,
      Complex.ofReal_inv]
  have hcross :
      (starRingEnd ℂ) (Complex.I * (s : ℂ) / (Complex.I * (s : ℂ) + 1) ^ 2) *
          (1 / (Complex.I * (s : ℂ) + 1) ^ 2) =
        -(Complex.I * (s : ℂ)) / (((1 + s ^ 2) ^ 2 : ℝ) : ℂ) := by
    rw [map_div₀, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal, hstar_s1]
    have hmul : (1 - Complex.I * (s : ℂ)) ^ 2 * (Complex.I * (s : ℂ) + 1) ^ 2 =
        (((1 + s ^ 2) ^ 2 : ℝ) : ℂ) := by
      rw [← mul_pow, ← hstar_s1, hprod, Complex.ofReal_pow]
    rw [div_mul_div_comm, hmul]
    ring
  have hQ00 : prop11CounterQ 0 0 = 1 := rfl
  have hQ13 : prop11CounterQ 1 3 = 2 := rfl
  have hQ31 : prop11CounterQ 3 1 = 2 := rfl
  have hQ33 : prop11CounterQ 3 3 = 1 := rfl
  have hmul_entry : ∀ a b : Fin 2,
      (Gᴴ * prop11CounterQ.map Complex.ofRealHom * G) a b =
        star (G 0 a) * G 0 b + 2 * star (G 1 a) * G 3 b +
          2 * star (G 3 a) * G 1 b + star (G 3 a) * G 3 b := by
    intro a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, Fin.sum_univ_four]
    have hq : ∀ i j : Fin 4, prop11CounterQ i j =
        if (i = 0 ∧ j = 0) ∨ (i = 3 ∧ j = 3) then 1
        else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 2 else 0 := by
      intro i j; fin_cases i <;> fin_cases j <;> rfl
    simp only [hq, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_self, or_false,
      or_true, ↓reduceIte, Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_ofNat,
      mul_zero, add_zero, zero_add, mul_one]
    ring
  have hG00 : G 0 0 = 1 / (Complex.I * (s : ℂ) + 1) := by rw [hG]; rfl
  have hG10 : G 1 0 = Complex.I * (s : ℂ) / (Complex.I * (s : ℂ) + 1) ^ 2 := by rw [hG]; rfl
  have hG30 : G 3 0 = 0 := by rw [hG]; rfl
  have hG01 : G 0 1 = 0 := by rw [hG]; rfl
  have hG11 : G 1 1 = 0 := by rw [hG]; rfl
  have hG31 : G 3 1 = 1 / (Complex.I * (s : ℂ) + 1) ^ 2 := by rw [hG]; rfl
  ext i j
  rw [hmul_entry i j]
  fin_cases i <;> fin_cases j
  · change star (G 0 0) * G 0 0 + 2 * star (G 1 0) * G 3 0 +
        2 * star (G 3 0) * G 1 0 + star (G 3 0) * G 3 0 = (((1 + s ^ 2)⁻¹ : ℝ) : ℂ)
    rw [hG00, hG30]
    simpa [Complex.star_def] using hinv_eq
  · change star (G 0 0) * G 0 1 + 2 * star (G 1 0) * G 3 1 +
        2 * star (G 3 0) * G 1 1 + star (G 3 0) * G 3 1 =
      -(2 * Complex.I * (s : ℂ)) / (((1 + s ^ 2) ^ 2 : ℝ) : ℂ)
    rw [hG01, hG10, hG30, hG11, hG31]
    simp only [Complex.star_def, map_zero, mul_zero, add_zero, zero_add]
    rw [mul_assoc, hcross]
    ring
  · change star (G 0 1) * G 0 0 + 2 * star (G 1 1) * G 3 0 +
        2 * star (G 3 1) * G 1 0 + star (G 3 1) * G 3 0 =
      (2 * Complex.I * (s : ℂ)) / (((1 + s ^ 2) ^ 2 : ℝ) : ℂ)
    rw [hG01, hG10, hG30, hG11, hG31]
    simp only [Complex.star_def, map_zero, mul_zero, zero_mul, add_zero, zero_add]
    have hstep :
        2 * (starRingEnd ℂ) (1 / (Complex.I * (s : ℂ) + 1) ^ 2) *
            (Complex.I * (s : ℂ) / (Complex.I * (s : ℂ) + 1) ^ 2) =
          2 * (starRingEnd ℂ)
            ((starRingEnd ℂ) (Complex.I * (s : ℂ) / (Complex.I * (s : ℂ) + 1) ^ 2) *
              (1 / (Complex.I * (s : ℂ) + 1) ^ 2)) := by
      rw [map_mul, Complex.conj_conj]
      ring
    rw [hstep, hcross, map_div₀, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_ofReal]
    ring
  · change star (G 0 1) * G 0 1 + 2 * star (G 1 1) * G 3 1 +
        2 * star (G 3 1) * G 1 1 + star (G 3 1) * G 3 1 = ((((1 + s ^ 2) ^ 2)⁻¹ : ℝ) : ℂ)
    rw [hG01, hG11, hG31]
    simpa [Complex.star_def] using hinv_sq

/-- For every $s \in \mathbb R$, the real-part frequency-gain matrix
$H(s) = \mathrm{Re}(G^*(\mathrm{i}s) Q G(\mathrm{i}s))$ of the Proposition 11 counterexample is
diagonal with strictly positive entries $1/(1+s^2)$ and $1/(1+s^2)^2$. -/
theorem freqGainMatrix_prop11Counter (s : ℝ) :
    freqGainMatrix prop11CounterA prop11CounterB prop11CounterQ s =
      Matrix.diagonal ![1 / (1 + s ^ 2), 1 / (1 + s ^ 2) ^ 2] := by
  rw [freqGainMatrix_def]
  have hM := hermFreqGain_prop11Counter s
  ext i j
  rw [complexMatrixRe_apply, hM]
  fin_cases i <;> fin_cases j
  · change ((((1 + s ^ 2)⁻¹ : ℝ) : ℂ)).re = 1 / (1 + s ^ 2)
    rw [Complex.ofReal_re, one_div]
  · change (-(2 * Complex.I * (s : ℂ)) / (((1 + s ^ 2) ^ 2 : ℝ) : ℂ)).re = 0
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul]
    simp
  · change ((2 * Complex.I * (s : ℂ)) / (((1 + s ^ 2) ^ 2 : ℝ) : ℂ)).re = 0
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul]
    simp
  · change (((((1 + s ^ 2) ^ 2)⁻¹ : ℝ) : ℂ)).re = 1 / (1 + s ^ 2) ^ 2
    rw [Complex.ofReal_re, one_div]

/-- Condition (2) of Proposition 11 holds strictly for the counterexample:
$H(s) = \mathrm{Re}(G^*(\mathrm{i}s) Q G(\mathrm{i}s))$ is positive definite (hence positive
semidefinite) for every $s > 0$. -/
theorem posDef_freqGainMatrix_prop11Counter (s : ℝ) :
    (freqGainMatrix prop11CounterA prop11CounterB prop11CounterQ s).PosDef := by
  rw [freqGainMatrix_prop11Counter s, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
             exact Matrix.isSymm_diagonal _, fun x hx ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  have h1 : 0 ≤ x 0 * (1 / (1 + s ^ 2) * x 0) := by
    have : x 0 * (1 / (1 + s ^ 2) * x 0) = x 0 ^ 2 / (1 + s ^ 2) := by ring
    rw [this]; positivity
  have h2 : 0 ≤ x 1 * (1 / (1 + s ^ 2) ^ 2 * x 1) := by
    have : x 1 * (1 / (1 + s ^ 2) ^ 2 * x 1) = x 1 ^ 2 / (1 + s ^ 2) ^ 2 := by ring
    rw [this]; positivity
  rcases hne with h0 | h1'
  · have hpos : 0 < x 0 * (1 / (1 + s ^ 2) * x 0) := by
      have : x 0 * (1 / (1 + s ^ 2) * x 0) = x 0 ^ 2 / (1 + s ^ 2) := by ring
      rw [this]; exact div_pos (sq_pos_of_ne_zero h0) (by positivity)
    linarith
  · have hpos : 0 < x 1 * (1 / (1 + s ^ 2) ^ 2 * x 1) := by
      have : x 1 * (1 / (1 + s ^ 2) ^ 2 * x 1) = x 1 ^ 2 / (1 + s ^ 2) ^ 2 := by ring
      rw [this]; exact div_pos (sq_pos_of_ne_zero h1') (by positivity)
    linarith

/-- Condition (2) of Proposition 11 holds for the counterexample: $H(s) \succeq 0$ for all
$s > 0$. -/
theorem posSemidef_freqGainMatrix_prop11Counter (s : ℝ) :
    (freqGainMatrix prop11CounterA prop11CounterB prop11CounterQ s).PosSemidef :=
  (posDef_freqGainMatrix_prop11Counter s).posSemidef

/-- The control `prop11CounterControl` is $2\pi$-periodic. -/
theorem periodic_prop11CounterControl :
    Function.Periodic prop11CounterControl (2 * Real.pi) := by
  intro t
  ext i
  fin_cases i <;> simp [prop11CounterControl_def, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The control `prop11CounterControl` is smooth (continuous). -/
theorem continuous_prop11CounterControl : Continuous prop11CounterControl := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · simpa [prop11CounterControl_def] using Real.continuous_cos
  · simpa [prop11CounterControl_def] using Real.continuous_sin

/-- The control `prop11CounterControl` is nonconstant. -/
theorem nonconst_prop11CounterControl :
    ¬ ∃ c : Fin 2 → ℝ, ∀ t : ℝ, prop11CounterControl t = c := by
  rintro ⟨c, hc⟩
  have h0 := congrFun (hc 0) 0
  have hpi := congrFun (hc Real.pi) 0
  simp [prop11CounterControl_def] at h0 hpi
  linarith

/-- The control `prop11CounterControl` has zero time average over $[0, 2\pi]$. -/
theorem timeAverage_prop11CounterControl :
    timeAverage (2 * Real.pi) prop11CounterControl = 0 := by
  have hint : IntervalIntegrable prop11CounterControl volume 0 (2 * Real.pi) :=
    continuous_prop11CounterControl.intervalIntegrable 0 (2 * Real.pi)
  ext i
  rw [timeAverage_pi_apply (2 * Real.pi) hint i, timeAverage_real_eq]
  fin_cases i
  · change 1 / (2 * Real.pi) * ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t = 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ Real.hasDerivAt_sin t)
      (Real.continuous_cos.intervalIntegrable 0 (2 * Real.pi))]
    simp
  · change 1 / (2 * Real.pi) * ∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin t = 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ by simpa using (Real.hasDerivAt_cos t).neg)
      (Real.continuous_sin.intervalIntegrable 0 (2 * Real.pi))]
    simp

/-- `prop11CounterOrbit` is the unique $2\pi$-periodic entrained orbit of
`(prop11CounterA, prop11CounterB)` for `prop11CounterControl`. -/
theorem isPeriodicOrbit_prop11CounterOrbit :
    IsPeriodicOrbit prop11CounterA prop11CounterB (2 * Real.pi)
      prop11CounterControl prop11CounterOrbit := by
  rw [isPeriodicOrbit_iff]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · ext i
    fin_cases i <;>
      simp [prop11CounterOrbit_def, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · have hfn : prop11CounterOrbit =
        fun s : ℝ ↦ Real.cos s • (![1 / 2, 1 / 2, -1 / 2, -1 / 2] : Fin 4 → ℝ) +
          Real.sin s • (![1 / 2, 0, 1 / 2, 0] : Fin 4 → ℝ) := by
      ext s i
      fin_cases i <;> simp [prop11CounterOrbit_def] <;> ring
    rw [hfn]
    have hd :=
      ((Real.hasDerivAt_cos t).smul_const (![1 / 2, 1 / 2, -1 / 2, -1 / 2] : Fin 4 → ℝ)).add
        ((Real.hasDerivAt_sin t).smul_const (![1 / 2, 0, 1 / 2, 0] : Fin 4 → ℝ))
    convert hd using 1
    ext i
    fin_cases i <;>
      simp [prop11CounterA_def, prop11CounterB_def, prop11CounterControl_def] <;>
      ring

/-- **Counterexample to the literal general-periodic wording of Proposition 11
(`\label{prop:iff_for_quad}`, `main.tex`, lines 1224–1234)**:
The 4-state, 2-input system `(prop11CounterA, prop11CounterB)` with symmetric quadratic output
`prop11CounterQ` is Hurwitz and controllable, satisfies
$\mathrm{Re}(G^*(\mathrm{i}s) Q G(\mathrm{i}s)) \succ 0$ for all $s > 0$, yet the smooth
nonconstant $2\pi$-periodic control $v(t) = [\cos t, \sin t]^\top$ attains
$\mathrm{GOE}(v) = -1/8 < 0$. -/
theorem prop_11_general_counterexample :
    prop11CounterA.IsHurwitzStable ∧
    prop11CounterA.IsControllable prop11CounterB ∧
    prop11CounterQ.IsSymm ∧
    (∀ s : ℝ, 0 < s →
      (freqGainMatrix prop11CounterA prop11CounterB prop11CounterQ s).PosSemidef) ∧
    IsPeriodicOrbit prop11CounterA prop11CounterB (2 * Real.pi)
      prop11CounterControl prop11CounterOrbit ∧
    gainOfEntrainment prop11CounterA prop11CounterB (quadOutput prop11CounterQ) (2 * Real.pi)
      prop11CounterControl prop11CounterOrbit = -1 / 8 := by
  refine ⟨isHurwitzStable_prop11CounterA, isControllable_prop11Counter, isSymm_prop11CounterQ,
    fun s _ ↦ posSemidef_freqGainMatrix_prop11Counter s, isPeriodicOrbit_prop11CounterOrbit, ?_⟩
  rw [gainOfEntrainment_def, avgEquilibrium_def, timeAverage_prop11CounterControl,
    equilibrium_zero, quadOutput_zero, sub_zero, timeAverage_real_eq]
  have hpt : ∀ t : ℝ,
      quadOutput prop11CounterQ (prop11CounterOrbit t) =
        -(1 / 8 : ℝ) + (1 / 4 : ℝ) * Real.sin (2 * t) - (3 / 8 : ℝ) * Real.cos (2 * t) := by
    intro t
    have hq_exp : quadOutput prop11CounterQ (prop11CounterOrbit t) =
        (prop11CounterOrbit t 0) ^ 2 + 4 * prop11CounterOrbit t 1 * prop11CounterOrbit t 3 +
          (prop11CounterOrbit t 3) ^ 2 := by
      simp only [quadOutput_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
      have hq : ∀ i j : Fin 4, prop11CounterQ i j =
          if (i = 0 ∧ j = 0) ∨ (i = 3 ∧ j = 3) then 1
          else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 2 else 0 := by
        intro i j; fin_cases i <;> fin_cases j <;> rfl
      simp only [hq, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_self, or_false,
        or_true, ↓reduceIte]
      ring
    rw [hq_exp]
    have h0 : prop11CounterOrbit t 0 = (Real.cos t + Real.sin t) / 2 := rfl
    have h1 : prop11CounterOrbit t 1 = Real.cos t / 2 := rfl
    have h3 : prop11CounterOrbit t 3 = -Real.cos t / 2 := rfl
    rw [h0, h1, h3]
    have hsc := Real.sin_sq_add_cos_sq t
    have hsin2 := Real.sin_two_mul t
    have hcos2 := Real.cos_two_mul t
    nlinarith
  simp_rw [hpt]
  have hF : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s ↦ -(1 / 8 : ℝ) * s - (1 / 8 : ℝ) * Real.cos (2 * s) -
          (3 / 16 : ℝ) * Real.sin (2 * s))
        (-(1 / 8 : ℝ) + (1 / 4 : ℝ) * Real.sin (2 * t) - (3 / 8 : ℝ) * Real.cos (2 * t)) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have h1 : HasDerivAt (fun s : ℝ ↦ -(1 / 8 : ℝ) * s) (-(1 / 8 : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(1 / 8 : ℝ))
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 8 : ℝ) * Real.cos (2 * s))
        (-(1 / 4 : ℝ) * Real.sin (2 * t)) t := by
      have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * s)) (-Real.sin (2 * t) * 2) t :=
        (Real.hasDerivAt_cos (2 * t)).comp t hlin
      exact (hc.const_mul (1 / 8 : ℝ)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s : ℝ ↦ (3 / 16 : ℝ) * Real.sin (2 * s))
        ((3 / 8 : ℝ) * Real.cos (2 * t)) t := by
      have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * s)) (Real.cos (2 * t) * 2) t :=
        (Real.hasDerivAt_sin (2 * t)).comp t hlin
      exact (hs.const_mul (3 / 16 : ℝ)).congr_deriv (by ring)
    convert (h1.sub h2).sub h3 using 1
    ring
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ -(1 / 8 : ℝ) + (1 / 4 : ℝ) * Real.sin (2 * t) - (3 / 8 : ℝ) * Real.cos (2 * t))
      volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show 2 * (2 * Real.pi) = 0 + (2 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi, Real.sin_zero]
  have hcos4 : Real.cos (2 * (2 * Real.pi)) = 1 := by
    rw [show 2 * (2 * Real.pi) = 0 + (2 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.cos_zero]
  simp only [hsin4, hcos4, mul_zero, Real.cos_zero, Real.sin_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Formal refutation of the literal implication "(2) ⇒ (1) for all nonconstant periodic controls"
in Proposition 11 (`main.tex`, lines 1224–1234) for MISO systems with $m = 2$. -/
theorem not_prop_11_general_periodic :
    ¬ (∀ (A : Matrix (Fin 4) (Fin 4) ℝ) (B : Matrix (Fin 4) (Fin 2) ℝ)
        (Q : Matrix (Fin 4) (Fin 4) ℝ),
        A.IsHurwitzStable → A.IsControllable B → Q.IsSymm →
        (∀ s : ℝ, 0 < s → (freqGainMatrix A B Q s).PosSemidef) →
        ∀ (T : ℝ) (v : ℝ → (Fin 2 → ℝ)) (γ : ℝ → (Fin 4 → ℝ)),
          0 < T → Continuous v → Function.Periodic v T →
          (¬ ∃ c : Fin 2 → ℝ, ∀ t : ℝ, v t = c) → IsPeriodicOrbit A B T v γ →
          0 ≤ gainOfEntrainment A B (quadOutput Q) T v γ) := by
  intro hall
  obtain ⟨hA, hctrl, hQ, hpsd, horb, hval⟩ := prop_11_general_counterexample
  have hnonneg := hall prop11CounterA prop11CounterB prop11CounterQ hA hctrl hQ hpsd
    (2 * Real.pi) prop11CounterControl prop11CounterOrbit (by positivity)
    continuous_prop11CounterControl periodic_prop11CounterControl nonconst_prop11CounterControl horb
  linarith

end Prop11Counterexample

/-! ### Part 2: Sharp General-Phase Repair of Proposition 11 & SISO Coincidence -/

section Prop11HermitianRepair

/-- General phase-asynchronous multi-harmonic periodic control
$v(t) = \bar v + \sum_{k \in K}(a^k \cos(k\omega t) + b^k \sin(k\omega t))$, allowing independent
phases across the $m$ input channels. -/
noncomputable def generalHarmonicControl (vBar : κ → ℝ) (K : Finset ℕ) (ω : ℝ)
    (a b : ℕ → (κ → ℝ)) (t : ℝ) : κ → ℝ :=
  vBar + ∑ k ∈ K, (Real.cos ((k : ℝ) * ω * t) • a k + Real.sin ((k : ℝ) * ω * t) • b k)

theorem generalHarmonicControl_def (vBar : κ → ℝ) (K : Finset ℕ) (ω : ℝ)
    (a b : ℕ → (κ → ℝ)) (t : ℝ) :
    generalHarmonicControl vBar K ω a b t =
      vBar + ∑ k ∈ K, (Real.cos ((k : ℝ) * ω * t) • a k + Real.sin ((k : ℝ) * ω * t) • b k) := by
  rfl

/-- Entrained $T$-periodic state orbit corresponding to `generalHarmonicControl`:
obtained by superposition of the cosine-phase ($\eta = \pi/2$) and sine-phase ($\eta = 0$)
harmonic orbits. -/
noncomputable def generalHarmonicOrbit [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (vBar : κ → ℝ) (K : Finset ℕ) (ω : ℝ) (a b : ℕ → (κ → ℝ)) (t : ℝ) : ι → ℝ :=
  equilibrium A B vBar +
    ∑ k ∈ K,
      ((complexMatrixIm
        (Complex.exp (Complex.I * (((k : ℝ) * ω * t + Real.pi / 2 : ℝ) : ℂ)) •
          transferMatrix A B (Complex.I * ((k : ℝ) * ω : ℝ)))).mulVec (a k) +
       (complexMatrixIm
        (Complex.exp (Complex.I * (((k : ℝ) * ω * t : ℝ) : ℂ)) •
          transferMatrix A B (Complex.I * ((k : ℝ) * ω : ℝ)))).mulVec (b k))

theorem generalHarmonicOrbit_def [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (vBar : κ → ℝ) (K : Finset ℕ) (ω : ℝ) (a b : ℕ → (κ → ℝ)) (t : ℝ) :
    generalHarmonicOrbit A B vBar K ω a b t =
      equilibrium A B vBar +
        ∑ k ∈ K,
          ((complexMatrixIm
            (Complex.exp (Complex.I * (((k : ℝ) * ω * t + Real.pi / 2 : ℝ) : ℂ)) •
              transferMatrix A B (Complex.I * ((k : ℝ) * ω : ℝ)))).mulVec (a k) +
           (complexMatrixIm
            (Complex.exp (Complex.I * (((k : ℝ) * ω * t : ℝ) : ℂ)) •
              transferMatrix A B (Complex.I * ((k : ℝ) * ω : ℝ)))).mulVec (b k)) := by
  rfl

/-- Decomposition of `generalHarmonicControl` as the sum of a cosine-phase ($\eta = \pi/2$) and a
zero-mean sine-phase ($\eta = 0$) `harmonicControl`. -/
theorem generalHarmonicControl_eq_add_harmonicControl (vBar : κ → ℝ) (K : Finset ℕ) (ω : ℝ)
    (a b : ℕ → (κ → ℝ)) (t : ℝ) :
    generalHarmonicControl vBar K ω a b t =
      harmonicControl vBar K ω a (fun _ ↦ Real.pi / 2) t +
        harmonicControl 0 K ω b (fun _ ↦ 0) t := by
  simp only [generalHarmonicControl_def, harmonicControl_def, zero_add, add_zero,
    Real.sin_add_pi_div_two, Finset.sum_add_distrib]
  abel

/-- Decomposition of `generalHarmonicOrbit` as the sum of a cosine-phase ($\eta = \pi/2$) and a
zero-mean sine-phase ($\eta = 0$) `harmonicOrbit`. -/
theorem generalHarmonicOrbit_eq_add_harmonicOrbit [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (vBar : κ → ℝ) (K : Finset ℕ) (ω : ℝ) (a b : ℕ → (κ → ℝ)) (t : ℝ) :
    generalHarmonicOrbit A B vBar K ω a b t =
      harmonicOrbit A B vBar K ω a (fun _ ↦ Real.pi / 2) t +
        harmonicOrbit A B 0 K ω b (fun _ ↦ 0) t := by
  simp only [generalHarmonicOrbit_def, harmonicOrbit_def, equilibrium_zero, zero_add, add_zero,
    Finset.sum_add_distrib]
  abel

/-- `generalHarmonicOrbit` is the unique $(2\pi/\omega)$-periodic entrained orbit of
`(A, B)` for `generalHarmonicControl`. -/
theorem isPeriodicOrbit_generalHarmonicOrbit [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) (B : Matrix ι κ ℝ)
    (vBar : κ → ℝ) (K : Finset ℕ) {ω : ℝ} (hω : 0 < ω) (a b : ℕ → (κ → ℝ)) :
    IsPeriodicOrbit A B (2 * Real.pi / ω)
      (generalHarmonicControl vBar K ω a b) (generalHarmonicOrbit A B vBar K ω a b) := by
  have h1 := isPeriodicOrbit_harmonicOrbit hA B vBar K hω a (fun _ ↦ Real.pi / 2)
  have h2 := isPeriodicOrbit_harmonicOrbit hA B 0 K hω b (fun _ ↦ 0)
  rw [isPeriodicOrbit_iff]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · simp only [generalHarmonicOrbit_eq_add_harmonicOrbit, h1.periodic t, h2.periodic t]
  · have hsum := (h1.hasDerivAt t).add (h2.hasDerivAt t)
    have hfn : generalHarmonicOrbit A B vBar K ω a b =
        (harmonicOrbit A B vBar K ω a (fun _ ↦ Real.pi / 2)) +
          (harmonicOrbit A B 0 K ω b (fun _ ↦ 0)) := by
      ext s i
      exact congrFun (generalHarmonicOrbit_eq_add_harmonicOrbit A B vBar K ω a b s) i
    rw [hfn]
    convert hsum using 1
    rw [Pi.add_apply, generalHarmonicControl_eq_add_harmonicControl, Matrix.mulVec_add,
      Matrix.mulVec_add]
    abel

/-- Explicit single-harmonic phase-asynchronous orbit formula. -/
private lemma single_generalHarmonicOrbit_sub_eq [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (vBar : κ → ℝ) {ω : ℝ} (a b : κ → ℝ) (t : ℝ) :
    let Gr := complexMatrixRe (transferMatrix A B (Complex.I * (ω : ℂ)))
    let Gi := complexMatrixIm (transferMatrix A B (Complex.I * (ω : ℂ)))
    generalHarmonicOrbit A B vBar {1} ω (fun _ ↦ a) (fun _ ↦ b) t - equilibrium A B vBar =
      Real.cos (ω * t) • (Gr.mulVec a + Gi.mulVec b) +
        Real.sin (ω * t) • (Gr.mulVec b - Gi.mulVec a) := by
  intro Gr Gi
  rw [generalHarmonicOrbit_def]
  simp only [Finset.sum_singleton, add_sub_cancel_left]
  have ha := harmonicOrbit_eq_sin_cos A B ω (fun _ ↦ a) (fun _ ↦ Real.pi / 2) 1 t
  have hb := harmonicOrbit_eq_sin_cos A B ω (fun _ ↦ b) (fun _ ↦ 0) 1 t
  simp only [Nat.cast_one, one_mul, add_zero, Real.sin_add_pi_div_two,
    Real.cos_add_pi_div_two, neg_smul] at ha hb
  have ha' : (complexMatrixIm
      (Complex.exp (Complex.I * (((1 : ℕ) : ℝ) * ω * t + Real.pi / 2 : ℝ)) •
        transferMatrix A B (Complex.I * (((1 : ℕ) : ℝ) * ω : ℝ)))).mulVec a =
      Real.cos (ω * t) • Gr.mulVec a + -(Real.sin (ω * t) • Gi.mulVec a) := by
    simpa [Nat.cast_one, one_mul, Gr, Gi] using ha
  have hb' : (complexMatrixIm
      (Complex.exp (Complex.I * (((1 : ℕ) : ℝ) * ω * t : ℝ)) •
        transferMatrix A B (Complex.I * (((1 : ℕ) : ℝ) * ω : ℝ)))).mulVec b =
      Real.sin (ω * t) • Gr.mulVec b + Real.cos (ω * t) • Gi.mulVec b := by
    simpa [Nat.cast_one, one_mul, Gr, Gi] using hb
  rw [ha', hb', smul_add, smul_sub]
  abel

/-- Exact Hermitian quadratic-form formula for a single phase-asynchronous harmonic control
$v(t) = \bar v + a \cos(\omega t) + b \sin(\omega t)$:
$$\mathrm{GOE}(v) = \frac{1}{2}\,\mathrm{Re}\!\left(z^* G^*(\mathrm{i}\omega) Q
G(\mathrm{i}\omega) z\right), \qquad z = a - \mathrm{i} b.$$ -/
theorem gainOfEntrainment_singleGeneralHarmonic [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) (B : Matrix ι κ ℝ)
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (vBar : κ → ℝ) {ω : ℝ} (hω : 0 < ω)
    (a b : κ → ℝ) :
    gainOfEntrainment A B (quadOutput Q) (2 * Real.pi / ω)
      (generalHarmonicControl vBar {1} ω (fun _ ↦ a) (fun _ ↦ b))
      (generalHarmonicOrbit A B vBar {1} ω (fun _ ↦ a) (fun _ ↦ b)) =
      (1 / 2 : ℝ) *
        (dotProduct (star fun j ↦ (a j : ℂ) - Complex.I * (b j : ℂ))
          ((hermFreqGainMatrix A B Q ω).mulVec
            (fun j ↦ (a j : ℂ) - Complex.I * (b j : ℂ)))).re := by
  have hT : 2 * Real.pi / ω ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hω.ne'
  have horb :=
    isPeriodicOrbit_generalHarmonicOrbit hA B vBar {1} hω (fun _ ↦ a) (fun _ ↦ b)
  have hv_cont : Continuous (generalHarmonicControl vBar {1} ω (fun _ ↦ a) (fun _ ↦ b)) := by
    have hrew : generalHarmonicControl vBar {1} ω (fun _ ↦ a) (fun _ ↦ b) =
        harmonicControl vBar {1} ω (fun _ ↦ a) (fun _ ↦ Real.pi / 2) +
          harmonicControl 0 {1} ω (fun _ ↦ b) (fun _ ↦ 0) := by
      ext t j
      exact congrFun
        (generalHarmonicControl_eq_add_harmonicControl vBar {1} ω (fun _ ↦ a) (fun _ ↦ b) t) j
    rw [hrew]
    exact (continuous_harmonicControl vBar {1} ω (fun _ ↦ a) (fun _ ↦ Real.pi / 2)).add
      (continuous_harmonicControl 0 {1} ω (fun _ ↦ b) (fun _ ↦ 0))
  have hv_int : IntervalIntegrable (generalHarmonicControl vBar {1} ω (fun _ ↦ a) (fun _ ↦ b))
      volume 0 (2 * Real.pi / ω) :=
    hv_cont.intervalIntegrable 0 (2 * Real.pi / ω)
  have havg : avgEquilibrium A B (2 * Real.pi / ω)
      (generalHarmonicControl vBar {1} ω (fun _ ↦ a) (fun _ ↦ b)) = equilibrium A B vBar := by
    rw [avgEquilibrium_def]
    congr 1
    have hrew : generalHarmonicControl vBar {1} ω (fun _ ↦ a) (fun _ ↦ b) =
        harmonicControl vBar {1} ω (fun _ ↦ a) (fun _ ↦ Real.pi / 2) +
          harmonicControl 0 {1} ω (fun _ ↦ b) (fun _ ↦ 0) := by
      ext t j
      exact congrFun
        (generalHarmonicControl_eq_add_harmonicControl vBar {1} ω (fun _ ↦ a) (fun _ ↦ b) t) j
    rw [hrew,
      timeAverage_add
        ((continuous_harmonicControl vBar {1} ω (fun _ ↦ a)
          (fun _ ↦ Real.pi / 2)).intervalIntegrable (μ := volume) 0 (2 * Real.pi / ω))
        ((continuous_harmonicControl 0 {1} ω (fun _ ↦ b) (fun _ ↦ 0)).intervalIntegrable
          (μ := volume) 0 (2 * Real.pi / ω)),
      timeAverage_harmonicControl vBar {1} (by simp) hω,
      timeAverage_harmonicControl 0 {1} (by simp) hω, add_zero]
  rw [cor_8_gainOfEntrainment_quadOutput_eq_integral hA hQ hT horb hv_int, havg]
  set G : Matrix ι κ ℂ := transferMatrix A B (Complex.I * (ω : ℂ))
  set Gr : Matrix ι κ ℝ := complexMatrixRe G
  set Gi : Matrix ι κ ℝ := complexMatrixIm G
  set uc : ι → ℝ := Gr.mulVec a + Gi.mulVec b
  set us : ι → ℝ := Gr.mulVec b - Gi.mulVec a
  have hdev : ∀ t : ℝ,
      generalHarmonicOrbit A B vBar {1} ω (fun _ ↦ a) (fun _ ↦ b) t - equilibrium A B vBar =
        Real.cos (ω * t) • uc + Real.sin (ω * t) • us :=
    fun t ↦ single_generalHarmonicOrbit_sub_eq A B vBar a b t
  have hq_exp : ∀ t : ℝ,
      quadOutput Q
        (generalHarmonicOrbit A B vBar {1} ω (fun _ ↦ a) (fun _ ↦ b) t - equilibrium A B vBar) =
        (Real.cos (ω * t)) ^ 2 * quadOutput Q uc +
        2 * (Real.cos (ω * t) * Real.sin (ω * t)) * dotProduct uc (Q.mulVec us) +
        (Real.sin (ω * t)) ^ 2 * quadOutput Q us := by
    intro t
    rw [hdev t, quadOutput_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_dotProduct]
    have hsym : dotProduct us (Q.mulVec uc) = dotProduct uc (Q.mulVec us) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hQ.eq, dotProduct_comm]
    simp only [smul_eq_mul, quadOutput_apply, hsym]
    ring
  have havg_cos2 : timeAverage (2 * Real.pi / ω) (fun t ↦ (Real.cos (ω * t)) ^ 2) = 1 / 2 := by
    rw [timeAverage_real_eq]
    have hpt : ∀ t : ℝ,
        (Real.cos (ω * t)) ^ 2 = (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * ω * t) := by
      intro t
      have := Real.cos_two_mul (ω * t)
      have harg : 2 * (ω * t) = 2 * ω * t := by ring
      rw [harg] at this
      linarith
    simp_rw [hpt]
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi / ω),
        HasDerivAt (fun s ↦ (1 / 2 : ℝ) * s + (1 / (4 * ω)) * Real.sin (2 * ω * s))
          ((1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * ω * t)) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * ω * s) (2 * ω) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * ω)
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s) (1 / 2 : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (1 / 2 : ℝ)
      have h2 : HasDerivAt (fun s : ℝ ↦ (1 / (4 * ω)) * Real.sin (2 * ω * s))
          ((1 / 2 : ℝ) * Real.cos (2 * ω * t)) t := by
        have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * ω * s))
            (Real.cos (2 * ω * t) * (2 * ω)) t := (Real.hasDerivAt_sin (2 * ω * t)).comp t hlin
        exact (hs.const_mul (1 / (4 * ω))).congr_deriv (by field_simp [hω.ne']; ring)
      exact h1.add h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    have harg : 2 * ω * (2 * Real.pi / ω) = 0 + (2 : ℤ) * (2 * Real.pi) := by
      push_cast; field_simp [hω.ne']; ring
    rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_zero]
    simp only [mul_zero, Real.sin_zero, add_zero, sub_zero]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hω.ne', hpi]
  have havg_sin2 : timeAverage (2 * Real.pi / ω) (fun t ↦ (Real.sin (ω * t)) ^ 2) = 1 / 2 := by
    have hfn : (fun t : ℝ ↦ (Real.sin (ω * t)) ^ 2) =
        (fun _ : ℝ ↦ (1 : ℝ)) - (fun t : ℝ ↦ (Real.cos (ω * t)) ^ 2) := by
      ext t
      simp only [Pi.sub_apply]
      have := Real.sin_sq_add_cos_sq (ω * t)
      linarith
    rw [hfn, timeAverage_sub intervalIntegrable_const
      ((by fun_prop : Continuous _).intervalIntegrable _ _), timeAverage_const hT, havg_cos2]
    ring
  have havg_cs :
      timeAverage (2 * Real.pi / ω) (fun t ↦ Real.cos (ω * t) * Real.sin (ω * t)) = 0 := by
    rw [timeAverage_real_eq]
    have hpt : ∀ t : ℝ,
        Real.cos (ω * t) * Real.sin (ω * t) = (1 / 2 : ℝ) * Real.sin (2 * ω * t) := by
      intro t
      have := Real.sin_two_mul (ω * t)
      have harg : 2 * (ω * t) = 2 * ω * t := by ring
      rw [harg] at this
      linarith
    simp_rw [hpt]
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi / ω),
        HasDerivAt (fun s ↦ -(1 / (4 * ω)) * Real.cos (2 * ω * s))
          ((1 / 2 : ℝ) * Real.sin (2 * ω * t)) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * ω * s) (2 * ω) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * ω)
      have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * ω * s))
          (-Real.sin (2 * ω * t) * (2 * ω)) t := (Real.hasDerivAt_cos (2 * ω * t)).comp t hlin
      exact (hc.const_mul (-(1 / (4 * ω)))).congr_deriv (by field_simp [hω.ne']; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    have harg : 2 * ω * (2 * Real.pi / ω) = 0 + (2 : ℤ) * (2 * Real.pi) := by
      push_cast; field_simp [hω.ne']; ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_zero]
    simp
  have hlhs : timeAverage (2 * Real.pi / ω) (fun t ↦
      quadOutput Q
        (generalHarmonicOrbit A B vBar {1} ω (fun _ ↦ a) (fun _ ↦ b) t - equilibrium A B vBar)) =
      (1 / 2 : ℝ) * (quadOutput Q uc + quadOutput Q us) := by
    let f₁ : ℝ → ℝ := fun t ↦ quadOutput Q uc • (Real.cos (ω * t)) ^ 2
    let f₂ : ℝ → ℝ :=
      fun t ↦ (2 * dotProduct uc (Q.mulVec us)) • (Real.cos (ω * t) * Real.sin (ω * t))
    let f₃ : ℝ → ℝ := fun t ↦ quadOutput Q us • (Real.sin (ω * t)) ^ 2
    have hfn : (fun t ↦ quadOutput Q
        (generalHarmonicOrbit A B vBar {1} ω (fun _ ↦ a) (fun _ ↦ b) t - equilibrium A B vBar)) =
        (f₁ + f₂) + f₃ := by
      ext t
      rw [hq_exp t]
      simp only [f₁, f₂, f₃, Pi.add_apply, smul_eq_mul]
      ring
    have hf₁ : IntervalIntegrable f₁ volume 0 (2 * Real.pi / ω) :=
      (by fun_prop : Continuous f₁).intervalIntegrable _ _
    have hf₂ : IntervalIntegrable f₂ volume 0 (2 * Real.pi / ω) :=
      (by fun_prop : Continuous f₂).intervalIntegrable _ _
    have hf₃ : IntervalIntegrable f₃ volume 0 (2 * Real.pi / ω) :=
      (by fun_prop : Continuous f₃).intervalIntegrable _ _
    have hf₁₂ : IntervalIntegrable (f₁ + f₂) volume 0 (2 * Real.pi / ω) := hf₁.add hf₂
    rw [hfn, timeAverage_add hf₁₂ hf₃, timeAverage_add hf₁ hf₂]
    dsimp only [f₁, f₂, f₃]
    rw [timeAverage_smul, timeAverage_smul, timeAverage_smul, havg_cos2, havg_cs, havg_sin2]
    simp only [smul_eq_mul]
    ring
  rw [hlhs]
  congr 1
  set z : κ → ℂ := fun j ↦ (a j : ℂ) - Complex.I * (b j : ℂ)
  set w : ι → ℂ := G.mulVec z
  have hw_re : ∀ p : ι, (w p).re = uc p := by
    intro p
    simp only [w, uc, Gr, Gi, z, Matrix.mulVec, dotProduct, Pi.add_apply, Complex.re_sum,
      Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, complexMatrixRe_apply, complexMatrixIm_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hw_im : ∀ p : ι, (w p).im = -us p := by
    intro p
    simp only [w, us, Gr, Gi, z, Matrix.mulVec, dotProduct, Pi.sub_apply, Complex.im_sum,
      Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, complexMatrixRe_apply, complexMatrixIm_apply]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hrhs : dotProduct (star z) ((hermFreqGainMatrix A B Q ω).mulVec z) =
      dotProduct (star w) ((Q.map Complex.ofRealHom).mulVec w) := by
    rw [hermFreqGainMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec]
    have hvec : Matrix.vecMul (star z) Gᴴ = star w := by
      ext p
      simp only [w, Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
        Matrix.conjTranspose_apply, star_sum, star_mul']
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hvec]
  rw [hrhs]
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Complex.re_sum, Finset.mul_sum, quadOutput_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, hw_re p, hw_re q, hw_im p, hw_im q]
  ring

/-- Positive-harmonic Fourier coefficient of `generalHarmonicControl`. -/
theorem fourierCoeffVec_generalHarmonicControl
    (vBar : κ → ℝ) (K : Finset ℕ) (hK : ∀ k ∈ K, 0 < k) {ω : ℝ} (hω : 0 < ω)
    (a b : ℕ → (κ → ℝ)) (k : ℕ+) :
    fourierCoeffVec (by positivity : (0 : ℝ) < 2 * Real.pi / ω)
      (generalHarmonicControl vBar K ω a b) (k : ℤ) =
      if (k : ℕ) ∈ K then
        (1 / 2 : ℂ) • (fun j ↦ (a k j : ℂ) - Complex.I * (b k j : ℂ))
      else 0 := by
  have hT : (0 : ℝ) < 2 * Real.pi / ω := by positivity
  ext j
  rw [fourierCoeffVec_apply]
  have hcoord : (fun t : ℝ ↦ (generalHarmonicControl vBar K ω a b t j : ℂ)) =
      fun t : ℝ ↦ (vBar j : ℂ) +
        ∑ m ∈ K, ((a m j : ℂ) * (Real.cos ((m : ℝ) * ω * t) : ℂ) +
          (b m j : ℂ) * (Real.sin ((m : ℝ) * ω * t) : ℂ)) := by
    ext t
    simp only [generalHarmonicControl_def, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hterm_int : ∀ m ∈ K,
      IntervalIntegrable
        (fun t : ℝ ↦ (a m j : ℂ) * (Real.cos ((m : ℝ) * ω * t) : ℂ) +
          (b m j : ℂ) * (Real.sin ((m : ℝ) * ω * t) : ℂ)) volume 0 (2 * Real.pi / ω) :=
    fun m _ ↦ (by fun_prop : Continuous _).intervalIntegrable 0 _
  have hsum_int : IntervalIntegrable
      (fun t : ℝ ↦ ∑ m ∈ K, ((a m j : ℂ) * (Real.cos ((m : ℝ) * ω * t) : ℂ) +
        (b m j : ℂ) * (Real.sin ((m : ℝ) * ω * t) : ℂ))) volume 0 (2 * Real.pi / ω) := by
    have h := IntervalIntegrable.sum K hterm_int
    convert h using 1
    ext t
    simp [Finset.sum_apply]
  have hconst0 : fourierCoeffOn hT (fun _ : ℝ ↦ (vBar j : ℂ)) (k : ℤ) = 0 := by
    have h := TauCeti.fourierCoeffOn_const_add_mul_fourier hT (vBar j : ℂ) 0 0 (k : ℤ)
    have hne : (k : ℤ) ≠ 0 := by positivity
    simp only [zero_mul, add_zero, Pi.single_eq_of_ne hne] at h
    exact h
  have hsum_coeff :
      ∀ S : Finset ℕ,
        fourierCoeffOn hT
          (fun t : ℝ ↦ ∑ m ∈ S, ((a m j : ℂ) * (Real.cos ((m : ℝ) * ω * t) : ℂ) +
            (b m j : ℂ) * (Real.sin ((m : ℝ) * ω * t) : ℂ))) (k : ℤ) =
          ∑ m ∈ S, fourierCoeffOn hT
            (fun t : ℝ ↦ (a m j : ℂ) * (Real.cos ((m : ℝ) * ω * t) : ℂ) +
              (b m j : ℂ) * (Real.sin ((m : ℝ) * ω * t) : ℂ)) (k : ℤ) := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      rw [fourierCoeffOn_eq_integral]
      simp
    | @insert m s hm ih =>
      simp only [Finset.sum_insert hm]
      have hm_int : IntervalIntegrable
          (fun t : ℝ ↦ (a m j : ℂ) * (Real.cos ((m : ℝ) * ω * t) : ℂ) +
            (b m j : ℂ) * (Real.sin ((m : ℝ) * ω * t) : ℂ)) volume 0 (2 * Real.pi / ω) :=
        (by fun_prop : Continuous _).intervalIntegrable 0 _
      have hs_int : IntervalIntegrable
          (fun t : ℝ ↦ ∑ x ∈ s, ((a x j : ℂ) * (Real.cos ((x : ℝ) * ω * t) : ℂ) +
            (b x j : ℂ) * (Real.sin ((x : ℝ) * ω * t) : ℂ))) volume 0 (2 * Real.pi / ω) := by
        have h := IntervalIntegrable.sum s fun x _ ↦
          (by fun_prop : Continuous
            (fun t : ℝ ↦ (a x j : ℂ) * (Real.cos ((x : ℝ) * ω * t) : ℂ) +
              (b x j : ℂ) * (Real.sin ((x : ℝ) * ω * t) : ℂ))).intervalIntegrable
            (μ := volume) 0 (2 * Real.pi / ω)
        convert h using 1
        ext t
        simp [Finset.sum_apply]
      rw [TauCeti.fourierCoeffOn_add hT hm_int hs_int (k : ℤ), ih]
  rw [hcoord, TauCeti.fourierCoeffOn_add hT intervalIntegrable_const hsum_int (k : ℤ), hconst0,
    zero_add, hsum_coeff K]
  have hsingle : ∀ m ∈ K,
      fourierCoeffOn hT
        (fun t : ℝ ↦ (a m j : ℂ) * (Real.cos ((m : ℝ) * ω * t) : ℂ) +
          (b m j : ℂ) * (Real.sin ((m : ℝ) * ω * t) : ℂ)) (k : ℤ) =
        if m = (k : ℕ) then (1 / 2 : ℂ) * ((a k j : ℂ) - Complex.I * (b k j : ℂ)) else 0 := by
    intro m hm
    let mp : ℕ+ := ⟨m, hK m hm⟩
    have hc_int : IntervalIntegrable
        (fun t : ℝ ↦ (a m j : ℂ) * (Real.cos ((m : ℝ) * ω * t) : ℂ))
        volume 0 (2 * Real.pi / ω) := (by fun_prop : Continuous _).intervalIntegrable 0 _
    have hs_int : IntervalIntegrable
        (fun t : ℝ ↦ (b m j : ℂ) * (Real.sin ((m : ℝ) * ω * t) : ℂ))
        volume 0 (2 * Real.pi / ω) := (by fun_prop : Continuous _).intervalIntegrable 0 _
    have hsmul : ∀ (c : ℂ) (g : ℝ → ℂ),
        fourierCoeffOn hT (fun t ↦ c * g t) (k : ℤ) = c * fourierCoeffOn hT g (k : ℤ) := by
      intro c g
      rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, sub_zero]
      simp only [smul_eq_mul, Complex.real_smul]
      have hf : (fun t : ℝ ↦ (fourier (-(k : ℤ)) (t : AddCircle (2 * Real.pi / ω)) : ℂ) *
          (c * g t)) = fun t : ℝ ↦ c *
            ((fourier (-(k : ℤ)) (t : AddCircle (2 * Real.pi / ω)) : ℂ) * g t) := by
        ext t; ring
      rw [hf, intervalIntegral.integral_const_mul]
      ring
    rw [TauCeti.fourierCoeffOn_add hT hc_int hs_int (k : ℤ), hsmul, hsmul]
    have hcos := fourierCoeffOn_cos hω mp k
    have hsin : fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi / ω)
        (fun t ↦ (Real.sin ((mp : ℝ) * ω * t) : ℂ)) (k : ℤ) =
        if mp = k then (-Complex.I / 2 : ℂ) else 0 := by
      simpa using fourierCoeffOn_sin_add hω mp k 0
    change (a m j : ℂ) * fourierCoeffOn hT (fun t ↦ (Real.cos ((mp : ℝ) * ω * t) : ℂ)) (k : ℤ) +
      (b m j : ℂ) * fourierCoeffOn hT (fun t ↦ (Real.sin ((mp : ℝ) * ω * t) : ℂ)) (k : ℤ) = _
    rw [hcos, hsin]
    by_cases hmk : mp = k
    · have hmk' : m = (k : ℕ) := congrArg Subtype.val hmk
      subst hmk
      simp only [hmk', ↓reduceIte]
      ring
    · have hmk' : m ≠ (k : ℕ) := fun h ↦ hmk (Subtype.ext h)
      simp [hmk, hmk']
  rw [Finset.sum_congr rfl hsingle]
  by_cases hkK : (k : ℕ) ∈ K
  · simp [hkK]
  · simp [hkK]

/-- **Multi-harmonic phase-asynchronous spectral identity**:
for any finite harmonic index set `K : Finset ℕ` (`∀ k ∈ K, 0 < k`) and phase-asynchronous
control $v(t) = \bar v + \sum_{k \in K}(a^k \cos(k\omega t) + b^k \sin(k\omega t))$,
$$\mathrm{GOE}(v) = \frac{1}{2} \sum_{k \in K} \mathrm{Re}\!\left(
  (z^k)^* G^*(\mathrm{i}k\omega) Q G(\mathrm{i}k\omega) z^k\right),
  \qquad z^k = a^k - \mathrm{i} b^k.$$ -/
theorem gainOfEntrainment_generalHarmonicControl
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) (B : Matrix ι κ ℝ)
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    (vBar : κ → ℝ) (K : Finset ℕ) (hK : ∀ k ∈ K, 0 < k)
    {ω : ℝ} (hω : 0 < ω) (a b : ℕ → (κ → ℝ)) :
    gainOfEntrainment A B (quadOutput Q) (2 * Real.pi / ω)
      (generalHarmonicControl vBar K ω a b)
      (generalHarmonicOrbit A B vBar K ω a b) =
      (1 / 2 : ℝ) * ∑ k ∈ K,
        (dotProduct (star fun j ↦ (a k j : ℂ) - Complex.I * (b k j : ℂ))
          ((hermFreqGainMatrix A B Q ((k : ℝ) * ω)).mulVec
            (fun j ↦ (a k j : ℂ) - Complex.I * (b k j : ℂ)))).re := by
  have hT : (0 : ℝ) < 2 * Real.pi / ω := by positivity
  have horb := isPeriodicOrbit_generalHarmonicOrbit hA B vBar K hω a b
  have hv_cont : Continuous (generalHarmonicControl vBar K ω a b) := by
    have hrew : generalHarmonicControl vBar K ω a b =
        harmonicControl vBar K ω a (fun _ ↦ Real.pi / 2) +
          harmonicControl 0 K ω b (fun _ ↦ 0) := by
      ext t j
      exact congrFun (generalHarmonicControl_eq_add_harmonicControl vBar K ω a b t) j
    rw [hrew]
    exact (continuous_harmonicControl vBar K ω a (fun _ ↦ Real.pi / 2)).add
      (continuous_harmonicControl 0 K ω b (fun _ ↦ 0))
  have hparseval := hasSum_gainOfEntrainment_quadOutput_fourier hA B hQ hT horb
    (hv_cont.intervalIntegrable 0 _)
  rw [← hparseval.tsum_eq]
  have hfreq : ∀ k : ℕ+, (k : ℝ) * (2 * Real.pi / (2 * Real.pi / ω)) = (k : ℝ) * ω := fun k ↦ by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hω.ne', hpi]
  let g : ℕ+ → ℝ := fun k ↦
    if (k : ℕ) ∈ K then
      (1 / 2 : ℝ) *
        (dotProduct (star fun j ↦ (a k j : ℂ) - Complex.I * (b k j : ℂ))
          ((hermFreqGainMatrix A B Q ((k : ℝ) * ω)).mulVec
            (fun j ↦ (a k j : ℂ) - Complex.I * (b k j : ℂ)))).re
    else 0
  have hterm : ∀ k : ℕ+,
      2 * (dotProduct (star (fourierCoeffVec hT (generalHarmonicControl vBar K ω a b) (k : ℤ)))
        ((hermFreqGainMatrix A B Q ((k : ℝ) * (2 * Real.pi / (2 * Real.pi / ω)))).mulVec
          (fourierCoeffVec hT (generalHarmonicControl vBar K ω a b) (k : ℤ)))).re = g k := by
    intro k
    rw [hfreq k, fourierCoeffVec_generalHarmonicControl vBar K hK hω a b k]
    dsimp only [g]
    split_ifs with hkK
    · set z : κ → ℂ := fun j ↦ (a k j : ℂ) - Complex.I * (b k j : ℂ)
      set M : Matrix κ κ ℂ := hermFreqGainMatrix A B Q ((k : ℝ) * ω)
      rw [Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, smul_smul]
      have hhalf : (1 / 2 : ℂ) * star (1 / 2 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by
        simp
        norm_num
      rw [hhalf, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      ring
    · simp
  simp_rw [hterm]
  let Kp : Finset ℕ+ := K.attach.image fun x ↦ ⟨x.1, hK x.1 x.2⟩
  rw [tsum_eq_sum (s := Kp) (fun k hk ↦ by
    dsimp only [g]
    have hnot : (k : ℕ) ∉ K := by
      intro hmem
      apply hk
      exact Finset.mem_image.2 ⟨⟨k.1, hmem⟩, Finset.mem_attach K _, Subtype.ext rfl⟩
    simp [hnot])]
  rw [Finset.mul_sum]
  refine (Finset.sum_nbij (fun k : ℕ+ ↦ (k : ℕ))
    (fun k hk ↦ by
      rcases Finset.mem_image.1 hk with ⟨⟨m, hm⟩, _, rfl⟩
      exact hm)
    (fun k₁ _ k₂ _ h ↦ Subtype.ext h)
    (fun m hm ↦ ⟨⟨m, hK m hm⟩,
      Finset.mem_image.2 ⟨⟨m, hm⟩, Finset.mem_attach K _, rfl⟩, rfl⟩)
    (fun k hk ↦ by
      have hkK : (k : ℕ) ∈ K := by
        rcases Finset.mem_image.1 hk with ⟨⟨m, hm⟩, _, rfl⟩
        exact hm
      simp [g, hkK]))

/-- **Repaired Proposition 11 (arbitrary finite phase-asynchronous multi-harmonic controls)**:
for a Hurwitz system with symmetric quadratic output $h(z) = z^\top Q z$,
$\mathrm{GOE}(v) \ge 0$ for all finite phase-asynchronous multi-harmonic controls
$v(t) = \bar v + \sum_{k \in K}(a^k \cos(k\omega t) + b^k \sin(k\omega t))$ (`K : Finset ℕ`)
if and only if the full complex Hermitian matrix $G^*(\mathrm{i}s) Q G(\mathrm{i}s)$ is positive
semidefinite for every $s > 0$. -/
theorem prop_11_repaired_general_iff_posSemidef_hermFreqGainMatrix
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) (B : Matrix ι κ ℝ)
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) :
    (∀ (vBar : κ → ℝ) (K : Finset ℕ) (_ : ∀ k ∈ K, 0 < k) (ω : ℝ) (_ : 0 < ω)
      (a b : ℕ → (κ → ℝ)),
      0 ≤ gainOfEntrainment A B (quadOutput Q) (2 * Real.pi / ω)
        (generalHarmonicControl vBar K ω a b)
        (generalHarmonicOrbit A B vBar K ω a b)) ↔
    (∀ s : ℝ, 0 < s → (hermFreqGainMatrix A B Q s).PosSemidef) := by
  constructor
  · intro hgoe s hs
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_hermFreqGainMatrix A B hQ s, fun z ↦ ?_⟩
    let a : κ → ℝ := fun j ↦ (z j).re
    let b : κ → ℝ := fun j ↦ -(z j).im
    have hz : (fun j ↦ (a j : ℂ) - Complex.I * (b j : ℂ)) = z := by
      ext j
      apply Complex.ext <;> simp [a, b]
    have hnonneg := hgoe 0 {1} (by simp) s hs (fun _ ↦ a) (fun _ ↦ b)
    rw [gainOfEntrainment_singleGeneralHarmonic hA B hQ 0 hs a b, hz] at hnonneg
    have hHerm := isHermitian_hermFreqGainMatrix A B hQ s
    have him0 : (dotProduct (star z) ((hermFreqGainMatrix A B Q s).mulVec z)).im = 0 := by
      have heq : (starRingEnd ℂ) (dotProduct (star z) ((hermFreqGainMatrix A B Q s).mulVec z)) =
          dotProduct (star z) ((hermFreqGainMatrix A B Q s).mulVec z) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, map_sum, map_mul, Complex.star_def,
          Complex.conj_conj, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        have hij := congrFun (congrFun hHerm.eq j) i
        simp only [Matrix.conjTranspose_apply, Complex.star_def] at hij
        rw [hij]
        ring
      have h2 := congrArg Complex.im heq
      simp only [Complex.conj_im] at h2
      linarith
    have hreal_eq : dotProduct (star z) ((hermFreqGainMatrix A B Q s).mulVec z) =
        (((dotProduct (star z) ((hermFreqGainMatrix A B Q s).mulVec z)).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simp [him0]
    rw [hreal_eq, Complex.le_def]
    exact ⟨by simp; linarith, rfl⟩
  · intro hpsd vBar K hK ω hω a b
    rw [gainOfEntrainment_generalHarmonicControl hA B hQ vBar K hK hω a b]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k hk ↦ ?_)
    have hkw : 0 < (k : ℝ) * ω := mul_pos (Nat.cast_pos.2 (hK k hk)) hω
    have hnonneg :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.1 (hpsd ((k : ℝ) * ω) hkw)).2
        (fun j ↦ (a k j : ℂ) - Complex.I * (b k j : ℂ))
    exact (Complex.le_def.1 hnonneg).1

/-- **Repaired Proposition 11 (full general continuous $T$-periodic controls)**:
for a Hurwitz system with symmetric quadratic output $h(z) = z^\top Q z$,
$\mathrm{GOE}(v) \ge 0$ for **every** continuous $T$-periodic control $v$ ($T > 0$) and its
entrained $T$-periodic orbit $\gamma$ if and only if the full complex Hermitian matrix
$G^*(\mathrm{i}s) Q G(\mathrm{i}s)$ is positive semidefinite for every $s > 0$. -/
theorem prop_11_repaired_general_periodic_iff_posSemidef_hermFreqGainMatrix
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) (B : Matrix ι κ ℝ)
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) :
    (∀ (T : ℝ) (v : ℝ → (κ → ℝ)) (γ : ℝ → (ι → ℝ)),
      0 < T → Continuous v → Function.Periodic v T → IsPeriodicOrbit A B T v γ →
      0 ≤ gainOfEntrainment A B (quadOutput Q) T v γ) ↔
    (∀ s : ℝ, 0 < s → (hermFreqGainMatrix A B Q s).PosSemidef) := by
  constructor
  · intro hgoe
    rw [← prop_11_repaired_general_iff_posSemidef_hermFreqGainMatrix hA B hQ]
    intro vBar K _ ω hω a b
    have hcont : Continuous (generalHarmonicControl vBar K ω a b) := by
      have hrew : generalHarmonicControl vBar K ω a b =
          harmonicControl vBar K ω a (fun _ ↦ Real.pi / 2) +
            harmonicControl 0 K ω b (fun _ ↦ 0) := by
        ext t j
        exact congrFun (generalHarmonicControl_eq_add_harmonicControl vBar K ω a b t) j
      rw [hrew]
      exact (continuous_harmonicControl vBar K ω a (fun _ ↦ Real.pi / 2)).add
        (continuous_harmonicControl 0 K ω b (fun _ ↦ 0))
    have hper : Function.Periodic (generalHarmonicControl vBar K ω a b) (2 * Real.pi / ω) := by
      intro t
      rw [generalHarmonicControl_eq_add_harmonicControl,
        generalHarmonicControl_eq_add_harmonicControl,
        periodic_harmonicControl vBar K hω.ne' a (fun _ ↦ Real.pi / 2) t,
        periodic_harmonicControl 0 K hω.ne' b (fun _ ↦ 0) t]
    exact hgoe (2 * Real.pi / ω) _ _ (by positivity) hcont hper
      (isPeriodicOrbit_generalHarmonicOrbit hA B vBar K hω a b)
  · intro hpsd T v γ hT hv_cont _ hγ
    have hsum := hasSum_gainOfEntrainment_quadOutput_fourier hA B hQ hT hγ
      (hv_cont.intervalIntegrable 0 T)
    refine hsum.nonneg fun k ↦ ?_
    have hkw : 0 < (k : ℝ) * (2 * Real.pi / T) := by positivity
    have hdot := (Matrix.posSemidef_iff_dotProduct_mulVec.1 (hpsd _ hkw)).2
      (fourierCoeffVec hT v (k : ℤ))
    have hre : 0 ≤ (dotProduct (star (fourierCoeffVec hT v (k : ℤ)))
        ((hermFreqGainMatrix A B Q ((k : ℝ) * (2 * Real.pi / T))).mulVec
          (fourierCoeffVec hT v (k : ℤ)))).re :=
      (Complex.le_def.1 hdot).1
    linarith

end Prop11HermitianRepair

/-! ### Part 3: Direct Eigenvalue-Maximizer Formulation of Proposition 13 -/

section Prop13Wrapper

/-- **Proposition 13 (combined eigenvalue-maximizer form, `main.tex`,
lines 1277–1295)**: assuming $\omega^* > 0$ maximizes $\lambda_{\max}(H(\omega))$ over $\omega > 0$,
1. if $\lambda_{\max}(H(\omega^*)) > 0$, there exists a unit eigenvector $q^* \in \mathbb R^\kappa$
   of $H(\omega^*)$ such that the single-harmonic control $v^*(t) = \bar v + q^*\sin(\omega^* t)$
   is energy-feasible, achieves $\mathrm{GOE}(v^*) = \frac{1}{2}\lambda_{\max}(H(\omega^*))$, and
   maximizes $\mathrm{GOE}(v)$ over all energy-constrained multi-harmonic controls of the form (19);
2. if $\lambda_{\max}(H(\omega^*)) \le 0$, the constant control $u(t) \equiv \bar v$ maximizes
   $\mathrm{GOE}(v)$ over all energy-constrained multi-harmonic controls of the form (19). -/
theorem prop_13_optimal_of_isMaxOn_eigenvalues
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) (B : Matrix ι κ ℝ)
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    {ωStar : ℝ} (hωStar : 0 < ωStar)
    (hmax : ∀ ω : ℝ, 0 < ω →
      (isHermitian_freqGainMatrix A B hQ ω).eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤
        (isHermitian_freqGainMatrix A B hQ ωStar).eigenvalues₀ ⟨0, Fintype.card_pos⟩)
    (vBar : κ → ℝ) :
    let lamStar := (isHermitian_freqGainMatrix A B hQ ωStar).eigenvalues₀ ⟨0, Fintype.card_pos⟩
    (0 < lamStar →
      ∃ qStar : κ → ℝ,
        dotProduct qStar qStar = 1 ∧
        (freqGainMatrix A B Q ωStar).mulVec qStar = lamStar • qStar ∧
        gainOfEntrainment A B (quadOutput Q) (2 * Real.pi / ωStar)
          (harmonicControl vBar {1} ωStar (fun _ ↦ qStar) (fun _ ↦ 0))
          (harmonicOrbit A B vBar {1} ωStar (fun _ ↦ qStar) (fun _ ↦ 0)) =
          (1 / 2 : ℝ) * lamStar ∧
        ∀ (K : Finset ℕ) (_ : ∀ k ∈ K, 0 < k) (ω : ℝ) (_ : 0 < ω)
          (c : ℕ → (κ → ℝ)) (η : ℕ → ℝ),
          ∑ k ∈ K, dotProduct (c k) (c k) ≤ 1 →
          gainOfEntrainment A B (quadOutput Q) (2 * Real.pi / ω)
            (harmonicControl vBar K ω c η) (harmonicOrbit A B vBar K ω c η) ≤
          gainOfEntrainment A B (quadOutput Q) (2 * Real.pi / ωStar)
            (harmonicControl vBar {1} ωStar (fun _ ↦ qStar) (fun _ ↦ 0))
            (harmonicOrbit A B vBar {1} ωStar (fun _ ↦ qStar) (fun _ ↦ 0))) ∧
    (lamStar ≤ 0 →
      ∀ (K : Finset ℕ) (_ : ∀ k ∈ K, 0 < k) (ω : ℝ) (_ : 0 < ω)
        (c : ℕ → (κ → ℝ)) (η : ℕ → ℝ),
        ∑ k ∈ K, dotProduct (c k) (c k) ≤ 1 →
        gainOfEntrainment A B (quadOutput Q) (2 * Real.pi / ω)
          (harmonicControl vBar K ω c η) (harmonicOrbit A B vBar K ω c η) ≤
        gainOfEntrainment A B (quadOutput Q) (2 * Real.pi / ω)
          (fun _ ↦ vBar) (fun _ ↦ equilibrium A B vBar)) := by
  intro lamStar
  obtain ⟨qStar, hq_norm, hq_eig, hbound⟩ :=
    exists_maxEigenpair_freqGainMatrix A B hQ hmax
  refine ⟨fun hpos ↦ ?_, fun hnonpos K hK ω hω c η henergy ↦ ?_⟩
  · obtain ⟨_, hval, hopt⟩ :=
      prop_13_optimal_singleHarmonic_of_pos hA B hQ hωStar hpos hq_norm hq_eig hbound vBar
    exact ⟨qStar, hq_norm, hq_eig, hval, hopt⟩
  · exact prop_13_optimal_const_of_nonpos hA B hQ hnonpos hbound vBar K hK hω c η henergy

end Prop13Wrapper

end Papers.arxiv_2606_23149

end
