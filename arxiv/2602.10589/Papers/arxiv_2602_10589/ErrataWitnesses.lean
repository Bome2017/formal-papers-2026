module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Andrea Zecchi, Claudio Sanavio,
   Luca Cappelli, Simona Perotto, Alessandro Roggero, Sauro Succi, "Block encoding of sparse
   matrices with a periodic diagonal structure", arXiv:2602.10589 (v1),
   https://arxiv.org/abs/2602.10589v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10589.PDEApplications
public import Papers.arxiv_2602_10589.VelocityADR

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Alternative Multi-Target CNOT Circuit (`fig:circuit_new`) and Source Discrepancy Witnesses

This module formalizes Figure `fig:circuit_new` (`main.tex` lines 199–216) of Zecchi et al.,
*Block encoding of sparse matrices with a periodic diagonal structure* (`arXiv:2602.10589v1`),
together with its repaired ancilla-phase variant and compiling counterexamples and sharp repairs
for the source discrepancies documented in `Papers/arxiv_2602_10589/README.md`:

1. **Figure `fig:circuit_new` (`main.tex` lines 199–216)**: The simplified $n$-phase-gate circuit
   $(H \otimes I)\,\mathrm{CNOT}_{0 \to \{1,\dots,n\}}\,(I \otimes V(\omega))\,
   \mathrm{CNOT}_{0 \to \{1,\dots,n\}}\,(H \otimes I)$ produces the top-left diagonal block
   $\mathrm{diag}_{k}\!\left(\frac{1 + e^{\mathrm{i}(2^n - 1 - k)\omega}}{2}\right)$, which
   has a non-zero imaginary part and differs from $C(\omega)$ whenever
   $(2^n - 1)\omega \not\equiv 2k\omega \pmod{2\pi}$. Inserting the single-qubit ancilla phase
   gate $P(-(2^n - 1)\omega)$ between the two multi-target CNOTs restores exact block encoding of
   $C(\omega)$.
2. **Equation (35) (`main.tex` lines 508–510)**: The LCU decomposition of the periodic-velocity
   ADR matrix (`eq:matrixdiscperc`) writes right-multiplied $L S(\omega)$ and $-R S(\omega)$,
   which places $\sin(\omega x_{i-1})$ and $\sin(\omega x_{i+1})$ in row $i$ instead of
   $\sin(\omega x_i)$; left-multiplying $S(\omega) L$ and $-S(\omega) R$ restores exact
   equality with `eq:matrixdiscperc` (`adrVelocityEulerMatC_eq_leftMult_lcu`).
3. **Effective-Reaction Sign and Time-Step Scaling in `eq:matrixdiscperc` (`main.tex` lines
   490–506)**: For $\partial_t \psi = D \partial_{xx}\psi - \partial_x(\sin(\omega x)\psi) - a\psi$,
   the product rule gives $-a\psi - \partial_x(c\psi) = -(a + \omega \cos(\omega x))\psi -
   \sin(\omega x)\partial_x\psi$, so the semi-discrete diagonal is $-2D/\Delta x^2 - a -
   \omega \cos(\omega x_i)$, whereas `eq:matrixdiscperc` writes $-2D/\Delta x^2 - a +
   \omega \cos(\omega x_i)$ and omits the forward-Euler $I + \Delta t M$ scaling from line 492.

## Main declarations

- `Papers.arxiv_2602_10589.altCosCircuit`,
  `Papers.arxiv_2602_10589.topLeftBlock_altCosCircuit`,
  `Papers.arxiv_2602_10589.repairedAltCosCircuit`,
  `Papers.arxiv_2602_10589.repairedAltCosCircuit_isBlockEncoding`
- `Papers.arxiv_2602_10589.erratum1_altCosCircuit_counterexample`,
  `Papers.arxiv_2602_10589.not_isBlockEncoding_altCosCircuit_witness`
- `Papers.arxiv_2602_10589.erratum2_rightMult_lcu_counterexample`,
  `Papers.arxiv_2602_10589.forall_rightMultAdrVelocityLcu_ne`
- `Papers.arxiv_2602_10589.erratum3_adrVelocityWrittenMat_ne_pde_discretization`,
  `Papers.arxiv_2602_10589.erratum3_adrVelocityWrittenMat_ne_exactEuler`
-/

@[expose] public section

namespace Papers.arxiv_2602_10589

open scoped Matrix

/-! ### 1. Multi-target CNOT circuit (`fig:circuit_new`) and its ancilla-phase repair -/

/-- The alternative $n$-phase-gate circuit depicted in Figure `fig:circuit_new`
(`main.tex` lines 199–216):
$(H \otimes I)\,\mathrm{CNOT}_{0 \to \{1,\dots,n\}}\,(I \otimes V(\omega))\,
\mathrm{CNOT}_{0 \to \{1,\dots,n\}}\,(H \otimes I)$. -/
noncomputable def altCosCircuit (n : ℕ) (ω : ℝ) :
    Matrix (Fin (2 ^ (1 + n))) (Fin (2 ^ (1 + n))) ℂ :=
  qubitKron (lift1Qubit hadamardMat) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) *
    cnotAllTargets n *
    qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (diagPhaseUnitMat n ω 0) *
    cnotAllTargets n *
    qubitKron (lift1Qubit hadamardMat) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)

theorem altCosCircuit_mem_unitaryGroup (n : ℕ) (ω : ℝ) :
    altCosCircuit n ω ∈ Matrix.unitaryGroup (Fin (2 ^ (1 + n))) ℂ := by
  unfold altCosCircuit
  refine Submonoid.mul_mem _
    (Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ ?_ ?_) ?_) ?_) ?_
  · exact qubitKron_mem_unitaryGroup hadamardMat_mem_unitaryGroup (Submonoid.one_mem _)
  · exact cnotAllTargets_mem_unitaryGroup n
  · exact qubitKron_mem_unitaryGroup (Submonoid.one_mem _) (diagPhaseUnitMat_mem_unitaryGroup n ω 0)
  · exact cnotAllTargets_mem_unitaryGroup n
  · exact qubitKron_mem_unitaryGroup hadamardMat_mem_unitaryGroup (Submonoid.one_mem _)

/-- Conjugating $I \otimes V(\omega)$ by $\mathrm{CNOT}_{0 \to \{1,\dots,n\}}$ yields
$|0\rangle\langle 0| \otimes V(\omega) + |1\rangle\langle 1| \otimes
X^{\otimes n} V(\omega) X^{\otimes n}
= \mathrm{ctrl0Gate}(V(\omega), e^{\mathrm{i}(2^n - 1)\omega} V(-\omega))$. -/
theorem cnotAllTargets_conj_diagPhaseUnitMat (n : ℕ) (ω : ℝ) :
    cnotAllTargets n *
      qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (diagPhaseUnitMat n ω 0) *
      cnotAllTargets n =
    ctrl0Gate (diagPhaseUnitMat n ω 0)
      (Complex.exp (Complex.I * ((((2 ^ n - 1 : ℕ) : ℝ) * ω : ℝ) : ℂ)) •
        diagPhaseUnitMat n (-ω) 0) := by
  ext a b
  obtain ⟨⟨a₀, i⟩, rfl⟩ := (qubitSplitEquiv 1 n).symm.surjective a
  obtain ⟨⟨b₀, j⟩, rfl⟩ := (qubitSplitEquiv 1 n).symm.surjective b
  have h1 :
      (cnotAllTargets n *
        qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (diagPhaseUnitMat n ω 0) *
        cnotAllTargets n) ((qubitSplitEquiv 1 n).symm (a₀, i))
        ((qubitSplitEquiv 1 n).symm (b₀, j)) =
      ∑ c : Fin (2 ^ 1), ∑ l : Fin (2 ^ n),
        (∑ c' : Fin (2 ^ 1), ∑ l' : Fin (2 ^ n),
          ctrl1Gate (bitComplementMat n) ((qubitSplitEquiv 1 n).symm (a₀, i))
            ((qubitSplitEquiv 1 n).symm (c', l')) *
          qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (diagPhaseUnitMat n ω 0)
            ((qubitSplitEquiv 1 n).symm (c', l')) ((qubitSplitEquiv 1 n).symm (c, l))) *
          ctrl1Gate (bitComplementMat n) ((qubitSplitEquiv 1 n).symm (c, l))
            ((qubitSplitEquiv 1 n).symm (b₀, j)) := by
    simp only [cnotAllTargets_def, Matrix.mul_apply]
    rw [(Equiv.sum_comp (qubitSplitEquiv 1 n).symm _).symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [(Equiv.sum_comp (qubitSplitEquiv 1 n).symm _).symm, Fintype.sum_prod_type]
  rw [h1]
  simp only [ctrl0Gate_def, qubitKron_apply_symm,
    Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  have h00 : ∀ x y, ctrl1Gate (bitComplementMat n) ((qubitSplitEquiv 1 n).symm (0, x))
      ((qubitSplitEquiv 1 n).symm (0, y)) = (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) x y :=
    ctrl0Gate_apply_zero_zero 1 _
  have h01 : ∀ x y, ctrl1Gate (bitComplementMat n) ((qubitSplitEquiv 1 n).symm (0, x))
      ((qubitSplitEquiv 1 n).symm (1, y)) = 0 := ctrl0Gate_apply_zero_one 1 _
  have h10 : ∀ x y, ctrl1Gate (bitComplementMat n) ((qubitSplitEquiv 1 n).symm (1, x))
      ((qubitSplitEquiv 1 n).symm (0, y)) = 0 := ctrl0Gate_apply_one_zero 1 _
  have h11 : ∀ x y, ctrl1Gate (bitComplementMat n) ((qubitSplitEquiv 1 n).symm (1, x))
      ((qubitSplitEquiv 1 n).symm (1, y)) = bitComplementMat n x y := ctrl0Gate_apply_one_one 1 _
  rcases a₀ with ⟨_ | _ | a₀, ha₀⟩ <;> rcases b₀ with ⟨_ | _ | b₀, hb₀⟩
  · by_cases hij : i = j <;> simp [hij, h00, h01, h10, Matrix.one_apply, diagPhaseUnitMat_apply]
  · simp [h00, h01, h11, diagPhaseUnitMat_apply]
  · omega
  · simp [h00, h10, h11, diagPhaseUnitMat_apply]
  · have hconj := congr_fun (congr_fun (bitComplementMat_conj_diagPhaseUnitMat n ω) i) j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hconj
    simpa [h00, h01, h10, h11, diagPhaseUnitMat_apply] using hconj
  · omega
  · omega
  · omega
  · omega

/-- Exact top-left $2^n \times 2^n$ block of `altCosCircuit` (`fig:circuit_new`):
its $(i, i)$ diagonal entry is $(e^{\mathrm{i} i\omega} + e^{\mathrm{i}(2^n - 1 - i)\omega}) / 2$
rather than $\cos(i\omega)$. -/
theorem topLeftBlock_altCosCircuit (n : ℕ) (ω : ℝ) :
    topLeftBlock 1 n (altCosCircuit n ω) =
      Matrix.diagonal fun i : Fin (2 ^ n) ↦
        (Complex.exp (Complex.I * (((i.val : ℝ) * ω : ℝ) : ℂ)) +
          Complex.exp
            (Complex.I * (((((2 ^ n - 1 : ℕ) : ℝ) - (i.val : ℝ)) * ω : ℝ) : ℂ))) / 2 := by
  let D₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
    Complex.exp (Complex.I * ((((2 ^ n - 1 : ℕ) : ℝ) * ω : ℝ) : ℂ)) • diagPhaseUnitMat n (-ω) 0
  have hmid :
      altCosCircuit n ω =
        qubitKron (lift1Qubit hadamardMat) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) *
          ctrl0Gate (diagPhaseUnitMat n ω 0) D₁ *
          qubitKron (lift1Qubit hadamardMat) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
    unfold altCosCircuit
    calc
      qubitKron (lift1Qubit hadamardMat) 1 * cnotAllTargets n *
          qubitKron 1 (diagPhaseUnitMat n ω 0) * cnotAllTargets n *
          qubitKron (lift1Qubit hadamardMat) 1
        = qubitKron (lift1Qubit hadamardMat) 1 *
            (cnotAllTargets n * qubitKron 1 (diagPhaseUnitMat n ω 0) * cnotAllTargets n) *
            qubitKron (lift1Qubit hadamardMat) 1 := by
          simp only [Matrix.mul_assoc]
      _ = qubitKron (lift1Qubit hadamardMat) 1 *
            ctrl0Gate (diagPhaseUnitMat n ω 0) D₁ *
            qubitKron (lift1Qubit hadamardMat) 1 := by
          rw [cnotAllTargets_conj_diagPhaseUnitMat]
  have hM : ∀ (a b : Fin (2 ^ 1)) (i j : Fin (2 ^ n)),
      ctrl0Gate (diagPhaseUnitMat n ω 0) D₁
          ((qubitSplitEquiv 1 n).symm (a, i)) ((qubitSplitEquiv 1 n).symm (b, j)) =
        if a = b then (if a = 0 then diagPhaseUnitMat n ω 0 i j else D₁ i j) else 0 := by
    intro a b i j
    rcases a with ⟨_ | _ | a, ha⟩ <;> rcases b with ⟨_ | _ | b, hb⟩
    · exact ctrl0Gate_apply_zero_zero _ _ i j
    · exact ctrl0Gate_apply_zero_one _ _ i j
    · omega
    · exact ctrl0Gate_apply_one_zero _ _ i j
    · exact ctrl0Gate_apply_one_one _ _ i j
    · omega
    · omega
    · omega
    · omega
  ext i j
  rw [topLeftBlock_apply, hmid]
  erw [hadamard_sandwich_block n _ _ _ hM 0 0 i j]
  simp only [↓reduceIte, diagPhaseUnitMat_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, add_zero, smul_eq_mul, D₁]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, ← Complex.exp_add]
    have hexp :
        Complex.I * ((((2 ^ n - 1 : ℕ) : ℝ) : ℂ) * (ω : ℂ)) +
          Complex.I * (((i.val : ℝ) : ℂ) * ((-ω : ℝ) : ℂ)) =
        Complex.I * (((((2 ^ n - 1 : ℕ) : ℝ) - (i.val : ℝ)) : ℂ) * (ω : ℂ)) := by
      push_cast
      ring
    push_cast at hexp ⊢
    rw [hexp]
    ring
  · simp [hij]

/-- Repaired multi-target CNOT circuit obtained by applying the single-qubit ancilla phase
gate $P(-(2^n - 1)\omega)$ between the two multi-target CNOT gates in Figure `fig:circuit_new`. -/
noncomputable def repairedAltCosCircuit (n : ℕ) (ω : ℝ) :
    Matrix (Fin (2 ^ (1 + n))) (Fin (2 ^ (1 + n))) ℂ :=
  qubitKron (lift1Qubit hadamardMat) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) *
    cnotAllTargets n *
    qubitKron (lift1Qubit (phaseGateMat (-(((2 ^ n - 1 : ℕ) : ℝ) * ω))))
      (diagPhaseUnitMat n ω 0) *
    cnotAllTargets n *
    qubitKron (lift1Qubit hadamardMat) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)

theorem repairedAltCosCircuit_mem_unitaryGroup (n : ℕ) (ω : ℝ) :
    repairedAltCosCircuit n ω ∈ Matrix.unitaryGroup (Fin (2 ^ (1 + n))) ℂ := by
  unfold repairedAltCosCircuit
  refine Submonoid.mul_mem _
    (Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ ?_ ?_) ?_) ?_) ?_
  · exact qubitKron_mem_unitaryGroup hadamardMat_mem_unitaryGroup (Submonoid.one_mem _)
  · exact cnotAllTargets_mem_unitaryGroup n
  · exact qubitKron_mem_unitaryGroup (phaseGateMat_mem_unitaryGroup _)
      (diagPhaseUnitMat_mem_unitaryGroup n ω 0)
  · exact cnotAllTargets_mem_unitaryGroup n
  · exact qubitKron_mem_unitaryGroup hadamardMat_mem_unitaryGroup (Submonoid.one_mem _)

/-- **Sharp Repair of Erratum 1 (`fig:circuit_new`)**: `repairedAltCosCircuit` is an exact
$(1, 1)$-block encoding of $C(\omega)$ using only $n$ working-register phase gates, $1$ ancilla
phase gate, and $2$ multi-target CNOT gates. -/
theorem repairedAltCosCircuit_isBlockEncoding (n : ℕ) (ω : ℝ) :
    IsBlockEncoding 1 n 1 (cosDiagMatC n ω 0) (repairedAltCosCircuit n ω) := by
  rw [isBlockEncoding_iff]
  refine ⟨zero_lt_one, repairedAltCosCircuit_mem_unitaryGroup n ω, ?_⟩
  simp only [div_one, Complex.ofReal_one, one_smul]
  let θ : ℝ := -(((2 ^ n - 1 : ℕ) : ℝ) * ω)
  have hsplit :
      qubitKron (lift1Qubit (phaseGateMat θ)) (diagPhaseUnitMat n ω 0) =
        qubitKron (lift1Qubit (phaseGateMat θ)) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) *
          qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (diagPhaseUnitMat n ω 0) := by
    rw [← qubitKron_mul, mul_one, one_mul]
  have hp00 : lift1Qubit (phaseGateMat θ) 0 0 = 1 := by simp
  have hp01 : lift1Qubit (phaseGateMat θ) 0 1 = 0 := by simp
  have hp10 : lift1Qubit (phaseGateMat θ) 1 0 = 0 := by simp
  have hp11 : lift1Qubit (phaseGateMat θ) 1 1 = Complex.exp (Complex.I * (θ : ℂ)) := by simp
  have hp_kron :
      qubitKron (lift1Qubit (phaseGateMat θ)) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) =
        ctrl0Gate 1 (Complex.exp (Complex.I * (θ : ℂ)) • 1) := by
    ext a b
    obtain ⟨⟨a₀, i⟩, rfl⟩ := (qubitSplitEquiv 1 n).symm.surjective a
    obtain ⟨⟨b₀, j⟩, rfl⟩ := (qubitSplitEquiv 1 n).symm.surjective b
    rw [qubitKron_apply_symm]
    rcases a₀ with ⟨_ | _ | a₀, ha₀⟩ <;> rcases b₀ with ⟨_ | _ | b₀, hb₀⟩
    · have h0 : ctrl0Gate (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
          (Complex.exp (Complex.I * (θ : ℂ)) • 1)
          ((qubitSplitEquiv 1 n).symm (⟨0, ha₀⟩, i)) ((qubitSplitEquiv 1 n).symm (⟨0, hb₀⟩, j)) =
          (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j :=
        ctrl0Gate_apply_zero_zero _ _ i j
      change lift1Qubit (phaseGateMat θ) 0 0 * (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j = _
      rw [hp00, h0, one_mul]
    · have h0 : ctrl0Gate (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
          (Complex.exp (Complex.I * (θ : ℂ)) • 1)
          ((qubitSplitEquiv 1 n).symm (⟨0, ha₀⟩, i))
          ((qubitSplitEquiv 1 n).symm (⟨1, hb₀⟩, j)) = 0 :=
        ctrl0Gate_apply_zero_one _ _ i j
      change lift1Qubit (phaseGateMat θ) 0 1 * (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j = _
      rw [hp01, h0, zero_mul]
    · omega
    · have h0 : ctrl0Gate (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
          (Complex.exp (Complex.I * (θ : ℂ)) • 1)
          ((qubitSplitEquiv 1 n).symm (⟨1, ha₀⟩, i))
          ((qubitSplitEquiv 1 n).symm (⟨0, hb₀⟩, j)) = 0 :=
        ctrl0Gate_apply_one_zero _ _ i j
      change lift1Qubit (phaseGateMat θ) 1 0 * (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j = _
      rw [hp10, h0, zero_mul]
    · have h0 : ctrl0Gate (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
          (Complex.exp (Complex.I * (θ : ℂ)) • 1)
          ((qubitSplitEquiv 1 n).symm (⟨1, ha₀⟩, i)) ((qubitSplitEquiv 1 n).symm (⟨1, hb₀⟩, j)) =
          (Complex.exp (Complex.I * (θ : ℂ)) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) i j :=
        ctrl0Gate_apply_one_one _ _ i j
      change lift1Qubit (phaseGateMat θ) 1 1 * (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j = _
      rw [hp11, h0, Matrix.smul_apply, smul_eq_mul]
    · omega
    · omega
    · omega
    · omega
  have hctrl_mul : ∀ (D₀ D₁ E₀ E₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
      ctrl0Gate D₀ D₁ * ctrl0Gate E₀ E₁ = ctrl0Gate (D₀ * E₀) (D₁ * E₁) := by
    intro D₀ D₁ E₀ E₁
    ext a b
    obtain ⟨⟨a₀, i⟩, rfl⟩ := (qubitSplitEquiv 1 n).symm.surjective a
    obtain ⟨⟨b₀, j⟩, rfl⟩ := (qubitSplitEquiv 1 n).symm.surjective b
    rw [Matrix.mul_apply, (Equiv.sum_comp (qubitSplitEquiv 1 n).symm _).symm, Fintype.sum_prod_type]
    rcases a₀ with ⟨_ | _ | a₀, ha₀⟩ <;> rcases b₀ with ⟨_ | _ | b₀, hb₀⟩
    · rw [Fintype.sum_eq_single ⟨0, ha₀⟩ (fun c hc ↦ Finset.sum_eq_zero fun l _ ↦ by
        rcases c with ⟨_ | _ | c, hc'⟩
        · exact absurd rfl hc
        · have h0 : ctrl0Gate D₀ D₁ ((qubitSplitEquiv 1 n).symm (⟨0, ha₀⟩, i))
              ((qubitSplitEquiv 1 n).symm (⟨1, hc'⟩, l)) = 0 := ctrl0Gate_apply_zero_one D₀ D₁ i l
          rw [h0, zero_mul]
        · omega)]
      have h0 : ctrl0Gate (D₀ * E₀) (D₁ * E₁) ((qubitSplitEquiv 1 n).symm (⟨0, ha₀⟩, i))
          ((qubitSplitEquiv 1 n).symm (⟨0, hb₀⟩, j)) = (D₀ * E₀) i j :=
        ctrl0Gate_apply_zero_zero (D₀ * E₀) (D₁ * E₁) i j
      rw [h0, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have h1 : ctrl0Gate D₀ D₁ ((qubitSplitEquiv 1 n).symm (⟨0, ha₀⟩, i))
          ((qubitSplitEquiv 1 n).symm (⟨0, ha₀⟩, l)) = D₀ i l :=
        ctrl0Gate_apply_zero_zero D₀ D₁ i l
      have h2 : ctrl0Gate E₀ E₁ ((qubitSplitEquiv 1 n).symm (⟨0, ha₀⟩, l))
          ((qubitSplitEquiv 1 n).symm (⟨0, hb₀⟩, j)) = E₀ l j :=
        ctrl0Gate_apply_zero_zero E₀ E₁ l j
      rw [h1, h2]
    · rw [Fintype.sum_eq_single ⟨0, ha₀⟩ (fun c hc ↦ Finset.sum_eq_zero fun l _ ↦ by
        rcases c with ⟨_ | _ | c, hc'⟩
        · exact absurd rfl hc
        · have h0 : ctrl0Gate D₀ D₁ ((qubitSplitEquiv 1 n).symm (⟨0, ha₀⟩, i))
              ((qubitSplitEquiv 1 n).symm (⟨1, hc'⟩, l)) = 0 := ctrl0Gate_apply_zero_one D₀ D₁ i l
          rw [h0, zero_mul]
        · omega)]
      have h0 : ctrl0Gate (D₀ * E₀) (D₁ * E₁) ((qubitSplitEquiv 1 n).symm (⟨0, ha₀⟩, i))
          ((qubitSplitEquiv 1 n).symm (⟨1, hb₀⟩, j)) = 0 :=
        ctrl0Gate_apply_zero_one (D₀ * E₀) (D₁ * E₁) i j
      rw [h0]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have h2 : ctrl0Gate E₀ E₁ ((qubitSplitEquiv 1 n).symm (⟨0, ha₀⟩, l))
          ((qubitSplitEquiv 1 n).symm (⟨1, hb₀⟩, j)) = 0 :=
        ctrl0Gate_apply_zero_one E₀ E₁ l j
      rw [h2, mul_zero]
    · omega
    · rw [Fintype.sum_eq_single ⟨1, ha₀⟩ (fun c hc ↦ Finset.sum_eq_zero fun l _ ↦ by
        rcases c with ⟨_ | _ | c, hc'⟩
        · have h0 : ctrl0Gate D₀ D₁ ((qubitSplitEquiv 1 n).symm (⟨1, ha₀⟩, i))
              ((qubitSplitEquiv 1 n).symm (⟨0, hc'⟩, l)) = 0 := ctrl0Gate_apply_one_zero D₀ D₁ i l
          rw [h0, zero_mul]
        · exact absurd rfl hc
        · omega)]
      have h0 : ctrl0Gate (D₀ * E₀) (D₁ * E₁) ((qubitSplitEquiv 1 n).symm (⟨1, ha₀⟩, i))
          ((qubitSplitEquiv 1 n).symm (⟨0, hb₀⟩, j)) = 0 :=
        ctrl0Gate_apply_one_zero (D₀ * E₀) (D₁ * E₁) i j
      rw [h0]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have h2 : ctrl0Gate E₀ E₁ ((qubitSplitEquiv 1 n).symm (⟨1, ha₀⟩, l))
          ((qubitSplitEquiv 1 n).symm (⟨0, hb₀⟩, j)) = 0 :=
        ctrl0Gate_apply_one_zero E₀ E₁ l j
      rw [h2, mul_zero]
    · rw [Fintype.sum_eq_single ⟨1, ha₀⟩ (fun c hc ↦ Finset.sum_eq_zero fun l _ ↦ by
        rcases c with ⟨_ | _ | c, hc'⟩
        · have h0 : ctrl0Gate D₀ D₁ ((qubitSplitEquiv 1 n).symm (⟨1, ha₀⟩, i))
              ((qubitSplitEquiv 1 n).symm (⟨0, hc'⟩, l)) = 0 := ctrl0Gate_apply_one_zero D₀ D₁ i l
          rw [h0, zero_mul]
        · exact absurd rfl hc
        · omega)]
      have h0 : ctrl0Gate (D₀ * E₀) (D₁ * E₁) ((qubitSplitEquiv 1 n).symm (⟨1, ha₀⟩, i))
          ((qubitSplitEquiv 1 n).symm (⟨1, hb₀⟩, j)) = (D₁ * E₁) i j :=
        ctrl0Gate_apply_one_one (D₀ * E₀) (D₁ * E₁) i j
      rw [h0, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have h1 : ctrl0Gate D₀ D₁ ((qubitSplitEquiv 1 n).symm (⟨1, ha₀⟩, i))
          ((qubitSplitEquiv 1 n).symm (⟨1, ha₀⟩, l)) = D₁ i l :=
        ctrl0Gate_apply_one_one D₀ D₁ i l
      have h2 : ctrl0Gate E₀ E₁ ((qubitSplitEquiv 1 n).symm (⟨1, ha₀⟩, l))
          ((qubitSplitEquiv 1 n).symm (⟨1, hb₀⟩, j)) = E₁ l j :=
        ctrl0Gate_apply_one_one E₀ E₁ l j
      rw [h1, h2]
    · omega
    · omega
    · omega
    · omega
  have hconj :
      cnotAllTargets n *
        qubitKron (lift1Qubit (phaseGateMat θ)) (diagPhaseUnitMat n ω 0) *
        cnotAllTargets n =
      ctrl0Gate (diagPhaseUnitMat n ω 0) (diagPhaseUnitMat n (-ω) 0) := by
    have hcomm :
        cnotAllTargets n *
            qubitKron (lift1Qubit (phaseGateMat θ)) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) =
          qubitKron (lift1Qubit (phaseGateMat θ)) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) *
            cnotAllTargets n := by
      rw [hp_kron, cnotAllTargets_def, ctrl1Gate_def, hctrl_mul, hctrl_mul]
      simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
    calc
      cnotAllTargets n *
          qubitKron (lift1Qubit (phaseGateMat θ)) (diagPhaseUnitMat n ω 0) *
          cnotAllTargets n
        = (cnotAllTargets n *
            qubitKron (lift1Qubit (phaseGateMat θ)) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) *
          qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (diagPhaseUnitMat n ω 0) *
          cnotAllTargets n := by
          rw [hsplit, ← Matrix.mul_assoc]
      _ = qubitKron (lift1Qubit (phaseGateMat θ)) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) *
            (cnotAllTargets n *
              qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (diagPhaseUnitMat n ω 0) *
              cnotAllTargets n) := by
          rw [hcomm]
          simp only [Matrix.mul_assoc]
      _ = ctrl0Gate 1 (Complex.exp (Complex.I * (θ : ℂ)) • 1) *
            ctrl0Gate (diagPhaseUnitMat n ω 0)
              (Complex.exp (Complex.I * ((((2 ^ n - 1 : ℕ) : ℝ) * ω : ℝ) : ℂ)) •
                diagPhaseUnitMat n (-ω) 0) := by
          rw [hp_kron, cnotAllTargets_conj_diagPhaseUnitMat]
      _ = ctrl0Gate (diagPhaseUnitMat n ω 0) (diagPhaseUnitMat n (-ω) 0) := by
          rw [hctrl_mul, one_mul, smul_mul_assoc, one_mul, smul_smul, ← Complex.exp_add]
          have hexp :
              Complex.I * (θ : ℂ) +
                Complex.I * ((((2 ^ n - 1 : ℕ) : ℝ) * ω : ℝ) : ℂ) = 0 := by
            simp only [θ]
            push_cast
            ring
          rw [hexp, Complex.exp_zero, one_smul]
  have hmid :
      repairedAltCosCircuit n ω =
        qubitKron (lift1Qubit hadamardMat) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) *
          ctrl0Gate (diagPhaseUnitMat n ω 0) (diagPhaseUnitMat n (-ω) 0) *
          qubitKron (lift1Qubit hadamardMat) (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
    unfold repairedAltCosCircuit
    calc
      qubitKron (lift1Qubit hadamardMat) 1 * cnotAllTargets n *
          qubitKron (lift1Qubit (phaseGateMat (-(((2 ^ n - 1 : ℕ) : ℝ) * ω))))
            (diagPhaseUnitMat n ω 0) *
          cnotAllTargets n * qubitKron (lift1Qubit hadamardMat) 1
        = qubitKron (lift1Qubit hadamardMat) 1 *
            (cnotAllTargets n *
              qubitKron (lift1Qubit (phaseGateMat (-(((2 ^ n - 1 : ℕ) : ℝ) * ω))))
                (diagPhaseUnitMat n ω 0) *
              cnotAllTargets n) *
            qubitKron (lift1Qubit hadamardMat) 1 := by
          simp only [Matrix.mul_assoc]
      _ = qubitKron (lift1Qubit hadamardMat) 1 *
            ctrl0Gate (diagPhaseUnitMat n ω 0) (diagPhaseUnitMat n (-ω) 0) *
            qubitKron (lift1Qubit hadamardMat) 1 := by
          rw [hconj]
  have hM : ∀ (a b : Fin (2 ^ 1)) (i j : Fin (2 ^ n)),
      ctrl0Gate (diagPhaseUnitMat n ω 0) (diagPhaseUnitMat n (-ω) 0)
          ((qubitSplitEquiv 1 n).symm (a, i)) ((qubitSplitEquiv 1 n).symm (b, j)) =
        if a = b then
          (if a = 0 then diagPhaseUnitMat n ω 0 i j else diagPhaseUnitMat n (-ω) 0 i j)
        else 0 := by
    intro a b i j
    rcases a with ⟨_ | _ | a, ha⟩ <;> rcases b with ⟨_ | _ | b, hb⟩
    · exact ctrl0Gate_apply_zero_zero _ _ i j
    · exact ctrl0Gate_apply_zero_one _ _ i j
    · omega
    · exact ctrl0Gate_apply_one_zero _ _ i j
    · exact ctrl0Gate_apply_one_one _ _ i j
    · omega
    · omega
    · omega
    · omega
  rw [cosDiagMatC_eq_half_add_diagPhaseUnitMat n ω 0]
  ext i j
  rw [topLeftBlock_apply, hmid]
  erw [hadamard_sandwich_block n _ _ _ hM 0 0 i j]
  simp [Matrix.smul_apply, Matrix.add_apply]

/-! ### 2. Concrete compiling counterexamples for the source notes -/

/-- **Counterexample Witness for Erratum 1 (`fig:circuit_new`, `main.tex` lines 199–216)**:
For $n = 1$ qubit and $\omega = \pi / 2$, the circuit of Figure `fig:circuit_new` produces
top-left $(0, 0)$ entry $\frac{1 + \mathrm{i}}{2}$ instead of $C(\pi/2)_{0,0} = \cos(0) = 1$. -/
theorem erratum1_altCosCircuit_counterexample :
    topLeftBlock 1 1 (altCosCircuit 1 (Real.pi / 2)) 0 0 ≠
      cosDiagMatC 1 (Real.pi / 2) 0 0 0 := by
  rw [topLeftBlock_altCosCircuit]
  simp only [Matrix.diagonal_apply, ↓reduceIte, Fin.val_zero, Nat.cast_zero, sub_zero,
    cosDiagMatC_apply, zero_mul, add_zero, Real.cos_zero, Complex.ofReal_one]
  norm_num
  rw [mul_comm Complex.I, Complex.exp_pi_div_two_mul_I]
  intro h
  have him := congr_arg Complex.im h
  norm_num at him

/-- Stronger block-encoding disproof for Figure `fig:circuit_new`: for every scaling factor
$\alpha \in \mathbb{R}$, `altCosCircuit 1 (Real.pi / 2)` fails to be an $(\alpha, 1)$-block
encoding of `cosDiagMatC 1 (Real.pi / 2) 0`, because its $(0, 0)$ top-left entry has non-zero
imaginary part $1 / 2$ while $\alpha^{-1} C(\pi/2)_{0,0}$ is real. -/
theorem not_isBlockEncoding_altCosCircuit_witness (α : ℝ) :
    ¬ IsBlockEncoding 1 1 α (cosDiagMatC 1 (Real.pi / 2) 0) (altCosCircuit 1 (Real.pi / 2)) := by
  rw [isBlockEncoding_iff]
  rintro ⟨_, _, htop⟩
  have hij := congr_fun (congr_fun htop 0) 0
  rw [topLeftBlock_altCosCircuit] at hij
  simp only [Matrix.diagonal_apply, ↓reduceIte, Fin.val_zero, Nat.cast_zero, sub_zero,
    cosDiagMatC_apply, zero_mul, add_zero, Real.cos_zero, Complex.ofReal_one,
    Matrix.smul_apply, smul_eq_mul, mul_one] at hij
  norm_num at hij
  rw [mul_comm Complex.I, Complex.exp_pi_div_two_mul_I] at hij
  have him := congr_arg Complex.im hij
  norm_num at him

/-- The right-multiplied LCU formula written in Equation (35) (`main.tex` lines 508–510) with
the discretization coefficients of `eq:matrixdiscperc`. -/
noncomputable def rightMultAdrVelocityLcu (n : ℕ) (L D a ω dt : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  let dx := domainGridStep n L
  ((dt * ω : ℝ) : ℂ) • cosDiagMatC n (ω * dx) 0 +
  ((dt * D / dx ^ 2 : ℝ) : ℂ) • leftShiftMatC n +
  ((dt / (2 * dx) : ℝ) : ℂ) • (leftShiftMatC n * sinDiagMatC n (ω * dx) 0) +
  ((dt * D / dx ^ 2 : ℝ) : ℂ) • rightShiftMatC n +
  ((-(dt / (2 * dx)) : ℝ) : ℂ) • (rightShiftMatC n * sinDiagMatC n (ω * dx) 0) +
  ((1 - dt * (2 * D / dx ^ 2 + a) : ℝ) : ℂ) • 1

/-- **Counterexample Witness for Erratum 2 (Equation (35), `main.tex` lines 508–510)**:
For $n = 2$ ($N = 4$), $L = 1$, $D = 1$, $a = 1$, $\omega = \pi / 2$, and $\Delta t = 1 / 16$,
the right-multiplied LCU expression `rightMultAdrVelocityLcu` differs from the forward Euler
discretization matrix `adrVelocityEulerMatC` (`eq:matrixdiscperc`) at entry $(0, 1)$, because
$(R S(\omega \Delta x))_{0,1} = \sin(\pi / 8) > 0$ whereas row $0$ of `eq:matrixdiscperc`
requires $\sin(0 \cdot \omega \Delta x) = 0$. -/
theorem erratum2_rightMult_lcu_counterexample :
    rightMultAdrVelocityLcu 2 1 1 1 (Real.pi / 2) (1 / 16) 0 1 ≠
      adrVelocityEulerMatC 2 1 1 1 (Real.pi / 2) (1 / 16) 0 1 := by
  have hRS :
      (rightShiftMatC 2 * sinDiagMatC 2 (Real.pi / 2 * domainGridStep 2 1) 0) 0 1 =
        (Real.sin (Real.pi / 8) : ℂ) := by
    simp only [Matrix.mul_apply, rightShiftMatC_apply, sinDiagMatC_apply]
    rw [Finset.sum_eq_single (1 : Fin (2 ^ 2))
      (fun k _ hk ↦ by simp [hk])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    have h01 : (1 : Fin (2 ^ 2)) = (0 : Fin (2 ^ 2)) + 1 := by decide
    rw [← h01]
    simp only [↓reduceIte, one_mul, Fin.val_one, Nat.cast_one, add_zero]
    have hang : Real.pi / 2 * domainGridStep 2 1 = Real.pi / 8 := by
      rw [domainGridStep_def]
      norm_num
      ring
    rw [hang]
  have hLS :
      (leftShiftMatC 2 * sinDiagMatC 2 (Real.pi / 2 * domainGridStep 2 1) 0) 0 1 = 0 := by
    simp only [Matrix.mul_apply, leftShiftMatC_apply, sinDiagMatC_apply]
    rw [Finset.sum_eq_single (1 : Fin (2 ^ 2))
      (fun k _ hk ↦ by simp [hk])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp
  have h0_ne_1 : (0 : Fin (2 ^ 2)) ≠ 1 := by decide
  have h1_eq_01 : (1 : Fin (2 ^ 2)) = (0 : Fin (2 ^ 2)) + 1 := by decide
  have h0_ne_11 : (0 : Fin (2 ^ 2)) ≠ (1 : Fin (2 ^ 2)) + 1 := by decide
  have hLHS :
      rightMultAdrVelocityLcu 2 1 1 1 (Real.pi / 2) (1 / 16) 0 1 =
        (((1 / 16 : ℝ) * (1 / (domainGridStep 2 1) ^ 2) : ℝ) : ℂ) +
          ((-(1 / 16 / (2 * domainGridStep 2 1)) : ℝ) : ℂ) * (Real.sin (Real.pi / 8) : ℂ) := by
    simp only [rightMultAdrVelocityLcu, Matrix.add_apply, Matrix.smul_apply, cosDiagMatC_apply,
      leftShiftMatC_apply, rightShiftMatC_apply, Matrix.one_apply, h0_ne_1, h0_ne_11,
      hRS, hLS, ↓reduceIte, smul_eq_mul]
    rw [← h1_eq_01]
    simp only [↓reduceIte]
    push_cast
    ring
  have hRHS :
      adrVelocityEulerMatC 2 1 1 1 (Real.pi / 2) (1 / 16) 0 1 =
        (((1 / 16 : ℝ) * (1 / (domainGridStep 2 1) ^ 2) : ℝ) : ℂ) := by
    simp only [adrVelocityEulerMatC_def, adrVelocityEulerMat_def, Matrix.map_apply,
      Matrix.of_apply, h0_ne_1, ↓reduceIte, Fin.val_zero, Nat.cast_zero, zero_mul, Real.sin_zero]
    rw [← h1_eq_01]
    simp only [↓reduceIte]
    push_cast
    ring
  rw [hLHS, hRHS]
  intro h
  have hre := congr_arg Complex.re h
  rw [domainGridStep_def] at hre
  norm_num at hre
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Universally quantified disproof of the right-multiplied LCU form in Equation (35)
(`main.tex` lines 508–511): for *every* choice of real coefficients
$\alpha_0, \alpha_1, \alpha_2, \alpha_3, \alpha_4, \alpha_5 \in \mathbb{R}$, the right-multiplied
linear combination $\alpha_0 C(\omega\Delta x) + \alpha_1 L + \alpha_2 L S(\omega\Delta x) +
\alpha_3 R + \alpha_4 (-R S(\omega\Delta x)) + \alpha_5 (-I)$ fails to equal the forward-Euler
discretization matrix `adrVelocityEulerMatC` at $(n, L, D, a, \omega, \Delta t) =
(2, 1, 1, 1, 2\pi, 1/16)$ (since $(R S(\omega\Delta x))_{1,2} = 1$ whereas
$(R S(\omega\Delta x))_{3,0} = 0$, forcing $\alpha_3 - \alpha_4 = \alpha_3$ despite distinct
$(1,2)$ and $(3,0)$ matrix entries). -/
theorem forall_rightMultAdrVelocityLcu_ne (α₀ α₁ α₂ α₃ α₄ α₅ : ℝ) :
    let dx := domainGridStep 2 1
    let ω : ℝ := 2 * Real.pi
    (α₀ : ℂ) • cosDiagMatC 2 (ω * dx) 0 +
      (α₁ : ℂ) • leftShiftMatC 2 +
      (α₂ : ℂ) • (leftShiftMatC 2 * sinDiagMatC 2 (ω * dx) 0) +
      (α₃ : ℂ) • rightShiftMatC 2 +
      (α₄ : ℂ) • (-(rightShiftMatC 2 * sinDiagMatC 2 (ω * dx) 0)) +
      (α₅ : ℂ) • (-1) ≠
      adrVelocityEulerMatC 2 1 1 1 ω (1 / 16) := by
  intro dx ω h
  have hang : ω * dx = Real.pi / 2 := by
    dsimp only [ω, dx]
    rw [domainGridStep_def]
    norm_num
    ring
  have hRS01 : (rightShiftMatC 2 * sinDiagMatC 2 (ω * dx) 0) 0 1 = 1 := by
    simp only [Matrix.mul_apply, rightShiftMatC_apply, sinDiagMatC_apply]
    rw [Finset.sum_eq_single (1 : Fin (2 ^ 2))
      (fun k _ hk ↦ by simp [hk])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    have h01 : (1 : Fin (2 ^ 2)) = (0 : Fin (2 ^ 2)) + 1 := by decide
    rw [← h01]
    simp only [↓reduceIte, one_mul, Fin.val_one, Nat.cast_one, add_zero, hang, Real.sin_pi_div_two,
      Complex.ofReal_one]
  have hRS30 : (rightShiftMatC 2 * sinDiagMatC 2 (ω * dx) 0) 3 0 = 0 := by
    simp only [Matrix.mul_apply, rightShiftMatC_apply, sinDiagMatC_apply]
    rw [Finset.sum_eq_single (0 : Fin (2 ^ 2))
      (fun k _ hk ↦ by simp [hk])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp
  have hLS01 : (leftShiftMatC 2 * sinDiagMatC 2 (ω * dx) 0) 0 1 = 0 := by
    simp only [Matrix.mul_apply, leftShiftMatC_apply, sinDiagMatC_apply]
    rw [Finset.sum_eq_single (1 : Fin (2 ^ 2))
      (fun k _ hk ↦ by simp [hk])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp
  have hLS30 : (leftShiftMatC 2 * sinDiagMatC 2 (ω * dx) 0) 3 0 = 0 := by
    simp only [Matrix.mul_apply, leftShiftMatC_apply, sinDiagMatC_apply]
    rw [Finset.sum_eq_single (0 : Fin (2 ^ 2))
      (fun k _ hk ↦ by simp [hk])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp
  have h01 : (0 : Fin (2 ^ 2)) ≠ 1 ∧ (1 : Fin (2 ^ 2)) = 0 + 1 := by decide
  have h30 : (3 : Fin (2 ^ 2)) ≠ 0 ∧ (0 : Fin (2 ^ 2)) = 3 + 1 := by decide
  have e01 := congr_arg Complex.re (congr_fun (congr_fun h 0) 1)
  have e30 := congr_arg Complex.re (congr_fun (congr_fun h 3) 0)
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, cosDiagMatC_apply,
    leftShiftMatC_apply, rightShiftMatC_apply, Matrix.one_apply, h01.1, ← h01.2,
    h30.1, ← h30.2, ↓reduceIte, smul_eq_mul,
    adrVelocityEulerMatC_def, adrVelocityEulerMat_def, Matrix.map_apply, Matrix.of_apply,
    Fin.val_zero, Nat.cast_zero, zero_mul, Real.sin_zero] at e01 e30
  have hRS12 : (rightShiftMatC 2 * sinDiagMatC 2 (ω * dx) 0) 1 2 = 0 := by
    simp only [Matrix.mul_apply, rightShiftMatC_apply, sinDiagMatC_apply]
    rw [Finset.sum_eq_single (2 : Fin (2 ^ 2))
      (fun k _ hk ↦ by simp [hk])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    have h12 : (2 : Fin (2 ^ 2)) = (1 : Fin (2 ^ 2)) + 1 := by decide
    rw [← h12]
    simp only [↓reduceIte, one_mul, Fin.val_two, Nat.cast_ofNat, add_zero, hang]
    rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.sin_pi, Complex.ofReal_zero]
  have hLS12 : (leftShiftMatC 2 * sinDiagMatC 2 (ω * dx) 0) 1 2 = 0 := by
    simp only [Matrix.mul_apply, leftShiftMatC_apply, sinDiagMatC_apply]
    rw [Finset.sum_eq_single (2 : Fin (2 ^ 2))
      (fun k _ hk ↦ by simp [hk])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp
  have h12 : (1 : Fin (2 ^ 2)) ≠ 2 ∧ (2 : Fin (2 ^ 2)) = 1 + 1 := by decide
  have e12 := congr_arg Complex.re (congr_fun (congr_fun h 1) 2)
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, cosDiagMatC_apply,
    leftShiftMatC_apply, rightShiftMatC_apply, Matrix.one_apply, h12.1, ← h12.2,
    ↓reduceIte, smul_eq_mul, adrVelocityEulerMatC_def, adrVelocityEulerMat_def,
    Matrix.map_apply, Matrix.of_apply, Fin.val_one, Nat.cast_one, one_mul] at e12
  rw [hRS12, hLS12, hang, Real.sin_pi_div_two] at e12
  have hval3 : ((3 : Fin (2 ^ 2)).val : ℝ) = 3 := by norm_num
  rw [hRS30, hLS30, hval3, hang] at e30
  have hsin3 : Real.sin (3 * (Real.pi / 2)) = -1 := by
    rw [show (3 : ℝ) * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring, Real.sin_add_pi_div_two,
      Real.cos_pi]
  rw [hsin3] at e30
  norm_num [domainGridStep_def] at e12 e30
  linarith

/-- **Counterexample Witness for Note 3 (Effective-Reaction Sign in `eq:matrixdiscperc`,
`main.tex` lines 490–506)**:
At $(n, L, D, a, \omega) = (2, 1, 1, 1, 1)$ and grid index $0$ ($x_0 = 0$), the matrix written in
`eq:matrixdiscperc` (`adrVelocityWrittenMat`) has diagonal entry $-2/\Delta x^2 - 1 + 1 = -32$,
disagreeing with the centered finite-difference PDE discretization of
$D u'' - \partial_x(\sin(\omega x) u) - a u$ (`adrVelocityMat`, diagonal entry $-34$) and with
`NumericalAnalysis.centeredFunDiffOp` on the constant $1$-periodic state $u \equiv 1$. -/
theorem erratum3_adrVelocityWrittenMat_ne_pde_discretization :
    adrVelocityWrittenMat 2 1 1 1 1 0 0 ≠ adrVelocityMat 2 1 1 1 1 0 0 ∧
      (adrVelocityWrittenMat 2 1 1 1 1 *ᵥ (fun _ ↦ (1 : ℝ))) 0 ≠
        (adrVelocityMat 2 1 1 1 1 *ᵥ (fun _ ↦ (1 : ℝ))) 0 := by
  have hdiag : adrVelocityWrittenMat 2 1 1 1 1 0 0 ≠ adrVelocityMat 2 1 1 1 1 0 0 := by
    simp only [adrVelocityWrittenMat_def, adrVelocityMat_def, Matrix.of_apply, ↓reduceIte,
      Fin.val_zero, Nat.cast_zero, zero_mul, Real.cos_zero, domainGridStep_def]
    norm_num
  have hmul :
      (adrVelocityWrittenMat 2 1 1 1 1 *ᵥ (fun _ ↦ (1 : ℝ))) 0 ≠
        (adrVelocityMat 2 1 1 1 1 *ᵥ (fun _ ↦ (1 : ℝ))) 0 := by
    simp only [Matrix.mulVec, dotProduct, mul_one, adrVelocityWrittenMat_def, adrVelocityMat_def,
      Matrix.of_apply, Fin.val_zero, Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero,
      domainGridStep_def]
    intro h
    have hsub :
        (∑ x : Fin (2 ^ 2),
          ((if (0 : Fin (2 ^ 2)) = x then -(2 / (1 / ((2 ^ 2 : ℕ) : ℝ)) ^ 2) - 1 + 1
            else if x = 0 + 1 then
              1 / (1 / ((2 ^ 2 : ℕ) : ℝ)) ^ 2 - 0 / (2 * (1 / ((2 ^ 2 : ℕ) : ℝ)))
            else if (0 : Fin (2 ^ 2)) = x + 1 then
              1 / (1 / ((2 ^ 2 : ℕ) : ℝ)) ^ 2 + 0 / (2 * (1 / ((2 ^ 2 : ℕ) : ℝ)))
            else 0) -
           (if (0 : Fin (2 ^ 2)) = x then -(2 / (1 / ((2 ^ 2 : ℕ) : ℝ)) ^ 2) - 1 - 1
            else if x = 0 + 1 then
              1 / (1 / ((2 ^ 2 : ℕ) : ℝ)) ^ 2 - 0 / (2 * (1 / ((2 ^ 2 : ℕ) : ℝ)))
            else if (0 : Fin (2 ^ 2)) = x + 1 then
              1 / (1 / ((2 ^ 2 : ℕ) : ℝ)) ^ 2 + 0 / (2 * (1 / ((2 ^ 2 : ℕ) : ℝ)))
            else 0))) = 0 := by
      rw [Finset.sum_sub_distrib, h, sub_self]
    rw [Finset.sum_eq_single (0 : Fin (2 ^ 2))
      (fun k _ hk ↦ by simp [hk.symm])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)] at hsub
    norm_num at hsub
  exact ⟨hdiag, hmul⟩

/-- **Counterexample Witness for Note 3 (Forward-Euler $I + \Delta t M$ Scaling in
`eq:matrixdiscperc`, `main.tex` lines 492–506)**:
For $(n, L, D, a, \omega, \Delta t) = (2, 1, 1, 1, 1, 1 / 16)$ at entry $(0, 0)$, the unscaled
matrix written literally in `eq:matrixdiscperc` (`adrVelocityWrittenMat`, entry $-32$) disagrees
with both the PDE-consistent forward-Euler operator `adrVelocityExactEulerMat`
($I + \Delta t M$, entry $-9/8$) and the forward-Euler operator `adrVelocityEulerMat`
($I + \Delta t M_{\mathrm{written}}$, entry $-1$). -/
theorem erratum3_adrVelocityWrittenMat_ne_exactEuler :
    adrVelocityWrittenMat 2 1 1 1 1 0 0 ≠
      adrVelocityExactEulerMat 2 1 1 1 1 (1 / 16) 0 0 ∧
    adrVelocityWrittenMat 2 1 1 1 1 0 0 ≠
      adrVelocityEulerMat 2 1 1 1 1 (1 / 16) 0 0 := by
  have h1 :
      adrVelocityWrittenMat 2 1 1 1 1 0 0 ≠
        adrVelocityExactEulerMat 2 1 1 1 1 (1 / 16) 0 0 := by
    simp only [adrVelocityWrittenMat_def, adrVelocityExactEulerMat_def, adrVelocityMat_def,
      Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, ↓reduceIte,
      Fin.val_zero, Nat.cast_zero, zero_mul, Real.cos_zero, smul_eq_mul, domainGridStep_def]
    norm_num
  have h2 :
      adrVelocityWrittenMat 2 1 1 1 1 0 0 ≠
        adrVelocityEulerMat 2 1 1 1 1 (1 / 16) 0 0 := by
    simp only [adrVelocityWrittenMat_def, adrVelocityEulerMat_def, Matrix.of_apply, ↓reduceIte,
      Fin.val_zero, Nat.cast_zero, zero_mul, Real.cos_zero, domainGridStep_def]
    norm_num
  exact ⟨h1, h2⟩

/-- **Counterexample Witness for Note 3 (Forward-Euler Effective-Reaction Sign Discrepancy)**:
For $(n, L, D, a, \omega, \Delta t) = (2, 1, 1, 1, 1, 1 / 16)$ at entry $(0, 0)$, the forward-Euler
operator `adrVelocityEulerMat` ($I + \Delta t M_{\mathrm{written}}$, entry $-1$) differs from the
PDE-consistent forward-Euler operator `adrVelocityExactEulerMat` ($I +
  \Delta t M$, entry $-9/8$). -/
theorem erratum3_adrVelocityEulerMat_ne_exactEuler :
    adrVelocityEulerMat 2 1 1 1 1 (1 / 16) 0 0 ≠
      adrVelocityExactEulerMat 2 1 1 1 1 (1 / 16) 0 0 := by
  simp only [adrVelocityEulerMat_def, adrVelocityExactEulerMat_def, adrVelocityMat_def,
    Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, ↓reduceIte,
    Fin.val_zero, Nat.cast_zero, zero_mul, Real.cos_zero, smul_eq_mul, domainGridStep_def]
  norm_num

end Papers.arxiv_2602_10589
