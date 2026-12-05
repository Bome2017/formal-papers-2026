module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "MaxCut for $\mathrm{MTP}_2$
   Covariances", arXiv:2609.10474, https://arxiv.org/abs/2609.10474. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.QAOA
public import Papers.arxiv_2609_10474.Mtp2
public import Papers.arxiv_2609_10474.Quantum

/-!
# From Quantum to Classical Covariances: MaxCut for $\mathrm{MTP}_2$ Laws

Formalization of Section 3 (`From quantum to classical covariances`) and the main theorems and
corollaries of Section 1 (`Main results`) of Gleb Smirnov,
*MaxCut for $\mathrm{MTP}_2$ Covariances* (`main.tex`,
lines 158–259 and 571–717):

1. **Square-root quantum state of a hypercube measure**: associating to any measure $\mu$ on
   $\mathrm{Fin}\,n \to \mathrm{Bool}$ its real-amplitude state
   $\psi_\mu = \sum_{x \in \{0, 1\}^n} \sqrt{\mu(\{x\})}\,|x\rangle$, proving unit normalization for
   probability measures and the exact equivalence between `IsPosLogSupermodular (mtp2SqrtState μ)`
   and `ProbabilityTheory.IsLogSupermodularMeasure μ`.
2. **Two-qubit covariance comparison**: for a $2 \times 2$ probability table $(a, b, c, d)$ with
   $b c \le a d$ (and for any measurable Boolean pair $(U, V)$ satisfying the $2 \times 2$
   $\mathrm{MTP}_2$ inequality), proving $0 \le \mathrm{Cov}(U, V) = a d - b c \le
   2(\sqrt{a d} - \sqrt{b c}) = -\langle Y_0 \circ Y_1 \rangle_\phi$.
3. **Entrywise quantum domination and weighted/unweighted MaxCut inequalities**: proving
   $C_{ij} \le L_{ij}$ entrywise for every $\mathrm{MTP}_2$ random vector $X$, deducing the
   weighted MaxCut inequality $\sum_{i < j} w_{ij} C_{ij} \le 2\,\mathrm{MaxCut}(G, w) - W$ for both
   $\mathrm{MTP}_2$ and signed $\mathrm{MTP}_2$ laws, and specializing to the unweighted complete
   graph $K_n$ to obtain $\sum_{i < j} C_{ij} \le 2 \lfloor n^2 / 4 \rfloor - \binom{n}{2} \le
   n / 2$.
4. **Concrete non-degenerate intended-domain witnesses**: explicit $3$-variable ferromagnetic
   ($\mathrm{MTP}_2$) and antiferromagnetic (signed $\mathrm{MTP}_2$, not $\mathrm{MTP}_2$)
   probability laws with strictly positive conditioned covariance $C_{01} = 1 / 4 > 0$.

## Main declarations

- **Square-root state of a hypercube law**:
  - `Papers.arxiv_2609_10474.mtp2SqrtState`, `Papers.arxiv_2609_10474.mtp2SqrtState_def`,
    `Papers.arxiv_2609_10474.mtp2SqrtState_apply`,
    `Papers.arxiv_2609_10474.bornProb_mtp2SqrtState`,
    `Papers.arxiv_2609_10474.isNormalizedState_mtp2SqrtState`,
    `Papers.arxiv_2609_10474.isPosLogSupermodular_mtp2SqrtState_iff`.
- **Two-qubit covariance comparison**:
  - `Papers.arxiv_2609_10474.twoQubitTableState`,
    `Papers.arxiv_2609_10474.twoQubitTableState_def`,
    `Papers.arxiv_2609_10474.neg_inner_pauliYOp_twoQubitTableState`,
    `Papers.arxiv_2609_10474.neg_expectationValue_pauliYOp_twoQubitTableState`,
    `Papers.arxiv_2609_10474.twoQubit_table_cov_le_pauliY`.
  - `Papers.arxiv_2609_10474.covariance_bitVal_eq_det`,
    `Papers.arxiv_2609_10474.mtp2SqrtState_pair_eq_twoQubitTableState`,
    `Papers.arxiv_2609_10474.twoQubit_covariance_le_pauliY`.
- **Entrywise quantum domination and MaxCut theorems**:
  - `Papers.arxiv_2609_10474.fullCondCovMatrix_le_pauliYCorrMatrix`.
  - `Papers.arxiv_2609_10474.weighted_maxCut_fullCondCovMatrix_of_hasMtp2Law`,
    `Papers.arxiv_2609_10474.weighted_maxCut_fullCondCovMatrix_of_hasMtp2Law_nonneg`,
    `Papers.arxiv_2609_10474.weighted_maxCut_fullCondCovMatrix_of_hasSignedMtp2Law`,
    `Papers.arxiv_2609_10474.weighted_maxCut_fullCondCovMatrix_of_hasSignedMtp2Law_nonneg`.
  - `Papers.arxiv_2609_10474.sum_fullCondCovMatrix_le_two_mul_floor_sub_choose_of_hasMtp2Law`,
* `Papers.arxiv_2609_10474.sum_fullCondCovMatrix_le_two_mul_floor_sub_choose_of_hasSignedMtp2Law`,
    `Papers.arxiv_2609_10474.sum_fullCondCovMatrix_le_half_of_hasMtp2Law`,
    `Papers.arxiv_2609_10474.sum_fullCondCovMatrix_le_half_of_hasSignedMtp2Law`.
- **Concrete non-degenerate witnesses**:
  - `Papers.arxiv_2609_10474.ferromagneticTripleMeasure`,
    `Papers.arxiv_2609_10474.ferromagneticTripleMeasure_def`,
    `Papers.arxiv_2609_10474.isProbabilityMeasure_ferromagneticTripleMeasure`,
    `Papers.arxiv_2609_10474.hasMtp2Law_ferromagneticTripleMeasure`,
    `Papers.arxiv_2609_10474.fullCondCovMatrix_ferromagneticTripleMeasure_zero_one`,
    `Papers.arxiv_2609_10474.fullCondCovMatrix_ferromagneticTripleMeasure_zero_one_pos`.
  - `Papers.arxiv_2609_10474.antiferromagneticTripleMeasure`,
    `Papers.arxiv_2609_10474.antiferromagneticTripleMeasure_def`,
    `Papers.arxiv_2609_10474.map_coordFlip_ferromagneticTripleMeasure`,
    `Papers.arxiv_2609_10474.isProbabilityMeasure_antiferromagneticTripleMeasure`,
    `Papers.arxiv_2609_10474.hasSignedMtp2Law_antiferromagneticTripleMeasure`,
    `Papers.arxiv_2609_10474.not_hasMtp2Law_antiferromagneticTripleMeasure`,
    `Papers.arxiv_2609_10474.fullCondCovMatrix_antiferromagneticTripleMeasure_zero_one`,
    `Papers.arxiv_2609_10474.fullCondCovMatrix_antiferromagneticTripleMeasure_zero_one_pos`.

## Source correspondence

- Section 3 (`\label{classical}`, `main.tex`, lines 572–595):
  square-root state $\psi = \sum_x \sqrt{\mu(x)}\,e_x$ and equivalence with positive
  log-supermodularity (`mtp2SqrtState`, `isNormalizedState_mtp2SqrtState`,
  `isPosLogSupermodular_mtp2SqrtState_iff`).
- Lemma 3.1 (`\label{2qubit}`, `main.tex`, lines 604–655):
  two-qubit covariance comparison $0 \le \mathrm{Cov}(U, V) = a d - b c \le
  -\langle \phi, (Y \otimes Y)\phi \rangle$ (`twoQubitTableState`,
  `neg_expectationValue_pauliYOp_twoQubitTableState`, `twoQubit_table_cov_le_pauliY`,
  `covariance_bitVal_eq_det`, `mtp2SqrtState_pair_eq_twoQubitTableState`,
  `twoQubit_covariance_le_pauliY`).
- Proof of Theorem 1.1 (`\label{thm:main}`, `main.tex`,
  lines 158–175 and 657–716): entrywise comparison $C_{ij} \le L_{ij}$
  (`fullCondCovMatrix_le_pauliYCorrMatrix`) and weighted MaxCut inequality
  (`weighted_maxCut_fullCondCovMatrix_of_hasMtp2Law`).
- Section 1 (`\label{intro}`, `main.tex`, lines 189–259):
  signed $\mathrm{MTP}_2$ extension (`weighted_maxCut_fullCondCovMatrix_of_hasSignedMtp2Law`) and
  unweighted complete-graph bound $\sum_{i < j} C_{ij} \le 2 \lfloor n^2 / 4 \rfloor - \binom{n}{2}
  \le n / 2$ (`\label{eq:average}`,
  `sum_fullCondCovMatrix_le_two_mul_floor_sub_choose_of_hasMtp2Law`,
  `sum_fullCondCovMatrix_le_two_mul_floor_sub_choose_of_hasSignedMtp2Law`,
  `sum_fullCondCovMatrix_le_half_of_hasMtp2Law`,
  `sum_fullCondCovMatrix_le_half_of_hasSignedMtp2Law`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2609_10474

/-! ### 1. Square-Root State of a Hypercube Law -/

section SqrtState

/-- Square-root $n$-qubit state $\psi_\mu = \sum_{x \in \{0, 1\}^n} \sqrt{\mu(\{x\})}\,|x\rangle$
associated to a measure $\mu$ on $\mathrm{Fin}\,n \to \mathrm{Bool}$. -/
def mtp2SqrtState {n : ℕ} (μ : MeasureTheory.Measure (Fin n → Bool)) :
    QuantumInformation.QubitSpace n :=
  QuantumInformation.sqrtState (fun x ↦ μ.real {x})

/-- Explicit `sqrtState` formula for `mtp2SqrtState`. -/
theorem mtp2SqrtState_def {n : ℕ} (μ : MeasureTheory.Measure (Fin n → Bool)) :
    mtp2SqrtState μ = QuantumInformation.sqrtState (fun x ↦ μ.real {x}) := by
  rfl

@[simp, grind =]
theorem mtp2SqrtState_apply {n : ℕ} (μ : MeasureTheory.Measure (Fin n → Bool))
    (x : Fin n → Bool) :
    (mtp2SqrtState μ).ofLp x = (Real.sqrt (μ.real {x}) : ℂ) := by
  rw [mtp2SqrtState_def, QuantumInformation.sqrtState_apply]

/-- The computational-basis Born probabilities of `mtp2SqrtState μ` recover the singleton masses
$x \mapsto \mu.\mathrm{real}\,\{x\}$. -/
theorem bornProb_mtp2SqrtState {n : ℕ} (μ : MeasureTheory.Measure (Fin n → Bool)) :
    QuantumInformation.bornProb (mtp2SqrtState μ) = fun x ↦ μ.real {x} := by
  rw [mtp2SqrtState_def]
  exact QuantumInformation.bornProb_sqrtState fun _ ↦ MeasureTheory.measureReal_nonneg

/-- For any probability measure $\mu$ on $\mathrm{Fin}\,n \to \mathrm{Bool}$, its square-root state
`mtp2SqrtState μ` has unit norm. -/
theorem isNormalizedState_mtp2SqrtState {n : ℕ}
    (μ : MeasureTheory.Measure (Fin n → Bool)) [MeasureTheory.IsProbabilityMeasure μ] :
    QuantumInformation.IsNormalizedState (mtp2SqrtState μ) := by
  rw [mtp2SqrtState_def]
  refine QuantumInformation.isNormalizedState_sqrtState_of_isProbDist ?_
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun _ ↦ MeasureTheory.measureReal_nonneg, ?_⟩
  have hint := MeasureTheory.integral_fintype (μ := μ) (f := fun _ ↦ (1 : ℝ))
    MeasureTheory.Integrable.of_finite
  simp only [MeasureTheory.integral_const, MeasureTheory.probReal_univ, smul_eq_mul, mul_one]
    at hint
  exact hint.symm

/-- For any finite measure $\mu$ on $\mathrm{Fin}\,n \to \mathrm{Bool}$, its square-root state
`mtp2SqrtState μ` is positive log-supermodular if and only if $\mu$ is log-supermodular. -/
theorem isPosLogSupermodular_mtp2SqrtState_iff {n : ℕ}
    (μ : MeasureTheory.Measure (Fin n → Bool)) [MeasureTheory.IsFiniteMeasure μ] :
    IsPosLogSupermodular (mtp2SqrtState μ) ↔ ProbabilityTheory.IsLogSupermodularMeasure μ := by
  rw [isPosLogSupermodular_iff, ProbabilityTheory.isLogSupermodularMeasure_iff_measureReal]
  have hreal : ∀ x : Fin n → Bool,
      ((mtp2SqrtState μ).ofLp x).im = 0 ∧ 0 ≤ ((mtp2SqrtState μ).ofLp x).re := fun x ↦ by
    rw [mtp2SqrtState_apply, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, Real.sqrt_nonneg _⟩
  refine ⟨fun ⟨_, hlsm⟩ x y ↦ ?_, fun hμ ↦ ⟨hreal, fun x y ↦ ?_⟩⟩
  · have hxy := hlsm x y
    simp only [mtp2SqrtState_apply, Complex.ofReal_re] at hxy
    rw [← Real.sqrt_mul MeasureTheory.measureReal_nonneg,
      ← Real.sqrt_mul MeasureTheory.measureReal_nonneg] at hxy
    exact (Real.sqrt_le_sqrt_iff
      (mul_nonneg MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_nonneg)).mp hxy
  · simp only [mtp2SqrtState_apply, Complex.ofReal_re]
    rw [← Real.sqrt_mul MeasureTheory.measureReal_nonneg,
      ← Real.sqrt_mul MeasureTheory.measureReal_nonneg]
    exact Real.sqrt_le_sqrt (hμ x y)

end SqrtState

/-! ### 2. Two-Qubit Covariance Comparison -/

section TwoQubitComparison

/-- Two-qubit real-amplitude state
$\phi = \sqrt{a}\,|11\rangle + \sqrt{b}\,|10\rangle + \sqrt{c}\,|01\rangle + \sqrt{d}\,|00\rangle$
on `QubitSpace 2` (with `true` $= 1$ and `false` $= 0$). -/
def twoQubitTableState (a b c d : ℝ) : QuantumInformation.QubitSpace 2 :=
  (Real.sqrt a : ℂ) • QuantumInformation.ket ![true, true] +
    (Real.sqrt b : ℂ) • QuantumInformation.ket ![true, false] +
    (Real.sqrt c : ℂ) • QuantumInformation.ket ![false, true] +
    (Real.sqrt d : ℂ) • QuantumInformation.ket ![false, false]

/-- Explicit ket-expansion formula for `twoQubitTableState`. -/
theorem twoQubitTableState_def (a b c d : ℝ) :
    twoQubitTableState a b c d =
      (Real.sqrt a : ℂ) • QuantumInformation.ket ![true, true] +
        (Real.sqrt b : ℂ) • QuantumInformation.ket ![true, false] +
        (Real.sqrt c : ℂ) • QuantumInformation.ket ![false, true] +
        (Real.sqrt d : ℂ) • QuantumInformation.ket ![false, false] := by
  rfl

private lemma fin_two_ext_iff {α : Type*} {x y : Fin 2 → α} :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  rw [funext_iff, Fin.forall_fin_two]

private lemma twoQubitTableState_ofLp (a b c d : ℝ) (x : Fin 2 → Bool) :
    (twoQubitTableState a b c d).ofLp x =
      if x 0 then (if x 1 then (Real.sqrt a : ℂ) else (Real.sqrt b : ℂ))
      else (if x 1 then (Real.sqrt c : ℂ) else (Real.sqrt d : ℂ)) := by
  rw [twoQubitTableState_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, QuantumInformation.ket_apply, smul_eq_mul,
    fin_two_ext_iff, Matrix.cons_val_zero, Matrix.cons_val_one]
  cases x 0 <;> cases x 1 <;> simp

private lemma sum_fin_two_bool {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Bool) → M) :
    (∑ x : Fin 2 → Bool, f x) =
      f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false] := by
  let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun x ↦ (x 0, x 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun x ↦ by
        rw [fin_two_ext_iff]
        exact ⟨rfl, rfl⟩ }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk]
  abel

private lemma sqrt_mul_eq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt x * Real.sqrt y = Real.sqrt (x * y) := by
  refine ((Real.sqrt_eq_iff_eq_sq (mul_nonneg hx hy)
    (mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y))).mpr ?_).symm
  rw [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]

private lemma neg_inner_pauliYOp_twoQubitTableState_raw (a b c d : ℝ) :
    -⟪twoQubitTableState a b c d,
        QuantumInformation.pauliYOp 0
          (QuantumInformation.pauliYOp 1 (twoQubitTableState a b c d))⟫_ℂ =
      ((2 * (Real.sqrt a * Real.sqrt d - Real.sqrt b * Real.sqrt c) : ℝ) : ℂ) := by
  have h01 : QuantumInformation.bitFlip (0 : Fin 2) = fun x ↦ ![!x 0, x 1] := by
    funext x
    rw [fin_two_ext_iff]
    simp [QuantumInformation.bitFlip_eval]
  have h10 : QuantumInformation.bitFlip (1 : Fin 2) = fun x ↦ ![x 0, !x 1] := by
    funext x
    rw [fin_two_ext_iff]
    simp [QuantumInformation.bitFlip_eval]
  rw [PiLp.inner_apply, sum_fin_two_bool]
  simp only [QuantumInformation.pauliYOp_apply, h01, h10, twoQubitTableState_ofLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, QuantumInformation.bitSpin_true, QuantumInformation.bitSpin_false,
    ↓reduceIte]
  rw [Complex.ext_iff]
  simp only [RCLike.inner_apply, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  constructor <;> ring

/-- For nonnegative $a, b, c, d \ge 0$, the negative two-qubit Pauli-$Y$ inner product of
`twoQubitTableState a b c d` equals $2(\sqrt{a d} - \sqrt{b c})$. -/
theorem neg_inner_pauliYOp_twoQubitTableState {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    -⟪twoQubitTableState a b c d,
        QuantumInformation.pauliYOp 0
          (QuantumInformation.pauliYOp 1 (twoQubitTableState a b c d))⟫_ℂ =
      ((2 * (Real.sqrt (a * d) - Real.sqrt (b * c)) : ℝ) : ℂ) := by
  rw [neg_inner_pauliYOp_twoQubitTableState_raw, sqrt_mul_eq_of_nonneg ha hd,
    sqrt_mul_eq_of_nonneg hb hc]

/-- For nonnegative $a, b, c, d \ge 0$, the negative two-qubit Pauli-$Y$ expectation value of
`twoQubitTableState a b c d` equals $2(\sqrt{a d} - \sqrt{b c})$. -/
theorem neg_expectationValue_pauliYOp_twoQubitTableState {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    -QuantumInformation.expectationValue
        (QuantumInformation.pauliYOp 0 ∘ₗ QuantumInformation.pauliYOp 1)
        (twoQubitTableState a b c d) =
      2 * (Real.sqrt (a * d) - Real.sqrt (b * c)) := by
  have h := congrArg Complex.re (neg_inner_pauliYOp_twoQubitTableState ha hb hc hd)
  simpa only [Complex.neg_re, Complex.ofReal_re, QuantumInformation.expectationValue_apply,
    LinearMap.comp_apply] using h

/-- Algebraic two-qubit covariance bound: for any $2 \times 2$ probability table $a, b, c, d \ge 0$
with $a + b + c + d = 1$ and $b c \le a d$,
$0 \le a d - b c \le -\langle Y_0 \circ Y_1 \rangle_{\phi}$. -/
theorem twoQubit_table_cov_le_pauliY {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hsum : a + b + c + d = 1) (hlsm : b * c ≤ a * d) :
    0 ≤ a * d - b * c ∧
      a * d - b * c ≤
        -QuantumInformation.expectationValue
          (QuantumInformation.pauliYOp 0 ∘ₗ QuantumInformation.pauliYOp 1)
          (twoQubitTableState a b c d) := by
  refine ⟨sub_nonneg.mpr hlsm, ?_⟩
  rw [neg_expectationValue_pauliYOp_twoQubitTableState ha hb hc hd]
  have had_nn : 0 ≤ a * d := mul_nonneg ha hd
  have hbc_nn : 0 ≤ b * c := mul_nonneg hb hc
  have hdiff_nn : 0 ≤ Real.sqrt (a * d) - Real.sqrt (b * c) :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt hlsm)
  have hfactor :
      a * d - b * c =
        (Real.sqrt (a * d) - Real.sqrt (b * c)) * (Real.sqrt (a * d) + Real.sqrt (b * c)) := by
    calc
      a * d - b * c = Real.sqrt (a * d) ^ 2 - Real.sqrt (b * c) ^ 2 := by
        rw [Real.sq_sqrt had_nn, Real.sq_sqrt hbc_nn]
      _ = (Real.sqrt (a * d) - Real.sqrt (b * c)) *
            (Real.sqrt (a * d) + Real.sqrt (b * c)) := by ring
  have hsum_sqrt_le : Real.sqrt (a * d) + Real.sqrt (b * c) ≤ 2 := by
    have hamgm1 : 2 * Real.sqrt (a * d) ≤ a + d := by
      rw [← sqrt_mul_eq_of_nonneg ha hd]
      nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt d), Real.sq_sqrt ha, Real.sq_sqrt hd]
    have hamgm2 : 2 * Real.sqrt (b * c) ≤ b + c := by
      rw [← sqrt_mul_eq_of_nonneg hb hc]
      nlinarith [sq_nonneg (Real.sqrt b - Real.sqrt c), Real.sq_sqrt hb, Real.sq_sqrt hc]
    linarith
  rw [hfactor]
  nlinarith

/-- For any two measurable Boolean random variables $U, V : \Omega \to \mathrm{Bool}$ on a
probability space $(\Omega, \mu)$, $\mathrm{Cov}(U, V) = a d - b c$, where $a, b, c, d$ are the
four joint probabilities of $(1, 1), (1, 0), (0, 1), (0, 0)$. -/
theorem covariance_bitVal_eq_det {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {U V : Ω → Bool} (hU : Measurable U) (hV : Measurable V) :
    ProbabilityTheory.covariance (fun ω ↦ bitVal (U ω)) (fun ω ↦ bitVal (V ω)) μ =
      μ.real {ω | U ω = true ∧ V ω = true} * μ.real {ω | U ω = false ∧ V ω = false} -
        μ.real {ω | U ω = true ∧ V ω = false} * μ.real {ω | U ω = false ∧ V ω = true} := by
  have hm_pair : ∀ (b₁ b₂ : Bool), MeasurableSet {ω : Ω | U ω = b₁ ∧ V ω = b₂} := fun b₁ b₂ ↦
    (hU (measurableSet_singleton b₁)).inter (hV (measurableSet_singleton b₂))
  have hU_lp : MeasureTheory.MemLp (fun ω ↦ bitVal (U ω)) 2 μ := by
    refine MeasureTheory.MemLp.of_bound (measurable_bitVal.comp hU).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (bitVal_nonneg _)]
    exact bitVal_le_one _
  have hV_lp : MeasureTheory.MemLp (fun ω ↦ bitVal (V ω)) 2 μ := by
    refine MeasureTheory.MemLp.of_bound (measurable_bitVal.comp hV).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (bitVal_nonneg _)]
    exact bitVal_le_one _
  rw [ProbabilityTheory.covariance_eq_sub hU_lp hV_lp]
  have hint_UV :
      (∫ ω, (fun ω' ↦ bitVal (U ω') * bitVal (V ω')) ω ∂μ) =
        μ.real {ω | U ω = true ∧ V ω = true} := by
    have hind :
        (fun ω ↦ bitVal (U ω) * bitVal (V ω)) =
          {ω | U ω = true ∧ V ω = true}.indicator fun _ ↦ (1 : ℝ) := by
      funext ω
      cases hUo : U ω <;> cases hVo : V ω <;> simp [hUo, hVo]
    rw [hind, MeasureTheory.integral_indicator (hm_pair true true),
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  have hint_U :
      (∫ ω, bitVal (U ω) ∂μ) =
        μ.real {ω | U ω = true ∧ V ω = true} + μ.real {ω | U ω = true ∧ V ω = false} := by
    have hind : (fun ω ↦ bitVal (U ω)) = {ω | U ω = true}.indicator fun _ ↦ (1 : ℝ) := by
      funext ω
      cases hUo : U ω <;> simp [hUo]
    have hU_meas : MeasurableSet {ω : Ω | U ω = true} := hU (measurableSet_singleton true)
    have hunion :
        {ω : Ω | U ω = true} =
          {ω | U ω = true ∧ V ω = true} ∪ {ω | U ω = true ∧ V ω = false} := by
      ext ω
      cases hVo : V ω <;> simp [hVo]
    have hdisj :
        Disjoint {ω : Ω | U ω = true ∧ V ω = true} {ω | U ω = true ∧ V ω = false} :=
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by simp [h₁.2] at h₂
    rw [hind, MeasureTheory.integral_indicator hU_meas,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, hunion,
      MeasureTheory.measureReal_union hdisj (hm_pair true false)]
  have hint_V :
      (∫ ω, bitVal (V ω) ∂μ) =
        μ.real {ω | U ω = true ∧ V ω = true} + μ.real {ω | U ω = false ∧ V ω = true} := by
    have hind : (fun ω ↦ bitVal (V ω)) = {ω | V ω = true}.indicator fun _ ↦ (1 : ℝ) := by
      funext ω
      cases hVo : V ω <;> simp [hVo]
    have hV_meas : MeasurableSet {ω : Ω | V ω = true} := hV (measurableSet_singleton true)
    have hunion :
        {ω : Ω | V ω = true} =
          {ω | U ω = true ∧ V ω = true} ∪ {ω | U ω = false ∧ V ω = true} := by
      ext ω
      cases hUo : U ω <;> simp [hUo]
    have hdisj :
        Disjoint {ω : Ω | U ω = true ∧ V ω = true} {ω | U ω = false ∧ V ω = true} :=
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by simp [h₁.1] at h₂
    rw [hind, MeasureTheory.integral_indicator hV_meas,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, hunion,
      MeasureTheory.measureReal_union hdisj (hm_pair false true)]
  have htotal :
      μ.real {ω | U ω = true ∧ V ω = true} + μ.real {ω | U ω = true ∧ V ω = false} +
        μ.real {ω | U ω = false ∧ V ω = true} + μ.real {ω | U ω = false ∧ V ω = false} = 1 := by
    let S : Bool × Bool → Set Ω := fun p ↦ {ω | U ω = p.1 ∧ V ω = p.2}
    have huniv : (⋃ p : Bool × Bool, S p) = Set.univ := by
      ext ω
      simp [S]
    have hdisj : Pairwise (Function.onFun Disjoint S) := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hne
      refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne ?_
      exact Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.symm.trans h₂.2)
    have hsum := MeasureTheory.measureReal_iUnion_fintype (μ := μ) hdisj fun p ↦ hm_pair p.1 p.2
    rw [huniv, MeasureTheory.probReal_univ] at hsum
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, S] at hsum
    linarith
  change (∫ ω, bitVal (U ω) * bitVal (V ω) ∂μ) -
      (∫ ω, bitVal (U ω) ∂μ) * (∫ ω, bitVal (V ω) ∂μ) = _
  rw [hint_UV, hint_U, hint_V]
  linear_combination -μ.real {ω | U ω = true ∧ V ω = true} * htotal

private lemma measurable_pairBool {Ω : Type*} [MeasurableSpace Ω] {U V : Ω → Bool}
    (hU : Measurable U) (hV : Measurable V) :
    Measurable (fun ω ↦ ![U ω, V ω]) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  rcases k with ⟨_ | _ | k, hk⟩
  · exact hU
  · exact hV
  · omega

/-- The square-root state of the joint pushforward law of a measurable Boolean pair $(U, V)$
coincides with `twoQubitTableState` evaluated at the four joint probabilities of $(U, V)$. -/
theorem mtp2SqrtState_pair_eq_twoQubitTableState {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {U V : Ω → Bool} (hU : Measurable U) (hV : Measurable V) :
    mtp2SqrtState (μ.map (fun ω ↦ ![U ω, V ω])) =
      twoQubitTableState
        (μ.real {ω | U ω = true ∧ V ω = true})
        (μ.real {ω | U ω = true ∧ V ω = false})
        (μ.real {ω | U ω = false ∧ V ω = true})
        (μ.real {ω | U ω = false ∧ V ω = false}) := by
  ext x
  rw [mtp2SqrtState_apply, twoQubitTableState_ofLp,
    MeasureTheory.map_measureReal_apply (measurable_pairBool hU hV) (measurableSet_singleton x)]
  have hpre :
      (fun ω : Ω ↦ ![U ω, V ω]) ⁻¹' {x} = {ω | U ω = x 0 ∧ V ω = x 1} := by
    ext ω
    simp [fin_two_ext_iff]
  rw [hpre]
  cases x 0 <;> cases x 1 <;> rfl

/-- **Two-Qubit Classical-to-Quantum Covariance Inequality**: for any measurable Boolean random
variables $U, V : \Omega \to \mathrm{Bool}$ on a probability space $(\Omega, \mu)$ satisfying the
$2 \times 2$ $\mathrm{MTP}_2$ inequality $b c \le a d$,
$0 \le \mathrm{Cov}(U, V) \le -\langle Y_0 \circ Y_1 \rangle_{\psi_{(U, V)}}$. -/
theorem twoQubit_covariance_le_pauliY {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {U V : Ω → Bool} (hU : Measurable U) (hV : Measurable V)
    (hlsm :
      μ.real {ω | U ω = true ∧ V ω = false} * μ.real {ω | U ω = false ∧ V ω = true} ≤
        μ.real {ω | U ω = true ∧ V ω = true} * μ.real {ω | U ω = false ∧ V ω = false}) :
    0 ≤ ProbabilityTheory.covariance (fun ω ↦ bitVal (U ω)) (fun ω ↦ bitVal (V ω)) μ ∧
      ProbabilityTheory.covariance (fun ω ↦ bitVal (U ω)) (fun ω ↦ bitVal (V ω)) μ ≤
        -QuantumInformation.expectationValue
          (QuantumInformation.pauliYOp 0 ∘ₗ QuantumInformation.pauliYOp 1)
          (mtp2SqrtState (μ.map (fun ω ↦ ![U ω, V ω]))) := by
  have hm_pair : ∀ (b₁ b₂ : Bool), MeasurableSet {ω : Ω | U ω = b₁ ∧ V ω = b₂} := fun b₁ b₂ ↦
    (hU (measurableSet_singleton b₁)).inter (hV (measurableSet_singleton b₂))
  have htotal :
      μ.real {ω | U ω = true ∧ V ω = true} + μ.real {ω | U ω = true ∧ V ω = false} +
        μ.real {ω | U ω = false ∧ V ω = true} + μ.real {ω | U ω = false ∧ V ω = false} = 1 := by
    let S : Bool × Bool → Set Ω := fun p ↦ {ω | U ω = p.1 ∧ V ω = p.2}
    have huniv : (⋃ p : Bool × Bool, S p) = Set.univ := by
      ext ω
      simp [S]
    have hdisj : Pairwise (Function.onFun Disjoint S) := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hne
      refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne ?_
      exact Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.symm.trans h₂.2)
    have hsum := MeasureTheory.measureReal_iUnion_fintype (μ := μ) hdisj fun p ↦ hm_pair p.1 p.2
    rw [huniv, MeasureTheory.probReal_univ] at hsum
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, S] at hsum
    linarith
  rw [covariance_bitVal_eq_det hU hV, mtp2SqrtState_pair_eq_twoQubitTableState hU hV]
  exact twoQubit_table_cov_le_pauliY MeasureTheory.measureReal_nonneg
    MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_nonneg
    MeasureTheory.measureReal_nonneg htotal hlsm

end TwoQubitComparison

/-! ### 3. Entrywise Quantum Domination and Main Weighted / Unweighted MaxCut Inequalities -/

section MainInequality

private lemma fiberJointProb_compl_eq_singleton {n : ℕ}
    (ν : MeasureTheory.Measure (Fin n → Bool)) {i j : Fin n} (hij : i ≠ j)
    (z : ({i, j}ᶜ : Finset (Fin n)) → Bool) (a b : Bool) :
    fiberJointProb ν ({i, j}ᶜ) i j z a b = ν.real {facePoint i j z a b} := by
  rw [fiberJointProb_def]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, coordRestrict_def,
    restrict_compl_eq_iff_eq_facePoint hij]
  refine ⟨fun ⟨ha, hb, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rw [hx, ha, hb]
  · subst hx
    refine ⟨facePoint_apply_left i j z a b, facePoint_apply_right hij z a b, ?_⟩
    rw [facePoint_apply_left, facePoint_apply_right hij]

private lemma fiberMarginalProb_compl_eq_projProb {n : ℕ}
    (ν : MeasureTheory.Measure (Fin n → Bool)) [MeasureTheory.IsFiniteMeasure ν]
    {i j : Fin n} (hij : i ≠ j) (z : ({i, j}ᶜ : Finset (Fin n)) → Bool) :
    fiberMarginalProb ν ({i, j}ᶜ) z = projProb (basisFaceProj i j) (mtp2SqrtState ν) z := by
  have hnorm : ∀ x : Fin n → Bool, ‖(mtp2SqrtState ν).ofLp x‖ ^ 2 = ν.real {x} := fun x ↦ by
    rw [← QuantumInformation.bornProb_apply, bornProb_mtp2SqrtState]
  rw [fiberMarginalProb_eq_sum_four ν ({i, j}ᶜ) i j z,
    projProb_basisFaceProj_eq_sum_four hij z (mtp2SqrtState ν)]
  simp only [fiberJointProb_compl_eq_singleton ν hij, hnorm]

/-- **Entrywise Classical-to-Quantum Domination ($C_{ij} \le L_{ij}$)**: for any measurable Boolean
random vector $X : \Omega \to \mathrm{Fin}\,n \to \mathrm{Bool}$ with an $\mathrm{MTP}_2$ law on a
probability space $(\Omega, \mu)$, every entry of `fullCondCovMatrix X μ` is bounded above by the
corresponding entry of `pauliYCorrMatrix (mtp2SqrtState (μ.map X))`. -/
theorem fullCondCovMatrix_le_pauliYCorrMatrix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → Fin n → Bool} (hX : Measurable X) (h : HasMtp2Law X μ) (i j : Fin n) :
    fullCondCovMatrix X μ i j ≤ pauliYCorrMatrix (mtp2SqrtState (μ.map X)) i j := by
  by_cases hij : i = j
  · subst hij
    simp
  · set ν := μ.map X
    set ψ := mtp2SqrtState ν
    have hν : ProbabilityTheory.IsLogSupermodularMeasure ν := hasMtp2Law_iff.mp h
    have hψ_im : ∀ x : Fin n → Bool, (ψ.ofLp x).im = 0 := fun x ↦ by
      simp [ψ]
    rw [fullCondCovMatrix_of_ne X μ hij, avgAbsCondCovGiven_eq_sum_fiberCondCovVal ({i, j}ᶜ) i j hX,
      pauliYCorrMatrix_of_ne ψ hij,
      expectationValue_eq_sum_condState (isSymmetric_basisFaceProj i j)
        (basisFaceProj_mul_self i j) (sum_basisFaceProj_eq_one i j)
        (commute_pauliYOp_comp_basisFaceProj i j) ψ,
      ← Finset.sum_neg_distrib]
    have hfilter_lhs :
        (∑ z : ({i, j}ᶜ : Finset (Fin n)) → Bool,
            fiberMarginalProb ν ({i, j}ᶜ) z * |fiberCondCovVal ν ({i, j}ᶜ) i j z|) =
          ∑ z ∈ Finset.univ.filter (fun z ↦ 0 < projProb (basisFaceProj i j) ψ z),
            projProb (basisFaceProj i j) ψ z * fiberCondCovVal ν ({i, j}ᶜ) i j z := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hcov_nn : 0 ≤ fiberCondCovVal ν ({i, j}ᶜ) i j z :=
        fiberCondCovVal_nonneg_of_isLogSupermodularMeasure hν ({i, j}ᶜ) i j z
      have hp_eq : fiberMarginalProb ν ({i, j}ᶜ) z = projProb (basisFaceProj i j) ψ z :=
        fiberMarginalProb_compl_eq_projProb ν hij z
      rw [abs_of_nonneg hcov_nn, hp_eq]
      split_ifs with hp
      · rfl
      · have hp0 : projProb (basisFaceProj i j) ψ z = 0 :=
          le_antisymm (not_lt.mp hp)
            (projProb_nonneg (isSymmetric_basisFaceProj i j) (basisFaceProj_mul_self i j) ψ z)
        rw [hp0, zero_mul]
    rw [hfilter_lhs]
    refine Finset.sum_le_sum fun z hz ↦ ?_
    have hp_pos : 0 < projProb (basisFaceProj i j) ψ z := (Finset.mem_filter.mp hz).2
    have hp_eq : fiberMarginalProb ν ({i, j}ᶜ) z = projProb (basisFaceProj i j) ψ z :=
      fiberMarginalProb_compl_eq_projProb ν hij z
    have hp_marg_pos : 0 < fiberMarginalProb ν ({i, j}ᶜ) z := by linarith
    have hp_ne : fiberMarginalProb ν ({i, j}ᶜ) z ≠ 0 := hp_marg_pos.ne'
    rw [← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ hp_pos.le
    set p := fiberMarginalProb ν ({i, j}ᶜ) z
    set a := p⁻¹ * fiberJointProb ν ({i, j}ᶜ) i j z true true
    set b := p⁻¹ * fiberJointProb ν ({i, j}ᶜ) i j z true false
    set c := p⁻¹ * fiberJointProb ν ({i, j}ᶜ) i j z false true
    set d := p⁻¹ * fiberJointProb ν ({i, j}ᶜ) i j z false false
    have ha : 0 ≤ a :=
      mul_nonneg (inv_nonneg.mpr hp_marg_pos.le) (fiberJointProb_nonneg ν ({i, j}ᶜ) i j z true true)
    have hb : 0 ≤ b :=
      mul_nonneg (inv_nonneg.mpr hp_marg_pos.le)
        (fiberJointProb_nonneg ν ({i, j}ᶜ) i j z true false)
    have hc : 0 ≤ c :=
      mul_nonneg (inv_nonneg.mpr hp_marg_pos.le)
        (fiberJointProb_nonneg ν ({i, j}ᶜ) i j z false true)
    have hd : 0 ≤ d :=
      mul_nonneg (inv_nonneg.mpr hp_marg_pos.le)
        (fiberJointProb_nonneg ν ({i, j}ᶜ) i j z false false)
    have hsum_abcd : a + b + c + d = 1 := by
      have h4 := fiberMarginalProb_eq_sum_four ν ({i, j}ᶜ) i j z
      calc
        a + b + c + d
            = p⁻¹ * (fiberJointProb ν ({i, j}ᶜ) i j z true true +
                fiberJointProb ν ({i, j}ᶜ) i j z true false +
                fiberJointProb ν ({i, j}ᶜ) i j z false true +
                fiberJointProb ν ({i, j}ᶜ) i j z false false) := by ring
        _ = p⁻¹ * p := by rw [← h4]
        _ = 1 := inv_mul_cancel₀ hp_ne
    have hlsm_abcd : b * c ≤ a * d := by
      have hface := fiberJointProb_mul_le_of_isLogSupermodularMeasure hν ({i, j}ᶜ) i j z
      have hp_inv_sq : 0 ≤ p⁻¹ * p⁻¹ :=
        mul_nonneg (inv_nonneg.mpr hp_marg_pos.le) (inv_nonneg.mpr hp_marg_pos.le)
      have hscaled := mul_le_mul_of_nonneg_left hface hp_inv_sq
      linarith
    have hcov_eq : fiberCondCovVal ν ({i, j}ᶜ) i j z = a * d - b * c := by
      rw [fiberCondCovVal_def]
      change (if p = 0 then 0 else a * d - b * c) = a * d - b * c
      simp [hp_ne]
    have hamp : ∀ u v : Bool,
        ((condState (basisFaceProj i j) ψ z).ofLp (facePoint i j z u v)).re =
          Real.sqrt (p⁻¹ * fiberJointProb ν ({i, j}ᶜ) i j z u v) := by
      intro u v
      rw [condState_basisFaceProj_ofLp_facePoint, ← hp_eq]
      simp only [ψ, mtp2SqrtState_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, ← Real.sqrt_inv, ← fiberJointProb_compl_eq_singleton ν hij]
      exact sqrt_mul_eq_of_nonneg (inv_nonneg.mpr hp_marg_pos.le)
        (fiberJointProb_nonneg ν ({i, j}ᶜ) i j z u v)
    have hexp_eq :
        -QuantumInformation.expectationValue
            (QuantumInformation.pauliYOp i ∘ₗ QuantumInformation.pauliYOp j)
            (condState (basisFaceProj i j) ψ z) =
          -QuantumInformation.expectationValue
            (QuantumInformation.pauliYOp 0 ∘ₗ QuantumInformation.pauliYOp 1)
            (twoQubitTableState a b c d) := by
      rw [expectationValue_pauliYOp_comp_condState_basisFaceProj hij z hψ_im,
        neg_expectationValue_pauliYOp_twoQubitTableState ha hb hc hd,
        hamp true false, hamp false true, hamp true true, hamp false false,
        ← sqrt_mul_eq_of_nonneg ha hd, ← sqrt_mul_eq_of_nonneg hb hc]
      ring
    rw [hcov_eq, hexp_eq]
    exact (twoQubit_table_cov_le_pauliY ha hb hc hd hsum_abcd hlsm_abcd).2

/-- **Weighted MaxCut Inequality for $\mathrm{MTP}_2$ Conditional Covariances**: for any measurable
Boolean random vector $X : \Omega \to \mathrm{Fin}\,n \to \mathrm{Bool}$ with an $\mathrm{MTP}_2$
law on a probability space $(\Omega, \mu)$ and any symmetric edge-weight matrix $w$ with
nonnegative upper-triangular weights ($w_{ij} \ge 0$ for $i < j$),
$\sum_{i < j} w_{ij} C_{ij} \le 2\,\mathrm{MaxCut}(G, w) - W$. -/
theorem weighted_maxCut_fullCondCovMatrix_of_hasMtp2Law {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → Fin n → Bool} (hX : Measurable X) (h : HasMtp2Law X μ)
    {w : Matrix (Fin n) (Fin n) ℝ} (hw_symm : w.IsSymm) (hw_nonneg : ∀ i j, i < j → 0 ≤ w i j) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), w i j * fullCondCovMatrix X μ i j) ≤
      2 * maxCut w - totalEdgeWeight w := by
  have hprob : MeasureTheory.IsProbabilityMeasure (μ.map X) :=
    ⟨by rw [MeasureTheory.Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ,
      MeasureTheory.measure_univ]⟩
  have hψ_norm : QuantumInformation.IsNormalizedState (mtp2SqrtState (μ.map X)) :=
    isNormalizedState_mtp2SqrtState (μ.map X)
  have hψ_lsm : IsPosLogSupermodular (mtp2SqrtState (μ.map X)) :=
    (isPosLogSupermodular_mtp2SqrtState_iff (μ.map X)).mpr (hasMtp2Law_iff.mp h)
  have hdom :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), w i j * fullCondCovMatrix X μ i j) ≤
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
          w i j * pauliYCorrMatrix (mtp2SqrtState (μ.map X)) i j :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left (fullCondCovMatrix_le_pauliYCorrMatrix hX h i j)
        (hw_nonneg i j (Finset.mem_filter.mp hj).2)
  exact hdom.trans (quantum_maxCut_inequality hψ_norm hψ_lsm hw_symm).2

/-- Entrywise-nonnegative weight specialization of
`weighted_maxCut_fullCondCovMatrix_of_hasMtp2Law`. -/
theorem weighted_maxCut_fullCondCovMatrix_of_hasMtp2Law_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → Fin n → Bool} (hX : Measurable X) (h : HasMtp2Law X μ)
    {w : Matrix (Fin n) (Fin n) ℝ} (hw_symm : w.IsSymm) (hw_nonneg : ∀ i j, 0 ≤ w i j) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), w i j * fullCondCovMatrix X μ i j) ≤
      2 * maxCut w - totalEdgeWeight w :=
  weighted_maxCut_fullCondCovMatrix_of_hasMtp2Law hX h hw_symm fun i j _ ↦ hw_nonneg i j

/-- **Weighted MaxCut Inequality for Signed $\mathrm{MTP}_2$ Conditional Covariances**: the
weighted MaxCut bound $\sum_{i < j} w_{ij} C_{ij} \le 2\,\mathrm{MaxCut}(G, w) - W$ remains valid
under any signed $\mathrm{MTP}_2$ law. -/
theorem weighted_maxCut_fullCondCovMatrix_of_hasSignedMtp2Law {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → Fin n → Bool} (hX : Measurable X) (h : HasSignedMtp2Law X μ)
    {w : Matrix (Fin n) (Fin n) ℝ} (hw_symm : w.IsSymm) (hw_nonneg : ∀ i j, i < j → 0 ≤ w i j) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), w i j * fullCondCovMatrix X μ i j) ≤
      2 * maxCut w - totalEdgeWeight w := by
  obtain ⟨ε, hε⟩ := hasSignedMtp2Law_iff.mp h
  rw [← fullCondCovMatrix_coordFlip ε hX]
  exact weighted_maxCut_fullCondCovMatrix_of_hasMtp2Law ((measurable_coordFlip ε).comp hX) hε
    hw_symm hw_nonneg

/-- Entrywise-nonnegative weight specialization of
`weighted_maxCut_fullCondCovMatrix_of_hasSignedMtp2Law`. -/
theorem weighted_maxCut_fullCondCovMatrix_of_hasSignedMtp2Law_nonneg {Ω : Type*}
    [MeasurableSpace Ω] {n : ℕ} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {X : Ω → Fin n → Bool} (hX : Measurable X)
    (h : HasSignedMtp2Law X μ) {w : Matrix (Fin n) (Fin n) ℝ} (hw_symm : w.IsSymm)
    (hw_nonneg : ∀ i j, 0 ≤ w i j) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), w i j * fullCondCovMatrix X μ i j) ≤
      2 * maxCut w - totalEdgeWeight w :=
  weighted_maxCut_fullCondCovMatrix_of_hasSignedMtp2Law hX h hw_symm fun i j _ ↦ hw_nonneg i j

/-- Unweighted complete-graph MaxCut bound $\sum_{i < j} C_{ij} \le 2 \lfloor n^2 / 4 \rfloor -
\binom{n}{2}$ for signed $\mathrm{MTP}_2$ laws. -/
theorem sum_fullCondCovMatrix_le_two_mul_floor_sub_choose_of_hasSignedMtp2Law {Ω : Type*}
    [MeasurableSpace Ω] {n : ℕ} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {X : Ω → Fin n → Bool} (hX : Measurable X)
    (h : HasSignedMtp2Law X μ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), fullCondCovMatrix X μ i j) ≤
      2 * ((n ^ 2 / 4 : ℕ) : ℝ) - (Nat.choose n 2 : ℝ) := by
  have hunit := weighted_maxCut_fullCondCovMatrix_of_hasSignedMtp2Law_nonneg hX h
    (isSymm_unitEdgeWeight n) unitEdgeWeight_nonneg
  simpa only [unitEdgeWeight_apply, one_mul, maxCut_unitEdgeWeight, totalEdgeWeight_unitEdgeWeight]
    using hunit

/-- Unweighted complete-graph MaxCut bound $\sum_{i < j} C_{ij} \le 2 \lfloor n^2 / 4 \rfloor -
\binom{n}{2}$ for $\mathrm{MTP}_2$ laws. -/
theorem sum_fullCondCovMatrix_le_two_mul_floor_sub_choose_of_hasMtp2Law {Ω : Type*}
    [MeasurableSpace Ω] {n : ℕ} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {X : Ω → Fin n → Bool} (hX : Measurable X)
    (h : HasMtp2Law X μ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), fullCondCovMatrix X μ i j) ≤
      2 * ((n ^ 2 / 4 : ℕ) : ℝ) - (Nat.choose n 2 : ℝ) :=
  sum_fullCondCovMatrix_le_two_mul_floor_sub_choose_of_hasSignedMtp2Law hX h.hasSignedMtp2Law

/-- **Linear Upper Bound on Total Full-Conditioning Covariance for Signed $\mathrm{MTP}_2$ Laws**:
$\sum_{i < j} \mathbb{E}[|\mathrm{Cov}(X_i, X_j \mid X_{[n] \setminus \{i, j\}})|] \le n / 2$. -/
theorem sum_fullCondCovMatrix_le_half_of_hasSignedMtp2Law {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → Fin n → Bool} (hX : Measurable X) (h : HasSignedMtp2Law X μ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), fullCondCovMatrix X μ i j) ≤ (n : ℝ) / 2 :=
  (sum_fullCondCovMatrix_le_two_mul_floor_sub_choose_of_hasSignedMtp2Law hX h).trans
    (two_mul_floor_sq_div_four_sub_choose_le_half n)

/-- **Linear Upper Bound on Total Full-Conditioning Covariance for $\mathrm{MTP}_2$ Laws**:
$\sum_{i < j} \mathbb{E}[|\mathrm{Cov}(X_i, X_j \mid X_{[n] \setminus \{i, j\}})|] \le n / 2$. -/
theorem sum_fullCondCovMatrix_le_half_of_hasMtp2Law {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : Ω → Fin n → Bool} (hX : Measurable X) (h : HasMtp2Law X μ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), fullCondCovMatrix X μ i j) ≤ (n : ℝ) / 2 :=
  sum_fullCondCovMatrix_le_half_of_hasSignedMtp2Law hX h.hasSignedMtp2Law

end MainInequality

/-! ### 4. Non-Degenerate Ferromagnetic and Antiferromagnetic $3$-Variable Witnesses -/

section Witnesses

private lemma fin_three_ext_iff {α : Type*} {x y : Fin 3 → α} :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 := by
  refine ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  exact ⟨h0, h1, h2⟩

private lemma two_atom_measureReal_singleton (u v x : Fin 3 → Bool) :
    (((2 : ℝ≥0∞)⁻¹) • MeasureTheory.Measure.dirac u +
        ((2 : ℝ≥0∞)⁻¹) • MeasureTheory.Measure.dirac v).real {x} =
      (if x = u then (1 / 2 : ℝ) else 0) + (if x = v then (1 / 2 : ℝ) else 0) := by
  rw [MeasureTheory.measureReal_def]
  simp only [add_apply, smul_apply,
    MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton x), Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have h1 : (if u = x then (2 : ℝ≥0∞)⁻¹ else 0) ≠ ∞ := by split_ifs <;> simp
  have h2 : (if v = x then (2 : ℝ≥0∞)⁻¹ else 0) ≠ ∞ := by split_ifs <;> simp
  rw [ENNReal.toReal_add h1 h2]
  congr 1
  · by_cases hxu : x = u
    · subst hxu; norm_num
    · have hux : u ≠ x := Ne.symm hxu
      simp [hxu, hux]
  · by_cases hxv : x = v
    · subst hxv; norm_num
    · have hvx : v ≠ x := Ne.symm hxv
      simp [hxv, hvx]

/-- Concrete genuinely dependent $3$-variable ferromagnetic $\mathrm{MTP}_2$ probability measure on
$\mathrm{Fin}\,3 \to \mathrm{Bool}$, supported with equal weight $1 / 2$ on `![false, false, false]`
and `![true, true, false]`. -/
def ferromagneticTripleMeasure : MeasureTheory.Measure (Fin 3 → Bool) :=
  ((2 : ℝ≥0∞)⁻¹) • MeasureTheory.Measure.dirac ![false, false, false] +
    ((2 : ℝ≥0∞)⁻¹) • MeasureTheory.Measure.dirac ![true, true, false]

/-- Explicit two-atom Dirac formula for `ferromagneticTripleMeasure`. -/
theorem ferromagneticTripleMeasure_def :
    ferromagneticTripleMeasure =
      ((2 : ℝ≥0∞)⁻¹) • MeasureTheory.Measure.dirac ![false, false, false] +
        ((2 : ℝ≥0∞)⁻¹) • MeasureTheory.Measure.dirac ![true, true, false] := by
  rfl

/-- `ferromagneticTripleMeasure` is a probability measure on `Fin 3 → Bool`. -/
instance isProbabilityMeasure_ferromagneticTripleMeasure :
    MeasureTheory.IsProbabilityMeasure ferromagneticTripleMeasure := by
  refine ⟨?_⟩
  rw [ferromagneticTripleMeasure_def]
  simp [MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ, ENNReal.inv_two_add_inv_two]

private lemma ferromagnetic_atom_le :
    (![false, false, false] : Fin 3 → Bool) ≤ ![true, true, false] := by
  rw [Pi.le_def, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  decide

private lemma ferromagneticTripleMeasure_real_singleton (x : Fin 3 → Bool) :
    ferromagneticTripleMeasure.real {x} =
      (if x = ![false, false, false] then (1 / 2 : ℝ) else 0) +
        (if x = ![true, true, false] then (1 / 2 : ℝ) else 0) := by
  rw [ferromagneticTripleMeasure_def]
  exact two_atom_measureReal_singleton _ _ x

/-- The canonical coordinate vector `id` under `ferromagneticTripleMeasure` has an
$\mathrm{MTP}_2$ law. -/
theorem hasMtp2Law_ferromagneticTripleMeasure :
    HasMtp2Law id ferromagneticTripleMeasure := by
  rw [hasMtp2Law_id_iff, ProbabilityTheory.isLogSupermodularMeasure_iff_measureReal]
  intro x y
  have hle : (![false, false, false] : Fin 3 → Bool) ≤ ![true, true, false] := ferromagnetic_atom_le
  by_cases hx : x = ![false, false, false] ∨ x = ![true, true, false]
  · by_cases hy : y = ![false, false, false] ∨ y = ![true, true, false]
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · simp
      · rw [inf_eq_left.mpr hle, sup_eq_right.mpr hle]
      · rw [inf_eq_right.mpr hle, sup_eq_left.mpr hle, mul_comm]
      · simp
    · simp only [not_or] at hy
      have hy0 : ferromagneticTripleMeasure.real {y} = 0 := by
        simp [ferromagneticTripleMeasure_real_singleton, hy.1, hy.2]
      rw [hy0, mul_zero]
      exact mul_nonneg MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_nonneg
  · simp only [not_or] at hx
    have hx0 : ferromagneticTripleMeasure.real {x} = 0 := by
      simp [ferromagneticTripleMeasure_real_singleton, hx.1, hx.2]
    rw [hx0, zero_mul]
    exact mul_nonneg MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_nonneg

/-- Under `ferromagneticTripleMeasure`, the conditioned covariance entry $C_{01}$ equals $1 / 4$. -/
theorem fullCondCovMatrix_ferromagneticTripleMeasure_zero_one :
    fullCondCovMatrix id ferromagneticTripleMeasure 0 1 = 1 / 4 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  rw [fullCondCovMatrix_of_ne id ferromagneticTripleMeasure h01,
    avgAbsCondCovGiven_eq_sum_fiberCondCovVal ({0, 1}ᶜ) 0 1 measurable_id,
    MeasureTheory.Measure.map_id]
  let k₂ : ({(0 : Fin 3), 1}ᶜ : Finset (Fin 3)) := ⟨2, by decide⟩
  let e : Bool ≃ (({(0 : Fin 3), 1}ᶜ : Finset (Fin 3)) → Bool) :=
    { toFun := fun b _ ↦ b
      invFun := fun z ↦ z k₂
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ by
        funext k
        have hk : k = k₂ := by
          rcases k with ⟨_ | _ | _ | m, hm⟩
          · exact absurd (by decide : (0 : Fin 3) ∈ ({(0 : Fin 3), 1} : Finset (Fin 3)))
              (Finset.mem_compl.mp hm)
          · exact absurd (by decide : (1 : Fin 3) ∈ ({(0 : Fin 3), 1} : Finset (Fin 3)))
              (Finset.mem_compl.mp hm)
          · rfl
          · omega
        rw [hk] }
  rw [← Equiv.sum_comp e, Fintype.sum_bool]
  have hjoint : ∀ b a₁ a₂ : Bool,
      fiberJointProb ferromagneticTripleMeasure ({0, 1}ᶜ) 0 1 (e b) a₁ a₂ =
        ferromagneticTripleMeasure.real {facePoint 0 1 (e b) a₁ a₂} :=
    fun b a₁ a₂ ↦ fiberJointProb_compl_eq_singleton ferromagneticTripleMeasure h01 (e b) a₁ a₂
  have hfp_eq : ∀ b a₁ a₂ c₀ c₁ c₂ : Bool,
      (facePoint (0 : Fin 3) 1 (e b) a₁ a₂ = ![c₀, c₁, c₂]) ↔
        (a₁ = c₀ ∧ a₂ = c₁ ∧ b = c₂) := by
    intro b a₁ a₂ c₀ c₁ c₂
    rw [fin_three_ext_iff, facePoint_apply_left, facePoint_apply_right h01]
    have h2 : facePoint (0 : Fin 3) 1 (e b) a₁ a₂ 2 = b :=
      facePoint_apply_compl 0 1 (e b) a₁ a₂ k₂
    rw [h2]
    rfl
  have hmarg_true : fiberMarginalProb ferromagneticTripleMeasure ({0, 1}ᶜ) (e true) = 0 := by
    rw [fiberMarginalProb_eq_sum_four ferromagneticTripleMeasure ({0, 1}ᶜ) 0 1 (e true)]
    simp only [hjoint, ferromagneticTripleMeasure_real_singleton, hfp_eq]
    norm_num
  have hmarg_false : fiberMarginalProb ferromagneticTripleMeasure ({0, 1}ᶜ) (e false) = 1 := by
    rw [fiberMarginalProb_eq_sum_four ferromagneticTripleMeasure ({0, 1}ᶜ) 0 1 (e false)]
    simp only [hjoint, ferromagneticTripleMeasure_real_singleton, hfp_eq]
    norm_num
  have hcov_false :
      fiberCondCovVal ferromagneticTripleMeasure ({0, 1}ᶜ) 0 1 (e false) = 1 / 4 := by
    rw [fiberCondCovVal_def, hmarg_false]
    simp only [one_ne_zero, ↓reduceIte, hjoint, ferromagneticTripleMeasure_real_singleton, hfp_eq]
    norm_num
  rw [hmarg_true, zero_mul, zero_add, hmarg_false, hcov_false]
  norm_num

/-- `ferromagneticTripleMeasure` has strictly positive conditioned covariance $C_{01} > 0$. -/
theorem fullCondCovMatrix_ferromagneticTripleMeasure_zero_one_pos :
    0 < fullCondCovMatrix id ferromagneticTripleMeasure 0 1 := by
  rw [fullCondCovMatrix_ferromagneticTripleMeasure_zero_one]
  norm_num

/-- Concrete $3$-variable negatively correlated signed-$\mathrm{MTP}_2$ probability measure on
$\mathrm{Fin}\,3 \to \mathrm{Bool}$, supported with equal weight $1 / 2$ on `![false, true, false]`
and `![true, false, false]`. -/
def antiferromagneticTripleMeasure : MeasureTheory.Measure (Fin 3 → Bool) :=
  ((2 : ℝ≥0∞)⁻¹) • MeasureTheory.Measure.dirac ![false, true, false] +
    ((2 : ℝ≥0∞)⁻¹) • MeasureTheory.Measure.dirac ![true, false, false]

/-- Explicit two-atom Dirac formula for `antiferromagneticTripleMeasure`. -/
theorem antiferromagneticTripleMeasure_def :
    antiferromagneticTripleMeasure =
      ((2 : ℝ≥0∞)⁻¹) • MeasureTheory.Measure.dirac ![false, true, false] +
        ((2 : ℝ≥0∞)⁻¹) • MeasureTheory.Measure.dirac ![true, false, false] := by
  rfl

/-- Pushing forward `ferromagneticTripleMeasure` along `coordFlip ![false, true, false]` yields
`antiferromagneticTripleMeasure`. -/
theorem map_coordFlip_ferromagneticTripleMeasure :
    ferromagneticTripleMeasure.map (coordFlip ![false, true, false]) =
      antiferromagneticTripleMeasure := by
  have hf : Measurable (coordFlip (![false, true, false] : Fin 3 → Bool)) :=
    measurable_coordFlip _
  have h0 :
      coordFlip (![false, true, false] : Fin 3 → Bool) ![false, false, false] =
        ![false, true, false] := by
    simp [fin_three_ext_iff, coordFlip_apply]
  have h1 :
      coordFlip (![false, true, false] : Fin 3 → Bool) ![true, true, false] =
        ![true, false, false] := by
    simp [fin_three_ext_iff, coordFlip_apply]
  refine MeasureTheory.Measure.ext fun (s : Set (Fin 3 → Bool)) hs ↦ ?_
  rw [MeasureTheory.Measure.map_apply hf hs, ferromagneticTripleMeasure_def,
    antiferromagneticTripleMeasure_def]
  simp only [add_apply, smul_apply, MeasureTheory.Measure.dirac_apply' _ (hf hs),
    MeasureTheory.Measure.dirac_apply' _ hs, smul_eq_mul]
  congr 2
  · by_cases hs0 : (![false, true, false] : Fin 3 → Bool) ∈ s
    · have hp0 : (![false, false, false] : Fin 3 → Bool) ∈
          coordFlip ![false, true, false] ⁻¹' s := by
        simpa only [Set.mem_preimage, h0] using hs0
      rw [Set.indicator_of_mem hp0, Set.indicator_of_mem hs0]
      rfl
    · have hp0 : (![false, false, false] : Fin 3 → Bool) ∉
          coordFlip ![false, true, false] ⁻¹' s := by
        simpa only [Set.mem_preimage, h0] using hs0
      rw [Set.indicator_of_notMem hp0, Set.indicator_of_notMem hs0]
  · by_cases hs1 : (![true, false, false] : Fin 3 → Bool) ∈ s
    · have hp1 : (![true, true, false] : Fin 3 → Bool) ∈
          coordFlip ![false, true, false] ⁻¹' s := by
        simpa only [Set.mem_preimage, h1] using hs1
      rw [Set.indicator_of_mem hp1, Set.indicator_of_mem hs1]
      rfl
    · have hp1 : (![true, true, false] : Fin 3 → Bool) ∉
          coordFlip ![false, true, false] ⁻¹' s := by
        simpa only [Set.mem_preimage, h1] using hs1
      rw [Set.indicator_of_notMem hp1, Set.indicator_of_notMem hs1]

/-- `antiferromagneticTripleMeasure` is a probability measure on `Fin 3 → Bool`. -/
instance isProbabilityMeasure_antiferromagneticTripleMeasure :
    MeasureTheory.IsProbabilityMeasure antiferromagneticTripleMeasure := by
  refine ⟨?_⟩
  rw [antiferromagneticTripleMeasure_def]
  simp [MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ, ENNReal.inv_two_add_inv_two]

/-- The canonical coordinate vector `id` under `antiferromagneticTripleMeasure` has a signed
$\mathrm{MTP}_2$ law (flipped by `![false, true, false]`). -/
theorem hasSignedMtp2Law_antiferromagneticTripleMeasure :
    HasSignedMtp2Law id antiferromagneticTripleMeasure := by
  rw [hasSignedMtp2Law_iff]
  refine ⟨![false, true, false], ?_⟩
  rw [hasMtp2Law_iff]
  change ProbabilityTheory.IsLogSupermodularMeasure
    (antiferromagneticTripleMeasure.map (coordFlip ![false, true, false]))
  rw [← map_coordFlip_ferromagneticTripleMeasure,
    MeasureTheory.Measure.map_map (measurable_coordFlip _) (measurable_coordFlip _)]
  have hinv :
      coordFlip (![false, true, false] : Fin 3 → Bool) ∘
        coordFlip ![false, true, false] = id := by
    funext x
    exact coordFlip_coordFlip _ x
  rw [hinv]
  exact hasMtp2Law_iff.mp hasMtp2Law_ferromagneticTripleMeasure

/-- The canonical coordinate vector `id` under `antiferromagneticTripleMeasure` does **not** have an
$\mathrm{MTP}_2$ law (`(1 / 2) * (1 / 2) > 0 * 0` at `![false, true, false]` and
`![true, false, false]`). -/
theorem not_hasMtp2Law_antiferromagneticTripleMeasure :
    ¬ HasMtp2Law id antiferromagneticTripleMeasure := by
  rw [hasMtp2Law_id_iff, ProbabilityTheory.isLogSupermodularMeasure_iff_measureReal]
  intro h
  have hbad := h ![false, true, false] ![true, false, false]
  have hinf :
      (![false, true, false] : Fin 3 → Bool) ⊓ ![true, false, false] = ![false, false, false] := by
    rw [fin_three_ext_iff]
    decide
  have hsup :
      (![false, true, false] : Fin 3 → Bool) ⊔ ![true, false, false] = ![true, true, false] := by
    rw [fin_three_ext_iff]
    decide
  rw [hinf, hsup] at hbad
  have hreal : ∀ x : Fin 3 → Bool,
      antiferromagneticTripleMeasure.real {x} =
        (if x = ![false, true, false] then (1 / 2 : ℝ) else 0) +
          (if x = ![true, false, false] then (1 / 2 : ℝ) else 0) := fun x ↦ by
    rw [antiferromagneticTripleMeasure_def]
    exact two_atom_measureReal_singleton _ _ x
  simp only [hreal, fin_three_ext_iff] at hbad
  norm_num at hbad

/-- Under `antiferromagneticTripleMeasure`, the conditioned absolute covariance entry $C_{01}$
equals $1 / 4$. -/
theorem fullCondCovMatrix_antiferromagneticTripleMeasure_zero_one :
    fullCondCovMatrix id antiferromagneticTripleMeasure 0 1 = 1 / 4 := by
  have hmat :
      fullCondCovMatrix id antiferromagneticTripleMeasure =
        fullCondCovMatrix id ferromagneticTripleMeasure := by
    rw [← map_coordFlip_ferromagneticTripleMeasure,
      ← fullCondCovMatrix_eq_map (measurable_coordFlip _)]
    exact fullCondCovMatrix_coordFlip ![false, true, false] measurable_id
  rw [hmat, fullCondCovMatrix_ferromagneticTripleMeasure_zero_one]

/-- `antiferromagneticTripleMeasure` has strictly positive conditioned covariance $C_{01} > 0$. -/
theorem fullCondCovMatrix_antiferromagneticTripleMeasure_zero_one_pos :
    0 < fullCondCovMatrix id antiferromagneticTripleMeasure 0 1 := by
  rw [fullCondCovMatrix_antiferromagneticTripleMeasure_zero_one]
  norm_num

end Witnesses

end Papers.arxiv_2609_10474

end
