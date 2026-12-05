module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nana Liu, "Fundamental questions on
   robustness and accuracy for classical and quantum learning algorithms", arXiv:2602.15079
   (v1), https://arxiv.org/abs/2602.15079. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.HolevoHelstrom
public import Papers.arxiv_2602_15079.Definitions

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Absence of Trade-Offs Under Quantum Measurements and Clustering

Formalization of the margin-based sufficient conditions for unit and quantile prediction-change
robustness under quantum measurements and quantum clustering models (`arXiv:2602.15079v1`, Section
3.1.2, `main.tex` L563--620) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence

Corresponds to `main.tex`, Section 3.1.2
(`\subsubsection{Absence of trade-offs}`, L563--620):
- Eqs. (571)--(573), (579): `marginDelta`, `marginTauBound`, `marginDelta_eq_abs_sub_half`,
  `marginDelta_eq_sub_half`, `marginTauBound_nonneg`, `marginTauBound_pos`,
  `marginTauBound_le_sub_half`, `marginTauBound_monoOn`.
- Local POVM prediction invariance and Theorem 3 (L569--590, Eq. 587): `povmScore`,
  `povmScore_strict_argmax_of_traceDist_lt`, `povm_argmax_eq_of_traceDist_lt_marginTauBound`,
  `pcRobustness_eq_one_of_traceDist_lt_marginTauBound`,
  `ciRobustAccuracy_eq_accuracy_of_traceDist_lt_marginTauBound`.
- Sub-majority three-class counterexample (L569--590):
  `counterexample_theorem3_submajority_three_class`.
- Quantum clustering model (L592--608, Eqs. 594, 598, 602, 606): `clusterScore`,
  `re_trace_pureState_centroid_eq_norm_sq`, `clusterScore_pureState_eq`,
  `cluster_pcRobustness_eq_one_of_traceDist_lt_marginTauBound`,
  `counterexample_cluster_nonOrthogonal_centroids`.
- Quantile prediction-change bound and literal-equality counterexample (L610--620, Eqs. 614, 618):
  `quantile_le_pcRobustness_of_traceDist_lt_marginTauBound`,
  `counterexample_quantile_literal_equality`.

## Formalization Notes

Discrepancies in `arXiv:2602.15079v1` documented with compiling counterexamples and sharp repairs
(see `README.md#formalization-notes`):
1. **Theorem 3 & quantum clustering (L585--608)**: Theorem 3 requires $p_{\min} \ge 1/2$ in
   multi-class ($|C| \ge 3$) classification (`counterexample_theorem3_submajority_three_class`), and
   quantum clustering requires maximal inter-centroid separation $\tau(C_j, C_k) = 1$ since
   $H_k(\sigma) = 1 - \tau(\sigma, C_k)$ does not sum to $1$ across $k$
   (`counterexample_cluster_nonOrthogonal_centroids`).
2. **Quantile prediction-change bound (L610--620, Eqs. 614, 618)**: the literal equality
   $a = A^*$ can fail strictly ($a < A^*$) even when $p_a \ge 1/2$, and $p_a \ge 1/2$ is necessary
   for even the sharp lower bound $a \le A^*$ (`counterexample_quantile_literal_equality`).
-/

public section

open MeasureTheory
open scoped BigOperators ComplexOrder ENNReal

namespace Papers.arxiv_2602_15079

/-! ### Margin Bound, Multi-Class POVM Invariance, Clustering, and Quantile Robustness -/

section AbsenceOfTradeOffs

/-- Margin parameter $\delta(p) = \sqrt{1 - 4 p (1 - p)} / 2$ measuring the gap between class
probability $p$ and $1/2$. -/
noncomputable def marginDelta (p : ℝ) : ℝ :=
  Real.sqrt (1 - 4 * p * (1 - p)) / 2

lemma marginDelta_def (p : ℝ) :
    marginDelta p = Real.sqrt (1 - 4 * p * (1 - p)) / 2 := by rfl

@[simp, grind =]
lemma marginDelta_apply (p : ℝ) :
    marginDelta p = Real.sqrt (1 - 4 * p * (1 - p)) / 2 := by rfl

/-- Trace-distance margin bound $\tau(p) = \delta(p)\,(1 - \sqrt{1 - \delta(p)^2})$. -/
noncomputable def marginTauBound (p : ℝ) : ℝ :=
  marginDelta p * (1 - Real.sqrt (1 - marginDelta p ^ 2))

lemma marginTauBound_def (p : ℝ) :
    marginTauBound p = marginDelta p * (1 - Real.sqrt (1 - marginDelta p ^ 2)) := by rfl

@[simp, grind =]
lemma marginTauBound_apply (p : ℝ) :
    marginTauBound p = marginDelta p * (1 - Real.sqrt (1 - marginDelta p ^ 2)) := by rfl

/-- For any real $p$, $\delta(p) = |p - 1/2|$. -/
lemma marginDelta_eq_abs_sub_half (p : ℝ) : marginDelta p = |p - 1 / 2| := by
  rw [marginDelta_def]
  have hsq : 1 - 4 * p * (1 - p) = (2 * p - 1) ^ 2 := by ring
  have habs : |2 * p - 1| / 2 = |p - 1 / 2| := by
    have h2 : 2 * p - 1 = 2 * (p - 1 / 2) := by ring
    rw [h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [hsq, Real.sqrt_sq_eq_abs, habs]

/-- On $[1/2, 1]$ (and for all $p \ge 1/2$), $\delta(p) = p - 1/2$. -/
lemma marginDelta_eq_sub_half {p : ℝ} (hp : 1 / 2 ≤ p) : marginDelta p = p - 1 / 2 := by
  rw [marginDelta_eq_abs_sub_half, abs_of_nonneg (by linarith)]

lemma marginDelta_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) :
    marginDelta p ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  rw [marginDelta_eq_sub_half hp.1]
  exact ⟨by linarith [hp.1], by linarith [hp.2]⟩

/-- Nonnegativity of `marginTauBound p` for $p \in [1/2, 1]$. -/
lemma marginTauBound_nonneg {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) :
    0 ≤ marginTauBound p := by
  have hδ := marginDelta_mem_Icc hp
  rw [marginTauBound_def]
  refine mul_nonneg hδ.1 ?_
  have hle1 : 1 - marginDelta p ^ 2 ≤ 1 := by nlinarith [sq_nonneg (marginDelta p)]
  linarith [Real.sqrt_le_one.mpr hle1]

/-- Strict positivity of `marginTauBound p` for $p \in (1/2, 1]$. -/
lemma marginTauBound_pos {p : ℝ} (hp : p ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    0 < marginTauBound p := by
  have hδpos : 0 < marginDelta p := by
    rw [marginDelta_eq_sub_half hp.1.le]; linarith [hp.1]
  rw [marginTauBound_def]
  refine mul_pos hδpos ?_
  have hlt1 : Real.sqrt (1 - marginDelta p ^ 2) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    nlinarith
  linarith

/-- Key upper bound $\tau(p) \le p - 1/2$ for $p \in [1/2, 1]$. -/
lemma marginTauBound_le_sub_half {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) :
    marginTauBound p ≤ p - 1 / 2 := by
  rw [marginTauBound_def, marginDelta_eq_sub_half hp.1]
  have hnn : 0 ≤ p - 1 / 2 := by linarith [hp.1]
  have hsqrt : 0 ≤ Real.sqrt (1 - (p - 1 / 2) ^ 2) := Real.sqrt_nonneg _
  nlinarith

/-- Monotonicity of `marginTauBound` on $[1/2, 1]$. -/
lemma marginTauBound_monoOn : MonotoneOn marginTauBound (Set.Icc (1 / 2 : ℝ) 1) := by
  intro p hp q hq hpq
  rw [marginTauBound_def, marginTauBound_def]
  have hδp := marginDelta_mem_Icc hp
  have hδq := marginDelta_mem_Icc hq
  have hδpq : marginDelta p ≤ marginDelta q := by
    rw [marginDelta_eq_sub_half hp.1, marginDelta_eq_sub_half hq.1]; linarith
  have h1 : 1 - marginDelta q ^ 2 ≤ 1 - marginDelta p ^ 2 := by
    nlinarith [hδp.1, hδq.1]
  have hsqrt : Real.sqrt (1 - marginDelta q ^ 2) ≤ Real.sqrt (1 - marginDelta p ^ 2) :=
    Real.sqrt_le_sqrt h1
  have hfac_p : 0 ≤ 1 - Real.sqrt (1 - marginDelta p ^ 2) := by
    have hle1 : 1 - marginDelta p ^ 2 ≤ 1 := by nlinarith [sq_nonneg (marginDelta p)]
    linarith [Real.sqrt_le_one.mpr hle1]
  exact mul_le_mul hδpq (by linarith) hfac_p hδq.1

/-- Born-rule class probability $H_k(\sigma) = \mathrm{Re}\,\mathrm{Tr}(\Pi_k \sigma)$ assigned to
class $k$ by measurement operator $\Pi_k$. -/
noncomputable def povmScore {m C : Type*} [Fintype m]
    (povm : C → Matrix m m ℂ) (k : C) (σ : Matrix m m ℂ) : ℝ :=
  RCLike.re (povm k * σ).trace

lemma povmScore_def {m C : Type*} [Fintype m]
    (povm : C → Matrix m m ℂ) (k : C) (σ : Matrix m m ℂ) :
    povmScore povm k σ = RCLike.re (povm k * σ).trace := by rfl

@[simp, grind =]
lemma povmScore_apply {m C : Type*} [Fintype m]
    (povm : C → Matrix m m ℂ) (k : C) (σ : Matrix m m ℂ) :
    povmScore povm k σ = RCLike.re (povm k * σ).trace := by rfl

private lemma sum_povmScore_eq_one {m C : Type*} [Fintype m] [DecidableEq m] [Fintype C]
    {povm : C → Matrix m m ℂ} (hSum : ∑ k, povm k = 1) {τ : Matrix m m ℂ}
    (hτ : τ.IsDensityMatrix) : ∑ k, povmScore povm k τ = 1 := by
  have hmul : ∑ k, (povm k * τ).trace = ((∑ k, povm k) * τ).trace := by
    rw [Finset.sum_mul, Matrix.trace_sum]
  calc ∑ k, povmScore povm k τ
      = RCLike.re (∑ k, (povm k * τ).trace) := by simp
    _ = RCLike.re ((∑ k, povm k) * τ).trace := by rw [hmul]
    _ = 1 := by rw [hSum, Matrix.one_mul, hτ.re_trace]

private lemma povmScore_other_le_one_sub {m C : Type*} [Fintype m] [DecidableEq m] [Fintype C]
    {povm : C → Matrix m m ℂ} (hpovm : Matrix.IsPOVM povm)
    {τ : Matrix m m ℂ} (hτ : τ.IsDensityMatrix) {j kStar : C} (hjk : j ≠ kStar) :
    povmScore povm j τ ≤ 1 - povmScore povm kStar τ := by
  classical
  have hpair : povmScore povm j τ + povmScore povm kStar τ ≤ ∑ k, povmScore povm k τ := by
    have hsub : ({j, kStar} : Finset C) ⊆ Finset.univ := Finset.subset_univ _
    have hsum2 : ∑ k ∈ ({j, kStar} : Finset C), povmScore povm k τ =
        povmScore povm j τ + povmScore povm kStar τ := Finset.sum_pair hjk
    rw [← hsum2]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
      (hpovm.isEffect k).re_trace_mul_nonneg hτ.posSemidef
  linarith [sum_povmScore_eq_one hpovm.2 hτ]

/-- Local POVM prediction invariance: if class $k^*$ has Born-rule confidence at least $1/2$ on
$\sigma$ and $\tau(\sigma, \rho) < H_{k^*}(\sigma) - 1/2$, then $k^*$ has confidence strictly above
$1/2$ on both $\sigma$ and $\rho$, and strictly dominates every other class $j \neq k^*$ on both
states. -/
theorem povmScore_strict_argmax_of_traceDist_lt {m C : Type*} [Fintype m] [DecidableEq m]
    [Fintype C] {povm : C → Matrix m m ℂ} (hpovm : Matrix.IsPOVM povm)
    {σ ρ : Matrix m m ℂ} (hσ : σ.IsDensityMatrix) (hρ : ρ.IsDensityMatrix)
    {kStar : C} (hlt : Matrix.traceDist σ ρ < povmScore povm kStar σ - 1 / 2) :
    1 / 2 < povmScore povm kStar ρ ∧
      (∀ j, j ≠ kStar → povmScore povm j σ < povmScore povm kStar σ) ∧
      (∀ j, j ≠ kStar → povmScore povm j ρ < povmScore povm kStar ρ) := by
  have hσ_gt : 1 / 2 < povmScore povm kStar σ := by
    linarith [Matrix.traceDist_nonneg σ ρ]
  have hdiff : povmScore povm kStar σ - povmScore povm kStar ρ ≤ Matrix.traceDist σ ρ := by
    have hh := hσ.re_trace_mul_sub_le_traceDist hρ (hpovm.isEffect kStar)
    rwa [mul_sub, Matrix.trace_sub, map_sub, ← povmScore_def, ← povmScore_def] at hh
  have hρ_gt : 1 / 2 < povmScore povm kStar ρ := by linarith
  refine ⟨hρ_gt, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · linarith [povmScore_other_le_one_sub hpovm hσ hj]
  · linarith [povmScore_other_le_one_sub hpovm hρ hj]

/-- Local argmax invariance under `marginTauBound`: if $1/2 \le p_{\min} \le H_{k^*}(\sigma)$ and
$\tau(\sigma, \rho) < \tau(p_{\min})$, any strict-argmax classifier $h$ assigns $h(\rho) = h(\sigma)
= k^*$. -/
theorem povm_argmax_eq_of_traceDist_lt_marginTauBound {m C : Type*} [Fintype m] [DecidableEq m]
    [Fintype C] {povm : C → Matrix m m ℂ} (hpovm : Matrix.IsPOVM povm)
    {h : Matrix m m ℂ → C}
    (hArgmax : ∀ τ kStar,
      (∀ j, j ≠ kStar → povmScore povm j τ < povmScore povm kStar τ) → h τ = kStar)
    {σ ρ : Matrix m m ℂ} (hσ : σ.IsDensityMatrix) (hρ : ρ.IsDensityMatrix)
    {pMin : ℝ} (hpMin : 1 / 2 ≤ pMin) {kStar : C} (hConf : pMin ≤ povmScore povm kStar σ)
    (hDist : Matrix.traceDist σ ρ < marginTauBound pMin) :
    h ρ = kStar ∧ h σ = kStar := by
  have hp_le1 : povmScore povm kStar σ ≤ 1 := (hpovm.isEffect kStar).re_trace_mul_le_one hσ
  have hpMin_mem : pMin ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hpMin, hConf.trans hp_le1⟩
  have hlt : Matrix.traceDist σ ρ < povmScore povm kStar σ - 1 / 2 :=
    lt_of_lt_of_le hDist ((marginTauBound_le_sub_half hpMin_mem).trans (by linarith))
  obtain ⟨_, hMaxσ, hMaxρ⟩ := povmScore_strict_argmax_of_traceDist_lt hpovm hσ hρ hlt
  exact ⟨hArgmax ρ kStar hMaxρ, hArgmax σ kStar hMaxσ⟩

/-- Global absence of trade-offs for multi-class POVM classification: if minimum confidence
satisfies $p_{\min} \ge 1/2$ across the distribution and every noisy state $\rho(\omega)$ lies
strictly within trace distance `marginTauBound pMin` of $\sigma(\omega)$, then predictions are
invariant everywhere and prediction-change robustness equals $1$. -/
theorem pcRobustness_eq_one_of_traceDist_lt_marginTauBound
    {Ω m C : Type*} [MeasurableSpace Ω] [Fintype m] [DecidableEq m] [Fintype C]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {povm : C → Matrix m m ℂ} (hpovm : Matrix.IsPOVM povm)
    {h : Matrix m m ℂ → C}
    (hArgmax : ∀ τ kStar,
      (∀ j, j ≠ kStar → povmScore povm j τ < povmScore povm kStar τ) → h τ = kStar)
    {σ ρ : Ω → Matrix m m ℂ}
    (hStates : ∀ ω, (σ ω).IsDensityMatrix ∧ (ρ ω).IsDensityMatrix)
    {pMin : ℝ} (hpMin : 1 / 2 ≤ pMin)
    (hConf : ∀ ω, pMin ≤ povmScore povm (h (σ ω)) (σ ω))
    (hDist : ∀ ω, Matrix.traceDist (σ ω) (ρ ω) < marginTauBound pMin) :
    (∀ ω, h (ρ ω) = h (σ ω)) ∧ pcRobustness P (h ∘ ρ) (h ∘ σ) = 1 := by
  have hEq : ∀ ω, h (ρ ω) = h (σ ω) := fun ω ↦
    (povm_argmax_eq_of_traceDist_lt_marginTauBound hpovm hArgmax
      (hStates ω).1 (hStates ω).2 hpMin (hConf ω) (hDist ω)).1
  refine ⟨hEq, ?_⟩
  have huniv : {ω | (h ∘ ρ) ω = (h ∘ σ) ω} = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦ hEq ω
  rw [pcRobustness_def, huniv, measureReal_def, measure_univ, ENNReal.toReal_one]

/-- Under the trace-distance margin condition of
`pcRobustness_eq_one_of_traceDist_lt_marginTauBound`, corrupted-instance robust accuracy equals
clean accuracy. -/
theorem ciRobustAccuracy_eq_accuracy_of_traceDist_lt_marginTauBound
    {Ω m C : Type*} [MeasurableSpace Ω] [Fintype m] [DecidableEq m] [Fintype C]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {povm : C → Matrix m m ℂ} (hpovm : Matrix.IsPOVM povm)
    {h : Matrix m m ℂ → C}
    (hArgmax : ∀ τ kStar,
      (∀ j, j ≠ kStar → povmScore povm j τ < povmScore povm kStar τ) → h τ = kStar)
    {σ ρ : Ω → Matrix m m ℂ}
    (hStates : ∀ ω, (σ ω).IsDensityMatrix ∧ (ρ ω).IsDensityMatrix)
    {pMin : ℝ} (hpMin : 1 / 2 ≤ pMin)
    (hConf : ∀ ω, pMin ≤ povmScore povm (h (σ ω)) (σ ω))
    (hDist : ∀ ω, Matrix.traceDist (σ ω) (ρ ω) < marginTauBound pMin)
    (c : Ω → C) :
    ciRobustAccuracy P (h ∘ ρ) c = accuracy P (h ∘ σ) c := by
  obtain ⟨hEq, -⟩ := pcRobustness_eq_one_of_traceDist_lt_marginTauBound P hpovm hArgmax
    hStates hpMin hConf hDist
  simp only [ciRobustAccuracy_def, accuracy_def]
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, Function.comp_apply, hEq ω]

private lemma isDensityMatrix_diagonal_of_nonneg_sum_one {n : ℕ} (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    (Matrix.diagonal fun i ↦ (w i : ℂ)).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact RCLike.nonneg_iff.mpr ⟨by simp [hw i], by simp⟩
  · simp [Matrix.trace_diagonal, ← Complex.ofReal_sum, hsum]

open scoped Matrix MatrixOrder in
private lemma schattenNorm_one_diagonal_ofReal {m : Type*} [Fintype m] [DecidableEq m]
    (d : m → ℝ) :
    Matrix.schattenNorm 1 (Matrix.diagonal (fun i ↦ (d i : ℂ))) = ∑ i : m, |d i| := by
  let D : Matrix m m ℂ := Matrix.diagonal (fun i ↦ (d i : ℂ))
  let Dabs : Matrix m m ℂ := Matrix.diagonal (fun i ↦ ((|d i| : ℝ) : ℂ))
  have hDabs_pos : Dabs.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; exact_mod_cast abs_nonneg (d i)
  have hsqrt : CFC.sqrt (Dᴴ * D) = Dabs := by
    refine CFC.sqrt_unique ?_ hDabs_pos.nonneg
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Dabs, D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply_eq, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
      exact_mod_cast (by rw [← sq, ← sq, sq_abs] : |d i| * |d i| = d i * d i)
    · simp [Dabs, D, hij]
  rw [Matrix.schattenNorm_one_eq_re_trace_sqrt_conjTranspose_mul, hsqrt]
  simp [Dabs, Matrix.trace_diagonal]

/-- Three-class sub-majority counterexample showing necessity of $p_{\min} \ge 1/2$: on
`Matrix (Fin 3) (Fin 3) ℂ` with computational-basis projectors, diagonal states with plural-majority
confidence $p_\sigma = 2/5 < 1/2$ satisfy $0 < \tau(\sigma, \rho) < \tau(2/5)$, yet the unique
strict argmax class flips from $0$ to $1$. -/
theorem counterexample_theorem3_submajority_three_class :
    let povm : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
      fun k ↦ Matrix.pureVecDensity (Pi.single k 1)
    let σ : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.diagonal ![(4000 / 10000 : ℂ), 3999 / 10000, 2001 / 10000]
    let ρ : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.diagonal ![(3998 / 10000 : ℂ), 4001 / 10000, 2001 / 10000]
    Matrix.IsPOVM povm ∧
      σ.IsDensityMatrix ∧ ρ.IsDensityMatrix ∧
      povmScore povm 0 σ = 2 / 5 ∧
      (∀ j : Fin 3, j ≠ 0 → povmScore povm j σ < povmScore povm 0 σ) ∧
      0 < marginTauBound (2 / 5) ∧
      Matrix.traceDist σ ρ < marginTauBound (2 / 5) ∧
      (∀ j : Fin 3, j ≠ 1 → povmScore povm j ρ < povmScore povm 1 ρ) := by
  dsimp only
  let povm : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
    fun k ↦ Matrix.pureVecDensity (Pi.single k 1)
  let wσ : Fin 3 → ℝ := ![4000 / 10000, 3999 / 10000, 2001 / 10000]
  let wρ : Fin 3 → ℝ := ![3998 / 10000, 4001 / 10000, 2001 / 10000]
  let σ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun i ↦ (wσ i : ℂ)
  let ρ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun i ↦ (wρ i : ℂ)
  have hσ_eq : σ = Matrix.diagonal ![(4000 / 10000 : ℂ), 3999 / 10000, 2001 / 10000] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [σ, wσ]
  have hρ_eq : ρ = Matrix.diagonal ![(3998 / 10000 : ℂ), 4001 / 10000, 2001 / 10000] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρ, wρ]
  rw [← hσ_eq, ← hρ_eq]
  have hSum : ∑ k, povm k = 1 := by
    ext i j
    simp only [Matrix.sum_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [povm, Matrix.pureVecDensity_apply]
  have hpovm : Matrix.IsPOVM povm :=
    Matrix.isPOVM_iff.mpr ⟨fun _ ↦ Matrix.pureVecDensity_posSemidef _, hSum⟩
  have hσ_dm : σ.IsDensityMatrix := by
    refine isDensityMatrix_diagonal_of_nonneg_sum_one wσ (fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num [wσ]
    · simp [Fin.sum_univ_three, wσ]; norm_num
  have hρ_dm : ρ.IsDensityMatrix := by
    refine isDensityMatrix_diagonal_of_nonneg_sum_one wρ (fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num [wρ]
    · simp [Fin.sum_univ_three, wρ]; norm_num
  have hScore_diag (k : Fin 3) (w : Fin 3 → ℝ) :
      povmScore povm k (Matrix.diagonal fun i ↦ (w i : ℂ)) = w k := by
    rw [povmScore_def, Matrix.trace_pureVecDensity_mul]
    fin_cases k <;> simp [dotProduct, Fin.sum_univ_three, Matrix.mulVec_diagonal]
  have hScore0 : povmScore povm 0 σ = 2 / 5 := by
    rw [hScore_diag 0 wσ]; norm_num [wσ]
  have hMaxσ : ∀ j : Fin 3, j ≠ 0 → povmScore povm j σ < povmScore povm 0 σ := by
    intro j hj
    rw [hScore_diag j wσ, hScore_diag 0 wσ]
    fin_cases j
    · exact absurd rfl hj
    · norm_num [wσ]
    · norm_num [wσ]
  have hMaxρ : ∀ j : Fin 3, j ≠ 1 → povmScore povm j ρ < povmScore povm 1 ρ := by
    intro j hj
    rw [hScore_diag j wρ, hScore_diag 1 wρ]
    fin_cases j
    · norm_num [wρ]
    · exact absurd rfl hj
    · norm_num [wρ]
  have hδ : marginDelta (2 / 5) = 1 / 10 := by
    rw [marginDelta_eq_abs_sub_half]; norm_num
  have hsqrt_lt : Real.sqrt (1 - (1 / 10 : ℝ) ^ 2) < 199 / 200 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hTau_gt : 1 / 2000 < marginTauBound (2 / 5) := by
    rw [marginTauBound_def, hδ]
    linarith
  have hDist_eq : Matrix.traceDist σ ρ = 1 / 5000 := by
    have hsub : σ - ρ = Matrix.diagonal fun i ↦ ((wσ i - wρ i : ℝ) : ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [σ, ρ]
    rw [Matrix.traceDist_def, hsub, schattenNorm_one_diagonal_ofReal, Fin.sum_univ_three]
    simp only [wσ, wρ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.head_cons, Matrix.tail_cons]
    norm_num
  exact ⟨hpovm, hσ_dm, hρ_dm, hScore0, hMaxσ, by linarith, by linarith, hMaxρ⟩

/-- Quantum clustering similarity score $H_k(\sigma) = 1 - \tau(\sigma, C_k)$ relative to cluster
centroid state $C_k$. -/
noncomputable def clusterScore {m C : Type*} [Fintype m] [DecidableEq m]
    (centroid : C → Matrix m m ℂ) (k : C) (σ : Matrix m m ℂ) : ℝ :=
  1 - Matrix.traceDist σ (centroid k)

lemma clusterScore_def {m C : Type*} [Fintype m] [DecidableEq m]
    (centroid : C → Matrix m m ℂ) (k : C) (σ : Matrix m m ℂ) :
    clusterScore centroid k σ = 1 - Matrix.traceDist σ (centroid k) := by rfl

@[simp, grind =]
lemma clusterScore_apply {m C : Type*} [Fintype m] [DecidableEq m]
    (centroid : C → Matrix m m ℂ) (k : C) (σ : Matrix m m ℂ) :
    clusterScore centroid k σ = 1 - Matrix.traceDist σ (centroid k) := by rfl

/-- Pure-state fidelity overlap
$\mathrm{Re}\,\mathrm{Tr}(|c\rangle\langle c|\,|\psi\rangle\langle\psi|) =
|\langle c | \psi \rangle|^2$. -/
theorem re_trace_pureState_centroid_eq_norm_sq {m : Type*} [Fintype m] (cVec ψ : m → ℂ) :
    RCLike.re (Matrix.pureVecDensity cVec * Matrix.pureVecDensity ψ).trace =
      ‖star cVec ⬝ᵥ ψ‖ ^ 2 :=
  Matrix.re_trace_pureVecDensity_mul_pureVecDensity cVec ψ

/-- Pure-state quantum clustering score formula
$1 - \tau(|\psi\rangle\langle\psi|, |c_k\rangle\langle c_k|) =
1 - \sqrt{1 - |\langle c_k|\psi\rangle|^2}$ for unit state vectors. -/
theorem clusterScore_pureState_eq {m C : Type*} [Fintype m] [DecidableEq m]
    {cVec : C → m → ℂ} (hc : ∀ k, star (cVec k) ⬝ᵥ cVec k = 1)
    {ψ : m → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (k : C) :
    clusterScore (fun j ↦ Matrix.pureVecDensity (cVec j)) k (Matrix.pureVecDensity ψ) =
      1 - Real.sqrt (1 - ‖star (cVec k) ⬝ᵥ ψ‖ ^ 2) := by
  have hsymm : ‖star ψ ⬝ᵥ cVec k‖ = ‖star (cVec k) ⬝ᵥ ψ‖ := by
    rw [← norm_star, Matrix.star_dotProduct, star_star]
  rw [clusterScore_def,
    Matrix.traceDist_pureVecDensity_eq ((Matrix.star_dotProduct_self_eq_one_iff ψ).mp hψ)
      ((Matrix.star_dotProduct_self_eq_one_iff (cVec k)).mp (hc k)),
    hsymm]

/-- Global absence of trade-offs for quantum clustering with maximally distinguishable centroids
($\tau(C_j, C_k) = 1$ for $j \neq k$): if minimum cluster score satisfies $p_{\min} \ge 1/2$ and
$\tau(\sigma(\omega), \rho(\omega)) < \tau(p_{\min})$, then predictions are invariant everywhere
and prediction-change robustness equals $1$. -/
theorem cluster_pcRobustness_eq_one_of_traceDist_lt_marginTauBound
    {Ω m C : Type*} [MeasurableSpace Ω] [Fintype m] [DecidableEq m]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {centroid : C → Matrix m m ℂ}
    (hOrth : ∀ j k, j ≠ k → Matrix.traceDist (centroid j) (centroid k) = 1)
    {h : Matrix m m ℂ → C}
    (hArgmax : ∀ τ kStar,
      (∀ j, j ≠ kStar → clusterScore centroid j τ < clusterScore centroid kStar τ) → h τ = kStar)
    {σ ρ : Ω → Matrix m m ℂ}
    {pMin : ℝ} (hpMin : 1 / 2 ≤ pMin)
    (hConf : ∀ ω, pMin ≤ clusterScore centroid (h (σ ω)) (σ ω))
    (hDist : ∀ ω, Matrix.traceDist (σ ω) (ρ ω) < marginTauBound pMin) :
    (∀ ω, h (ρ ω) = h (σ ω)) ∧ pcRobustness P (h ∘ ρ) (h ∘ σ) = 1 := by
  have hEq : ∀ ω, h (ρ ω) = h (σ ω) := by
    intro ω
    set kStar := h (σ ω)
    have hcs_le1 : clusterScore centroid kStar (σ ω) ≤ 1 := by
      rw [clusterScore_def]; linarith [Matrix.traceDist_nonneg (σ ω) (centroid kStar)]
    have hpMin_mem : pMin ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hpMin, (hConf ω).trans hcs_le1⟩
    have hlt : Matrix.traceDist (σ ω) (ρ ω) < clusterScore centroid kStar (σ ω) - 1 / 2 :=
      lt_of_lt_of_le (hDist ω)
        ((marginTauBound_le_sub_half hpMin_mem).trans (by linarith [hConf ω]))
    have hdρ : Matrix.traceDist (ρ ω) (centroid kStar) < 1 / 2 := by
      have htri := Matrix.traceDist_triangle (ρ ω) (σ ω) (centroid kStar)
      rw [Matrix.traceDist_comm (ρ ω) (σ ω)] at htri
      rw [clusterScore_def] at hlt
      linarith
    refine hArgmax (ρ ω) kStar fun j hj ↦ ?_
    have htri_c := Matrix.traceDist_triangle (centroid j) (ρ ω) (centroid kStar)
    rw [hOrth j kStar hj, Matrix.traceDist_comm (centroid j) (ρ ω)] at htri_c
    rw [clusterScore_def, clusterScore_def]
    linarith
  refine ⟨hEq, ?_⟩
  have huniv : {ω | (h ∘ ρ) ω = (h ∘ σ) ω} = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦ hEq ω
  rw [pcRobustness_def, huniv, measureReal_def, measure_univ, ENNReal.toReal_one]

/-- Pure-state qubit counterexample showing necessity of inter-centroid separation `hOrth` in
`cluster_pcRobustness_eq_one_of_traceDist_lt_marginTauBound`: for unit vectors
$\psi_0 = (1, 0)$ and $\psi_1 = (1599 / 1601, 80 / 1601)$, pure centroids
$C_k = |\psi_k\rangle\langle\psi_k|$ with $\sigma = C_0$ ($p_{\min} = 1 \ge 1 / 2$) and
$\rho = C_1$ satisfy $\tau(\sigma, \rho) = 80 / 1601 < \tau(1)$, yet the strict argmax flips from
$0$ to $1$ and $A^* = 0 \neq 1$. -/
theorem counterexample_cluster_nonOrthogonal_centroids :
    ∃ (centroid : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (h : Matrix (Fin 2) (Fin 2) ℂ → Fin 2)
      (σ ρ : Unit → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ k, (centroid k).IsDensityMatrix) ∧
      (∀ τ kStar, (∀ j, j ≠ kStar → clusterScore centroid j τ < clusterScore centroid kStar τ) →
        h τ = kStar) ∧
      (∀ ω, (1 : ℝ) ≤ clusterScore centroid (h (σ ω)) (σ ω)) ∧
      (∀ ω, Matrix.traceDist (σ ω) (ρ ω) < marginTauBound 1) ∧
      h (ρ ()) ≠ h (σ ()) ∧
      pcRobustness (Measure.dirac ()) (h ∘ ρ) (h ∘ σ) = 0 := by
  classical
  let ψ₀ : Fin 2 → ℂ := ![1, 0]
  let ψ₁ : Fin 2 → ℂ := ![1599 / 1601, 80 / 1601]
  let centroid : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![Matrix.pureVecDensity ψ₀, Matrix.pureVecDensity ψ₁]
  let h : Matrix (Fin 2) (Fin 2) ℂ → Fin 2 :=
    fun τ ↦ if clusterScore centroid 1 τ ≤ clusterScore centroid 0 τ then 0 else 1
  have hψ₀ : star ψ₀ ⬝ᵥ ψ₀ = 1 := by simp [ψ₀, dotProduct, Fin.sum_univ_two]
  have hψ₁ : star ψ₁ ⬝ᵥ ψ₁ = 1 := by
    refine Complex.ext ?_ ?_ <;> simp [ψ₁, dotProduct, Fin.sum_univ_two, map_ofNat]; norm_num
  have hd01 : Matrix.traceDist (centroid 0) (centroid 1) = 80 / 1601 := by
    have hdot : star ψ₀ ⬝ᵥ ψ₁ = ((1599 / 1601 : ℝ) : ℂ) := by
      simp [ψ₀, ψ₁, dotProduct, Fin.sum_univ_two]
    rw [show centroid 0 = Matrix.pureVecDensity ψ₀ from rfl,
      show centroid 1 = Matrix.pureVecDensity ψ₁ from rfl,
      Matrix.traceDist_pureVecDensity_eq ((Matrix.star_dotProduct_self_eq_one_iff ψ₀).mp hψ₀)
        ((Matrix.star_dotProduct_self_eq_one_iff ψ₁).mp hψ₁),
      hdot, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      show (1 : ℝ) - (1599 / 1601) ^ 2 = (80 / 1601) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs00 : clusterScore centroid 0 (centroid 0) = 1 := by
    rw [clusterScore_def, Matrix.traceDist_self, sub_zero]
  have hs10 : clusterScore centroid 1 (centroid 0) = 1521 / 1601 := by
    rw [clusterScore_def, hd01]; norm_num
  have hs11 : clusterScore centroid 1 (centroid 1) = 1 := by
    rw [clusterScore_def, Matrix.traceDist_self, sub_zero]
  have hs01 : clusterScore centroid 0 (centroid 1) = 1521 / 1601 := by
    rw [clusterScore_def, Matrix.traceDist_comm, hd01]; norm_num
  have hh0 : h (centroid 0) = 0 := ite_eq_left_iff.mpr fun hc ↦ absurd (by linarith) hc
  have hh1 : h (centroid 1) = 1 := ite_eq_right_iff.mpr fun hc ↦ absurd hc (by linarith)
  have hδ : marginDelta 1 = 1 / 2 := by rw [marginDelta_eq_abs_sub_half]; norm_num
  have hsqrt : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) < 9 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨centroid, h, fun _ ↦ centroid 0, fun _ ↦ centroid 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k
    · exact Matrix.isDensityMatrix_pureVecDensity_of_star_dotProduct hψ₀
    · exact Matrix.isDensityMatrix_pureVecDensity_of_star_dotProduct hψ₁
  · intro τ kStar hmax; fin_cases kStar
    · exact ite_eq_left_iff.mpr fun hc ↦ absurd (le_of_lt (hmax 1 (by decide))) hc
    · exact ite_eq_right_iff.mpr fun hc ↦ absurd hc (not_le_of_gt (hmax 0 (by decide)))
  · intro _; rw [hh0, hs00]
  · intro _; rw [hd01, marginTauBound_def, hδ]; linarith
  · rw [hh1, hh0]; decide
  · have hempty : {ω : Unit | (h ∘ fun _ ↦ centroid 1) ω = (h ∘ fun _ ↦ centroid 0) ω} = ∅ := by
      ext ⟨⟩; simp [hh0, hh1]
    rw [pcRobustness_def, hempty, measureReal_def, measure_empty, ENNReal.toReal_zero]

/-- Quantile prediction-change robustness bound: if confidence threshold $p_a \ge 1/2$ has tail
probability $P(\{\omega \mid p_a \le H_{h(\sigma(\omega))}(\sigma(\omega))\}) = a$ and every
perturbation satisfies $\tau(\sigma(\omega), \rho(\omega)) < \tau(p_a)$, then prediction-change
robustness satisfies $a \le A^*$. -/
theorem quantile_le_pcRobustness_of_traceDist_lt_marginTauBound
    {Ω m C : Type*} [MeasurableSpace Ω] [Fintype m] [DecidableEq m] [Fintype C]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {povm : C → Matrix m m ℂ} (hpovm : Matrix.IsPOVM povm)
    {h : Matrix m m ℂ → C}
    (hArgmax : ∀ τ kStar,
      (∀ j, j ≠ kStar → povmScore povm j τ < povmScore povm kStar τ) → h τ = kStar)
    {σ ρ : Ω → Matrix m m ℂ}
    (hStates : ∀ ω, (σ ω).IsDensityMatrix ∧ (ρ ω).IsDensityMatrix)
    {pa a : ℝ} (hpa : 1 / 2 ≤ pa)
    (hQuantile : P.real {ω | pa ≤ povmScore povm (h (σ ω)) (σ ω)} = a)
    (hDist : ∀ ω, Matrix.traceDist (σ ω) (ρ ω) < marginTauBound pa) :
    a ≤ pcRobustness P (h ∘ ρ) (h ∘ σ) := by
  rw [← hQuantile, pcRobustness_def]
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
  exact (povm_argmax_eq_of_traceDist_lt_marginTauBound hpovm hArgmax
    (hStates ω).1 (hStates ω).2 hpa hω (hDist ω)).1

/-- Counterexample refuting the literal equality $a = A^*$ and demonstrating necessity of
$p_a \ge 1/2$ in the quantile bound (`main.tex` L612--620, Eqs. 614, 618):
1. Even with $p_a = 4/5 \ge 1/2$ on a four-point uniform distribution and trivial perturbations
   $\rho = \sigma$ ($\tau = 0 < \tau(4/5)$), $a = 3/4 < 1 = A^*$ ($a \neq A^*$).
2. Below $1/2$ ($p_a = 2/5 < 1/2$), the sub-majority three-class states on `Measure.dirac ()`
   satisfy $a = 1$ and $\tau(\sigma, \rho) < \tau(2/5)$, yet $A^* = 0 < 1 = a$. -/
theorem counterexample_quantile_literal_equality :
    (∃ (P : Measure (Fin 4)) (_ : IsProbabilityMeasure P)
      (povm : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) (h : Matrix (Fin 3) (Fin 3) ℂ → Fin 3)
      (σ ρ : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ) (pa a : ℝ),
      Matrix.IsPOVM povm ∧
      (∀ τ kStar, (∀ j, j ≠ kStar → povmScore povm j τ < povmScore povm kStar τ) →
        h τ = kStar) ∧
      (∀ ω, (σ ω).IsDensityMatrix ∧ (ρ ω).IsDensityMatrix) ∧
      1 / 2 ≤ pa ∧ pa = 4 / 5 ∧
      P.real {ω | pa ≤ povmScore povm (h (σ ω)) (σ ω)} = a ∧ a = 3 / 4 ∧
      (∀ ω, Matrix.traceDist (σ ω) (ρ ω) < marginTauBound pa) ∧
      pcRobustness P (h ∘ ρ) (h ∘ σ) = 1 ∧
      a < pcRobustness P (h ∘ ρ) (h ∘ σ) ∧
      a ≠ pcRobustness P (h ∘ ρ) (h ∘ σ)) ∧
    (∃ (P : Measure Unit) (_ : IsProbabilityMeasure P)
      (povm : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) (h : Matrix (Fin 3) (Fin 3) ℂ → Fin 3)
      (σ ρ : Unit → Matrix (Fin 3) (Fin 3) ℂ) (pa a : ℝ),
      Matrix.IsPOVM povm ∧
      (∀ τ kStar, (∀ j, j ≠ kStar → povmScore povm j τ < povmScore povm kStar τ) →
        h τ = kStar) ∧
      (∀ ω, (σ ω).IsDensityMatrix ∧ (ρ ω).IsDensityMatrix) ∧
      pa < 1 / 2 ∧ pa = 2 / 5 ∧
      P.real {ω | pa ≤ povmScore povm (h (σ ω)) (σ ω)} = a ∧ a = 1 ∧
      (∀ ω, Matrix.traceDist (σ ω) (ρ ω) < marginTauBound pa) ∧
      pcRobustness P (h ∘ ρ) (h ∘ σ) = 0 ∧
      pcRobustness P (h ∘ ρ) (h ∘ σ) < a) := by
  classical
  let povm : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
    fun k ↦ Matrix.pureVecDensity (Pi.single k 1)
  have hSum : ∑ k, povm k = 1 := by
    ext i j
    simp only [Matrix.sum_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [povm, Matrix.pureVecDensity_apply]
  have hpovm : Matrix.IsPOVM povm :=
    Matrix.isPOVM_iff.mpr ⟨fun _ ↦ Matrix.pureVecDensity_posSemidef _, hSum⟩
  let h : Matrix (Fin 3) (Fin 3) ℂ → Fin 3 := fun τ ↦
    if povmScore povm 1 τ ≤ povmScore povm 0 τ ∧ povmScore povm 2 τ ≤ povmScore povm 0 τ then 0
    else if povmScore povm 2 τ ≤ povmScore povm 1 τ then 1 else 2
  have hArgmax : ∀ τ kStar,
      (∀ j, j ≠ kStar → povmScore povm j τ < povmScore povm kStar τ) → h τ = kStar := by
    intro τ kStar hk
    fin_cases kStar <;> (dsimp only [h]; split_ifs with h0 h1)
    · rfl
    · exact absurd ⟨(hk 1 (by decide)).le, (hk 2 (by decide)).le⟩ h0
    · exact absurd ⟨(hk 1 (by decide)).le, (hk 2 (by decide)).le⟩ h0
    · exact absurd (hk 0 (by decide)) (not_lt_of_ge h0.1)
    · rfl
    · exact absurd (hk 2 (by decide)).le h1
    · exact absurd (hk 0 (by decide)) (not_lt_of_ge h0.2)
    · exact absurd (hk 1 (by decide)) (not_lt_of_ge h1)
    · rfl
  have hpovm_dm (k : Fin 3) : (povm k).IsDensityMatrix := by
    refine Matrix.isDensityMatrix_pureVecDensity ?_
    fin_cases k <;> simp [Fin.sum_univ_three]
  have hScore_basis (k j : Fin 3) :
      povmScore povm k (povm j) = if k = j then 1 else 0 := by
    rw [povmScore_def, Matrix.re_trace_pureVecDensity_mul_pureVecDensity]
    fin_cases k <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_three]
  let p₁ : PMF (Fin 4) :=
    PMF.ofFintype (fun _ : Fin 4 ↦ (4 : ℝ≥0∞)⁻¹) (by simp [ENNReal.mul_inv_cancel])
  let P₁ : Measure (Fin 4) := p₁.toMeasure
  let e0 : Matrix (Fin 3) (Fin 3) ℂ := povm 0
  let e1 : Matrix (Fin 3) (Fin 3) ℂ := povm 1
  let σ₃ : Matrix (Fin 3) (Fin 3) ℂ := (3 / 4 : ℝ) • e0 + (1 / 4 : ℝ) • e1
  have hσ₃_dm : σ₃.IsDensityMatrix :=
    Matrix.convex_setOf_isDensityMatrix (hpovm_dm 0) (hpovm_dm 1)
      (by norm_num) (by norm_num) (by norm_num)
  let σ₁ : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ := ![e0, e0, e0, σ₃]
  have hσ₁_dm : ∀ ω, (σ₁ ω).IsDensityMatrix ∧ (σ₁ ω).IsDensityMatrix := by
    intro ω
    have hdm : (σ₁ ω).IsDensityMatrix := by
      fin_cases ω <;> simp [σ₁, e0, hpovm_dm, hσ₃_dm]
    exact ⟨hdm, hdm⟩
  have hScore_σ₃ (k : Fin 3) :
      povmScore povm k σ₃ = if k = 0 then 3 / 4 else if k = 1 then 1 / 4 else 0 := by
    have hmul : povm k * σ₃ = (3 / 4 : ℝ) • (povm k * e0) + (1 / 4 : ℝ) • (povm k * e1) := by
      simp [σ₃, Matrix.mul_add]
    rw [povmScore_def, hmul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, map_add,
      RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul,
      RCLike.re_ofReal_mul, ← povmScore_def, ← povmScore_def]
    change (3 / 4 : ℝ) * povmScore povm k (povm 0) + (1 / 4 : ℝ) * povmScore povm k (povm 1) = _
    rw [hScore_basis k 0, hScore_basis k 1]
    fin_cases k <;> norm_num
  have he0_h : h e0 = 0 := hArgmax e0 0 fun j hj ↦ by
    fin_cases j
    · exact absurd rfl hj
    · dsimp only [e0]; rw [hScore_basis _ 0, hScore_basis 0 0]; simp
    · dsimp only [e0]; rw [hScore_basis _ 0, hScore_basis 0 0]; simp
  have hσ₃_h : h σ₃ = 0 := hArgmax σ₃ 0 fun j hj ↦ by
    fin_cases j
    · exact absurd rfl hj
    · rw [hScore_σ₃ _, hScore_σ₃ 0]; simp; norm_num
    · rw [hScore_σ₃ _, hScore_σ₃ 0]; simp
  have ha1 : P₁.real {ω : Fin 4 | (4 / 5 : ℝ) ≤ povmScore povm (h (σ₁ ω)) (σ₁ ω)} = 3 / 4 := by
    have h0 : (4 / 5 : ℝ) ≤ povmScore povm (h (σ₁ 0)) (σ₁ 0) := by
      rw [show σ₁ 0 = e0 from rfl, he0_h]; dsimp only [e0]; rw [hScore_basis 0 0]; norm_num
    have h1 : (4 / 5 : ℝ) ≤ povmScore povm (h (σ₁ 1)) (σ₁ 1) := by
      rw [show σ₁ 1 = e0 from rfl, he0_h]; dsimp only [e0]; rw [hScore_basis 0 0]; norm_num
    have h2 : (4 / 5 : ℝ) ≤ povmScore povm (h (σ₁ 2)) (σ₁ 2) := by
      rw [show σ₁ 2 = e0 from rfl, he0_h]; dsimp only [e0]; rw [hScore_basis 0 0]; norm_num
    have h3 : ¬ ((4 / 5 : ℝ) ≤ povmScore povm (h (σ₁ 3)) (σ₁ 3)) := by
      rw [show σ₁ 3 = σ₃ from rfl, hσ₃_h, hScore_σ₃ 0]; norm_num
    rw [measureReal_def, PMF.toMeasure_apply p₁ (.of_discrete), tsum_fintype]
    have hind : (∑ i : Fin 4,
        ({ω : Fin 4 | (4 / 5 : ℝ) ≤ povmScore povm (h (σ₁ ω)) (σ₁ ω)} : Set (Fin 4)).indicator
          p₁ i) = (3 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ := by
      simp only [Fin.sum_univ_four]
      rw [Set.indicator_of_mem h0, Set.indicator_of_mem h1, Set.indicator_of_mem h2,
        Set.indicator_of_notMem h3]
      simp only [p₁, PMF.ofFintype_apply, add_zero]
      ring
    rw [hind, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have hpc1 : pcRobustness P₁ (h ∘ σ₁) (h ∘ σ₁) = 1 := by
    have huniv : {ω : Fin 4 | (h ∘ σ₁) ω = (h ∘ σ₁) ω} = Set.univ := by ext ω; simp
    rw [pcRobustness_def, huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
  have hdist1 : ∀ ω, Matrix.traceDist (σ₁ ω) (σ₁ ω) < marginTauBound (4 / 5) := by
    intro ω
    rw [Matrix.traceDist_self]
    exact marginTauBound_pos ⟨by norm_num, by norm_num⟩
  obtain ⟨-, hσ₀_dm, hρ₀_dm, hScore0, hMaxσ₀, _, hDist0, hMaxρ₀⟩ :=
    counterexample_theorem3_submajority_three_class
  let σ₀ : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.diagonal ![(4000 / 10000 : ℂ), 3999 / 10000, 2001 / 10000]
  let ρ₀ : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.diagonal ![(3998 / 10000 : ℂ), 4001 / 10000, 2001 / 10000]
  have hhσ₀ : h σ₀ = 0 := hArgmax σ₀ 0 hMaxσ₀
  have hhρ₀ : h ρ₀ = 1 := hArgmax ρ₀ 1 hMaxρ₀
  have ha2 : (Measure.dirac ()).real
      {ω : Unit | (2 / 5 : ℝ) ≤ povmScore povm (h ((fun _ ↦ σ₀) ω)) ((fun _ ↦ σ₀) ω)} = 1 := by
    have huniv :
        {ω : Unit | (2 / 5 : ℝ) ≤ povmScore povm (h ((fun _ ↦ σ₀) ω)) ((fun _ ↦ σ₀) ω)} =
          Set.univ := by
      ext ⟨⟩
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [hhσ₀, hScore0]
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
  have hpc2 : pcRobustness (Measure.dirac ()) (h ∘ fun _ : Unit ↦ ρ₀)
      (h ∘ fun _ : Unit ↦ σ₀) = 0 := by
    have hempty :
        {ω : Unit | (h ∘ fun _ ↦ ρ₀) ω = (h ∘ fun _ ↦ σ₀) ω} = ∅ := by
      ext ⟨⟩
      simp [hhρ₀, hhσ₀]
    rw [pcRobustness_def, hempty, measureReal_def, measure_empty, ENNReal.toReal_zero]
  refine ⟨⟨P₁, inferInstance, povm, h, σ₁, σ₁, 4 / 5, 3 / 4, hpovm, hArgmax, hσ₁_dm,
    by norm_num, rfl, ha1, rfl, hdist1, hpc1, by rw [hpc1]; norm_num, by rw [hpc1]; norm_num⟩,
    ⟨Measure.dirac (), inferInstance, povm, h, fun _ ↦ σ₀, fun _ ↦ ρ₀, 2 / 5, 1, hpovm,
      hArgmax, fun _ ↦ ⟨hσ₀_dm, hρ₀_dm⟩, by norm_num, rfl, ha2, rfl, fun _ ↦ hDist0, hpc2,
      by rw [hpc2]; norm_num⟩⟩

end AbsenceOfTradeOffs

end Papers.arxiv_2602_15079
