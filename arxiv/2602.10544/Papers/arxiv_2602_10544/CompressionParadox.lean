module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuyang Zhang, Zhen Luo, Chuqiao Gu,
   Jianming Ma, Yebo Cao, Wangming Yuan, Yinzhi Jin, "Bridging the Compression-Precision
   Paradox: A Hybrid Architecture for Clinical EEG Report Generation with Guaranteed Measurement
   Accuracy", arXiv:2602.10544 (v1), https://arxiv.org/abs/2602.10544v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Basic

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Compression-Precision Paradox and Encoder Indistinguishability

Mathematical formalization of Section 3 of
*Bridging the Compression-Precision Paradox: A Hybrid Architecture for Clinical EEG Report
Generation with Guaranteed Measurement Accuracy* (`arXiv:2602.10544v1`):

- Clinical EEG signal representations, compression ratios, clinical measurement tolerances, and
  structured provenance reports.
- Information-theoretic capacity bound $I(X; Z) \le \log_2 |\mathcal{Z}|$ and spectral/temporal
  quantization resolution bounds.
- Theorem 1: unquantized counterexample demonstrating the
  necessity of finite-precision or bounded-codebook constraints, together with the quantized
  codebook pigeonhole theorem and the bounded continuous encoder grid-pigeonhole theorem.

## Main declarations (`Papers.arxiv_2602_10544.*`)

- `compressionRatio`, `freqTolerance`, `durationTolerance`, `amplitudeTolerance`,
  `ProvenanceRecord`, `ClinicalReport`: task definitions and clinical tolerances.
- `mutualInfoBits_le_log2_card`, `mutualInfoBits_le_bitBudget`, `freqResolution`,
  `timeResolution`: information-theoretic and spectral/temporal resolution bounds.
- `unquantized_encoder_counterexample`: refutation of unquantized Theorem 1 without precision
  or range hypotheses.
- `theorem1_quantized_pigeonhole`, `exists_separated_quantized_signals`,
  `theorem1_bounded_continuous_pigeonhole`: repaired finite-precision and bounded-range
  encoder indistinguishability theorems.

## Source correspondence

- `\label{sec:task-definition}` (`sections/3_Problem_Formulation.tex:4-8`): `compressionRatio`,
  `freqTolerance`, `durationTolerance`, `amplitudeTolerance`, `ProvenanceRecord`, `ClinicalReport`.
- `\label{sec:compression-paradox}` (`sections/3_Problem_Formulation.tex:9-13`):
  `mutualInfoBits_le_log2_card`, `mutualInfoBits_le_bitBudget`, `freqResolution`, `timeResolution`.
- Theorem 1 (`sections/3_Problem_Formulation.tex:19-21`): `unquantized_encoder_counterexample`,
  `theorem1_quantized_pigeonhole`, `exists_separated_quantized_signals`,
  `theorem1_bounded_continuous_pigeonhole`.

## Formalization Notes

- Theorem 1 (`sections/3_Problem_Formulation.tex:19-21`) is stated for general encoders
  $f_\theta : \mathbb{R}^{C \times T} \to \mathbb{R}^d$ with $\rho > 100$ without specifying the
  bit-precision parameters $(b, b')$ or range bounds used in its proof;
  `unquantized_encoder_counterexample` shows the literal unquantized statement fails for
  $\delta \le \epsilon_{\mathrm{clinical}}$, while `theorem1_quantized_pigeonhole` and
  `theorem1_bounded_continuous_pigeonhole` establish the repaired statements under explicit
  codebook-precision and bounded-range hypotheses.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2602_10544

/-! ### Section 3.1: Task Definition and Clinical Tolerances -/

/-- Compression ratio $\rho = (C \cdot T) / d$ mapping a $C \times T$ EEG matrix to
$\mathbb{R}^d$. -/
noncomputable def compressionRatio (C T d : ℕ) : ℝ := ((C * T : ℕ) : ℝ) / (d : ℝ)

lemma compressionRatio_def (C T d : ℕ) :
    compressionRatio C T d = ((C * T : ℕ) : ℝ) / (d : ℝ) := rfl

/-- Clinical frequency diagnostic tolerance $\epsilon_f = 0.1\text{ Hz}$. -/
noncomputable def freqTolerance : ℝ := (1 : ℝ) / 10

/-- Clinical event duration diagnostic tolerance $\epsilon_d = 0.5\text{ s}$. -/
noncomputable def durationTolerance : ℝ := (1 : ℝ) / 2

/-- Clinical amplitude diagnostic tolerance $\epsilon_a = 5\ \mu\text{V}$. -/
def amplitudeTolerance : ℝ := 5

/-- Provenance metadata $(v_i, c_i, s_i)$ attached to each extracted clinical measurement. -/
@[ext]
structure ProvenanceRecord (Channel Window : Type*) where
  /-- Extracted quantitative measurement value $v_i$. -/
  value : ℝ
  /-- Source channel or montage descriptor $c_i$. -/
  channel : Channel
  /-- Signal-processing method and window provenance $s_i$. -/
  sourceWindow : Window

/-- Structured clinical EEG report $\mathcal{R} = (\mathcal{T}, \mathcal{V})$ pairing narrative
text with an ordered list of provenance-tracked measurements. -/
@[ext]
structure ClinicalReport (Text Channel Window : Type*) where
  /-- Generated narrative report $\mathcal{T}$. -/
  narrative : Text
  /-- Immutable list of provenance-tracked measurements $\mathcal{V}$. -/
  measurements : List (ProvenanceRecord Channel Window)

/-! ### Section 3.2: Information Capacity and Spectral/Temporal Resolution Bounds -/

/-- Mutual information $I(X; Z)$ measured in bits satisfies $I(X; Z) \le \log_2 |\mathcal{Z}|$
for any discrete latent codebook $\mathcal{Z}$. -/
theorem mutualInfoBits_le_log2_card {Ω X Z : Type*} [MeasurableSpace Ω]
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X} {V : Ω → Z}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    (InformationTheory.mutualInfoRV U V P).toReal / Real.log 2 ≤
      Real.logb 2 (Fintype.card Z) := by
  have : Fintype X := Fintype.ofFinite X
  have hmi : (InformationTheory.mutualInfoRV U V P).toReal ≤
      InformationTheory.shannonEntropyRVReal V P := by
    rw [InformationTheory.toReal_mutualInfoRV_eq_add_sub_joint hU hV,
      InformationTheory.shannonEntropyRVReal_prod_eq_left hU hV]
    have hce : 0 ≤ InformationTheory.condEntropyRVReal V U P :=
      InformationTheory.condEntropyRVReal_nonneg V U P
    linarith
  have hent : InformationTheory.shannonEntropyRVReal V P ≤ Real.log (Fintype.card Z) := by
    rw [InformationTheory.shannonEntropyRVReal_def]
    have hmap : IsProbabilityMeasure (P.map V) :=
      (Measure.isProbabilityMeasure_map_iff hV).mpr inferInstance
    exact InformationTheory.shannonEntropyReal_le_log_card (P.map V)
  rw [Real.logb]
  exact div_le_div_of_nonneg_right (hmi.trans hent) (Real.log_pos one_lt_two).le

/-- Specialization of `mutualInfoBits_le_log2_card` to a $d$-dimensional latent representation
quantized at $b'$ bits per coordinate ($|\mathcal{Z}| = 2^{d b'}$): $I(X; Z) \le d \cdot b'$. -/
theorem mutualInfoBits_le_bitBudget {Ω X Z : Type*} [MeasurableSpace Ω]
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X} {V : Ω → Z}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (d b' : ℕ)
    (hcard : Fintype.card Z ≤ 2 ^ (d * b')) :
    (InformationTheory.mutualInfoRV U V P).toReal / Real.log 2 ≤ ((d * b' : ℕ) : ℝ) := by
  have hbase := mutualInfoBits_le_log2_card hU hV
  have hneΩ : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact IsProbabilityMeasure.ne_zero P (Measure.eq_zero_of_isEmpty P)
  have hposZ : (0 : ℝ) < (Fintype.card Z : ℝ) := by
    have : Nonempty Z := ⟨V hneΩ.some⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hcardReal : (Fintype.card Z : ℝ) ≤ (2 : ℝ) ^ (d * b') := by exact_mod_cast hcard
  have hlog : Real.logb 2 (Fintype.card Z) ≤ Real.logb 2 ((2 : ℝ) ^ (d * b')) :=
    (Real.logb_le_logb one_lt_two hposZ (by positivity)).mpr hcardReal
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog
  exact hbase.trans hlog

/-- Minimum spectral frequency resolution $\Delta f_{\min} = f_s / N$ for sampling rate $f_s$
and window length $N$. -/
noncomputable def freqResolution (fs N : ℝ) : ℝ := fs / N

lemma freqResolution_def (fs N : ℝ) : freqResolution fs N = fs / N := rfl

/-- Minimum temporal step resolution $\Delta t_{\min} = \mathrm{hop} / f_s$. -/
noncomputable def timeResolution (fs hop : ℝ) : ℝ := hop / fs

lemma timeResolution_def (fs hop : ℝ) : timeResolution fs hop = hop / fs := rfl

/-- Whenever $N \cdot \epsilon_f < f_s$ with $0 < N$, spectral bin spacing exceeds clinical
frequency tolerance $\epsilon_f$. -/
theorem freqTolerance_lt_freqResolution {fs N : ℝ} (hN : 0 < N)
    (hfs : N * freqTolerance < fs) : freqTolerance < freqResolution fs N := by
  rw [freqResolution_def, lt_div_iff₀ hN]
  linarith

/-- Whenever $f_s \cdot \epsilon_d < \mathrm{hop}$ with $0 < f_s$, temporal quantization exceeds
clinical duration tolerance $\epsilon_d$. -/
theorem durationTolerance_lt_timeResolution {fs hop : ℝ} (hfs : 0 < fs)
    (hhop : fs * durationTolerance < hop) : durationTolerance < timeResolution fs hop := by
  rw [timeResolution_def, lt_div_iff₀ hfs]
  linarith

/-! ### Section 3.3: Theorem 1 — Counterexample and Repaired Pigeonhole Bounds -/

/-- Counterexample showing that without finite-precision or bounded-range hypotheses, an unquantized
encoder $f_\theta : \mathbb{R}^{C \times T} \to \mathbb{R}^d$ with $\rho > 100$ can separate
clinically distinct signals by strictly more than $\epsilon_{\mathrm{clinical}}$, falsifying
$\|f_\theta(\mathbf{X}_1) - f_\theta(\mathbf{X}_2)\|_2 < \delta$ for $\delta \le \epsilon$. -/
theorem unquantized_encoder_counterexample :
    ∃ (C T d : ℕ) (f : Matrix (Fin C) (Fin T) ℝ → EuclideanSpace ℝ (Fin d))
      (v : Matrix (Fin C) (Fin T) ℝ → ℝ) (ε δ : ℝ),
      100 < compressionRatio C T d ∧ 0 < ε ∧ 0 < δ ∧
      (∀ X₁ X₂, ε < |v X₁ - v X₂| → δ ≤ ‖f X₁ - f X₂‖) ∧
      ∃ X₁ X₂, X₁ ≠ X₂ ∧ ε < |v X₁ - v X₂| := by
  refine ⟨1, 101, 1,
    fun X ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ X 0 0),
    fun X ↦ X 0 0, freqTolerance, freqTolerance / 2, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [compressionRatio]
  · norm_num [freqTolerance]
  · norm_num [freqTolerance]
  · intro X₁ X₂ hv
    have hnorm : ‖(WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ : Fin 1 ↦ X₁ 0 0) -
        (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ : Fin 1 ↦ X₂ 0 0)‖ = |X₁ 0 0 - X₂ 0 0| := by
      rw [EuclideanSpace.norm_eq]
      simp [Real.sqrt_sq_eq_abs]
    rw [hnorm]
    linarith [show (0 : ℝ) < freqTolerance by norm_num [freqTolerance]]
  · refine ⟨0, Matrix.of (fun _ _ ↦ 1), ?_, ?_⟩
    · intro h
      have h0 := congr_fun (congr_fun h 0) 0
      simp at h0
    · norm_num [freqTolerance]

/-- **Theorem 1 (Quantized codebook pigeonhole repair)**: for any quantized encoder
$f_\theta : \mathbb{R}^{C \times T} \to \mathcal{Z}$ into a finite codebook of size
$|\mathcal{Z}| \le 2^{d \cdot b'}$ followed by reconstruction $\mathrm{dec} : \mathcal{Z} \to
\mathbb{R}^d$, any family of $M > 2^{d \cdot b'}$ signals with pairwise clinical measurement
separation $|v(\mathbf{X}_i) - v(\mathbf{X}_j)| > \epsilon_{\mathrm{clinical}} \ge 0$ contains
distinct signals $\mathbf{X}_1 \neq \mathbf{X}_2$ with
$|v(\mathbf{X}_1) - v(\mathbf{X}_2)| > \epsilon_{\mathrm{clinical}}$ and identical embeddings
($\|f_\theta(\mathbf{X}_1) - f_\theta(\mathbf{X}_2)\|_2 = 0 < \delta$). -/
theorem theorem1_quantized_pigeonhole {C T d b' M : ℕ} {Z : Type*} [Fintype Z]
    (hZ : Fintype.card Z ≤ 2 ^ (d * b')) (hM : 2 ^ (d * b') < M)
    (enc : Matrix (Fin C) (Fin T) ℝ → Z)
    (dec : Z → EuclideanSpace ℝ (Fin d))
    (v : Matrix (Fin C) (Fin T) ℝ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (X : Fin M → Matrix (Fin C) (Fin T) ℝ)
    (hsep : ∀ i j : Fin M, i ≠ j → ε < |v (X i) - v (X j)|) :
    ∃ X₁ X₂ : Matrix (Fin C) (Fin T) ℝ,
      X₁ ≠ X₂ ∧ ε < |v X₁ - v X₂| ∧
      ∀ δ : ℝ, 0 < δ → ‖dec (enc X₁) - dec (enc X₂)‖ < δ := by
  have hcard : Fintype.card Z < Fintype.card (Fin M) := by
    rw [Fintype.card_fin]
    exact hZ.trans_lt hM
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin M ↦ enc (X k)) hcard
  refine ⟨X i, X j, ?_, hsep i j hij, fun δ hδ ↦ ?_⟩
  · intro hX
    have hv := hsep i j hij
    rw [hX, sub_self, abs_zero] at hv
    linarith
  · simp [heq, hδ]

/-- Whenever the input bit budget $C \cdot T \cdot b$ exceeds the latent bit budget $d \cdot b'$,
there exist $M = 2^{d \cdot b'} + 1$ distinct $b$-bit quantized signals in $\mathbb{R}^{C \times T}$
whose clinical measurement values are pairwise separated by strictly more than $\epsilon$. -/
theorem exists_separated_quantized_signals {C T d b b' : ℕ}
    (hbudget : d * b' < C * T * b) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ (v : Matrix (Fin C) (Fin T) ℝ → ℝ)
      (X : Fin (2 ^ (d * b') + 1) → Matrix (Fin C) (Fin T) ℝ),
      (∀ i, ∃ q : Fin C → Fin T → Fin (2 ^ b),
        X i = Matrix.of (fun c t ↦ (q c t : ℝ))) ∧
      (∀ i j : Fin (2 ^ (d * b') + 1), i ≠ j → ε < |v (X i) - v (X j)|) := by
  have hpow : 2 ^ (d * b') + 1 ≤ 2 ^ (C * T * b) :=
    Nat.succ_le_of_lt (Nat.pow_lt_pow_right one_lt_two hbudget)
  have hcardEquiv : Fintype.card (Fin C → Fin T → Fin (2 ^ b)) = 2 ^ (C * T * b) := by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  let e : Fin (2 ^ (C * T * b)) ≃ (Fin C → Fin T → Fin (2 ^ b)) :=
    (Fintype.equivFinOfCardEq hcardEquiv).symm
  let qFam : Fin (2 ^ (d * b') + 1) → Fin C → Fin T → Fin (2 ^ b) :=
    fun i ↦ e ⟨i.1, Nat.lt_of_lt_of_le i.2 hpow⟩
  let X : Fin (2 ^ (d * b') + 1) → Matrix (Fin C) (Fin T) ℝ :=
    fun i ↦ Matrix.of (fun c t ↦ (qFam i c t : ℝ))
  classical
  let v : Matrix (Fin C) (Fin T) ℝ → ℝ := fun M ↦
    if h : ∃ q : Fin C → Fin T → Fin (2 ^ b), M = Matrix.of (fun c t ↦ (q c t : ℝ)) then
      (ε + 1) * ((e.symm (Classical.choose h)).1 : ℝ)
    else 0
  have hX_inj : ∀ q₁ q₂ : Fin C → Fin T → Fin (2 ^ b),
      Matrix.of (fun c t ↦ (q₁ c t : ℝ)) = Matrix.of (fun c t ↦ (q₂ c t : ℝ)) → q₁ = q₂ := by
    intro q₁ q₂ hM
    ext c t
    have hct : ((q₁ c t : ℕ) : ℝ) = ((q₂ c t : ℕ) : ℝ) := congr_fun (congr_fun hM c) t
    exact Nat.cast_injective (R := ℝ) hct
  have hv_eval : ∀ i : Fin (2 ^ (d * b') + 1),
      v (X i) = (ε + 1) * (i.1 : ℝ) := by
    intro i
    have hex : ∃ q : Fin C → Fin T → Fin (2 ^ b), X i = Matrix.of (fun c t ↦ (q c t : ℝ)) :=
      ⟨qFam i, rfl⟩
    have hchoose : Classical.choose hex = qFam i :=
      hX_inj _ _ (Classical.choose_spec hex).symm
    have hdite : v (X i) = (ε + 1) * ((e.symm (Classical.choose hex)).1 : ℝ) := by
      dsimp [v]
      split_ifs
      rfl
    rw [hdite, hchoose]
    simp [qFam, e]
  refine ⟨v, X, fun i ↦ ⟨qFam i, rfl⟩, fun i j hij ↦ ?_⟩
  rw [hv_eval i, hv_eval j, ← mul_sub, abs_mul, abs_of_pos (by linarith)]
  have hij_ne : (i.1 : ℝ) ≠ (j.1 : ℝ) := (Nat.cast_injective (R := ℝ)).ne (Fin.val_ne_of_ne hij)
  have habs : (1 : ℝ) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| := by
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · have hle : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_neg (by linarith)]
      linarith
    · exact absurd heq (Fin.val_ne_of_ne hij)
    · have hle : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [abs_of_pos (by linarith)]
      linarith
  nlinarith

private noncomputable def coordBin (R : ℝ) (N : ℕ) (y : ℝ) : Fin (N + 1) :=
  ⟨min ⌊(y + R) * ((N + 1 : ℕ) : ℝ) / (2 * R)⌋₊ N, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

private lemma coordBin_sub_abs_le {R : ℝ} (hR : 0 < R) (N : ℕ) {y₁ y₂ : ℝ}
    (hy₁ : |y₁| ≤ R) (hy₂ : |y₂| ≤ R) (heq : coordBin R N y₁ = coordBin R N y₂) :
    |y₁ - y₂| ≤ 2 * R / ((N + 1 : ℕ) : ℝ) := by
  have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  have h2R : 0 < 2 * R := by linarith
  have hbound : ∀ {y : ℝ}, |y| ≤ R →
      ((coordBin R N y : ℕ) : ℝ) * (2 * R / ((N + 1 : ℕ) : ℝ)) ≤ y + R ∧
      y + R ≤ (((coordBin R N y : ℕ) + 1 : ℕ) : ℝ) * (2 * R / ((N + 1 : ℕ) : ℝ)) := by
    intro y hy
    obtain ⟨hyL, hyU⟩ := abs_le.mp hy
    set t : ℝ := (y + R) * ((N + 1 : ℕ) : ℝ) / (2 * R)
    have ht0 : 0 ≤ t := div_nonneg (mul_nonneg (by linarith) hNpos.le) h2R.le
    have htN : t ≤ ((N + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ h2R]
      nlinarith
    have hmin_eq : (coordBin R N y : ℕ) = min ⌊t⌋₊ N := rfl
    by_cases hlt : ⌊t⌋₊ ≤ N
    · rw [hmin_eq, Nat.min_eq_left hlt]
      have hfl1 : ((⌊t⌋₊ : ℕ) : ℝ) ≤ t := Nat.floor_le ht0
      have hfl2 : t ≤ (((⌊t⌋₊ + 1 : ℕ) : ℝ)) := by
        push_cast
        linarith [Nat.lt_floor_add_one t]
      constructor
      · rw [← le_div_iff₀ (div_pos h2R hNpos), div_div_eq_mul_div]
        exact hfl1
      · rw [← div_le_iff₀ (div_pos h2R hNpos), div_div_eq_mul_div]
        exact hfl2
    · push Not at hlt
      have hge : N + 1 ≤ ⌊t⌋₊ := hlt
      have hfl : ((N + 1 : ℕ) : ℝ) ≤ t := (Nat.cast_le.mpr hge).trans (Nat.floor_le ht0)
      have ht_eq : t = ((N + 1 : ℕ) : ℝ) := le_antisymm htN hfl
      rw [hmin_eq, Nat.min_eq_right hlt.le]
      have hyR : y + R = 2 * R := by
        have hmul := congr_arg (· * (2 * R)) ht_eq
        dsimp [t] at hmul
        rw [div_mul_cancel₀ _ h2R.ne'] at hmul
        have hmul' : (y + R) * ((N + 1 : ℕ) : ℝ) = (2 * R) * ((N + 1 : ℕ) : ℝ) := by linarith
        exact mul_right_cancel₀ hNpos.ne' hmul'
      rw [hyR]
      constructor
      · rw [div_eq_mul_inv, ← mul_assoc, mul_comm _ (2 * R), mul_assoc]
        exact mul_le_of_le_one_right h2R.le (mul_inv_le_one_of_le₀
          (Nat.cast_le.mpr (Nat.le_succ N)) hNpos.le)
      · rw [div_eq_mul_inv, ← mul_assoc, mul_comm _ (2 * R), mul_assoc, mul_inv_cancel₀ hNpos.ne',
          mul_one]
  have h1 := hbound hy₁
  have h2 := hbound hy₂
  rw [heq] at h1
  push_cast at h1 h2 ⊢
  rw [abs_le]
  constructor <;> linarith

/-- **Theorem 1 (Bounded continuous encoder grid-pigeonhole repair)**: for any encoder
$f_\theta : \mathbb{R}^{C \times T} \to \mathbb{R}^d$ bounded in $\ell^\infty$ by $R > 0$ and any
tolerance $\delta > 0$, if $M > (\lceil 2 R \sqrt{d} / \delta \rceil_+ + 1)^d$ signals have
pairwise clinical separation $|v(\mathbf{X}_i) - v(\mathbf{X}_j)| > \epsilon_{\mathrm{clinical}}
\ge 0$, then there exist distinct $\mathbf{X}_1 \neq \mathbf{X}_2$ with
$|v(\mathbf{X}_1) - v(\mathbf{X}_2)| > \epsilon_{\mathrm{clinical}}$ and
$\|f_\theta(\mathbf{X}_1) - f_\theta(\mathbf{X}_2)\|_2 < \delta$. -/
theorem theorem1_bounded_continuous_pigeonhole {C T d M : ℕ}
    (f : Matrix (Fin C) (Fin T) ℝ → EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) (hfR : ∀ X k, |f X k| ≤ R)
    {δ : ℝ} (hδ : 0 < δ)
    (hM : (⌈2 * R * Real.sqrt d / δ⌉₊ + 1) ^ d < M)
    (v : Matrix (Fin C) (Fin T) ℝ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (X : Fin M → Matrix (Fin C) (Fin T) ℝ)
    (hsep : ∀ i j : Fin M, i ≠ j → ε < |v (X i) - v (X j)|) :
    ∃ X₁ X₂ : Matrix (Fin C) (Fin T) ℝ,
      X₁ ≠ X₂ ∧ ε < |v X₁ - v X₂| ∧ ‖f X₁ - f X₂‖ < δ := by
  set N : ℕ := ⌈2 * R * Real.sqrt d / δ⌉₊
  let cell : Fin M → (Fin d → Fin (N + 1)) := fun i k ↦ coordBin R N (f (X i) k)
  have hcard : Fintype.card (Fin d → Fin (N + 1)) < Fintype.card (Fin M) := by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    exact hM
  obtain ⟨i, j, hij, hcell⟩ := Fintype.exists_ne_map_eq_of_card_lt cell hcard
  have hXne : X i ≠ X j := by
    intro hX
    have hv := hsep i j hij
    rw [hX, sub_self, abs_zero] at hv
    linarith
  refine ⟨X i, X j, hXne, hsep i j hij, ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : f (X i) - f (X j) = 0 := by ext k; exact Fin.elim0 k
    rw [hzero, norm_zero]
    exact hδ
  · have hcoord : ∀ k : Fin d, |(f (X i) - f (X j)) k| ≤ 2 * R / ((N + 1 : ℕ) : ℝ) := fun k ↦ by
      simpa using coordBin_sub_abs_le hR N (hfR (X i) k) (hfR (X j) k) (congr_fun hcell k)
    have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
    have hnormSq : ‖f (X i) - f (X j)‖ ^ 2 ≤ (d : ℝ) * (2 * R / ((N + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ k : Fin d, ‖(f (X i) - f (X j)) k‖ ^ 2
          ≤ ∑ _k : Fin d, (2 * R / ((N + 1 : ℕ) : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs]
            exact sq_le_sq.mpr (by
              rw [abs_of_nonneg (div_nonneg (by linarith) hNpos.le)]
              exact hcoord k)
        _ = (d : ℝ) * (2 * R / ((N + 1 : ℕ) : ℝ)) ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ]
    have hnorm : ‖f (X i) - f (X j)‖ ≤ 2 * R * Real.sqrt d / ((N + 1 : ℕ) : ℝ) := by
      have hrhs_nonneg : 0 ≤ 2 * R * Real.sqrt d / ((N + 1 : ℕ) : ℝ) :=
        div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) hNpos.le
      refine le_of_sq_le_sq ?_ hrhs_nonneg
      calc ‖f (X i) - f (X j)‖ ^ 2
          ≤ (d : ℝ) * (2 * R / ((N + 1 : ℕ) : ℝ)) ^ 2 := hnormSq
        _ = (2 * R * Real.sqrt d / ((N + 1 : ℕ) : ℝ)) ^ 2 := by
            symm
            rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
            ring
    have hceil : 2 * R * Real.sqrt d / δ < ((N + 1 : ℕ) : ℝ) := by
      have h1 : 2 * R * Real.sqrt d / δ ≤ (N : ℝ) := Nat.le_ceil _
      push_cast
      linarith
    have hlt : 2 * R * Real.sqrt d / ((N + 1 : ℕ) : ℝ) < δ := by
      rw [div_lt_iff₀ hNpos]
      rw [div_lt_iff₀ hδ] at hceil
      linarith
    exact hnorm.trans_lt hlt

end Papers.arxiv_2602_10544
