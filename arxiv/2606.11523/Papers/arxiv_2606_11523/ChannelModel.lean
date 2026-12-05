module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Saif, Shahrokh Valaee, "Maximizing
   Connectivity of Uplink RIS-Assisted UAV Networks", arXiv:2606.11523 (v1),
   https://arxiv.org/abs/2606.11523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Nakagami.Moments

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Notation
import Mathlib.Tactic.Positivity

/-!
# Uplink RIS-Assisted UAV Channel Model, Coherent Phase Alignment, and SINR

Formalization of Section II, `\eqref{exact}`, and the expectation derivation
`\eqref{appro1}` of Mohammed Saif and Shahrokh Valaee, *Maximizing Connectivity of Uplink
RIS-Assisted UAV Networks* (`arXiv:2606.11523v1`):

1. **System and channel parameters (`UplinkRisChannel`)**: $M$ single-antenna UEs, $K$
   single-antenna UAVs, $N$ passive RIS elements virtually partitioned into $K_{\mathrm{RIS}}$
   subsets with designated element counts $N_k = \lceil \alpha_k N \rceil$, direct UE-UAV
   fading $(g_{m,k}^{\mathrm{MK}}, \beta_{m,k}^{\mathrm{MK}})$, UE-RIS $(g_{n,m}^{\mathrm{MR}},
   \beta_m^{\mathrm{MR}})$, RIS-UAV $(g_{n,k}^{\mathrm{RK}}, \beta_k^{\mathrm{RK}})$, and
   cascaded reflection $g_{m,n,k}^{\mathrm{MRK}} = g_{n,m}^{\mathrm{MR}} g_{n,k}^{\mathrm{RK}}$.
2. **Coherent phase alignment and SINR (`\eqref{exact}`, `\eqref{appro1}`)**: polar channel form
   $|g|e^{-j\phi}$, coherent cancellation $g_{m,n,k}^{\mathrm{MRK}} e^{j(\phi_{n,m}+\psi_{n,k})}
   = |g_{n,m}^{\mathrm{MR}}||g_{n,k}^{\mathrm{RK}}|$, exact SINR over a disjoint RIS partition,
   and expected SINR formula `\eqref{appro1}`.
3. **Double-Nakagami-$f$ moments via `TauCeti.Probability.nakagamiMeasure`**: exact first/second
   moments of independent unit-spread Nakagami-$f$ amplitudes, product factor
   $z(f_1, f_2) = \frac{1}{f_1 f_2} \frac{\Gamma(f_1+1/2)^2}{\Gamma(f_1)^2}
   \frac{\Gamma(f_2+1/2)^2}{\Gamma(f_2)^2}$, first/second moments and positive variance of
   $Q = \sum_{n=1}^N |g_{n,m}^{\mathrm{MR}}||g_{n,k}^{\mathrm{RK}}|$, and independent cross-term
   cancellation in the expected signal power.

## Main declarations

- `Papers.arxiv_2606_11523.UplinkRisChannel`, `Papers.arxiv_2606_11523.sampleChannel`
- `Papers.arxiv_2606_11523.cascadedGain`, `Papers.arxiv_2606_11523.designatedElements`
- `Papers.arxiv_2606_11523.polarChannel`, `Papers.arxiv_2606_11523.cascaded_phase_alignment`,
  `Papers.arxiv_2606_11523.alignedPhase`,
  `Papers.arxiv_2606_11523.mul_cascaded_exp_alignedPhase`
- `Papers.arxiv_2606_11523.exactSinrNumerator`, `Papers.arxiv_2606_11523.exactSinrDenominator`,
  `Papers.arxiv_2606_11523.exactSinr`, `Papers.arxiv_2606_11523.interferencePower`,
  `Papers.arxiv_2606_11523.expectedSinr`, `Papers.arxiv_2606_11523.expectedSinr_nonneg`,
  `Papers.arxiv_2606_11523.expectedSinr_mono`,
  `Papers.arxiv_2606_11523.expectedSinrNumerator_of_indep`
- `Papers.arxiv_2606_11523.nakagamiProductFactor`,
  `Papers.arxiv_2606_11523.nakagamiProductFactor_pos`,
  `Papers.arxiv_2606_11523.nakagamiProductFactor_lt_one`,
  `Papers.arxiv_2606_11523.nakagamiProduct_expectation_sq`,
  `Papers.arxiv_2606_11523.nakagamiProduct_secondMoment`,
  `Papers.arxiv_2606_11523.nakagamiSum_expectation_sq`,
  `Papers.arxiv_2606_11523.nakagamiSum_secondMoment`,
  `Papers.arxiv_2606_11523.nakagamiSum_variance`

## Source correspondence

Corresponds to `Globecom2027.tex`, Section II,
Equation `\eqref{exact}`, and Section IV-B lines 439–442 (`\eqref{appro1}`).

## Formalization notes

In the proof of Proposition 2 (`Globecom2027.tex`, line 439), the second moment
$\mathbb{E}[Q^2]$ of $Q = \sum_{n=1}^N |g_{n,m}^{\mathrm{MR}}||g_{n,k}^{\mathrm{RK}}|$ is
evaluated as $N^2 z$, which equals $(\mathbb{E}[Q])^2$ rather than
$\mathbb{E}[Q^2] = N + N(N - 1)z$; the variance $\mathrm{Var}(Q) = N(1 - z)$ is strictly positive
for $N \ge 1$ and $f_1, f_2 > 0$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

namespace Papers.arxiv_2606_11523

/-! ### 1. System and Channel Parameters -/

/-- Physical channel, path-loss, and power parameters for an uplink RIS-assisted UAV network with
`numUes` UEs, `numUavs` UAVs, `numRisElements` passive RIS elements, and `numPartitions` virtual
RIS partitions. -/
@[ext]
structure UplinkRisChannel where
  /-- Number of single-antenna UEs $M$. -/
  numUes : ℕ
  /-- Number of single-antenna UAVs $K$. -/
  numUavs : ℕ
  /-- Number of passive RIS elements $N$. -/
  numRisElements : ℕ
  /-- Number of virtual RIS partitions $K_{\mathrm{RIS}}$. -/
  numPartitions : ℕ
  /-- UE transmit power $p > 0$. -/
  transmitPower : ℝ
  /-- Additive white Gaussian noise power density $N_0 > 0$. -/
  noisePower : ℝ
  /-- Direct UE-to-UAV small-scale fading coefficients $g_{m,k}^{\mathrm{MK}}$. -/
  directGain : Fin numUes → Fin numUavs → ℂ
  /-- UE-to-RIS small-scale fading coefficients $g_{n,m}^{\mathrm{MR}}$. -/
  ueRisGain : Fin numRisElements → Fin numUes → ℂ
  /-- RIS-to-UAV small-scale fading coefficients $g_{n,k}^{\mathrm{RK}}$. -/
  risUavGain : Fin numRisElements → Fin numUavs → ℂ
  /-- Direct UE-to-UAV large-scale path-loss coefficients $\beta_{m,k}^{\mathrm{MK}} \ge 0$. -/
  directPathLoss : Fin numUes → Fin numUavs → ℝ
  /-- UE-to-RIS large-scale path-loss coefficients $\beta_m^{\mathrm{MR}} \ge 0$. -/
  ueRisPathLoss : Fin numUes → ℝ
  /-- RIS-to-UAV large-scale path-loss coefficients $\beta_k^{\mathrm{RK}} \ge 0$. -/
  risUavPathLoss : Fin numUavs → ℝ
  /-- Positivity of UE transmit power. -/
  transmitPower_pos : 0 < transmitPower
  /-- Positivity of AWGN noise power. -/
  noisePower_pos : 0 < noisePower
  /-- Nonnegativity of direct path-loss. -/
  directPathLoss_nonneg : ∀ m k, 0 ≤ directPathLoss m k
  /-- Nonnegativity of UE-to-RIS path-loss. -/
  ueRisPathLoss_nonneg : ∀ m, 0 ≤ ueRisPathLoss m
  /-- Nonnegativity of RIS-to-UAV path-loss. -/
  risUavPathLoss_nonneg : ∀ k, 0 ≤ risUavPathLoss k

/-- Concrete non-degenerate channel instance with 2 UEs, 3 UAVs, 100 RIS elements, and 2 virtual
partitions matching the Section V parameter regime. -/
noncomputable def sampleChannel : UplinkRisChannel where
  numUes := 2
  numUavs := 3
  numRisElements := 100
  numPartitions := 2
  transmitPower := 1 / 5
  noisePower := 1
  directGain := fun _ _ ↦ 1
  ueRisGain := fun _ _ ↦ 1
  risUavGain := fun _ _ ↦ 1
  directPathLoss := fun _ _ ↦ 1 / 100
  ueRisPathLoss := fun _ ↦ 1 / 10
  risUavPathLoss := fun _ ↦ 1 / 10
  transmitPower_pos := by norm_num
  noisePower_pos := by norm_num
  directPathLoss_nonneg := fun _ _ ↦ by norm_num
  ueRisPathLoss_nonneg := fun _ ↦ by norm_num
  risUavPathLoss_nonneg := fun _ ↦ by norm_num

/-- Definitional values for `sampleChannel`. -/
@[simp, grind =]
lemma sampleChannel_numUes : sampleChannel.numUes = 2 := rfl

@[simp, grind =]
lemma sampleChannel_numUavs : sampleChannel.numUavs = 3 := rfl

@[simp, grind =]
lemma sampleChannel_numRisElements : sampleChannel.numRisElements = 100 := rfl

@[simp, grind =]
lemma sampleChannel_numPartitions : sampleChannel.numPartitions = 2 := rfl

@[simp, grind =]
lemma sampleChannel_transmitPower : sampleChannel.transmitPower = 1 / 5 := rfl

@[simp, grind =]
lemma sampleChannel_noisePower : sampleChannel.noisePower = 1 := rfl

@[simp, grind =]
lemma sampleChannel_directPathLoss (m : Fin 2) (k : Fin 3) :
    sampleChannel.directPathLoss m k = 1 / 100 := rfl

@[simp, grind =]
lemma sampleChannel_ueRisPathLoss (m : Fin 2) : sampleChannel.ueRisPathLoss m = 1 / 10 := rfl

@[simp, grind =]
lemma sampleChannel_risUavPathLoss (k : Fin 3) : sampleChannel.risUavPathLoss k = 1 / 10 := rfl

/-- Cascaded small-scale fading coefficient $g_{m,n,k}^{\mathrm{MRK}} = g_{n,m}^{\mathrm{MR}}
g_{n,k}^{\mathrm{RK}}$ from $\mathrm{UE}_m$ to $\mathrm{UAV}_k$ through the $n$-th RIS
element. -/
def cascadedGain (C : UplinkRisChannel) (m : Fin C.numUes) (n : Fin C.numRisElements)
    (k : Fin C.numUavs) : ℂ :=
  C.ueRisGain n m * C.risUavGain n k

/-- Definitional unfolding of `cascadedGain`. -/
lemma cascadedGain_def (C : UplinkRisChannel) (m : Fin C.numUes) (n : Fin C.numRisElements)
    (k : Fin C.numUavs) :
    cascadedGain C m n k = C.ueRisGain n m * C.risUavGain n k := rfl

/-- Number of RIS elements $N_k = \lceil \alpha_k N \rceil$ designated for $\mathrm{UAV}_k$. -/
noncomputable def designatedElements (N : ℕ) (α : ℝ) : ℕ := Nat.ceil (α * N)

/-- Definitional unfolding of `designatedElements`. -/
lemma designatedElements_def (N : ℕ) (α : ℝ) :
    designatedElements N α = Nat.ceil (α * N) := rfl

@[simp, grind =]
lemma designatedElements_zero (N : ℕ) : designatedElements N 0 = 0 := by
  simp [designatedElements_def]

/-- Whenever $\alpha \le 1$, at most $N$ RIS elements are designated. -/
theorem designatedElements_le (N : ℕ) {α : ℝ} (hα : α ≤ 1) :
    designatedElements N α ≤ N := by
  rw [designatedElements_def, Nat.ceil_le]
  calc α * (N : ℝ) ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg N)
    _ = N := one_mul _

/-! ### 2. Coherent Phase Alignment and SINR Expressions -/

/-- Polar channel representation $a e^{-j \phi}$ with amplitude $a$ and phase $\phi$. -/
noncomputable def polarChannel (amp phase : ℝ) : ℂ :=
  (amp : ℂ) * Complex.exp (-Complex.I * phase)

/-- Definitional unfolding of `polarChannel`. -/
lemma polarChannel_def (amp phase : ℝ) :
    polarChannel amp phase = (amp : ℂ) * Complex.exp (-Complex.I * phase) := rfl

/-- Magnitude of `polarChannel amp phase` for nonnegative amplitude `amp ≥ 0`. -/
theorem norm_polarChannel {amp : ℝ} (hamp : 0 ≤ amp) (phase : ℝ) :
    ‖polarChannel amp phase‖ = amp := by
  rw [polarChannel_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hamp]
  have hunit : ‖Complex.exp (-Complex.I * phase)‖ = 1 := by
    rw [show (-Complex.I * (phase : ℂ)) = ((-phase : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hunit, mul_one]

/-- Coherent phase cancellation for a cascaded RIS reflection:
$(a_1 e^{-j\phi})(a_2 e^{-j\psi}) e^{j\theta} = a_1 a_2 e^{j(\theta - \phi - \psi)}$. -/
theorem cascaded_phase_shift (a₁ a₂ φ ψ θ : ℝ) :
    polarChannel a₁ φ * polarChannel a₂ ψ * Complex.exp (Complex.I * θ) =
      ((a₁ * a₂ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ - φ - ψ)) := by
  simp only [polarChannel_def, Complex.ofReal_mul]
  calc ((a₁ : ℂ) * Complex.exp (-Complex.I * φ)) *
        ((a₂ : ℂ) * Complex.exp (-Complex.I * ψ)) * Complex.exp (Complex.I * θ)
      = ((a₁ : ℂ) * (a₂ : ℂ)) *
          (Complex.exp (-Complex.I * φ) * Complex.exp (-Complex.I * ψ) *
            Complex.exp (Complex.I * θ)) := by ring
    _ = ((a₁ : ℂ) * (a₂ : ℂ)) *
          Complex.exp (-Complex.I * φ + -Complex.I * ψ + Complex.I * θ) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
    _ = ((a₁ : ℂ) * (a₂ : ℂ)) * Complex.exp (Complex.I * (θ - φ - ψ)) := by
        congr 2; ring

/-- When the RIS element phase shift satisfies $\theta = \phi + \psi$, the cascaded reflection
becomes purely real and equals the product of channel amplitudes $a_1 a_2$. -/
theorem cascaded_phase_alignment (a₁ a₂ φ ψ : ℝ) :
    polarChannel a₁ φ * polarChannel a₂ ψ * Complex.exp (Complex.I * (φ + ψ)) =
      ((a₁ * a₂ : ℝ) : ℂ) := by
  rw [← Complex.ofReal_add, cascaded_phase_shift]
  have h0 : ((φ + ψ : ℝ) : ℂ) - (φ : ℂ) - (ψ : ℂ) = 0 := by push_cast; ring
  rw [h0, mul_zero, Complex.exp_zero, mul_one]

/-- Optimal phase shift $\theta = -(\arg g_1 + \arg g_2)$ aligning a pair of complex gains
`g₁, g₂ : ℂ` into a nonnegative real product `‖g₁‖ * ‖g₂‖`. -/
noncomputable def alignedPhase (g₁ g₂ : ℂ) : ℝ := -(Complex.arg g₁ + Complex.arg g₂)

/-- Definitional unfolding of `alignedPhase`. -/
lemma alignedPhase_def (g₁ g₂ : ℂ) :
    alignedPhase g₁ g₂ = -(Complex.arg g₁ + Complex.arg g₂) := rfl

/-- Multiplying `g₁ * g₂` by `exp (I * alignedPhase g₁ g₂)` yields the real product
`‖g₁‖ * ‖g₂‖`. -/
theorem mul_cascaded_exp_alignedPhase (g₁ g₂ : ℂ) :
    g₁ * g₂ * Complex.exp (Complex.I * alignedPhase g₁ g₂) =
      ((‖g₁‖ * ‖g₂‖ : ℝ) : ℂ) := by
  have h1 : g₁ = (‖g₁‖ : ℂ) * Complex.exp (Complex.I * Complex.arg g₁) := by
    simpa [mul_comm] using (Complex.norm_mul_exp_arg_mul_I g₁).symm
  have h2 : g₂ = (‖g₂‖ : ℂ) * Complex.exp (Complex.I * Complex.arg g₂) := by
    simpa [mul_comm] using (Complex.norm_mul_exp_arg_mul_I g₂).symm
  rw [alignedPhase_def]
  have hexp :
      Complex.exp (Complex.I * Complex.arg g₁) * Complex.exp (Complex.I * Complex.arg g₂) *
        Complex.exp (Complex.I * (-(Complex.arg g₁ + Complex.arg g₂) : ℝ)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    have hzero : Complex.I * Complex.arg g₁ + Complex.I * Complex.arg g₂ +
        Complex.I * (-(Complex.arg g₁ + Complex.arg g₂) : ℝ) = 0 := by
      push_cast; ring
    rw [hzero, Complex.exp_zero]
  calc g₁ * g₂ * Complex.exp (Complex.I * (-(Complex.arg g₁ + Complex.arg g₂) : ℝ))
      = ((‖g₁‖ : ℂ) * Complex.exp (Complex.I * Complex.arg g₁)) *
          ((‖g₂‖ : ℂ) * Complex.exp (Complex.I * Complex.arg g₂)) *
          Complex.exp (Complex.I * (-(Complex.arg g₁ + Complex.arg g₂) : ℝ)) := by
        nth_rw 1 [h1]
        nth_rw 1 [h2]
    _ = (‖g₁‖ : ℂ) * (‖g₂‖ : ℂ) *
          (Complex.exp (Complex.I * Complex.arg g₁) * Complex.exp (Complex.I * Complex.arg g₂) *
            Complex.exp (Complex.I * (-(Complex.arg g₁ + Complex.arg g₂) : ℝ))) := by ring
    _ = ((‖g₁‖ * ‖g₂‖ : ℝ) : ℂ) := by rw [hexp, mul_one, Complex.ofReal_mul]

/-- Exact signal power numerator in `\eqref{exact}` for $\mathrm{UE}_m \to \mathrm{UAV}_k$
under RIS element partition `alloc` (mapping each UAV to its disjoint set of RIS elements) and
element phase shifts `θ`. -/
noncomputable def exactSinrNumerator (C : UplinkRisChannel) (m : Fin C.numUes)
    (k : Fin C.numUavs) (alloc : Fin C.numUavs → Finset (Fin C.numRisElements))
    (θ : Fin C.numRisElements → ℝ) : ℝ :=
  let directTerm : ℂ :=
    ((Real.sqrt (C.directPathLoss m k) : ℝ) : ℂ) * C.directGain m k
  let alignedTerm : ℂ :=
    ((Real.sqrt (C.ueRisPathLoss m * C.risUavPathLoss k) : ℝ) : ℂ) *
      ∑ n ∈ alloc k, cascadedGain C m n k * Complex.exp (Complex.I * θ n)
  let nonAlignedTerm : ℂ :=
    ∑ k' : Fin C.numUavs, if k' = k then (0 : ℂ) else
      ((Real.sqrt (C.ueRisPathLoss m * C.risUavPathLoss k') : ℝ) : ℂ) *
        ∑ n' ∈ alloc k', cascadedGain C m n' k' * Complex.exp (Complex.I * θ n')
  C.transmitPower * ‖directTerm + alignedTerm + nonAlignedTerm‖ ^ 2

/-- Definitional unfolding of `exactSinrNumerator`. -/
lemma exactSinrNumerator_def (C : UplinkRisChannel) (m : Fin C.numUes)
    (k : Fin C.numUavs) (alloc : Fin C.numUavs → Finset (Fin C.numRisElements))
    (θ : Fin C.numRisElements → ℝ) :
    exactSinrNumerator C m k alloc θ =
      C.transmitPower *
        ‖((Real.sqrt (C.directPathLoss m k) : ℝ) : ℂ) * C.directGain m k +
          ((Real.sqrt (C.ueRisPathLoss m * C.risUavPathLoss k) : ℝ) : ℂ) *
            ∑ n ∈ alloc k, cascadedGain C m n k * Complex.exp (Complex.I * θ n) +
          ∑ k' : Fin C.numUavs, if k' = k then (0 : ℂ) else
            ((Real.sqrt (C.ueRisPathLoss m * C.risUavPathLoss k') : ℝ) : ℂ) *
              ∑ n' ∈ alloc k', cascadedGain C m n' k' * Complex.exp (Complex.I * θ n')‖ ^ 2 :=
  rfl

/-- Under coherent phase alignment $\theta_n = \mathrm{alignedPhase}(g_{n,m}^{\mathrm{MR}},
g_{n,k}^{\mathrm{RK}})$ on `alloc k`, the aligned RIS reflection sum equals the real sum of
cascaded channel amplitudes. -/
theorem aligned_ris_sum_eq_norm_sum (C : UplinkRisChannel) (m : Fin C.numUes)
    (k : Fin C.numUavs) (alloc : Fin C.numUavs → Finset (Fin C.numRisElements))
    (θ : Fin C.numRisElements → ℝ)
    (hθ : ∀ n ∈ alloc k, θ n = alignedPhase (C.ueRisGain n m) (C.risUavGain n k)) :
    ∑ n ∈ alloc k, cascadedGain C m n k * Complex.exp (Complex.I * θ n) =
      ((∑ n ∈ alloc k, ‖C.ueRisGain n m‖ * ‖C.risUavGain n k‖ : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [cascadedGain_def, hθ n hn, mul_cascaded_exp_alignedPhase]

/-- Exact instantaneous multi-user interference-plus-noise denominator
$\sum_{m' \ne m} p \beta_{m',k}^{\mathrm{MK}} |g_{m',k}^{\mathrm{MK}}|^2 + N_0$ at
$\mathrm{UAV}_k$. -/
noncomputable def exactSinrDenominator (C : UplinkRisChannel) (m : Fin C.numUes)
    (k : Fin C.numUavs) : ℝ :=
  (∑ m' : Fin C.numUes,
      if m' = m then 0 else C.transmitPower * C.directPathLoss m' k * ‖C.directGain m' k‖ ^ 2) +
    C.noisePower

/-- Definitional unfolding of `exactSinrDenominator`. -/
lemma exactSinrDenominator_def (C : UplinkRisChannel) (m : Fin C.numUes)
    (k : Fin C.numUavs) :
    exactSinrDenominator C m k =
      (∑ m' : Fin C.numUes,
        if m' = m then 0 else C.transmitPower * C.directPathLoss m' k * ‖C.directGain m' k‖ ^ 2) +
        C.noisePower := rfl

/-- Strict positivity of `exactSinrDenominator`. -/
theorem exactSinrDenominator_pos (C : UplinkRisChannel) (m : Fin C.numUes) (k : Fin C.numUavs) :
    0 < exactSinrDenominator C m k := by
  rw [exactSinrDenominator_def]
  have hsum : 0 ≤ ∑ m' : Fin C.numUes,
      if m' = m then 0 else C.transmitPower * C.directPathLoss m' k * ‖C.directGain m' k‖ ^ 2 := by
    refine Finset.sum_nonneg fun m' _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg C.transmitPower_pos.le (C.directPathLoss_nonneg m' k))
        (sq_nonneg _)
  linarith [C.noisePower_pos]

/-- Exact instantaneous SINR at $\mathrm{UAV}_k$ for $\mathrm{UE}_m$ under RIS partition
`alloc` and phase vector `θ`. -/
noncomputable def exactSinr (C : UplinkRisChannel) (m : Fin C.numUes) (k : Fin C.numUavs)
    (alloc : Fin C.numUavs → Finset (Fin C.numRisElements)) (θ : Fin C.numRisElements → ℝ) :
    ℝ :=
  exactSinrNumerator C m k alloc θ / exactSinrDenominator C m k

/-- Definitional unfolding of `exactSinr`. -/
lemma exactSinr_def (C : UplinkRisChannel) (m : Fin C.numUes) (k : Fin C.numUavs)
    (alloc : Fin C.numUavs → Finset (Fin C.numRisElements)) (θ : Fin C.numRisElements → ℝ) :
    exactSinr C m k alloc θ =
      exactSinrNumerator C m k alloc θ / exactSinrDenominator C m k := rfl

/-- Nonnegativity of `exactSinr`. -/
theorem exactSinr_nonneg (C : UplinkRisChannel) (m : Fin C.numUes) (k : Fin C.numUavs)
    (alloc : Fin C.numUavs → Finset (Fin C.numRisElements)) (θ : Fin C.numRisElements → ℝ) :
    0 ≤ exactSinr C m k alloc θ := by
  rw [exactSinr_def, exactSinrNumerator_def]
  exact div_nonneg (mul_nonneg C.transmitPower_pos.le (sq_nonneg _))
    (exactSinrDenominator_pos C m k).le

/-- Multi-user expected direct-link interference power $\tilde{\gamma}_k = \sum_{m' \neq m}
p \beta_{m',k}^{\mathrm{MK}}$ at $\mathrm{UAV}_k$. -/
def interferencePower (C : UplinkRisChannel) (m : Fin C.numUes) (k : Fin C.numUavs) : ℝ :=
  ∑ m' : Fin C.numUes, if m' = m then 0 else C.transmitPower * C.directPathLoss m' k

/-- Definitional unfolding of `interferencePower`. -/
lemma interferencePower_def (C : UplinkRisChannel) (m : Fin C.numUes) (k : Fin C.numUavs) :
    interferencePower C m k =
      ∑ m' : Fin C.numUes, if m' = m then 0 else C.transmitPower * C.directPathLoss m' k := rfl

/-- Nonnegativity of multi-user interference power. -/
theorem interferencePower_nonneg (C : UplinkRisChannel) (m : Fin C.numUes)
    (k : Fin C.numUavs) :
    0 ≤ interferencePower C m k := by
  rw [interferencePower_def]
  refine Finset.sum_nonneg fun m' _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg C.transmitPower_pos.le (C.directPathLoss_nonneg m' k)

/-- Positivity of total interference-plus-noise power $\tilde{\gamma}_k + N_0$. -/
theorem interferencePlusNoise_pos (C : UplinkRisChannel) (m : Fin C.numUes)
    (k : Fin C.numUavs) :
    0 < interferencePower C m k + C.noisePower :=
  add_pos_of_nonneg_of_pos (interferencePower_nonneg C m k) C.noisePower_pos

/-- Expected SINR expression `\eqref{appro1}` for $\mathrm{UE}_m \xrightarrow{\mathrm{RIS}}
\mathrm{UAV}_k$ with RIS partition fraction $\alpha$ and double-Nakagami moment factor $z$:
$$\mathrm{SINR}_k(\alpha) = \frac{p \bigl(\beta_{m,k}^{\mathrm{MK}} + \beta_m^{\mathrm{MR}}
\beta_k^{\mathrm{RK}} \alpha^2 N^2 z\bigr)}{\tilde{\gamma}_k + N_0}.$$ -/
noncomputable def expectedSinr (C : UplinkRisChannel) (m : Fin C.numUes) (k : Fin C.numUavs)
    (z α : ℝ) : ℝ :=
  C.transmitPower *
    (C.directPathLoss m k +
      C.ueRisPathLoss m * C.risUavPathLoss k * α ^ 2 * (C.numRisElements : ℝ) ^ 2 * z) /
    (interferencePower C m k + C.noisePower)

/-- Definitional unfolding of `expectedSinr`. -/
lemma expectedSinr_def (C : UplinkRisChannel) (m : Fin C.numUes) (k : Fin C.numUavs)
    (z α : ℝ) :
    expectedSinr C m k z α =
      C.transmitPower *
        (C.directPathLoss m k +
          C.ueRisPathLoss m * C.risUavPathLoss k * α ^ 2 * (C.numRisElements : ℝ) ^ 2 * z) /
        (interferencePower C m k + C.noisePower) := rfl

/-- Nonnegativity of `expectedSinr` whenever `0 ≤ z`. -/
theorem expectedSinr_nonneg (C : UplinkRisChannel) (m : Fin C.numUes) (k : Fin C.numUavs)
    {z : ℝ} (hz : 0 ≤ z) (α : ℝ) :
    0 ≤ expectedSinr C m k z α := by
  rw [expectedSinr_def]
  refine div_nonneg (mul_nonneg C.transmitPower_pos.le ?_)
    (interferencePlusNoise_pos C m k).le
  refine add_nonneg (C.directPathLoss_nonneg m k) ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (C.ueRisPathLoss_nonneg m)
    (C.risUavPathLoss_nonneg k)) (sq_nonneg α)) (sq_nonneg _)) hz

/-- Monotonicity of `expectedSinr` in `α ≥ 0` when `0 ≤ z`. -/
theorem expectedSinr_mono (C : UplinkRisChannel) (m : Fin C.numUes) (k : Fin C.numUavs)
    {z : ℝ} (hz : 0 ≤ z) {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hle : α₁ ≤ α₂) :
    expectedSinr C m k z α₁ ≤ expectedSinr C m k z α₂ := by
  rw [expectedSinr_def, expectedSinr_def]
  refine div_le_div_of_nonneg_right ?_ (interferencePlusNoise_pos C m k).le
  refine mul_le_mul_of_nonneg_left ?_ C.transmitPower_pos.le
  refine add_le_add_right ?_ _
  have hsq : α₁ ^ 2 ≤ α₂ ^ 2 := by nlinarith
  have hc : 0 ≤ C.ueRisPathLoss m * C.risUavPathLoss k :=
    mul_nonneg (C.ueRisPathLoss_nonneg m) (C.risUavPathLoss_nonneg k)
  calc C.ueRisPathLoss m * C.risUavPathLoss k * α₁ ^ 2 * (C.numRisElements : ℝ) ^ 2 * z
      ≤ C.ueRisPathLoss m * C.risUavPathLoss k * α₂ ^ 2 * (C.numRisElements : ℝ) ^ 2 * z := by
        refine mul_le_mul_of_nonneg_right ?_ hz
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left hsq hc

/-! ### 3. Double-Nakagami-$f$ Moments and Expected Signal Power -/

/-- Double-Nakagami-$f$ first-moment squared factor
$$z(\tilde{f}, \hat{f}) = \frac{1}{\tilde{f} \hat{f}}
\frac{\Gamma(\tilde{f} + 1/2)^2}{\Gamma(\tilde{f})^2}
\frac{\Gamma(\hat{f} + 1/2)^2}{\Gamma(\hat{f})^2}$$
appearing in `\eqref{appro1}` and Proposition 2. -/
noncomputable def nakagamiProductFactor (f₁ f₂ : ℝ) : ℝ :=
  (1 / (f₁ * f₂)) * (Real.Gamma (f₁ + 1 / 2) / Real.Gamma f₁) ^ 2 *
    (Real.Gamma (f₂ + 1 / 2) / Real.Gamma f₂) ^ 2

/-- Definitional unfolding of `nakagamiProductFactor`. -/
lemma nakagamiProductFactor_def (f₁ f₂ : ℝ) :
    nakagamiProductFactor f₁ f₂ =
      (1 / (f₁ * f₂)) * (Real.Gamma (f₁ + 1 / 2) / Real.Gamma f₁) ^ 2 *
        (Real.Gamma (f₂ + 1 / 2) / Real.Gamma f₂) ^ 2 := rfl

/-- Strict positivity of `nakagamiProductFactor f₁ f₂` for positive shape parameters
`0 < f₁`, `0 < f₂`. -/
theorem nakagamiProductFactor_pos {f₁ f₂ : ℝ} (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) :
    0 < nakagamiProductFactor f₁ f₂ := by
  rw [nakagamiProductFactor_def]
  have hg1 : 0 < Real.Gamma f₁ := Real.Gamma_pos_of_pos hf₁
  have hg1h : 0 < Real.Gamma (f₁ + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hg2 : 0 < Real.Gamma f₂ := Real.Gamma_pos_of_pos hf₂
  have hg2h : 0 < Real.Gamma (f₂ + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- For any positive shape parameter `0 < f`, a unit-spread Nakagami-$f$ variable has strictly
positive variance and therefore `(Gamma (f + 1 / 2) / Gamma f) ^ 2 / f < 1`. -/
theorem gamma_ratio_sq_div_lt_one {f : ℝ} (hf : 0 < f) :
    (Real.Gamma (f + 1 / 2) / Real.Gamma f) ^ 2 / f < 1 := by
  let μ := TauCeti.Probability.nakagamiMeasure f 1
  let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hf one_pos
  have hLp : MemLp (id : ℝ → ℝ) 2 μ :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
      (TauCeti.Probability.integrable_pow_nakagamiMeasure f 1 2)
  have hvar_eq : variance id μ = 1 - (Real.Gamma (f + 1 / 2) / Real.Gamma f) ^ 2 / f := by
    simpa [μ] using TauCeti.Probability.variance_id_nakagamiMeasure hf one_pos
  have hvar_pos : 0 < variance id μ := by
    by_contra hle
    have hvar0 : variance id μ = 0 :=
      le_antisymm (not_lt.mp hle) (variance_nonneg id μ)
    have hae : ∀ᵐ x ∂μ, x = ∫ y, y ∂μ :=
      ProbabilityTheory.ae_eq_integral_of_variance_eq_zero hLp hvar0
    set c : ℝ := ∫ y, y ∂μ
    have hsupp : μ.support = Set.Ici 0 := by
      simp [μ, TauCeti.Probability.support_nakagamiMeasure, hf]
    have hmem1 : (1 / 2 : ℝ) ∈ μ.support := by
      rw [hsupp]
      norm_num
    have hmem2 : (3 / 2 : ℝ) ∈ μ.support := by
      rw [hsupp]
      norm_num
    have hpos1 : 0 < μ (Set.Ioo 0 1) :=
      (μ.mem_support_iff_forall (1 / 2)).mp hmem1 (Set.Ioo 0 1)
        (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)
    have hpos2 : 0 < μ (Set.Ioo 1 2) :=
      (μ.mem_support_iff_forall (3 / 2)).mp hmem2 (Set.Ioo 1 2)
        (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)
    have h1 : ∃ x ∈ Set.Ioo (0 : ℝ) 1, x = c := by
      by_contra hnone
      push Not at hnone
      have hnull : μ (Set.Ioo (0 : ℝ) 1) = 0 :=
        measure_mono_null (fun x hx ↦ hnone x hx) (ae_iff.mp hae)
      exact hpos1.ne' hnull
    have h2 : ∃ y ∈ Set.Ioo (1 : ℝ) 2, y = c := by
      by_contra hnone
      push Not at hnone
      have hnull : μ (Set.Ioo (1 : ℝ) 2) = 0 :=
        measure_mono_null (fun y hy ↦ hnone y hy) (ae_iff.mp hae)
      exact hpos2.ne' hnull
    obtain ⟨x, hx, rfl⟩ := h1
    obtain ⟨y, hy, hyx⟩ := h2
    linarith [hx.2, hy.1]
  linarith

/-- The double-Nakagami factor `nakagamiProductFactor f₁ f₂` is strictly less than `1` for all
`0 < f₁`, `0 < f₂`. -/
theorem nakagamiProductFactor_lt_one {f₁ f₂ : ℝ} (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) :
    nakagamiProductFactor f₁ f₂ < 1 := by
  have h1 := gamma_ratio_sq_div_lt_one hf₁
  have h2 := gamma_ratio_sq_div_lt_one hf₂
  have h2_nn : 0 ≤ (Real.Gamma (f₂ + 1 / 2) / Real.Gamma f₂) ^ 2 / f₂ := by positivity
  have hprod :
      ((Real.Gamma (f₁ + 1 / 2) / Real.Gamma f₁) ^ 2 / f₁) *
        ((Real.Gamma (f₂ + 1 / 2) / Real.Gamma f₂) ^ 2 / f₂) < 1 := by
    calc ((Real.Gamma (f₁ + 1 / 2) / Real.Gamma f₁) ^ 2 / f₁) *
          ((Real.Gamma (f₂ + 1 / 2) / Real.Gamma f₂) ^ 2 / f₂)
        ≤ 1 * ((Real.Gamma (f₂ + 1 / 2) / Real.Gamma f₂) ^ 2 / f₂) :=
          mul_le_mul_of_nonneg_right h1.le h2_nn
      _ = (Real.Gamma (f₂ + 1 / 2) / Real.Gamma f₂) ^ 2 / f₂ := one_mul _
      _ < 1 := h2
  have heq :
      nakagamiProductFactor f₁ f₂ =
        ((Real.Gamma (f₁ + 1 / 2) / Real.Gamma f₁) ^ 2 / f₁) *
          ((Real.Gamma (f₂ + 1 / 2) / Real.Gamma f₂) ^ 2 / f₂) := by
    rw [nakagamiProductFactor_def]
    ring
  rwa [heq]

/-- For independent unit-spread Nakagami random variables $X \sim \mathrm{Nakagami}(f_1, 1)$
and $Y \sim \mathrm{Nakagami}(f_2, 1)$, the squared expectation $(\mathbb{E}[X Y])^2$ equals
`nakagamiProductFactor f₁ f₂`. -/
theorem nakagamiProduct_expectation_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X Y : Ω → ℝ} {f₁ f₂ : ℝ} (hf₁ : 0 < f₁) (hf₂ : 0 < f₂)
    (hX : HasLaw X (TauCeti.Probability.nakagamiMeasure f₁ 1) P)
    (hY : HasLaw Y (TauCeti.Probability.nakagamiMeasure f₂ 1) P)
    (hXY : X ⟂ᵢ[P] Y) :
    (∫ ω, X ω * Y ω ∂P) ^ 2 = nakagamiProductFactor f₁ f₂ := by
  have hmul : ∫ ω, X ω * Y ω ∂P = (∫ ω, X ω ∂P) * ∫ ω, Y ω ∂P :=
    hXY.integral_fun_mul_eq_mul_integral
      hX.aemeasurable.aestronglyMeasurable hY.aemeasurable.aestronglyMeasurable
  have hEX : ∫ ω, X ω ∂P = √(1 / f₁) * Real.Gamma (f₁ + 1 / 2) / Real.Gamma f₁ := by
    rw [hX.integral_eq]
    exact TauCeti.Probability.integral_id_nakagamiMeasure hf₁ one_pos
  have hEY : ∫ ω, Y ω ∂P = √(1 / f₂) * Real.Gamma (f₂ + 1 / 2) / Real.Gamma f₂ := by
    rw [hY.integral_eq]
    exact TauCeti.Probability.integral_id_nakagamiMeasure hf₂ one_pos
  rw [hmul, hEX, hEY, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity),
    div_pow, mul_pow, Real.sq_sqrt (by positivity), nakagamiProductFactor_def]
  ring

/-- For independent unit-spread Nakagami random variables $X \sim \mathrm{Nakagami}(f_1, 1)$
and $Y \sim \mathrm{Nakagami}(f_2, 1)$, the second moment $\mathbb{E}[(X Y)^2]$ equals `1`. -/
theorem nakagamiProduct_secondMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X Y : Ω → ℝ} {f₁ f₂ : ℝ} (hf₁ : 0 < f₁) (hf₂ : 0 < f₂)
    (hX : HasLaw X (TauCeti.Probability.nakagamiMeasure f₁ 1) P)
    (hY : HasLaw Y (TauCeti.Probability.nakagamiMeasure f₂ 1) P)
    (hXY : X ⟂ᵢ[P] Y) :
    ∫ ω, (X ω * Y ω) ^ 2 ∂P = 1 := by
  have hsq : (fun ω ↦ (X ω * Y ω) ^ 2) = fun ω ↦ X ω ^ 2 * Y ω ^ 2 := funext fun ω ↦ by ring
  have hindep_sq : (fun ω ↦ X ω ^ 2) ⟂ᵢ[P] fun ω ↦ Y ω ^ 2 :=
    hXY.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hX2_meas : AEStronglyMeasurable (fun ω ↦ X ω ^ 2) P :=
    (hX.aemeasurable.pow_const 2).aestronglyMeasurable
  have hY2_meas : AEStronglyMeasurable (fun ω ↦ Y ω ^ 2) P :=
    (hY.aemeasurable.pow_const 2).aestronglyMeasurable
  have hEX2 : ∫ ω, X ω ^ 2 ∂P = 1 := by
    have hmap := integral_map hX.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (Measure.map X P))
    rw [hX.map_eq] at hmap
    exact hmap.symm.trans (TauCeti.Probability.integral_sq_nakagamiMeasure hf₁ one_pos)
  have hEY2 : ∫ ω, Y ω ^ 2 ∂P = 1 := by
    have hmap := integral_map hY.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (Measure.map Y P))
    rw [hY.map_eq] at hmap
    exact hmap.symm.trans (TauCeti.Probability.integral_sq_nakagamiMeasure hf₂ one_pos)
  rw [hsq, hindep_sq.integral_fun_mul_eq_mul_integral hX2_meas hY2_meas, hEX2, hEY2, mul_one]

/-- For $N$ i.i.d. cascaded Nakagami products $Z_n = |g_{n,m}^{\mathrm{MR}}||g_{n,k}^{\mathrm{RK}}|$
with $(\mathbb{E}[Z_n])^2 = z$, the squared expectation of $Q = \sum_{n=1}^N Z_n$ equals
$N^2 z$. -/
theorem nakagamiSum_expectation_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} {Z : Fin N → Ω → ℝ} {z : ℝ}
    (hInt : ∀ n, Integrable (Z n) P)
    (hMean : ∀ n, ∫ ω, Z n ω ∂P = Real.sqrt z) (hz : 0 ≤ z) :
    (∫ ω, ∑ n : Fin N, Z n ω ∂P) ^ 2 = (N : ℝ) ^ 2 * z := by
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun n _ ↦ hInt n)]
  simp [hMean, mul_pow, Real.sq_sqrt hz]

/-- Exact second moment $\mathbb{E}[Q^2] = N + N(N - 1)z$ for $Q = \sum_{n=1}^N Z_n$ when
$Z_1, \dots, Z_N$ are pairwise independent with $\mathbb{E}[Z_n] = \sqrt{z}$ and
$\mathbb{E}[Z_n^2] = 1$. -/
theorem nakagamiSum_secondMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} {Z : Fin N → Ω → ℝ} {z : ℝ} (hz : 0 ≤ z)
    (hMeas : ∀ n, AEStronglyMeasurable (Z n) P)
    (hIntProd : ∀ n₁ n₂, Integrable (fun ω ↦ Z n₁ ω * Z n₂ ω) P)
    (hIndep : Pairwise fun n₁ n₂ ↦ Z n₁ ⟂ᵢ[P] Z n₂)
    (hMean : ∀ n, ∫ ω, Z n ω ∂P = Real.sqrt z)
    (hSec : ∀ n, ∫ ω, Z n ω ^ 2 ∂P = 1) :
    ∫ ω, (∑ n : Fin N, Z n ω) ^ 2 ∂P = (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * z := by
  have hexp : (fun ω ↦ (∑ n : Fin N, Z n ω) ^ 2) =
      fun ω ↦ ∑ n₁ : Fin N, ∑ n₂ : Fin N, Z n₁ ω * Z n₂ ω := by
    ext ω
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hexp, MeasureTheory.integral_finsetSum Finset.univ (fun n₁ _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun n₂ _ ↦ hIntProd n₁ n₂)]
  have hterm : ∀ n₁ n₂ : Fin N,
      ∫ ω, Z n₁ ω * Z n₂ ω ∂P = if n₁ = n₂ then 1 else z := fun n₁ n₂ ↦ by
    rcases eq_or_ne n₁ n₂ with rfl | hne
    · simp only [ite_true, ← sq]
      exact hSec n₁
    · simp only [hne, ite_false]
      rw [(hIndep hne).integral_fun_mul_eq_mul_integral (hMeas n₁) (hMeas n₂), hMean n₁, hMean n₂,
        ← sq, Real.sq_sqrt hz]
  have hsum_term :
      (∑ n₁ : Fin N, ∫ ω, ∑ n₂ : Fin N, Z n₁ ω * Z n₂ ω ∂P) =
        ∑ n₁ : Fin N, ∑ n₂ : Fin N, if n₁ = n₂ then (1 : ℝ) else z := by
    refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun n₂ _ ↦ hIntProd n₁ n₂)]
    exact Finset.sum_congr rfl fun n₂ _ ↦ hterm n₁ n₂
  rw [hsum_term]
  have hrow : ∀ n₁ : Fin N,
      (∑ n₂ : Fin N, if n₁ = n₂ then (1 : ℝ) else z) = 1 + ((N : ℝ) - 1) * z := fun n₁ ↦ by
    have hsplit : (∑ n₂ : Fin N, if n₁ = n₂ then (1 : ℝ) else z) =
        (∑ n₂ : Fin N, if n₁ = n₂ then (1 - z : ℝ) else 0) + ∑ _n₂ : Fin N, z := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
      split_ifs <;> ring
    rw [hsplit, Finset.sum_ite_eq Finset.univ n₁ (fun _ ↦ (1 - z : ℝ))]
    simp
    ring
  simp [hrow]
  ring

/-- Exact variance discrepancy $\mathbb{E}[Q^2] - (\mathbb{E}[Q])^2 = N(1 - z)$, which is
strictly positive whenever $N \ge 1$ and $z < 1$. -/
theorem nakagamiSum_variance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} {Z : Fin N → Ω → ℝ} {z : ℝ} (hz : 0 ≤ z)
    (hInt : ∀ n, Integrable (Z n) P)
    (hMeas : ∀ n, AEStronglyMeasurable (Z n) P)
    (hIntProd : ∀ n₁ n₂, Integrable (fun ω ↦ Z n₁ ω * Z n₂ ω) P)
    (hIndep : Pairwise fun n₁ n₂ ↦ Z n₁ ⟂ᵢ[P] Z n₂)
    (hMean : ∀ n, ∫ ω, Z n ω ∂P = Real.sqrt z)
    (hSec : ∀ n, ∫ ω, Z n ω ^ 2 ∂P = 1) :
    ∫ ω, (∑ n : Fin N, Z n ω) ^ 2 ∂P - (∫ ω, ∑ n : Fin N, Z n ω ∂P) ^ 2 =
      (N : ℝ) * (1 - z) := by
  rw [nakagamiSum_secondMoment P hz hMeas hIntProd hIndep hMean hSec,
    nakagamiSum_expectation_sq P hInt hMean hz]
  ring

/-- Exact expected signal power $\mathbb{E}[|\sqrt{\beta_{\mathrm{dir}}} g_{\mathrm{dir}} +
\sqrt{\beta_{\mathrm{MR}} \beta_{\mathrm{RK}}} \alpha Q|^2]$ when $g_{\mathrm{dir}}$ is
zero-mean with unit second moment and independent of $Q$. -/
theorem expectedSinrNumerator_of_indep {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {β_dir β_casc α : ℝ} (hβ_dir : 0 ≤ β_dir) (hβ_casc : 0 ≤ β_casc)
    {gDir : Ω → ℂ} {Q : Ω → ℝ}
    (hg_int : Integrable gDir P) (hg_sq : Integrable (fun ω ↦ ‖gDir ω‖ ^ 2) P)
    (hQ_meas : AEStronglyMeasurable Q P) (hQ_sq : Integrable (fun ω ↦ Q ω ^ 2) P)
    (hCross : Integrable (fun ω ↦ (gDir ω).re * Q ω) P)
    (hg_zero : ∫ ω, gDir ω ∂P = 0) (hg_unit : ∫ ω, ‖gDir ω‖ ^ 2 ∂P = 1)
    (hgQ : gDir ⟂ᵢ[P] Q) :
    ∫ ω, ‖((Real.sqrt β_dir : ℝ) : ℂ) * gDir ω +
        ((Real.sqrt β_casc * α * Q ω : ℝ) : ℂ)‖ ^ 2 ∂P =
      β_dir + β_casc * α ^ 2 * ∫ ω, Q ω ^ 2 ∂P := by
  have hexpand : ∀ ω,
      ‖((Real.sqrt β_dir : ℝ) : ℂ) * gDir ω + ((Real.sqrt β_casc * α * Q ω : ℝ) : ℂ)‖ ^ 2 =
        β_dir * ‖gDir ω‖ ^ 2 +
          2 * (Real.sqrt β_dir * (Real.sqrt β_casc * α)) * ((gDir ω).re * Q ω) +
          (β_casc * α ^ 2) * Q ω ^ 2 := fun ω ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hnormSq_g : (gDir ω).re * (gDir ω).re + (gDir ω).im * (gDir ω).im = ‖gDir ω‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero]
    calc (Real.sqrt β_dir * (gDir ω).re + Real.sqrt β_casc * α * Q ω) *
            (Real.sqrt β_dir * (gDir ω).re + Real.sqrt β_casc * α * Q ω) +
            Real.sqrt β_dir * (gDir ω).im * (Real.sqrt β_dir * (gDir ω).im)
        = (Real.sqrt β_dir) ^ 2 * ((gDir ω).re * (gDir ω).re + (gDir ω).im * (gDir ω).im) +
            2 * (Real.sqrt β_dir * (Real.sqrt β_casc * α)) * ((gDir ω).re * Q ω) +
            (Real.sqrt β_casc) ^ 2 * α ^ 2 * Q ω ^ 2 := by ring
      _ = β_dir * ‖gDir ω‖ ^ 2 +
            2 * (Real.sqrt β_dir * (Real.sqrt β_casc * α)) * ((gDir ω).re * Q ω) +
            (β_casc * α ^ 2) * Q ω ^ 2 := by
          rw [hnormSq_g, Real.sq_sqrt hβ_dir, Real.sq_sqrt hβ_casc]
  simp_rw [hexpand]
  have hre_ind : (fun ω ↦ (gDir ω).re) ⟂ᵢ[P] Q :=
    hgQ.comp Complex.continuous_re.measurable measurable_id
  have hre_meas : AEStronglyMeasurable (fun ω ↦ (gDir ω).re) P :=
    hg_int.aestronglyMeasurable.re
  have hre_zero : ∫ ω, (gDir ω).re ∂P = 0 := by
    have hre := Complex.reCLM.integral_comp_comm hg_int
    simpa [hg_zero] using hre
  have hcross_zero : ∫ ω, (gDir ω).re * Q ω ∂P = 0 := by
    rw [hre_ind.integral_fun_mul_eq_mul_integral hre_meas hQ_meas, hre_zero, zero_mul]
  have h1 : Integrable (fun ω ↦ β_dir * ‖gDir ω‖ ^ 2) P := hg_sq.const_mul β_dir
  have h2 : Integrable (fun ω ↦ 2 * (Real.sqrt β_dir * (Real.sqrt β_casc * α)) *
      ((gDir ω).re * Q ω)) P :=
    hCross.const_mul _
  have h3 : Integrable (fun ω ↦ (β_casc * α ^ 2) * Q ω ^ 2) P := hQ_sq.const_mul _
  have hadd12 :
      ∫ ω, β_dir * ‖gDir ω‖ ^ 2 +
          2 * (Real.sqrt β_dir * (Real.sqrt β_casc * α)) * ((gDir ω).re * Q ω) +
          (β_casc * α ^ 2) * Q ω ^ 2 ∂P =
        (∫ ω, β_dir * ‖gDir ω‖ ^ 2 +
          2 * (Real.sqrt β_dir * (Real.sqrt β_casc * α)) * ((gDir ω).re * Q ω) ∂P) +
        ∫ ω, (β_casc * α ^ 2) * Q ω ^ 2 ∂P :=
    MeasureTheory.integral_add
      (f := fun ω ↦ β_dir * ‖gDir ω‖ ^ 2 +
        2 * (Real.sqrt β_dir * (Real.sqrt β_casc * α)) * ((gDir ω).re * Q ω))
      (g := fun ω ↦ (β_casc * α ^ 2) * Q ω ^ 2) (h1.add h2) h3
  have hadd1 :
      ∫ ω, β_dir * ‖gDir ω‖ ^ 2 +
          2 * (Real.sqrt β_dir * (Real.sqrt β_casc * α)) * ((gDir ω).re * Q ω) ∂P =
        (∫ ω, β_dir * ‖gDir ω‖ ^ 2 ∂P) +
        ∫ ω, 2 * (Real.sqrt β_dir * (Real.sqrt β_casc * α)) * ((gDir ω).re * Q ω) ∂P :=
    MeasureTheory.integral_add
      (f := fun ω ↦ β_dir * ‖gDir ω‖ ^ 2)
      (g := fun ω ↦ 2 * (Real.sqrt β_dir * (Real.sqrt β_casc * α)) * ((gDir ω).re * Q ω))
      h1 h2
  rw [hadd12, hadd1, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, hg_unit, hcross_zero, mul_one, mul_zero, add_zero]

end Papers.arxiv_2606_11523
