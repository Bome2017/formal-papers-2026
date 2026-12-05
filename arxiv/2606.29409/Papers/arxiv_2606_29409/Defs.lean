module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilmar Gahramanov, Tuğba Hırlı, R. Semih
   Kanber, Hjalmar Rosengren, "New Beta Integral from Supersymmetric Gauge Theory on Projective
   Space", arXiv:2606.29409 (v1), https://arxiv.org/abs/2606.29409. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import TauCeti.Analysis.Contour.Cycle.Circle

/-!
# Core Definitions for the $\mathbb{RP}^2 \times \mathbb{S}^1$ Beta Integral

Defines the normalized contour integral $\oint_C \frac{dz}{2\pi i\, z} (\cdots)$ on
`TauCeti.Contour.Cycle`, the pole-separation predicate `SeparatesPoles`, the quasi-periodicity
predicate `IsQuasiPeriodic`, the corrected Gasper and generalized Gasper integrands and right-hand
sides, the duality theta function, the $\mathbb{RP}^2 \times \mathbb{S}^1$ superconformal index
$\mathcal{I}_A = \mathcal{I}_B$, and the Section 3–4 Boltzmann weights, normalization factor, and
pentagon function $\mathcal{B}$.

## Main declarations

* `Papers.arxiv_2606_29409.contourIntegral`: normalized contour integral
  $\oint_C \frac{dz}{2\pi i\, z}\, g(z)$.
* `Papers.arxiv_2606_29409.SeparatesPoles`: pole-separation condition for contour cycles
  relative to interior poles $b_j q^k$ and exterior poles $(a_i q^k)^{-1}$.
* `Papers.arxiv_2606_29409.IsQuasiPeriodic`: theta quasi-periodicity
  $f(q z) = -(b_0 b_1 b_2 / (q^2 z^3)) f(z)$.
* `Papers.arxiv_2606_29409.gasperIntegrand`, `Papers.arxiv_2606_29409.gasperRHS`:
  integrand and closed form for the specialized Gasper integral identity.
* `Papers.arxiv_2606_29409.genGasperIntegrand`, `Papers.arxiv_2606_29409.genGasperRHS`:
  integrand and closed form for the generalized theta-space integral identity.
* `Papers.arxiv_2606_29409.dualityThetaFn`, `Papers.arxiv_2606_29409.mainIntegrand`,
  `Papers.arxiv_2606_29409.mainLHS`, `Papers.arxiv_2606_29409.mainRHS`:
  expressions for the $\mathbb{RP}^2 \times \mathbb{S}^1$ beta integral.
* `Papers.arxiv_2606_29409.theoryAIndex`, `Papers.arxiv_2606_29409.theoryBIndex`,
  `Papers.arxiv_2606_29409.boltzmannWeight`, `Papers.arxiv_2606_29409.spinNormFactor`,
  `Papers.arxiv_2606_29409.pentagonB`: Section 2–4 partition functions and lattice weights.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.29409v1`):

* `\eqref{mainintegral}` (L86–113): `mainLHS`, `mainRHS`.
* `\eqref{eq:IA}`, `\eqref{eq:IB}`, `\eqref{balancingcond}` (L156–197): `theoryAIndex`,
  `theoryBIndex`.
* Section 3 lattice weights (L254–271): `boltzmannWeight`, `spinNormFactor`.
* Section 4 pentagon function (L305–307): `pentagonB`.
* `\eqref{gci}` (L341–344, corrected factor $\theta(z q a_1^{-1} b_2^{-1} b_3^{-1}; q)$):
  `gasperIntegrand`, `gasperRHS`, `SeparatesPoles`.
* `\eqref{gcig}`, `\eqref{quasi-per}` (L347–351): `genGasperIntegrand`, `genGasperRHS`,
  `IsQuasiPeriodic`.
* Appendix A (L361): `dualityThetaFn`.
-/

public section

namespace Papers.arxiv_2606_29409

open Complex Metric Set TauCeti TauCeti.Contour
open scoped Real

/-! ### Normalized contour integrals and pole separation -/

/-- Normalized contour integral $\oint_C \frac{dz}{2\pi i\, z}\, g(z)$ along a contour cycle
`C`. -/
noncomputable def contourIntegral (C : Cycle) (g : ℂ → ℂ) : ℂ :=
  Cycle.integral (fun z ↦ (2 * Real.pi * Complex.I * z)⁻¹ * g z) C

theorem contourIntegral_def (C : Cycle) (g : ℂ → ℂ) :
    contourIntegral C g = Cycle.integral (fun z ↦ (2 * Real.pi * Complex.I * z)⁻¹ * g z) C := by
  rw [contourIntegral]

@[simp]
theorem contourIntegral_circleCycle (c : ℂ) (R : ℝ) (g : ℂ → ℂ) :
    contourIntegral (circleCycle c R) g =
      ∮ z in C(c, R), (2 * Real.pi * Complex.I * z)⁻¹ * g z := by
  rw [contourIntegral_def]
  exact Cycle.integral_circleCycle (E := ℂ) _ c R

theorem contourIntegral_congr {C : Cycle} {g h : ℂ → ℂ} (hgh : EqOn g h (Cycle.trace C)) :
    contourIntegral C g = contourIntegral C h := by
  rw [contourIntegral_def, contourIntegral_def]
  exact Cycle.integral_congr fun z hz ↦ by rw [hgh hz]

theorem contourIntegral_add {C : Cycle} {g h : ℂ → ℂ} (hz0 : (0 : ℂ) ∉ Cycle.trace C)
    (hg : ContinuousOn g (Cycle.trace C)) (hh : ContinuousOn h (Cycle.trace C)) :
    contourIntegral C (fun z ↦ g z + h z) = contourIntegral C g + contourIntegral C h := by
  have hinv : ContinuousOn (fun z : ℂ ↦ (2 * Real.pi * Complex.I * z)⁻¹) (Cycle.trace C) :=
    ContinuousOn.inv₀ (continuousOn_const.mul continuousOn_id) fun z hz ↦ by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) I_ne_zero) ?_
      · exact ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact fun hz' ↦ hz0 (hz' ▸ hz)
  have hg' : ContinuousOn (fun z ↦ (2 * Real.pi * Complex.I * z)⁻¹ * g z) (Cycle.trace C) :=
    hinv.mul hg
  have hh' : ContinuousOn (fun z ↦ (2 * Real.pi * Complex.I * z)⁻¹ * h z) (Cycle.trace C) :=
    hinv.mul hh
  rw [contourIntegral_def, contourIntegral_def, contourIntegral_def, ← Cycle.integral_add hg' hh']
  refine Cycle.integral_congr fun z _ ↦ ?_
  ring

theorem contourIntegral_sub {C : Cycle} {g h : ℂ → ℂ} (hz0 : (0 : ℂ) ∉ Cycle.trace C)
    (hg : ContinuousOn g (Cycle.trace C)) (hh : ContinuousOn h (Cycle.trace C)) :
    contourIntegral C (fun z ↦ g z - h z) = contourIntegral C g - contourIntegral C h := by
  have hinv : ContinuousOn (fun z : ℂ ↦ (2 * Real.pi * Complex.I * z)⁻¹) (Cycle.trace C) :=
    ContinuousOn.inv₀ (continuousOn_const.mul continuousOn_id) fun z hz ↦ by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) I_ne_zero) ?_
      · exact ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact fun hz' ↦ hz0 (hz' ▸ hz)
  have hg' : ContinuousOn (fun z ↦ (2 * Real.pi * Complex.I * z)⁻¹ * g z) (Cycle.trace C) :=
    hinv.mul hg
  have hh' : ContinuousOn (fun z ↦ (2 * Real.pi * Complex.I * z)⁻¹ * h z) (Cycle.trace C) :=
    hinv.mul hh
  rw [contourIntegral_def, contourIntegral_def, contourIntegral_def, ← Cycle.integral_sub hg' hh']
  refine Cycle.integral_congr fun z _ ↦ ?_
  ring

@[simp]
theorem contourIntegral_const_mul (C : Cycle) (c : ℂ) (g : ℂ → ℂ) :
    contourIntegral C (fun z ↦ c * g z) = c * contourIntegral C g := by
  rw [contourIntegral_def, contourIntegral_def, ← smul_eq_mul c,
    ← Cycle.integral_smul (𝕜 := ℂ) (E := ℂ) c]
  refine Cycle.integral_congr fun z _ ↦ ?_
  simp only [smul_eq_mul]
  ring

@[simp]
theorem contourIntegral_zero (C : Cycle) :
    contourIntegral C (fun _ ↦ 0) = 0 := by
  simpa using contourIntegral_const_mul C 0 (fun _ ↦ 0)

/-- A contour cycle `C` avoids `0` and the geometric pole sequences `{(outBase i * q ^ k)⁻¹}`
and `{inBase j * q ^ k}` ($k \in \mathbb{N}$), winds once counterclockwise around `0` and every
`inBase j * q ^ k`, and winds zero times around every `(outBase i * q ^ k)⁻¹`. -/
def SeparatesPoles {m n : ℕ} (q : ℂ) (outBase : Fin m → ℂ) (inBase : Fin n → ℂ)
    (C : Cycle) : Prop :=
  (0 : ℂ) ∉ Cycle.trace C ∧
    Cycle.windingNumber 0 C = 1 ∧
    (∀ i (k : ℕ), (outBase i * q ^ k)⁻¹ ∉ Cycle.trace C ∧
      Cycle.windingNumber (outBase i * q ^ k)⁻¹ C = 0) ∧
    (∀ j (k : ℕ), inBase j * q ^ k ∉ Cycle.trace C ∧
      Cycle.windingNumber (inBase j * q ^ k) C = 1)

theorem separatesPoles_def {m n : ℕ} (q : ℂ) (outBase : Fin m → ℂ) (inBase : Fin n → ℂ)
    (C : Cycle) :
    SeparatesPoles q outBase inBase C ↔
      (0 : ℂ) ∉ Cycle.trace C ∧
        Cycle.windingNumber 0 C = 1 ∧
        (∀ i (k : ℕ), (outBase i * q ^ k)⁻¹ ∉ Cycle.trace C ∧
          Cycle.windingNumber (outBase i * q ^ k)⁻¹ C = 0) ∧
        (∀ j (k : ℕ), inBase j * q ^ k ∉ Cycle.trace C ∧
          Cycle.windingNumber (inBase j * q ^ k) C = 1) := by
  rw [SeparatesPoles]

namespace SeparatesPoles

theorem zero_not_mem {m n : ℕ} {q : ℂ} {outBase : Fin m → ℂ} {inBase : Fin n → ℂ} {C : Cycle}
    (h : SeparatesPoles q outBase inBase C) :
    (0 : ℂ) ∉ Cycle.trace C := by
  rw [separatesPoles_def] at h
  exact h.1

theorem windingNumber_zero {m n : ℕ} {q : ℂ} {outBase : Fin m → ℂ} {inBase : Fin n → ℂ}
    {C : Cycle} (h : SeparatesPoles q outBase inBase C) :
    Cycle.windingNumber 0 C = 1 := by
  rw [separatesPoles_def] at h
  exact h.2.1

theorem out_not_mem {m n : ℕ} {q : ℂ} {outBase : Fin m → ℂ} {inBase : Fin n → ℂ} {C : Cycle}
    (h : SeparatesPoles q outBase inBase C) (i : Fin m) (k : ℕ) :
    (outBase i * q ^ k)⁻¹ ∉ Cycle.trace C := by
  rw [separatesPoles_def] at h
  exact (h.2.2.1 i k).1

theorem out_windingNumber {m n : ℕ} {q : ℂ} {outBase : Fin m → ℂ} {inBase : Fin n → ℂ}
    {C : Cycle} (h : SeparatesPoles q outBase inBase C) (i : Fin m) (k : ℕ) :
    Cycle.windingNumber (outBase i * q ^ k)⁻¹ C = 0 := by
  rw [separatesPoles_def] at h
  exact (h.2.2.1 i k).2

theorem in_not_mem {m n : ℕ} {q : ℂ} {outBase : Fin m → ℂ} {inBase : Fin n → ℂ} {C : Cycle}
    (h : SeparatesPoles q outBase inBase C) (j : Fin n) (k : ℕ) :
    inBase j * q ^ k ∉ Cycle.trace C := by
  rw [separatesPoles_def] at h
  exact (h.2.2.2 j k).1

theorem in_windingNumber {m n : ℕ} {q : ℂ} {outBase : Fin m → ℂ} {inBase : Fin n → ℂ}
    {C : Cycle} (h : SeparatesPoles q outBase inBase C) (j : Fin n) (k : ℕ) :
    Cycle.windingNumber (inBase j * q ^ k) C = 1 := by
  rw [separatesPoles_def] at h
  exact (h.2.2.2 j k).2

/-- Restrict pole separation from `Fin 3` parameter tuples to the `(1, 2)` subtuples used in
Gasper's integral. -/
theorem subTail {q : ℂ} {a b : Fin 3 → ℂ} {C : Cycle} (h : SeparatesPoles q a b C) :
    SeparatesPoles q ![a 1, a 2] ![b 1, b 2] C := by
  rw [separatesPoles_def]
  refine ⟨h.zero_not_mem, h.windingNumber_zero, ?_, ?_⟩
  · intro i k
    fin_cases i
    · exact ⟨h.out_not_mem 1 k, h.out_windingNumber 1 k⟩
    · exact ⟨h.out_not_mem 2 k, h.out_windingNumber 2 k⟩
  · intro j k
    fin_cases j
    · exact ⟨h.in_not_mem 1 k, h.in_windingNumber 1 k⟩
    · exact ⟨h.in_not_mem 2 k, h.in_windingNumber 2 k⟩

/-- Reindexing pole-separation along permutations of parameter tuples. -/
theorem comp_equiv {m n : ℕ} {q : ℂ} {outBase : Fin m → ℂ} {inBase : Fin n → ℂ} {C : Cycle}
    (h : SeparatesPoles q outBase inBase C) (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    SeparatesPoles q (outBase ∘ σ) (inBase ∘ τ) C := by
  rw [separatesPoles_def]
  exact ⟨h.zero_not_mem, h.windingNumber_zero,
    fun i k ↦ ⟨h.out_not_mem (σ i) k, h.out_windingNumber (σ i) k⟩,
    fun j k ↦ ⟨h.in_not_mem (τ j) k, h.in_windingNumber (τ j) k⟩⟩

end SeparatesPoles

/-- The unit circle separates all poles whenever $0 < \lVert q \rVert < 1$ and every parameter
satisfies $0 < \lVert \cdot \rVert < 1$ (or $\lVert \cdot \rVert < 1$ for interior bases). -/
theorem separatesPoles_circleCycle_one {m n : ℕ} {q : ℂ} {outBase : Fin m → ℂ}
    {inBase : Fin n → ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hout : ∀ i, outBase i ≠ 0 ∧ ‖outBase i‖ < 1)
    (hin : ∀ j, ‖inBase j‖ < 1) :
    SeparatesPoles q outBase inBase (circleCycle 0 1) := by
  rw [separatesPoles_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Cycle.trace_circleCycle]
    simp
  · exact Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simp)
  · intro i k
    have ho0 : 0 < ‖outBase i‖ := norm_pos_iff.mpr (hout i).1
    have hqk0 : 0 < ‖q ^ k‖ := norm_pos_iff.mpr (pow_ne_zero k hq0)
    have hnorm_pos : 0 < ‖outBase i * q ^ k‖ := by rw [norm_mul]; exact mul_pos ho0 hqk0
    have hnorm_lt : ‖outBase i * q ^ k‖ < 1 := by
      rw [norm_mul, norm_pow]
      have hqle : ‖q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg q) hq1.le
      nlinarith [(hout i).2]
    have hgt1 : 1 < ‖(outBase i * q ^ k)⁻¹‖ := by
      rw [norm_inv]
      exact (one_lt_inv₀ hnorm_pos).mpr hnorm_lt
    refine ⟨?_, ?_⟩
    · rw [Cycle.trace_circleCycle, mem_sphere_zero_iff_norm]
      simpa using hgt1.ne'
    · refine Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist zero_le_one ?_
      simpa [dist_zero_right] using hgt1
  · intro j k
    have hnorm_lt : ‖inBase j * q ^ k‖ < 1 := by
      rw [norm_mul, norm_pow]
      have hqle : ‖q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg q) hq1.le
      nlinarith [norm_nonneg (inBase j), hin j]
    refine ⟨?_, ?_⟩
    · rw [Cycle.trace_circleCycle, mem_sphere_zero_iff_norm]
      simpa using hnorm_lt.ne
    · exact Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
        (by simpa [dist_zero_right] using hnorm_lt)

/-! ### Quasi-periodicity and integral expressions -/

/-- Theta quasi-periodicity condition $f(q z) = -\frac{b_0 b_1 b_2}{q^2 z^3} f(z)$ on
$\mathbb{C} \setminus \{0\}$. -/
def IsQuasiPeriodic (q : ℂ) (b : Fin 3 → ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, z ≠ 0 → f (q * z) = -(b 0 * b 1 * b 2 / (q ^ 2 * z ^ 3)) * f z

theorem isQuasiPeriodic_def (q : ℂ) (b : Fin 3 → ℂ) (f : ℂ → ℂ) :
    IsQuasiPeriodic q b f ↔
      ∀ z : ℂ, z ≠ 0 → f (q * z) = -(b 0 * b 1 * b 2 / (q ^ 2 * z ^ 3)) * f z := by
  rw [IsQuasiPeriodic]

namespace IsQuasiPeriodic

theorem add {q : ℂ} {b : Fin 3 → ℂ} {f g : ℂ → ℂ}
    (hf : IsQuasiPeriodic q b f) (hg : IsQuasiPeriodic q b g) :
    IsQuasiPeriodic q b (fun z ↦ f z + g z) := by
  rw [isQuasiPeriodic_def] at hf hg ⊢
  intro z hz
  rw [hf z hz, hg z hz]
  ring

theorem sub {q : ℂ} {b : Fin 3 → ℂ} {f g : ℂ → ℂ}
    (hf : IsQuasiPeriodic q b f) (hg : IsQuasiPeriodic q b g) :
    IsQuasiPeriodic q b (fun z ↦ f z - g z) := by
  rw [isQuasiPeriodic_def] at hf hg ⊢
  intro z hz
  rw [hf z hz, hg z hz]
  ring

theorem const_mul {q : ℂ} {b : Fin 3 → ℂ} (c : ℂ) {f : ℂ → ℂ}
    (hf : IsQuasiPeriodic q b f) :
    IsQuasiPeriodic q b (fun z ↦ c * f z) := by
  rw [isQuasiPeriodic_def] at hf ⊢
  intro z hz
  rw [hf z hz]
  ring

theorem mul_neg_cube {q : ℂ} (hq0 : q ≠ 0) {b : Fin 3 → ℂ} (hb : ∀ i, b i ≠ 0)
    {f : ℂ → ℂ} (hf : IsQuasiPeriodic q b f) {z : ℂ} (hz : z ≠ 0) :
    f z = (q ^ 2 / (b 0 * b 1 * b 2)) * (-z) ^ 3 * f (q * z) := by
  rw [isQuasiPeriodic_def] at hf
  have hqp := hf z hz
  have hb0 : b 0 * b 1 * b 2 ≠ 0 := mul_ne_zero (mul_ne_zero (hb 0) (hb 1)) (hb 2)
  rw [hqp]
  field_simp [hq0, hz, hb 0, hb 1, hb 2]

end IsQuasiPeriodic

section PoleNonvanishing

open SeparatesPoles

theorem SeparatesPoles.qPochhammerInf_mul_ne_zero {m n : ℕ} {q : ℂ} {outBase : Fin m → ℂ}
    {inBase : Fin n → ℂ} {C : Cycle} (h : SeparatesPoles q outBase inBase C)
    (hq1 : ‖q‖ < 1) (i : Fin m) {z : ℂ} (hz : z ∈ Cycle.trace C) :
    qPochhammerInf (z * outBase i) q ≠ 0 := by
  refine qPochhammerInf_ne_zero hq1 fun k hk ↦ ?_
  have hz0 : z ≠ 0 := fun h0 ↦ h.zero_not_mem (h0 ▸ hz)
  have hzeq : z = (outBase i * q ^ k)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    simpa [mul_assoc] using hk
  exact h.out_not_mem i k (hzeq ▸ hz)

theorem SeparatesPoles.qPochhammerInf_div_ne_zero {m n : ℕ} {q : ℂ} {outBase : Fin m → ℂ}
    {inBase : Fin n → ℂ} {C : Cycle} (h : SeparatesPoles q outBase inBase C)
    (hq1 : ‖q‖ < 1) (j : Fin n) {z : ℂ} (hz : z ∈ Cycle.trace C) :
    qPochhammerInf (inBase j * z⁻¹) q ≠ 0 := by
  refine qPochhammerInf_ne_zero hq1 fun k hk ↦ ?_
  have hz0 : z ≠ 0 := fun h0 ↦ h.zero_not_mem (h0 ▸ hz)
  have hzeq : z = inBase j * q ^ k := by
    calc
      z = inBase j * z⁻¹ * q ^ k * z := by rw [hk, one_mul]
      _ = inBase j * q ^ k := by field_simp [hz0]
  exact h.in_not_mem j k (hzeq ▸ hz)

theorem SeparatesPoles.qPochhammerInf_sq_mul_ne_zero {m n : ℕ} {q : ℂ} {outBase : Fin m → ℂ}
    {inBase : Fin n → ℂ} {C : Cycle} (h : SeparatesPoles q outBase inBase C)
    (hq1 : ‖q‖ < 1) (i : Fin m) (p : ℕ) {z : ℂ} (hz : z ∈ Cycle.trace C) :
    qPochhammerInf (z * q ^ p * outBase i) (q ^ 2) ≠ 0 := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  refine qPochhammerInf_ne_zero hq2 fun k hk ↦ ?_
  have hzeq : z = (outBase i * q ^ (p + 2 * k))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    calc
      z * (outBase i * q ^ (p + 2 * k))
          = z * q ^ p * outBase i * (q ^ 2) ^ k := by rw [pow_add, pow_mul]; ring
      _ = 1 := hk
  exact h.out_not_mem i (p + 2 * k) (hzeq ▸ hz)

theorem SeparatesPoles.qPochhammerInf_sq_inv_mul_ne_zero {m n : ℕ} {q : ℂ}
    {outBase : Fin m → ℂ} {inBase : Fin n → ℂ} {C : Cycle}
    (h : SeparatesPoles q outBase inBase C) (hq1 : ‖q‖ < 1) (j : Fin n) (p : ℕ)
    {z : ℂ} (hz : z ∈ Cycle.trace C) :
    qPochhammerInf (z⁻¹ * q ^ p * inBase j) (q ^ 2) ≠ 0 := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  refine qPochhammerInf_ne_zero hq2 fun k hk ↦ ?_
  have hz0 : z ≠ 0 := fun h0 ↦ h.zero_not_mem (h0 ▸ hz)
  have hzeq : z = inBase j * q ^ (p + 2 * k) := by
    calc
      z = z⁻¹ * q ^ p * inBase j * (q ^ 2) ^ k * z := by rw [hk, one_mul]
      _ = inBase j * q ^ (p + 2 * k) := by rw [pow_add, pow_mul]; field_simp [hz0]
  exact h.in_not_mem j (p + 2 * k) (hzeq ▸ hz)

end PoleNonvanishing

/-- Integrand of the specialized Gasper identity `\eqref{gci}` (with corrected factor
$\theta_q(z q a_0^{-1} b_1^{-1} b_2^{-1})$). -/
noncomputable def gasperIntegrand (q : ℂ) (a b : Fin 3 → ℂ) (z : ℂ) : ℂ :=
  (qPochhammerInf (z * q * (b 0)⁻¹) q * qPochhammerInf (q * z⁻¹ * (a 0)⁻¹) q *
      qTheta q (z * q * (a 0)⁻¹ * (b 1)⁻¹ * (b 2)⁻¹)) /
    (qPochhammerInf (z * a 1) q * qPochhammerInf (z * a 2) q *
      qPochhammerInf (b 1 * z⁻¹) q * qPochhammerInf (b 2 * z⁻¹) q)

theorem gasperIntegrand_def (q : ℂ) (a b : Fin 3 → ℂ) (z : ℂ) :
    gasperIntegrand q a b z =
      (qPochhammerInf (z * q * (b 0)⁻¹) q * qPochhammerInf (q * z⁻¹ * (a 0)⁻¹) q *
          qTheta q (z * q * (a 0)⁻¹ * (b 1)⁻¹ * (b 2)⁻¹)) /
        (qPochhammerInf (z * a 1) q * qPochhammerInf (z * a 2) q *
          qPochhammerInf (b 1 * z⁻¹) q * qPochhammerInf (b 2 * z⁻¹) q) := by
  rw [gasperIntegrand]

/-- Right-hand side of the specialized Gasper identity `\eqref{gci}`. -/
noncomputable def gasperRHS (q : ℂ) (a b : Fin 3 → ℂ) : ℂ :=
  (qPochhammerInf (q * (a 0)⁻¹ * (b 0)⁻¹) q *
      qPochhammerInf (q * (a 1)⁻¹ * (b 0)⁻¹) q *
      qPochhammerInf (q * (a 2)⁻¹ * (b 0)⁻¹) q *
      qPochhammerInf (q * (a 0)⁻¹ * (b 1)⁻¹) q *
      qPochhammerInf (q * (a 0)⁻¹ * (b 2)⁻¹) q) /
    (qPochhammerInf q q *
      qPochhammerInf (a 1 * b 1) q * qPochhammerInf (a 2 * b 1) q *
      qPochhammerInf (a 1 * b 2) q * qPochhammerInf (a 2 * b 2) q)

theorem gasperRHS_def (q : ℂ) (a b : Fin 3 → ℂ) :
    gasperRHS q a b =
      (qPochhammerInf (q * (a 0)⁻¹ * (b 0)⁻¹) q *
          qPochhammerInf (q * (a 1)⁻¹ * (b 0)⁻¹) q *
          qPochhammerInf (q * (a 2)⁻¹ * (b 0)⁻¹) q *
          qPochhammerInf (q * (a 0)⁻¹ * (b 1)⁻¹) q *
          qPochhammerInf (q * (a 0)⁻¹ * (b 2)⁻¹) q) /
        (qPochhammerInf q q *
          qPochhammerInf (a 1 * b 1) q * qPochhammerInf (a 2 * b 1) q *
          qPochhammerInf (a 1 * b 2) q * qPochhammerInf (a 2 * b 2) q) := by
  rw [gasperRHS]

/-- Integrand of the generalized theta-space integral `\eqref{gcig}`. -/
noncomputable def genGasperIntegrand (q : ℂ) (a b : Fin 3 → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f z / ∏ i : Fin 3, qPochhammerInf (z * a i) q * qPochhammerInf (b i * z⁻¹) q

theorem genGasperIntegrand_def (q : ℂ) (a b : Fin 3 → ℂ) (f : ℂ → ℂ) (z : ℂ) :
    genGasperIntegrand q a b f z =
      f z / ∏ i : Fin 3, qPochhammerInf (z * a i) q * qPochhammerInf (b i * z⁻¹) q := by
  rw [genGasperIntegrand]

/-- Right-hand side of the generalized theta-space integral `\eqref{gcig}`. -/
noncomputable def genGasperRHS (q : ℂ) (a b : Fin 3 → ℂ) (f : ℂ → ℂ) : ℂ :=
  (a 1 * f (a 1)⁻¹ * (∏ i : Fin 3, qTheta q (a 0 * b i)) -
      a 0 * f (a 0)⁻¹ * (∏ i : Fin 3, qTheta q (a 1 * b i))) /
    (qPochhammerInf q q * a 1 * qTheta q (a 0 * (a 1)⁻¹) *
      ∏ i : Fin 3, ∏ j : Fin 3, qPochhammerInf (a i * b j) q)

theorem genGasperRHS_def (q : ℂ) (a b : Fin 3 → ℂ) (f : ℂ → ℂ) :
    genGasperRHS q a b f =
      (a 1 * f (a 1)⁻¹ * (∏ i : Fin 3, qTheta q (a 0 * b i)) -
          a 0 * f (a 0)⁻¹ * (∏ i : Fin 3, qTheta q (a 1 * b i))) /
        (qPochhammerInf q q * a 1 * qTheta q (a 0 * (a 1)⁻¹) *
          ∏ i : Fin 3, ∏ j : Fin 3, qPochhammerInf (a i * b j) q) := by
  rw [genGasperRHS]

/-- Special quasi-periodic theta function used in Appendix A to specialize `\eqref{gcig}` to the
$\mathbb{RP}^2 \times \mathbb{S}^1$ index identity. -/
noncomputable def dualityThetaFn (q : ℂ) (a b : Fin 3 → ℂ) (z : ℂ) : ℂ :=
  (∏ i : Fin 3, qTheta (q ^ 2) (z * q * a i) * qTheta (q ^ 2) (q * b i * z⁻¹)) +
    q * ∏ i : Fin 3, qTheta (q ^ 2) (z * a i) * qTheta (q ^ 2) (b i * z⁻¹)

theorem dualityThetaFn_def (q : ℂ) (a b : Fin 3 → ℂ) (z : ℂ) :
    dualityThetaFn q a b z =
      (∏ i : Fin 3, qTheta (q ^ 2) (z * q * a i) * qTheta (q ^ 2) (q * b i * z⁻¹)) +
        q * ∏ i : Fin 3, qTheta (q ^ 2) (z * a i) * qTheta (q ^ 2) (b i * z⁻¹) := by
  rw [dualityThetaFn]

/-- Integrand sum inside the contour integral `\eqref{mainintegral}`. -/
noncomputable def mainIntegrand (q : ℂ) (a b : Fin 3 → ℂ) (z : ℂ) : ℂ :=
  ∑ m ∈ Finset.range 2, q ^ m * ∏ i : Fin 3,
    (qPochhammerInf (z⁻¹ * q ^ (m + 1) * (a i)⁻¹) (q ^ 2) *
        qPochhammerInf (z * q ^ (m + 1) * (b i)⁻¹) (q ^ 2)) /
      (qPochhammerInf (z * q ^ m * a i) (q ^ 2) *
        qPochhammerInf (z⁻¹ * q ^ m * b i) (q ^ 2))

theorem mainIntegrand_def (q : ℂ) (a b : Fin 3 → ℂ) (z : ℂ) :
    mainIntegrand q a b z =
      ∑ m ∈ Finset.range 2, q ^ m * ∏ i : Fin 3,
        (qPochhammerInf (z⁻¹ * q ^ (m + 1) * (a i)⁻¹) (q ^ 2) *
            qPochhammerInf (z * q ^ (m + 1) * (b i)⁻¹) (q ^ 2)) /
          (qPochhammerInf (z * q ^ m * a i) (q ^ 2) *
            qPochhammerInf (z⁻¹ * q ^ m * b i) (q ^ 2)) := by
  rw [mainIntegrand]

/-- Left-hand side of `\eqref{mainintegral}`. -/
noncomputable def mainLHS (q : ℂ) (a b : Fin 3 → ℂ) (C : Cycle) : ℂ :=
  (qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf q (q ^ 2)) *
    contourIntegral C (mainIntegrand q a b)

theorem mainLHS_def (q : ℂ) (a b : Fin 3 → ℂ) (C : Cycle) :
    mainLHS q a b C =
      (qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf q (q ^ 2)) *
        contourIntegral C (mainIntegrand q a b) := by
  rw [mainLHS]

/-- Right-hand side of `\eqref{mainintegral}`. -/
noncomputable def mainRHS (q : ℂ) (a b : Fin 3 → ℂ) : ℂ :=
  ∏ i : Fin 3, ∏ j : Fin 3,
    qPochhammerInf (q * (a i)⁻¹ * (b j)⁻¹) (q ^ 2) / qPochhammerInf (a i * b j) (q ^ 2)

theorem mainRHS_def (q : ℂ) (a b : Fin 3 → ℂ) :
    mainRHS q a b =
      ∏ i : Fin 3, ∏ j : Fin 3,
        qPochhammerInf (q * (a i)⁻¹ * (b j)⁻¹) (q ^ 2) / qPochhammerInf (a i * b j) (q ^ 2) := by
  rw [mainRHS]

/-- Superconformal index $\mathcal{I}_A$ of Theory A on $\mathbb{RP}^2 \times \mathbb{S}^1$
(`\eqref{eq:IA}`). -/
noncomputable def theoryAIndex (q : ℂ) (a b : Fin 3 → ℂ) (C : Cycle) : ℂ :=
  (qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf q (q ^ 2)) * q ^ ((1 : ℂ) / 8) *
    contourIntegral C fun z ↦ ∑ m ∈ Finset.range 2,
      q ^ (-(1 : ℂ) / 2 + (m : ℂ)) * ∏ i : Fin 3,
        (qPochhammerInf (z⁻¹ * q ^ (m + 1) * (a i)⁻¹) (q ^ 2) *
            qPochhammerInf (z * q ^ (m + 1) * (b i)⁻¹) (q ^ 2)) /
          (qPochhammerInf (z * q ^ m * a i) (q ^ 2) *
            qPochhammerInf (z⁻¹ * q ^ m * b i) (q ^ 2))

theorem theoryAIndex_def (q : ℂ) (a b : Fin 3 → ℂ) (C : Cycle) :
    theoryAIndex q a b C =
      (qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf q (q ^ 2)) * q ^ ((1 : ℂ) / 8) *
        contourIntegral C fun z ↦ ∑ m ∈ Finset.range 2,
          q ^ (-(1 : ℂ) / 2 + (m : ℂ)) * ∏ i : Fin 3,
            (qPochhammerInf (z⁻¹ * q ^ (m + 1) * (a i)⁻¹) (q ^ 2) *
                qPochhammerInf (z * q ^ (m + 1) * (b i)⁻¹) (q ^ 2)) /
              (qPochhammerInf (z * q ^ m * a i) (q ^ 2) *
                qPochhammerInf (z⁻¹ * q ^ m * b i) (q ^ 2)) := by
  rw [theoryAIndex]

/-- Superconformal index $\mathcal{I}_B$ of Theory B on $\mathbb{RP}^2 \times \mathbb{S}^1$
(`\eqref{eq:IB}`). -/
noncomputable def theoryBIndex (q : ℂ) (a b : Fin 3 → ℂ) : ℂ :=
  q ^ (-(3 : ℂ) / 8) * mainRHS q a b

theorem theoryBIndex_def (q : ℂ) (a b : Fin 3 → ℂ) :
    theoryBIndex q a b = q ^ (-(3 : ℂ) / 8) * mainRHS q a b := by
  rw [theoryBIndex]

/-- Edge Boltzmann weight $W_\alpha(x, z, q, m)$ of the integrable lattice model in Section 3. -/
noncomputable def boltzmannWeight (α x z q : ℂ) (m : ℕ) : ℂ :=
  (qPochhammerInf (z⁻¹ * q ^ (m + 1) * x * α) (q ^ 2) *
      qPochhammerInf (z * q ^ (m + 1) * x⁻¹ * α) (q ^ 2)) /
    (qPochhammerInf (z * q ^ m * x⁻¹ * α⁻¹) (q ^ 2) *
      qPochhammerInf (z⁻¹ * q ^ m * x * α⁻¹) (q ^ 2))

theorem boltzmannWeight_def (α x z q : ℂ) (m : ℕ) :
    boltzmannWeight α x z q m =
      (qPochhammerInf (z⁻¹ * q ^ (m + 1) * x * α) (q ^ 2) *
          qPochhammerInf (z * q ^ (m + 1) * x⁻¹ * α) (q ^ 2)) /
        (qPochhammerInf (z * q ^ m * x⁻¹ * α⁻¹) (q ^ 2) *
          qPochhammerInf (z⁻¹ * q ^ m * x * α⁻¹) (q ^ 2)) := by
  rw [boltzmannWeight]

/-- Spin-independent normalization factor $R(\alpha_1, \alpha_2, \alpha_3)$ in Section 3. -/
noncomputable def spinNormFactor (q : ℂ) (α : Fin 3 → ℂ) : ℂ :=
  ∏ i : Fin 3, qPochhammerInf (q * α i ^ 2) (q ^ 2) / qPochhammerInf ((α i)⁻¹ ^ 2) (q ^ 2)

theorem spinNormFactor_def (q : ℂ) (α : Fin 3 → ℂ) :
    spinNormFactor q α =
      ∏ i : Fin 3, qPochhammerInf (q * α i ^ 2) (q ^ 2) / qPochhammerInf ((α i)⁻¹ ^ 2) (q ^ 2) := by
  rw [spinNormFactor]

/-- Pentagon function $\mathcal{B}(a, b, c, m; q^2)$ defined in Section 4 (with $q$ passed as the
square-root nome parameter matching $q^{m+1}$ and $q^m$). -/
noncomputable def pentagonB (a b c : ℂ) (m : ℕ) (q : ℂ) : ℂ :=
  (qPochhammerInf (q ^ (m + 1) * a⁻¹) (q ^ 2) *
      qPochhammerInf (q ^ (m + 1) * b⁻¹) (q ^ 2) *
      qPochhammerInf (q ^ (m + 1) * c⁻¹) (q ^ 2)) /
    (qPochhammerInf (q ^ m * a) (q ^ 2) *
      qPochhammerInf (q ^ m * b) (q ^ 2) *
      qPochhammerInf (q ^ m * c) (q ^ 2))

theorem pentagonB_def (a b c : ℂ) (m : ℕ) (q : ℂ) :
    pentagonB a b c m q =
      (qPochhammerInf (q ^ (m + 1) * a⁻¹) (q ^ 2) *
          qPochhammerInf (q ^ (m + 1) * b⁻¹) (q ^ 2) *
          qPochhammerInf (q ^ (m + 1) * c⁻¹) (q ^ 2)) /
        (qPochhammerInf (q ^ m * a) (q ^ 2) *
          qPochhammerInf (q ^ m * b) (q ^ 2) *
          qPochhammerInf (q ^ m * c) (q ^ 2)) := by
  rw [pentagonB]

end Papers.arxiv_2606_29409
