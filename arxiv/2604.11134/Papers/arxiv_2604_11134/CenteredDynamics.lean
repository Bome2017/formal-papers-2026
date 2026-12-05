module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Mourrat, Loucas
   Pillaud-Vivien, "Oscillating solutions to the mean-field Langevin descent-ascent flow",
   arXiv:2604.11134, https://arxiv.org/abs/2604.11134. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11134.MomentPropagation

/-!
# Centered Fluctuation Dynamics and Mean Evolution for MFL-DA

Derivation of the mean-field ODE (`(3.3)`), the centered fluctuation SDE (`(3.4)`), and exact
Itô moment derivatives (`(3.5)`) for $\mathbb{E}[\tilde X_t^k]$ and $\mathbb{E}[\tilde Y_t^k]$
from Section 3 of Jean-Christophe Mourrat and Loucas Pillaud-Vivien, *Oscillating solutions to the
mean-field Langevin descent-ascent flow* (`arXiv:2604.11134`,
`wasserstein_gda.tex`).

## Main declarations

- `component_mean_and_centered`, `mflda_drift_X`, `mflda_drift_Y`,
  `integrable_centered_even_of_raw`, `aestronglyMeasurable_X`, `aestronglyMeasurable_Y`:
  componentwise mean/centered fluctuation decompositions and $L^{2m}$ integrability transfer.
- `hasDerivWithinAt_meanProcess_X`, `hasDerivWithinAt_meanProcess_Y`: evolution ODE (`(3.3)`) for
  the marginal means $m_t = \mathbb{E}[X_t]$ and $n_t = \mathbb{E}[Y_t]$.
- `centered_isItoProcess_X`, `centered_isItoProcess_Y`: Itô SDE (`(3.4)`) for the centered
  fluctuations $\tilde X_t = X_t - m_t$ and $\tilde Y_t = Y_t - n_t$.
- `hasDerivWithinAt_centered_sq_X`, `hasDerivWithinAt_centered_sq_Y`,
  `hasDerivWithinAt_centered_cube_X`, `hasDerivWithinAt_centered_cube_Y`: exact Itô moment
  derivatives (`(3.5)`) for the second and third centered moments.

## Source correspondence

- Equations `(3.3)–(3.5)` in Section 3 of `wasserstein_gda.tex`.

-/

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2604_11134

public section

/-! ### Componentwise mean ODE and centered fluctuation decomposition -/

/-- Componentwise mean ODE and centered fluctuation Itô decomposition for a scalar Itô process
with drift `polyDrift a 1 0 Z`. -/
lemma component_mean_and_centered {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a : ℝ≥0 → ℝ} {ε : ℝ} {Z : ℝ≥0 → Ω → ℝ}
    (ha : Continuous a) (hε : 0 ≤ ε)
    (hZ : IsItoProcess ℱ W P Z (polyDrift a (fun _ ↦ 1) (fun _ ↦ 0) Z)
      (fun _ _ ↦ Real.sqrt (2 * ε)))
    (hint4 : Integrable (fun ω ↦ Z 0 ω ^ 4) P) :
    (∀ t : ℝ≥0, HasDerivWithinAt (fun s : ℝ ↦ meanProcess P Z s.toNNReal)
      (a t + meanProcess P Z t - (∫ ω, Z t ω ^ 3 ∂P) / 3) (Ici 0) t) ∧
    (IsItoProcess ℱ W P (centeredProcess P Z)
      (polyDrift
        (fun t ↦ meanProcess P Z t * (∫ ω, centeredProcess P Z t ω ^ 2 ∂P) +
          (∫ ω, centeredProcess P Z t ω ^ 3 ∂P) / 3)
        (fun t ↦ 1 - meanProcess P Z t ^ 2)
        (fun t ↦ -meanProcess P Z t) (centeredProcess P Z))
      (fun _ _ ↦ Real.sqrt (2 * ε))) ∧
    Continuous (fun t ↦ meanProcess P Z t * (∫ ω, centeredProcess P Z t ω ^ 2 ∂P) +
      (∫ ω, centeredProcess P Z t ω ^ 3 ∂P) / 3) ∧
    Continuous (fun t ↦ 1 - meanProcess P Z t ^ 2) ∧
    Continuous (fun t ↦ -meanProcess P Z t) := by
  have hint4' : Integrable (fun ω ↦ Z 0 ω ^ (2 * 2)) P := hint4
  obtain ⟨hint_q, hZ1_eq, -, hcont_q, -, -, -, -, -⟩ :=
    integral_pow_eq_of_polyDrift ha continuous_const continuous_const hε hZ
      (by omega : 1 ≤ 2) hint4'
  have hmean_eq (t : ℝ≥0) :
      meanProcess P Z t = meanProcess P Z 0 +
        ∫ s in Ioc (0 : ℝ) t, (a s.toNNReal + meanProcess P Z s.toNNReal -
          (∫ ω, Z s.toNNReal ω ^ 3 ∂P) / 3) := by
    simp only [meanProcess_apply]
    rw [hZ1_eq t]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    have hpt (ω : Ω) :
        polyDrift a (fun _ ↦ 1) (fun _ ↦ 0) Z s.toNNReal ω =
          a s.toNNReal + Z s.toNNReal ω - Z s.toNNReal ω ^ 3 / 3 := by
      rw [polyDrift_apply]; ring
    simp_rw [hpt]
    have i1 : Integrable (fun _ : Ω ↦ a s.toNNReal) P := integrable_const _
    have i2 : Integrable (fun ω ↦ Z s.toNNReal ω) P := by simpa using hint_q 1 (by omega) s.toNNReal
    have i3 : Integrable (fun ω ↦ Z s.toNNReal ω ^ 3 / 3) P :=
      (hint_q 3 (by omega) s.toNNReal).div_const 3
    rw [integral_sub (f := fun ω ↦ a s.toNNReal + Z s.toNNReal ω)
        (g := fun ω ↦ Z s.toNNReal ω ^ 3 / 3) (i1.add i2) i3,
      integral_add (f := fun _ : Ω ↦ a s.toNNReal) (g := fun ω ↦ Z s.toNNReal ω) i1 i2,
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div]
  have hmean_cont : Continuous (meanProcess P Z) := by
    simpa [meanProcess_def] using hcont_q 1 (by omega)
  have hrhs_cont : Continuous (fun t : ℝ≥0 ↦
      a t + meanProcess P Z t - (∫ ω, Z t ω ^ 3 ∂P) / 3) :=
    (ha.add hmean_cont).sub ((hcont_q 3 (by omega)).div_const 3)
  have hmean_deriv (t : ℝ≥0) :
      HasDerivWithinAt (fun s : ℝ ↦ meanProcess P Z s.toNNReal)
        (a t + meanProcess P Z t - (∫ ω, Z t ω ^ 3 ∂P) / 3) (Ici 0) t :=
    hasDerivWithinAt_of_integral_Ioc hrhs_cont hmean_eq t
  have hneg_ito : IsItoProcess ℱ W P (fun t (_ : Ω) ↦ -meanProcess P Z t)
      (fun t (_ : Ω) ↦ -(a t + meanProcess P Z t - (∫ ω, Z t ω ^ 3 ∂P) / 3)) 0 :=
    isItoProcess_of_integral_Ioc hZ.isFilteredPreBrownian hZ.ae_continuous_W hrhs_cont.neg
      fun t ↦ by
        rw [hmean_eq t, integral_neg]
        ring
  have hadd_ito := hZ.add hneg_ito
  have hZ_sum : Z + (fun t (_ : Ω) ↦ -meanProcess P Z t) = centeredProcess P Z := by
    ext t ω
    simp [centeredProcess_apply, sub_eq_add_neg]
  have hcent2_eq (t : ℝ≥0) :
      ∫ ω, centeredProcess P Z t ω ^ 2 ∂P = (∫ ω, Z t ω ^ 2 ∂P) - meanProcess P Z t ^ 2 := by
    set m : ℝ := meanProcess P Z t
    have hi1 : Integrable (fun ω ↦ Z t ω) P := by simpa using hint_q 1 (by omega) t
    have hi2 : Integrable (fun ω ↦ Z t ω ^ 2) P := hint_q 2 (by omega) t
    have hpt2 (ω : Ω) : centeredProcess P Z t ω ^ 2 = Z t ω ^ 2 - 2 * m * Z t ω + m ^ 2 := by
      simp only [centeredProcess_apply, m]; ring
    simp_rw [hpt2]
    rw [integral_add (f := fun ω ↦ Z t ω ^ 2 - 2 * m * Z t ω) (g := fun _ : Ω ↦ m ^ 2)
        (hi2.sub (hi1.const_mul (2 * m))) (integrable_const (m ^ 2)),
      integral_sub (f := fun ω ↦ Z t ω ^ 2) (g := fun ω ↦ 2 * m * Z t ω)
        hi2 (hi1.const_mul (2 * m)),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    change (∫ ω, Z t ω ^ 2 ∂P) - 2 * m * m + m ^ 2 = _
    ring
  have hmoment_rel (t : ℝ≥0) :
      ∫ ω, Z t ω ^ 3 ∂P =
        (∫ ω, centeredProcess P Z t ω ^ 3 ∂P) +
          3 * meanProcess P Z t * (∫ ω, centeredProcess P Z t ω ^ 2 ∂P) +
          meanProcess P Z t ^ 3 := by
    set m : ℝ := meanProcess P Z t
    have hi1 : Integrable (fun ω ↦ Z t ω) P := by simpa using hint_q 1 (by omega) t
    have hi2 : Integrable (fun ω ↦ Z t ω ^ 2) P := hint_q 2 (by omega) t
    have hi3 : Integrable (fun ω ↦ Z t ω ^ 3) P := hint_q 3 (by omega) t
    have hc3 : ∫ ω, centeredProcess P Z t ω ^ 3 ∂P =
        (∫ ω, Z t ω ^ 3 ∂P) - 3 * m * (∫ ω, Z t ω ^ 2 ∂P) + 2 * m ^ 3 := by
      have hpt3 (ω : Ω) : centeredProcess P Z t ω ^ 3 =
          Z t ω ^ 3 - 3 * m * Z t ω ^ 2 + 3 * m ^ 2 * Z t ω - m ^ 3 := by
        simp only [centeredProcess_apply, m]; ring
      simp_rw [hpt3]
      rw [integral_sub
          (f := fun ω ↦ Z t ω ^ 3 - 3 * m * Z t ω ^ 2 + 3 * m ^ 2 * Z t ω)
          (g := fun _ : Ω ↦ m ^ 3)
          ((hi3.sub (hi2.const_mul (3 * m))).add (hi1.const_mul (3 * m ^ 2)))
          (integrable_const (m ^ 3)),
        integral_add (f := fun ω ↦ Z t ω ^ 3 - 3 * m * Z t ω ^ 2)
          (g := fun ω ↦ 3 * m ^ 2 * Z t ω)
          (hi3.sub (hi2.const_mul (3 * m))) (hi1.const_mul (3 * m ^ 2)),
        integral_sub (f := fun ω ↦ Z t ω ^ 3) (g := fun ω ↦ 3 * m * Z t ω ^ 2)
          hi3 (hi2.const_mul (3 * m)),
        integral_const_mul, integral_const_mul, integral_const, probReal_univ,
        smul_eq_mul, one_mul]
      change (∫ ω, Z t ω ^ 3 ∂P) - 3 * m * (∫ ω, Z t ω ^ 2 ∂P) + 3 * m ^ 2 * m - m ^ 3 = _
      ring
    rw [hcent2_eq t, hc3]
    ring
  have hdrift_eq :
      (polyDrift a (fun _ ↦ 1) (fun _ ↦ 0) Z +
        fun t (_ : Ω) ↦ -(a t + meanProcess P Z t - (∫ ω, Z t ω ^ 3 ∂P) / 3)) =
      polyDrift
        (fun t ↦ meanProcess P Z t * (∫ ω, centeredProcess P Z t ω ^ 2 ∂P) +
          (∫ ω, centeredProcess P Z t ω ^ 3 ∂P) / 3)
        (fun t ↦ 1 - meanProcess P Z t ^ 2)
        (fun t ↦ -meanProcess P Z t) (centeredProcess P Z) := by
    ext t ω
    simp only [Pi.add_apply, polyDrift_apply, hmoment_rel t, centeredProcess_apply]
    ring
  have hdiff_eq : (fun (_ : ℝ≥0) (_ : Ω) ↦ Real.sqrt (2 * ε)) + (0 : ℝ≥0 → Ω → ℝ) =
      fun _ _ ↦ Real.sqrt (2 * ε) := by
    ext t ω
    simp
  rw [hZ_sum, hdrift_eq, hdiff_eq] at hadd_ito
  have hcent2_cont : Continuous (fun t ↦ ∫ ω, centeredProcess P Z t ω ^ 2 ∂P) := by
    rw [funext hcent2_eq]
    exact (hcont_q 2 (by omega)).sub (hmean_cont.pow 2)
  have hcent3_cont : Continuous (fun t ↦ ∫ ω, centeredProcess P Z t ω ^ 3 ∂P) := by
    have heq : (fun t ↦ ∫ ω, centeredProcess P Z t ω ^ 3 ∂P) =
        fun t ↦ (∫ ω, Z t ω ^ 3 ∂P) -
          3 * meanProcess P Z t * (∫ ω, centeredProcess P Z t ω ^ 2 ∂P) -
          meanProcess P Z t ^ 3 := by
      ext t
      linarith [hmoment_rel t]
    rw [heq]
    exact ((hcont_q 3 (by omega)).sub
      ((continuous_const.mul hmean_cont).mul hcent2_cont)).sub (hmean_cont.pow 3)
  exact ⟨hmean_deriv, hadd_ito,
    (hmean_cont.mul hcent2_cont).add (hcent3_cont.div_const 3),
    continuous_const.sub (hmean_cont.pow 2), hmean_cont.neg⟩

/-- Rewriting the `X`-equation of an MFL-DA solution in `polyDrift` form. -/
lemma mflda_drift_X {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {α ε : ℝ} {X Y : ℝ≥0 → Ω → ℝ} (hsol : IsMFLDASolution ℱ B B' P α ε X Y) :
    IsItoProcess ℱ B P X
      (polyDrift (fun t ↦ -α * meanProcess P Y t) (fun _ ↦ 1) (fun _ ↦ 0) X)
      (fun _ _ ↦ Real.sqrt (2 * ε)) := by
  convert hsol.isItoProcess_X using 2
  ext t
  rw [polyDrift_apply]
  ring

/-- Rewriting the `Y`-equation of an MFL-DA solution in `polyDrift` form. -/
lemma mflda_drift_Y {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {α ε : ℝ} {X Y : ℝ≥0 → Ω → ℝ} (hsol : IsMFLDASolution ℱ B B' P α ε X Y) :
    IsItoProcess ℱ B' P Y
      (polyDrift (fun t ↦ α * meanProcess P X t) (fun _ ↦ 1) (fun _ ↦ 0) Y)
      (fun _ _ ↦ Real.sqrt (2 * ε)) := by
  convert hsol.isItoProcess_Y using 2
  ext t
  rw [polyDrift_apply]
  ring

/-- Integrability of `(f - E[f])^(2m)` from integrability of `f^(2m)` on a probability space. -/
lemma integrable_centered_even_of_raw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hf_meas : AEStronglyMeasurable f P) (hf : Integrable (fun ω ↦ f ω ^ (2 * m)) P) :
    Integrable (fun ω ↦ (f ω - ∫ ω', f ω' ∂P) ^ (2 * m)) P := by
  set c : ℝ := ∫ ω', f ω' ∂P
  have h1 : Integrable f P := by
    simpa using integrable_pow_of_even_bound (by omega : 1 ≤ 2 * m) hf_meas hf
  have _ := h1
  have hconst : Integrable (fun _ : Ω ↦ (2 : ℝ) ^ (2 * m) * c ^ (2 * m)) P := integrable_const _
  refine ((hf.const_mul ((2 : ℝ) ^ (2 * m))).add hconst).mono'
    ((hf_meas.sub aestronglyMeasurable_const).pow (2 * m)) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (even_pow_nonneg m _)]
  have habs : |f ω - c| ≤ 2 * max |f ω| |c| := by
    calc |f ω - c| ≤ |f ω| + |c| := abs_sub _ _
      _ ≤ max |f ω| |c| + max |f ω| |c| := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max |f ω| |c| := by ring
  have hpow : (f ω - c) ^ (2 * m) ≤ (2 * max |f ω| |c|) ^ (2 * m) := by
    have heq : (f ω - c) ^ (2 * m) = |f ω - c| ^ (2 * m) := by
      calc (f ω - c) ^ (2 * m) = ((f ω - c) ^ 2) ^ m := pow_mul _ 2 m
        _ = (|f ω - c| ^ 2) ^ m := by rw [sq_abs]
        _ = |f ω - c| ^ (2 * m) := (pow_mul _ 2 m).symm
    rw [heq]
    exact pow_le_pow_left₀ (abs_nonneg _) habs _
  have hmax : (max |f ω| |c|) ^ (2 * m) ≤ f ω ^ (2 * m) + c ^ (2 * m) := by
    rcases le_total |f ω| |c| with hle | hle
    · rw [max_eq_right hle, pow_mul, sq_abs, ← pow_mul]
      linarith [even_pow_nonneg m (f ω)]
    · rw [max_eq_left hle, pow_mul, sq_abs, ← pow_mul]
      linarith [even_pow_nonneg m c]
  calc (f ω - c) ^ (2 * m) ≤ (2 * max |f ω| |c|) ^ (2 * m) := hpow
    _ = (2 : ℝ) ^ (2 * m) * (max |f ω| |c|) ^ (2 * m) := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ (2 * m) * (f ω ^ (2 * m) + c ^ (2 * m)) := by gcongr
    _ = (2 : ℝ) ^ (2 * m) * f ω ^ (2 * m) + (2 : ℝ) ^ (2 * m) * c ^ (2 * m) := by ring

/-- `X t` is `P`-a.e. strongly measurable at every time `t`. -/
lemma aestronglyMeasurable_X {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {α ε : ℝ} {X Y : ℝ≥0 → Ω → ℝ} (hsol : IsMFLDASolution ℱ B B' P α ε X Y) (t : ℝ≥0) :
    AEStronglyMeasurable (X t) P :=
  ((hsol.isItoProcess_X.isStronglyPredictable_X.stronglyAdapted t).mono
    (ℱ.le t)).aestronglyMeasurable (μ := P)

/-- `Y t` is `P`-a.e. strongly measurable at every time `t`. -/
lemma aestronglyMeasurable_Y {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {α ε : ℝ} {X Y : ℝ≥0 → Ω → ℝ} (hsol : IsMFLDASolution ℱ B B' P α ε X Y) (t : ℝ≥0) :
    AEStronglyMeasurable (Y t) P :=
  ((hsol.isItoProcess_Y.isStronglyPredictable_X.stronglyAdapted t).mono
    (ℱ.le t)).aestronglyMeasurable (μ := P)

private lemma hasDerivWithinAt_centered_pow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a : ℝ≥0 → ℝ} {ε : ℝ} {Z : ℝ≥0 → Ω → ℝ}
    (ha : Continuous a) (hε : 0 ≤ ε)
    (hZ : IsItoProcess ℱ W P Z (polyDrift a (fun _ ↦ 1) (fun _ ↦ 0) Z)
      (fun _ _ ↦ Real.sqrt (2 * ε)))
    {m p : ℕ} (hm : 2 ≤ m) (hp : 2 ≤ p) (hp1 : p + 2 ≤ 2 * m)
    (hint2m : Integrable (fun ω ↦ Z 0 ω ^ (2 * m)) P) (t : ℝ≥0) :
    HasDerivWithinAt (fun s : ℝ ↦ ∫ ω, centeredProcess P Z s.toNNReal ω ^ p ∂P)
      ((p : ℝ) * ∫ ω, centeredProcess P Z t ω ^ (p - 1) *
          ((1 - meanProcess P Z t ^ 2) * centeredProcess P Z t ω -
            meanProcess P Z t *
              (centeredProcess P Z t ω ^ 2 - ∫ ω', centeredProcess P Z t ω' ^ 2 ∂P) -
            (centeredProcess P Z t ω ^ 3 - ∫ ω', centeredProcess P Z t ω' ^ 3 ∂P) / 3) ∂P +
        ε * (p : ℝ) * ((p - 1 : ℕ) : ℝ) * ∫ ω, centeredProcess P Z t ω ^ (p - 2) ∂P)
      (Ici 0) t := by
  have hZ0_meas : AEStronglyMeasurable (Z 0) P :=
    ((hZ.isStronglyPredictable_X.stronglyAdapted 0).mono (ℱ.le 0)).aestronglyMeasurable
  have hint4 : Integrable (fun ω ↦ Z 0 ω ^ 4) P := by
    simpa using integrable_pow_of_even_bound (m := m) (q := 4) (by omega) hZ0_meas hint2m
  obtain ⟨-, hcent_ito, hbc, hcc, hdc⟩ := component_mean_and_centered ha hε hZ hint4
  have hcent0 : Integrable (fun ω ↦ centeredProcess P Z 0 ω ^ (2 * m)) P := by
    simpa only [centeredProcess_apply, meanProcess_apply] using
      integrable_centered_even_of_raw (by omega : 1 ≤ m) hZ0_meas hint2m
  obtain ⟨hint_c, -, -, -, -, -, -, -, -⟩ :=
    integral_pow_eq_of_polyDrift hbc hcc hdc hε hcent_ito (by omega : 1 ≤ m) hcent0
  have hcent_meas : AEStronglyMeasurable (centeredProcess P Z t) P :=
    ((hcent_ito.isStronglyPredictable_X.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
  have hd := hasDerivWithinAt_pow_of_polyDrift hbc hcc hdc hε hcent_ito
    (by omega : 1 ≤ m) hp hp1 hcent0 t
  refine hd.congr_deriv ?_
  have hpt (ω : Ω) :
      polyPowDrift
        (fun s ↦ meanProcess P Z s * (∫ ω', centeredProcess P Z s ω' ^ 2 ∂P) +
          (∫ ω', centeredProcess P Z s ω' ^ 3 ∂P) / 3)
        (fun s ↦ 1 - meanProcess P Z s ^ 2)
        (fun s ↦ -meanProcess P Z s) ε p (centeredProcess P Z) t ω =
      (p : ℝ) * centeredProcess P Z t ω ^ (p - 1) *
          ((1 - meanProcess P Z t ^ 2) * centeredProcess P Z t ω -
            meanProcess P Z t *
              (centeredProcess P Z t ω ^ 2 - ∫ ω', centeredProcess P Z t ω' ^ 2 ∂P) -
            (centeredProcess P Z t ω ^ 3 - ∫ ω', centeredProcess P Z t ω' ^ 3 ∂P) / 3) +
        ε * (p : ℝ) * ((p - 1 : ℕ) : ℝ) * centeredProcess P Z t ω ^ (p - 2) := by
    rw [polyPowDrift_apply, polyDrift_apply]
    ring
  simp_rw [hpt]
  have hi_pm1 := hint_c (p - 1) (by omega) t
  have hi_p := hint_c p (by omega) t
  have hi_p1 := hint_c (p + 1) (by omega) t
  have hi_p2 := hint_c (p + 2) hp1 t
  have hi_pm2 := hint_c (p - 2) (by omega) t
  let c₀ : ℝ := meanProcess P Z t * (∫ ω', centeredProcess P Z t ω' ^ 2 ∂P) +
    (∫ ω', centeredProcess P Z t ω' ^ 3 ∂P) / 3
  let c₁ : ℝ := 1 - meanProcess P Z t ^ 2
  let c₂ : ℝ := -meanProcess P Z t
  have hint_prod : Integrable (fun ω ↦ centeredProcess P Z t ω ^ (p - 1) *
      ((1 - meanProcess P Z t ^ 2) * centeredProcess P Z t ω -
        meanProcess P Z t *
          (centeredProcess P Z t ω ^ 2 - ∫ ω', centeredProcess P Z t ω' ^ 2 ∂P) -
        (centeredProcess P Z t ω ^ 3 - ∫ ω', centeredProcess P Z t ω' ^ 3 ∂P) / 3)) P := by
    have heq : (fun ω ↦ centeredProcess P Z t ω ^ (p - 1) *
        ((1 - meanProcess P Z t ^ 2) * centeredProcess P Z t ω -
          meanProcess P Z t *
            (centeredProcess P Z t ω ^ 2 - ∫ ω', centeredProcess P Z t ω' ^ 2 ∂P) -
          (centeredProcess P Z t ω ^ 3 - ∫ ω', centeredProcess P Z t ω' ^ 3 ∂P) / 3)) =
        fun ω ↦ c₀ * centeredProcess P Z t ω ^ (p - 1) +
          c₁ * centeredProcess P Z t ω ^ p +
          c₂ * centeredProcess P Z t ω ^ (p + 1) -
          (1 / 3 : ℝ) * centeredProcess P Z t ω ^ (p + 2) := by
      ext ω
      have hp1' : centeredProcess P Z t ω ^ (p - 1) * centeredProcess P Z t ω =
          centeredProcess P Z t ω ^ p := by
        conv_rhs => rw [show p = (p - 1) + 1 by omega, pow_add, pow_one]
      have hp2' : centeredProcess P Z t ω ^ (p - 1) * centeredProcess P Z t ω ^ 2 =
          centeredProcess P Z t ω ^ (p + 1) := by
        conv_rhs => rw [show p + 1 = (p - 1) + 2 by omega, pow_add]
      have hp3' : centeredProcess P Z t ω ^ (p - 1) * centeredProcess P Z t ω ^ 3 =
          centeredProcess P Z t ω ^ (p + 2) := by
        conv_rhs => rw [show p + 2 = (p - 1) + 3 by omega, pow_add]
      calc _ = c₀ * centeredProcess P Z t ω ^ (p - 1) +
            c₁ * (centeredProcess P Z t ω ^ (p - 1) * centeredProcess P Z t ω) +
            c₂ * (centeredProcess P Z t ω ^ (p - 1) * centeredProcess P Z t ω ^ 2) -
            (1 / 3 : ℝ) * (centeredProcess P Z t ω ^ (p - 1) * centeredProcess P Z t ω ^ 3) := by
            dsimp [c₀, c₁, c₂]; ring
        _ = _ := by rw [hp1', hp2', hp3']
    rw [heq]
    exact (((hi_pm1.const_mul c₀).add (hi_p.const_mul c₁)).add (hi_p1.const_mul c₂)).sub
      (hi_p2.const_mul (1 / 3))
  have _ := hcent_meas
  have hterm1 : Integrable (fun ω ↦ (p : ℝ) * (centeredProcess P Z t ω ^ (p - 1) *
      ((1 - meanProcess P Z t ^ 2) * centeredProcess P Z t ω -
        meanProcess P Z t *
          (centeredProcess P Z t ω ^ 2 - ∫ ω', centeredProcess P Z t ω' ^ 2 ∂P) -
        (centeredProcess P Z t ω ^ 3 - ∫ ω', centeredProcess P Z t ω' ^ 3 ∂P) / 3))) P :=
    hint_prod.const_mul _
  have hterm2 : Integrable (fun ω ↦
      ε * (p : ℝ) * ((p - 1 : ℕ) : ℝ) * centeredProcess P Z t ω ^ (p - 2)) P :=
    hi_pm2.const_mul _
  simp_rw [mul_assoc (p : ℝ) (centeredProcess P Z t _ ^ (p - 1))]
  rw [integral_add hterm1 hterm2, integral_const_mul, integral_const_mul]

/-! ### Mean ODE (`(3.3)`) and centered fluctuation SDE (`(3.4)`) -/

/-- Evolution ODE for the marginal mean $m_t = \mathbb{E}[X_t]$:
$\partial_t m_t = -\alpha n_t + m_t - \mathbb{E}[X_t^3] / 3$. -/
theorem hasDerivWithinAt_meanProcess_X {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α ε : ℝ} {X Y : ℝ≥0 → Ω → ℝ} (hε : 0 ≤ ε)
    (hsol : IsMFLDASolution ℱ B B' P α ε X Y)
    (hint4 : Integrable (fun ω ↦ X 0 ω ^ 4 + Y 0 ω ^ 4) P) (t : ℝ≥0) :
    HasDerivWithinAt (fun s : ℝ ↦ meanProcess P X s.toNNReal)
      (-α * meanProcess P Y t + meanProcess P X t - (∫ ω, X t ω ^ 3 ∂P) / 3) (Ici 0) t := by
  have hX0 := aestronglyMeasurable_X hsol 0
  have hY0 := aestronglyMeasurable_Y hsol 0
  have hint4X := (integrable_left_of_sum_even (m := 2) hX0 hY0 hint4).1
  exact (component_mean_and_centered (continuous_const.mul hsol.continuous_mean_Y) hε
    (mflda_drift_X hsol) hint4X).1 t

/-- Evolution ODE for the marginal mean $n_t = \mathbb{E}[Y_t]$:
$\partial_t n_t = \alpha m_t + n_t - \mathbb{E}[Y_t^3] / 3$. -/
theorem hasDerivWithinAt_meanProcess_Y {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α ε : ℝ} {X Y : ℝ≥0 → Ω → ℝ} (hε : 0 ≤ ε)
    (hsol : IsMFLDASolution ℱ B B' P α ε X Y)
    (hint4 : Integrable (fun ω ↦ X 0 ω ^ 4 + Y 0 ω ^ 4) P) (t : ℝ≥0) :
    HasDerivWithinAt (fun s : ℝ ↦ meanProcess P Y s.toNNReal)
      (α * meanProcess P X t + meanProcess P Y t - (∫ ω, Y t ω ^ 3 ∂P) / 3) (Ici 0) t := by
  have hX0 := aestronglyMeasurable_X hsol 0
  have hY0 := aestronglyMeasurable_Y hsol 0
  have hint4Y := (integrable_left_of_sum_even (m := 2) hX0 hY0 hint4).2
  exact (component_mean_and_centered (continuous_const.mul hsol.continuous_mean_X) hε
    (mflda_drift_Y hsol) hint4Y).1 t

/-- Centered fluctuation SDE for $\tilde X_t = X_t - m_t$:
$$d\tilde X_t = \bigl[(1 - m_t^2)\tilde X_t - m_t(\tilde X_t^2 - \mathbb{E}[\tilde X_t^2]) -
\tfrac{1}{3}(\tilde X_t^3 - \mathbb{E}[\tilde X_t^3])\bigr]\,dt + \sqrt{2\varepsilon}\,dB_t.$$ -/
theorem centered_isItoProcess_X {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α ε : ℝ} {X Y : ℝ≥0 → Ω → ℝ} (hε : 0 ≤ ε)
    (hsol : IsMFLDASolution ℱ B B' P α ε X Y)
    (hint4 : Integrable (fun ω ↦ X 0 ω ^ 4 + Y 0 ω ^ 4) P) :
    IsItoProcess ℱ B P (centeredProcess P X)
      (fun t ω ↦ (1 - meanProcess P X t ^ 2) * centeredProcess P X t ω -
        meanProcess P X t *
          (centeredProcess P X t ω ^ 2 - ∫ ω', centeredProcess P X t ω' ^ 2 ∂P) -
        (centeredProcess P X t ω ^ 3 - ∫ ω', centeredProcess P X t ω' ^ 3 ∂P) / 3)
      (fun _ _ ↦ Real.sqrt (2 * ε)) := by
  have hX0 := aestronglyMeasurable_X hsol 0
  have hY0 := aestronglyMeasurable_Y hsol 0
  have hint4X := (integrable_left_of_sum_even (m := 2) hX0 hY0 hint4).1
  convert (component_mean_and_centered (continuous_const.mul hsol.continuous_mean_Y) hε
    (mflda_drift_X hsol) hint4X).2.1 using 2
  ext t
  rw [polyDrift_apply]
  ring

/-- Centered fluctuation SDE for $\tilde Y_t = Y_t - n_t$:
$$d\tilde Y_t = \bigl[(1 - n_t^2)\tilde Y_t - n_t(\tilde Y_t^2 - \mathbb{E}[\tilde Y_t^2]) -
\tfrac{1}{3}(\tilde Y_t^3 - \mathbb{E}[\tilde Y_t^3])\bigr]\,dt + \sqrt{2\varepsilon}\,dB'_t.$$ -/
theorem centered_isItoProcess_Y {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α ε : ℝ} {X Y : ℝ≥0 → Ω → ℝ} (hε : 0 ≤ ε)
    (hsol : IsMFLDASolution ℱ B B' P α ε X Y)
    (hint4 : Integrable (fun ω ↦ X 0 ω ^ 4 + Y 0 ω ^ 4) P) :
    IsItoProcess ℱ B' P (centeredProcess P Y)
      (fun t ω ↦ (1 - meanProcess P Y t ^ 2) * centeredProcess P Y t ω -
        meanProcess P Y t *
          (centeredProcess P Y t ω ^ 2 - ∫ ω', centeredProcess P Y t ω' ^ 2 ∂P) -
        (centeredProcess P Y t ω ^ 3 - ∫ ω', centeredProcess P Y t ω' ^ 3 ∂P) / 3)
      (fun _ _ ↦ Real.sqrt (2 * ε)) := by
  have hX0 := aestronglyMeasurable_X hsol 0
  have hY0 := aestronglyMeasurable_Y hsol 0
  have hint4Y := (integrable_left_of_sum_even (m := 2) hX0 hY0 hint4).2
  convert (component_mean_and_centered (continuous_const.mul hsol.continuous_mean_X) hε
    (mflda_drift_Y hsol) hint4Y).2.1 using 2
  ext t
  rw [polyDrift_apply]
  ring

/-! ### Itô moment identities for centered fluctuations (`(3.5)`) -/

/-- Exact Itô moment derivative for the second centered moment $\mathbb{E}[\tilde X_t^2]$. -/
theorem hasDerivWithinAt_centered_sq_X {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α ε : ℝ} {X Y : ℝ≥0 → Ω → ℝ} (hε : 0 ≤ ε)
    (hsol : IsMFLDASolution ℱ B B' P α ε X Y)
    (hint4 : Integrable (fun ω ↦ X 0 ω ^ 4 + Y 0 ω ^ 4) P) (t : ℝ≥0) :
    HasDerivWithinAt (fun s : ℝ ↦ ∫ ω, centeredProcess P X s.toNNReal ω ^ 2 ∂P)
      (2 * ∫ ω, centeredProcess P X t ω *
          ((1 - meanProcess P X t ^ 2) * centeredProcess P X t ω -
            meanProcess P X t *
              (centeredProcess P X t ω ^ 2 - ∫ ω', centeredProcess P X t ω' ^ 2 ∂P) -
            (centeredProcess P X t ω ^ 3 - ∫ ω', centeredProcess P X t ω' ^ 3 ∂P) / 3) ∂P +
        2 * ε) (Ici 0) t := by
  have hX0 := aestronglyMeasurable_X hsol 0
  have hY0 := aestronglyMeasurable_Y hsol 0
  have hint4X := (integrable_left_of_sum_even (m := 2) hX0 hY0 hint4).1
  have hd := hasDerivWithinAt_centered_pow (continuous_const.mul hsol.continuous_mean_Y) hε
    (mflda_drift_X hsol) (m := 2) (p := 2) le_rfl le_rfl le_rfl hint4X t
  refine hd.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Nat.sub_self, pow_zero,
    integral_const, probReal_univ, smul_eq_mul, mul_one]
  ring

/-- Exact Itô moment derivative for the second centered moment $\mathbb{E}[\tilde Y_t^2]$. -/
theorem hasDerivWithinAt_centered_sq_Y {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α ε : ℝ} {X Y : ℝ≥0 → Ω → ℝ} (hε : 0 ≤ ε)
    (hsol : IsMFLDASolution ℱ B B' P α ε X Y)
    (hint4 : Integrable (fun ω ↦ X 0 ω ^ 4 + Y 0 ω ^ 4) P) (t : ℝ≥0) :
    HasDerivWithinAt (fun s : ℝ ↦ ∫ ω, centeredProcess P Y s.toNNReal ω ^ 2 ∂P)
      (2 * ∫ ω, centeredProcess P Y t ω *
          ((1 - meanProcess P Y t ^ 2) * centeredProcess P Y t ω -
            meanProcess P Y t *
              (centeredProcess P Y t ω ^ 2 - ∫ ω', centeredProcess P Y t ω' ^ 2 ∂P) -
            (centeredProcess P Y t ω ^ 3 - ∫ ω', centeredProcess P Y t ω' ^ 3 ∂P) / 3) ∂P +
        2 * ε) (Ici 0) t := by
  have hX0 := aestronglyMeasurable_X hsol 0
  have hY0 := aestronglyMeasurable_Y hsol 0
  have hint4Y := (integrable_left_of_sum_even (m := 2) hX0 hY0 hint4).2
  have hd := hasDerivWithinAt_centered_pow (continuous_const.mul hsol.continuous_mean_X) hε
    (mflda_drift_Y hsol) (m := 2) (p := 2) le_rfl le_rfl le_rfl hint4Y t
  refine hd.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Nat.sub_self, pow_zero,
    integral_const, probReal_univ, smul_eq_mul, mul_one]
  ring

/-- Exact Itô moment derivative for the third centered moment $\mathbb{E}[\tilde X_t^3]$. -/
theorem hasDerivWithinAt_centered_cube_X {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α ε : ℝ} {X Y : ℝ≥0 → Ω → ℝ} (hε : 0 ≤ ε)
    (hsol : IsMFLDASolution ℱ B B' P α ε X Y)
    (hint6 : Integrable (fun ω ↦ X 0 ω ^ 6 + Y 0 ω ^ 6) P) (t : ℝ≥0) :
    HasDerivWithinAt (fun s : ℝ ↦ ∫ ω, centeredProcess P X s.toNNReal ω ^ 3 ∂P)
      (3 * ∫ ω, centeredProcess P X t ω ^ 2 *
          ((1 - meanProcess P X t ^ 2) * centeredProcess P X t ω -
            meanProcess P X t *
              (centeredProcess P X t ω ^ 2 - ∫ ω', centeredProcess P X t ω' ^ 2 ∂P) -
            (centeredProcess P X t ω ^ 3 - ∫ ω', centeredProcess P X t ω' ^ 3 ∂P) / 3) ∂P +
        6 * ε * ∫ ω, centeredProcess P X t ω ∂P) (Ici 0) t := by
  have hX0 := aestronglyMeasurable_X hsol 0
  have hY0 := aestronglyMeasurable_Y hsol 0
  have hint6X := (integrable_left_of_sum_even (m := 3) hX0 hY0 hint6).1
  have hd := hasDerivWithinAt_centered_pow (continuous_const.mul hsol.continuous_mean_Y) hε
    (mflda_drift_X hsol) (m := 3) (p := 3) (by omega) (by omega) (by omega) hint6X t
  refine hd.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- Exact Itô moment derivative for the third centered moment $\mathbb{E}[\tilde Y_t^3]$. -/
theorem hasDerivWithinAt_centered_cube_Y {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α ε : ℝ} {X Y : ℝ≥0 → Ω → ℝ} (hε : 0 ≤ ε)
    (hsol : IsMFLDASolution ℱ B B' P α ε X Y)
    (hint6 : Integrable (fun ω ↦ X 0 ω ^ 6 + Y 0 ω ^ 6) P) (t : ℝ≥0) :
    HasDerivWithinAt (fun s : ℝ ↦ ∫ ω, centeredProcess P Y s.toNNReal ω ^ 3 ∂P)
      (3 * ∫ ω, centeredProcess P Y t ω ^ 2 *
          ((1 - meanProcess P Y t ^ 2) * centeredProcess P Y t ω -
            meanProcess P Y t *
              (centeredProcess P Y t ω ^ 2 - ∫ ω', centeredProcess P Y t ω' ^ 2 ∂P) -
            (centeredProcess P Y t ω ^ 3 - ∫ ω', centeredProcess P Y t ω' ^ 3 ∂P) / 3) ∂P +
        6 * ε * ∫ ω, centeredProcess P Y t ω ∂P) (Ici 0) t := by
  have hX0 := aestronglyMeasurable_X hsol 0
  have hY0 := aestronglyMeasurable_Y hsol 0
  have hint6Y := (integrable_left_of_sum_even (m := 3) hX0 hY0 hint6).2
  have hd := hasDerivWithinAt_centered_pow (continuous_const.mul hsol.continuous_mean_X) hε
    (mflda_drift_Y hsol) (m := 3) (p := 3) (by omega) (by omega) (by omega) hint6Y t
  refine hd.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

end

end Papers.arxiv_2604_11134
