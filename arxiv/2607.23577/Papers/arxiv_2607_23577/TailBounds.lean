module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Ranjan Bhowal, Debashis Paul, Gopal K
   Basak, Samarjit Das, "Estimation of multiple precision matrices under shared support with
   heterogeneous edge strengths", arXiv:2607.23577 (v1), https://arxiv.org/abs/2607.23577v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_23577/README.md.
-/

public import Papers.arxiv_2607_23577.Carriers
public import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tail Conditions, Sub-Gaussian Sample Covariance Bounds, and Inverse Rates

Tail conditions $\mathcal{T}(f, v_{l0})$, inverse rate functions $n_f(\delta, r)$ and
$\delta_f(n, r)$, sub-Gaussian random variables and multi-population vectors, the entrywise
sample-covariance tail inequality, explicit sub-Gaussian inverse formulas, and sup-norm
concentration for `arXiv:2607.23577v1`.

## Main declarations

- **Tail conditions and inverses (Section 3.2, Definition 1, Equations (17)–(20))**:
  `HasTailCondition`, `hasTailCondition_iff`, `sampleThresholdN`, `tailDeviationDelta`,
  `tailDeviationDelta_le_of_sampleThresholdN_lt`.
- **Sub-Gaussian random variables and populations (Definitions 2–3)**:
  `IsSubGaussianRV`, `isSubGaussianRV_iff`, `IsSubGaussianPop`, `isSubGaussianPop_iff`,
  `one_le_of_isSubGaussianRV`, `eLuxemburgNorm_expPowerYoung_two_le_of_isSubGaussianRV`.
- **Sample covariance matrix and sub-Gaussian concentration (Equations (21)–(25))**:
  `sampleCovMat`, `sampleCovMat_eq_sampleCovariance`, `subGaussian_sampleCovariance_tail`,
  `subGaussianTailFun`, `subGaussianDeltaFormula`, `subGaussianNFormula`,
  `tailDeviationDelta_subGaussianTailFun`, `sampleThresholdN_subGaussianTailFun`,
  `measureReal_entryMaxNorm_sampleCovariance_sub_gt_le`, `hasTailCondition_of_isSubGaussianPop`.
- **Uniform sup-norm concentration under general tail conditions (Equation (67))**:
  `measureReal_entryMaxNorm_sub_ge_tailDeviationDelta_le`,
  `measureReal_exists_entryMaxNorm_sub_ge_le`.

## Source correspondence

Compiled source `main2.tex`:
- Section `\label{Section 3.2}` (`\label{Definition 1}`, `\label{(17)}`–`\label{(20)}`):
  `HasTailCondition`, `sampleThresholdN`, `tailDeviationDelta`,
  `tailDeviationDelta_le_of_sampleThresholdN_lt`.
- Subsection `Sub-Gaussian distributions` (`\label{Definition 2}`, `\label{(21)}`–`\label{(25)}`):
  `IsSubGaussianRV`, `IsSubGaussianPop`, `subGaussian_sampleCovariance_tail`,
  `subGaussianTailFun`, `subGaussianDeltaFormula`, `subGaussianNFormula`,
  `tailDeviationDelta_subGaussianTailFun`, `sampleThresholdN_subGaussianTailFun`,
  `measureReal_entryMaxNorm_sampleCovariance_sub_gt_le`.
- Section `\label{Section 3.4}`:
  `measureReal_entryMaxNorm_sub_ge_tailDeviationDelta_le`,
  `measureReal_exists_entryMaxNorm_sub_ge_le`.

## Formalization notes

`HasTailCondition` uses strictly positive parameters $v_{l0} \in (0, \infty)$ so the admissible
interval $(0, \min_l v_{l0}^{-1}]$ is nonempty, and the general sup-norm tail bound states the
measurability, continuity, monotonicity, and boundedness hypotheses required for the monotone
limit argument. See `Papers/arxiv_2607_23577/README.md` (`## Formalization Notes`) for
package-wide formalization notes.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2607_23577

/-! ### 1. Tail Conditions and Inverse Functions -/

section TailConditions

/-- Multi-population entrywise tail condition $\mathcal{T}(f, v_{l0})$: positive scale bounds
$v_{l0} > 0$, positivity of $f(m, \delta)$ on $\delta > 0$, and uniform entrywise tail control
$\mathbb{P}(|S_{l,ij} - \Sigma_{l,ij}^0| > \delta) \le f(n_l, \delta)^{-1}$ on
$(0, \min_l v_{l0}^{-1}]$. -/
def HasTailCondition {Ω V ι : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (S : ι → Ω → Matrix V V ℝ) (Sigma₀ : ι → Matrix V V ℝ) (n : ι → ℕ)
    (f : ℕ → ℝ → ℝ) (v₀ : ι → ℝ) : Prop :=
  (∀ l, 0 < v₀ l) ∧ (∀ (_ : ι) m δ, 0 < δ → 0 < f m δ) ∧
    ∀ l i j δ, 0 < δ → (∀ l', δ ≤ (v₀ l')⁻¹) →
      ℙ.real {ω | δ < |S l ω i j - Sigma₀ l i j|} ≤ (f (n l) δ)⁻¹

/-- Unfolding equivalence for `HasTailCondition`. -/
@[simp, grind =]
lemma hasTailCondition_iff {Ω V ι : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (S : ι → Ω → Matrix V V ℝ) (Sigma₀ : ι → Matrix V V ℝ) (n : ι → ℕ)
    (f : ℕ → ℝ → ℝ) (v₀ : ι → ℝ) :
    HasTailCondition ℙ S Sigma₀ n f v₀ ↔
      (∀ l, 0 < v₀ l) ∧ (∀ (_ : ι) m δ, 0 < δ → 0 < f m δ) ∧
        ∀ l i j δ, 0 < δ → (∀ l', δ ≤ (v₀ l')⁻¹) →
          ℙ.real {ω | δ < |S l ω i j - Sigma₀ l i j|} ≤ (f (n l) δ)⁻¹ := Iff.rfl

/-- Inverse sample-size threshold $n_f(\delta, r) = \sup \{m \in \mathbb{N} : f(m, \delta) \le
r\}$. Guarded with `BddAbove {m : ℕ | f m δ ≤ r}` in downstream order implications. -/
def sampleThresholdN (f : ℕ → ℝ → ℝ) (δ r : ℝ) : ℕ :=
  sSup {m : ℕ | f m δ ≤ r}

/-- Definitional expansion of `sampleThresholdN`. -/
lemma sampleThresholdN_def (f : ℕ → ℝ → ℝ) (δ r : ℝ) :
    sampleThresholdN f δ r = sSup {m : ℕ | f m δ ≤ r} := rfl

/-- Inverse deviation threshold $\delta_f(n, r) = \sup \{\delta > 0 : f(n, \delta) \le r\}$. -/
def tailDeviationDelta (f : ℕ → ℝ → ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  sSup {δ : ℝ | 0 < δ ∧ f n δ ≤ r}

/-- Definitional expansion of `tailDeviationDelta`. -/
lemma tailDeviationDelta_def (f : ℕ → ℝ → ℝ) (n : ℕ) (r : ℝ) :
    tailDeviationDelta f n r = sSup {δ : ℝ | 0 < δ ∧ f n δ ≤ r} := rfl

/-- `tailDeviationDelta f n r` is unconditionally nonnegative. -/
lemma tailDeviationDelta_nonneg (f : ℕ → ℝ → ℝ) (n : ℕ) (r : ℝ) :
    0 ≤ tailDeviationDelta f n r :=
  Real.sSup_nonneg fun _ h ↦ h.1.le

/-- Any `m` satisfying `f m δ ≤ r` under an upper-bounded threshold set is at most
`sampleThresholdN f δ r`. -/
lemma le_sampleThresholdN {f : ℕ → ℝ → ℝ} {m : ℕ} {δ r : ℝ}
    (hbdd : BddAbove {k : ℕ | f k δ ≤ r}) (h : f m δ ≤ r) :
    m ≤ sampleThresholdN f δ r :=
  le_csSup hbdd h

/-- Monotone inversion implication: when $f(n, \cdot)$ is monotone on $(0, \infty)$ and
$\{m : f(m, \delta) \le r\}$ is bounded above, $n > n_f(\delta, r)$ with $\delta > 0$ implies
$\delta_f(n, r) \le \delta$. -/
theorem tailDeviationDelta_le_of_sampleThresholdN_lt {f : ℕ → ℝ → ℝ} {n : ℕ} {δ r : ℝ}
    (hδ : 0 < δ) (hbdd : BddAbove {m : ℕ | f m δ ≤ r})
    (hmono : MonotoneOn (f n) (Set.Ioi 0)) (hn : sampleThresholdN f δ r < n) :
    tailDeviationDelta f n r ≤ δ := by
  rw [tailDeviationDelta_def]
  refine Real.sSup_le (fun d hd ↦ ?_) hδ.le
  by_contra! hgt
  have hfn_le : f n δ ≤ r := (hmono (Set.mem_Ioi.mpr hδ) (Set.mem_Ioi.mpr hd.1) hgt.le).trans hd.2
  exact Nat.not_lt_of_ge (le_sampleThresholdN hbdd hfn_le) hn

private lemma exists_seq_lt_tendsto {δs : ℝ} (hδ : 0 < δs) :
    ∃ seq : ℕ → ℝ, (∀ k, 0 < seq k) ∧ (∀ k, seq k < δs) ∧ Monotone seq ∧
      Tendsto seq atTop (𝓝 δs) := by
  refine ⟨fun k ↦ δs * (1 - 1 / ((k : ℝ) + 2)), fun k ↦ ?_, fun k ↦ ?_, fun a b hab ↦ ?_, ?_⟩
  · have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact mul_pos hδ (sub_pos.mpr ((div_lt_one (by positivity)).mpr hk))
  · have hk : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    nlinarith
  · exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) _) hδ.le
  · have hdiv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds (x := δs)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv)

private lemma eval_tailDeviationDelta_eq {f : ℕ → ℝ → ℝ} {n : ℕ} {r : ℝ}
    (hcont : ContinuousOn (f n) (Set.Ioi 0)) (hmono : MonotoneOn (f n) (Set.Ioi 0))
    (hδ_pos : 0 < tailDeviationDelta f n r) (hbdd : BddAbove {δ : ℝ | 0 < δ ∧ f n δ ≤ r}) :
    f n (tailDeviationDelta f n r) = r := by
  set S : Set ℝ := {δ : ℝ | 0 < δ ∧ f n δ ≤ r}
  set δs : ℝ := tailDeviationDelta f n r
  have hS_ne : S.Nonempty := by
    by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
    exact hδ_pos.ne' (by simp [δs, tailDeviationDelta_def, S, hne])
  obtain ⟨seq, hseq_pos, hseq_lt, _, htend_seq⟩ := exists_seq_lt_tendsto hδ_pos
  have hseq_le_r : ∀ k : ℕ, f n (seq k) ≤ r := fun k ↦ by
    obtain ⟨d, hd, hlt⟩ := exists_lt_of_lt_csSup hS_ne (hseq_lt k)
    exact (hmono (Set.mem_Ioi.mpr (hseq_pos k)) (Set.mem_Ioi.mpr hd.1) hlt.le).trans hd.2
  have hcont_at : ContinuousAt (f n) δs := hcont.continuousAt (isOpen_Ioi.mem_nhds hδ_pos)
  refine le_antisymm
    (le_of_tendsto (hcont_at.tendsto.comp htend_seq) (Eventually.of_forall hseq_le_r)) ?_
  by_contra! hlt_r
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hcont_at (r - f n δs) (sub_pos.mpr hlt_r)
  have hdist : dist (δs + η / 2) δs < η := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hη)]; exact half_lt_self hη
  have hfx := (abs_lt.mp (by simpa [Real.dist_eq] using hball hdist)).2
  have hle : δs + η / 2 ≤ δs := le_csSup hbdd ⟨by linarith, by linarith⟩
  linarith

end TailConditions

/-! ### 2. Sub-Gaussian Random Variables and Multi-Population Vectors -/

section SubGaussianDefs

/-- Sub-Gaussian random variable predicate: $K_1 > 0$, a.e. strongly measurable, mean zero,
and $\mathbb{E}[\exp(X^2 / K_1^2)] \le 2$ (including integrability). -/
def IsSubGaussianRV {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) (X : Ω → ℝ)
    (K₁ : ℝ) : Prop :=
  0 < K₁ ∧ AEStronglyMeasurable X ℙ ∧ (∫ ω, X ω ∂ℙ = 0) ∧
    Integrable (fun ω ↦ Real.exp (X ω ^ 2 / K₁ ^ 2)) ℙ ∧
    ∫ ω, Real.exp (X ω ^ 2 / K₁ ^ 2) ∂ℙ ≤ 2

/-- Unfolding equivalence for `IsSubGaussianRV`. -/
@[simp, grind =]
lemma isSubGaussianRV_iff {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) (X : Ω → ℝ)
    (K₁ : ℝ) :
    IsSubGaussianRV ℙ X K₁ ↔
      0 < K₁ ∧ AEStronglyMeasurable X ℙ ∧ (∫ ω, X ω ∂ℙ = 0) ∧
        Integrable (fun ω ↦ Real.exp (X ω ^ 2 / K₁ ^ 2)) ℙ ∧
        ∫ ω, Real.exp (X ω ^ 2 / K₁ ^ 2) ∂ℙ ≤ 2 := Iff.rfl

/-- Multi-population sub-Gaussian condition: $K_1 > 0$, strictly positive population variances
$\Sigma_{l,ii}^0 > 0$, sample covariance structure $\mathbb{E}[X_{lk,i} X_{lk,j}] =
\Sigma_{l,ij}^0$, and uniform sub-Gaussianity of standardized coordinates
$X_{lk,i} / \sqrt{\Sigma_{l,ii}^0}$ with parameter $K_1$. -/
def IsSubGaussianPop {Ω V ι : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) (n : ι → ℕ)
    (X : (l : ι) → Fin (n l) → Ω → (V → ℝ)) (Sigma₀ : ι → Matrix V V ℝ) (K₁ : ℝ) : Prop :=
  0 < K₁ ∧ (∀ l i, 0 < Sigma₀ l i i) ∧
    (∀ l k i j, ∫ ω, X l k ω i * X l k ω j ∂ℙ = Sigma₀ l i j) ∧
    (∀ l k i, IsSubGaussianRV ℙ (fun ω ↦ X l k ω i / Real.sqrt (Sigma₀ l i i)) K₁)

/-- Unfolding equivalence for `IsSubGaussianPop`. -/
@[simp, grind =]
lemma isSubGaussianPop_iff {Ω V ι : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) (n : ι → ℕ)
    (X : (l : ι) → Fin (n l) → Ω → (V → ℝ)) (Sigma₀ : ι → Matrix V V ℝ) (K₁ : ℝ) :
    IsSubGaussianPop ℙ n X Sigma₀ K₁ ↔
      0 < K₁ ∧ (∀ l i, 0 < Sigma₀ l i i) ∧
        (∀ l k i j, ∫ ω, X l k ω i * X l k ω j ∂ℙ = Sigma₀ l i j) ∧
        (∀ l k i, IsSubGaussianRV ℙ (fun ω ↦ X l k ω i / Real.sqrt (Sigma₀ l i i)) K₁) := Iff.rfl

private lemma integrable_sq_of_isSubGaussianRV {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {Y : Ω → ℝ} {K₁ : ℝ} (hY : IsSubGaussianRV ℙ Y K₁) :
    Integrable (fun ω ↦ Y ω ^ 2) ℙ := by
  have hK₁ : 0 < K₁ := hY.1
  refine (hY.2.2.2.1.const_mul (K₁ ^ 2)).mono' (hY.2.1.pow 2) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg (Y ω))]
  have hexp : Y ω ^ 2 / K₁ ^ 2 ≤ Real.exp (Y ω ^ 2 / K₁ ^ 2) := by
    linarith [Real.add_one_le_exp (Y ω ^ 2 / K₁ ^ 2)]
  calc Y ω ^ 2 = K₁ ^ 2 * (Y ω ^ 2 / K₁ ^ 2) := by field_simp [hK₁.ne']
    _ ≤ K₁ ^ 2 * Real.exp (Y ω ^ 2 / K₁ ^ 2) :=
        mul_le_mul_of_nonneg_left hexp (sq_nonneg K₁)

/-- Any unit-variance sub-Gaussian random variable on a probability space has parameter
$K_1 \ge 1$. -/
theorem one_le_of_isSubGaussianRV {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {Y : Ω → ℝ} {K₁ : ℝ}
    (hY : IsSubGaussianRV ℙ Y K₁) (hvar : ∫ ω, Y ω ^ 2 ∂ℙ = 1) : 1 ≤ K₁ := by
  have hK₁ : 0 < K₁ := hY.1
  have hint_div := (integrable_sq_of_isSubGaussianRV hY).div_const (K₁ ^ 2)
  have hint_sub := hY.2.2.2.1.sub (integrable_const 1)
  have hmono : ∫ ω, Y ω ^ 2 / K₁ ^ 2 ∂ℙ ≤ ∫ ω, (Real.exp (Y ω ^ 2 / K₁ ^ 2) - 1) ∂ℙ :=
    integral_mono hint_div hint_sub fun ω ↦ by linarith [Real.add_one_le_exp (Y ω ^ 2 / K₁ ^ 2)]
  rw [integral_div, hvar, integral_sub hY.2.2.2.1 (integrable_const 1), integral_const,
    probReal_univ, one_smul] at hmono
  have hsq : 1 ≤ K₁ ^ 2 :=
    (div_le_one (sq_pos_of_pos hK₁)).mp (hmono.trans (by linarith [hY.2.2.2.2]))
  nlinarith

/-- Extended $\psi_2$-Orlicz norm bound $\|Y\|_{\psi_2}^{\mathrm{ext}} \le K_1$ for a
sub-Gaussian random variable with parameter $K_1$. -/
theorem eLuxemburgNorm_expPowerYoung_two_le_of_isSubGaussianRV {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {Y : Ω → ℝ} {K₁ : ℝ}
    (hY : IsSubGaussianRV ℙ Y K₁) :
    MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung 2) Y ℙ ≤ ENNReal.ofReal K₁ := by
  have hK₁ : 0 < K₁ := hY.1
  set c : ℝ≥0 := Real.toNNReal K₁
  have hc_coe : (c : ℝ) = K₁ := Real.coe_toNNReal K₁ hK₁.le
  rw [← hc_coe, ENNReal.ofReal_coe_nnreal,
    MeasureTheory.eLuxemburgNorm_le_coe_iff (ProbabilityTheory.isYoungFunction_expPowerYoung
      one_le_two) hY.2.1 (Real.toNNReal_pos.mpr hK₁)]
  have hint_sub : Integrable (fun ω ↦ Real.exp (Y ω ^ 2 / K₁ ^ 2) - 1) ℙ :=
    hY.2.2.2.1.sub (integrable_const 1)
  have hle : ∫⁻ ω, ProbabilityTheory.expPowerYoung 2 (‖Y ω‖₊ / c) ∂ℙ =
      ENNReal.ofReal (∫ ω, (Real.exp (Y ω ^ 2 / K₁ ^ 2) - 1) ∂ℙ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_sub (ae_of_all _ fun ω ↦
      sub_nonneg.mpr (Real.one_le_exp (div_nonneg (sq_nonneg _) (sq_nonneg _))))]
    refine lintegral_congr fun ω ↦ ?_
    rw [ProbabilityTheory.expPowerYoung_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
      hc_coe, Real.rpow_two, div_pow, sq_abs]
  rw [hle, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_sub hY.2.2.2.1 (integrable_const 1), integral_const, probReal_univ, one_smul]
  linarith [hY.2.2.2.2]

end SubGaussianDefs

/-! ### 3. Sample Covariance Matrix, Sub-Gaussian Entrywise Tail, and Inverse Rates -/

section SampleCovarianceTail

/-- Uncentered empirical sample covariance matrix $\hat{\Sigma} = n^{-1} \sum_{k=1}^n x_k x_k^\top$
for a sample `X : Fin n → Ω → (V → ℝ)`. -/
def sampleCovMat {Ω V : Type*} (n : ℕ) (X : Fin n → Ω → (V → ℝ)) (ω : Ω) : Matrix V V ℝ :=
  TauCeti.sampleSecondMoment (fun k ↦ X k ω)

/-- Definitional expansion of `sampleCovMat`. -/
lemma sampleCovMat_def {Ω V : Type*} (n : ℕ) (X : Fin n → Ω → (V → ℝ)) (ω : Ω) :
    sampleCovMat n X ω = TauCeti.sampleSecondMoment (fun k ↦ X k ω) := rfl

/-- Entrywise expansion of `sampleCovMat`. -/
@[simp, grind =]
lemma sampleCovMat_apply {Ω V : Type*} (n : ℕ) (X : Fin n → Ω → (V → ℝ)) (ω : Ω) (i j : V) :
    sampleCovMat n X ω i j = (n : ℝ)⁻¹ * ∑ k : Fin n, X k ω i * X k ω j := by
  simp [sampleCovMat_def, TauCeti.sampleSecondMoment_apply, TauCeti.finiteMean_eq_inv_smul_sum]

/-- Identification of `sampleCovMat` with `Matrix.sampleCovariance` of the `V × Fin n` sample
matrix whose columns are `X k ω`. -/
theorem sampleCovMat_eq_sampleCovariance {Ω V : Type*} (n : ℕ) (X : Fin n → Ω → (V → ℝ))
    (ω : Ω) :
    sampleCovMat n X ω = Matrix.sampleCovariance (Matrix.of fun i k ↦ X k ω i) := by
  rw [Matrix.sampleCovariance_eq_sampleSecondMoment]; rfl

/-- Almost-everywhere measurability of `sampleCovMat` for a sub-Gaussian population. -/
lemma aemeasurable_sampleCovMat_of_isSubGaussianPop {Ω V ι : Type*} [MeasurableSpace Ω]
    [Finite V] {ℙ : Measure Ω} {n : ι → ℕ} {X : (l : ι) → Fin (n l) → Ω → (V → ℝ)}
    {Sigma₀ : ι → Matrix V V ℝ} {K₁ : ℝ} (hpop : IsSubGaussianPop ℙ n X Sigma₀ K₁) (l : ι) :
    AEMeasurable (sampleCovMat (n l) (X l)) ℙ := by
  have hcoord : ∀ k r, AEStronglyMeasurable (fun ω ↦ X l k ω r) ℙ := fun k r ↦ by
    have hpos : Real.sqrt (Sigma₀ l r r) ≠ 0 := (Real.sqrt_pos.mpr (hpop.2.1 l r)).ne'
    simpa [div_mul_cancel₀ _ hpos] using
      (hpop.2.2.2 l k r).2.1.mul_const (Real.sqrt (Sigma₀ l r r))
  have hentry : ∀ i j, AEStronglyMeasurable (fun ω ↦ sampleCovMat (n l) (X l) ω i j) ℙ :=
    fun i j ↦ by
      simp_rw [sampleCovMat_apply]
      exact (Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
        (hcoord k i).mul (hcoord k j)).const_mul _
  exact (Matrix.ofMeasurableEquiv V V ℝ).measurable.comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ (hentry i j).aemeasurable)

private lemma abs_integral_mul_le_one {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {Y Z : Ω → ℝ} {K₁ : ℝ}
    (hY : IsSubGaussianRV ℙ Y K₁) (hZ : IsSubGaussianRV ℙ Z K₁)
    (hY2 : ∫ ω, Y ω ^ 2 ∂ℙ = 1) (hZ2 : ∫ ω, Z ω ^ 2 ∂ℙ = 1) :
    Integrable (fun ω ↦ Y ω * Z ω) ℙ ∧ |∫ ω, Y ω * Z ω ∂ℙ| ≤ 1 := by
  have hintY2 := integrable_sq_of_isSubGaussianRV hY
  have hintZ2 := integrable_sq_of_isSubGaussianRV hZ
  have hdom : Integrable (fun ω ↦ (1 / 2 : ℝ) * (Y ω ^ 2 + Z ω ^ 2)) ℙ :=
    (hintY2.add hintZ2).const_mul (1 / 2)
  have hpt : ∀ ω, |Y ω * Z ω| ≤ (1 / 2 : ℝ) * (Y ω ^ 2 + Z ω ^ 2) := fun ω ↦ by
    have hsq := sq_nonneg (|Y ω| - |Z ω|); rw [sub_sq, sq_abs, sq_abs] at hsq
    rw [abs_mul]; linarith
  have hintYZ : Integrable (fun ω ↦ Y ω * Z ω) ℙ :=
    hdom.mono' (hY.2.1.mul hZ.2.1)
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hpt ω)
  have hmono := integral_mono hintYZ.abs hdom hpt
  rw [integral_const_mul, integral_add hintY2 hintZ2, hY2, hZ2] at hmono
  exact ⟨hintYZ, abs_integral_le_integral_abs.trans (hmono.trans_eq (by norm_num))⟩

private lemma bernstein_subGaussian_threshold_lt {n : ℕ} {K₁ M δ : ℝ}
    (hn : 0 < n) (hK₁ : 1 ≤ K₁) (hM : 0 < M) (hδ : 0 < δ)
    (hδ_le : δ ≤ 8 * (1 + 12 * K₁ ^ 2) * M) :
    12 * (3 * K₁ ^ 2) *
        (Real.sqrt ((n : ℝ) * δ ^ 2 / (128 * (1 + 12 * K₁ ^ 2) ^ 2 * M ^ 2) / n) +
          (n : ℝ) * δ ^ 2 / (128 * (1 + 12 * K₁ ^ 2) ^ 2 * M ^ 2) / n) <
      δ / M := by
  set B : ℝ := 1 + 12 * K₁ ^ 2
  have hB : 0 < B := by positivity
  set t : ℝ := δ / M
  have ht : 0 < t := div_pos hδ hM
  have ht_le : t ≤ 8 * B := (div_le_iff₀ hM).mpr (by simpa [B, mul_assoc] using hδ_le)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiv_n : (n : ℝ) * δ ^ 2 / (128 * B ^ 2 * M ^ 2) / n = t ^ 2 / (128 * B ^ 2) := by
    dsimp only [t]; field_simp [hn_pos.ne', hM.ne', hB.ne']
  rw [hdiv_n]
  have hsqrt_le : Real.sqrt (t ^ 2 / (128 * B ^ 2)) ≤ t / (8 * B) := by
    refine Real.sqrt_le_left (by positivity) |>.mpr ?_
    have h64 : (t / (8 * B)) ^ 2 = t ^ 2 / (64 * B ^ 2) := by rw [div_pow, mul_pow]; norm_num
    rw [h64]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by nlinarith [sq_nonneg B])
  have hlin_le : t ^ 2 / (128 * B ^ 2) ≤ t / (16 * B) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [ht.le, show 16 * B * t ≤ 128 * B ^ 2 by nlinarith [ht_le]]
  have hsum : Real.sqrt (t ^ 2 / (128 * B ^ 2)) + t ^ 2 / (128 * B ^ 2) ≤
      (3 / 16 : ℝ) * (t / B) := by
    have h316 : t / (8 * B) + t / (16 * B) = (3 / 16 : ℝ) * (t / B) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]; ring
    linarith
  have hmul_le : 12 * (3 * K₁ ^ 2) *
      (Real.sqrt (t ^ 2 / (128 * B ^ 2)) + t ^ 2 / (128 * B ^ 2)) ≤ (9 / 16 : ℝ) * t := by
    calc 12 * (3 * K₁ ^ 2) *
          (Real.sqrt (t ^ 2 / (128 * B ^ 2)) + t ^ 2 / (128 * B ^ 2))
        ≤ (3 * B) * ((3 / 16 : ℝ) * (t / B)) :=
          mul_le_mul (by dsimp only [B]; linarith) hsum (by positivity) (by positivity)
      _ = (9 / 16 : ℝ) * t := by field_simp [hB.ne']; ring
  linarith [hmul_le, ht]

/-- **Sub-Gaussian entrywise sample-covariance tail bound**: for independent observations from
populations satisfying `IsSubGaussianPop`, every entry $(i, j)$ satisfies
$\mathbb{P}(|\hat{\Sigma}_{l,ij} - \Sigma_{l,ij}^0| > \delta) \le
4 \exp(- n_l \delta^2 / (128 (1 + 12 K_1^2)^2 (\max_r \Sigma_{l,rr}^0)^2))$
whenever $0 < \delta \le \min_{l_1} 8 (1 + 12 K_1^2) \max_r \Sigma_{l_1,rr}^0$. -/
theorem subGaussian_sampleCovariance_tail {Ω V ι : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] [Fintype V] [Nonempty V]
    {n : ι → ℕ} {X : (l : ι) → Fin (n l) → Ω → (V → ℝ)} {Sigma₀ : ι → Matrix V V ℝ} {K₁ : ℝ}
    (hn : ∀ l, 0 < n l) (hindep : ∀ l, ProbabilityTheory.iIndepFun (fun k ω ↦ X l k ω) ℙ)
    (hpop : IsSubGaussianPop ℙ n X Sigma₀ K₁) (l : ι) (i j : V) {δ : ℝ} (hδ : 0 < δ)
    (hδ_le : ∀ l₁, δ ≤ 8 * (1 + 12 * K₁ ^ 2) *
      Finset.univ.sup' Finset.univ_nonempty (fun r ↦ Sigma₀ l₁ r r)) :
    ℙ.real {ω | δ < |sampleCovMat (n l) (X l) ω i j - Sigma₀ l i j|} ≤
      4 * Real.exp (-(n l : ℝ) * δ ^ 2 / (128 * (1 + 12 * K₁ ^ 2) ^ 2 *
        (Finset.univ.sup' Finset.univ_nonempty (fun r ↦ Sigma₀ l r r)) ^ 2)) := by
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun r ↦ Sigma₀ l r r)
  have hK₁_pos : 0 < K₁ := hpop.1
  have hdiag_pos : ∀ r, 0 < Sigma₀ l r r := hpop.2.1 l
  have hMi : Sigma₀ l i i ≤ M := Finset.le_sup' (fun r ↦ Sigma₀ l r r) (Finset.mem_univ i)
  have hMj : Sigma₀ l j j ≤ M := Finset.le_sup' (fun r ↦ Sigma₀ l r r) (Finset.mem_univ j)
  have hM_pos : 0 < M := (hdiag_pos i).trans_le hMi
  set σi : ℝ := Real.sqrt (Sigma₀ l i i)
  set σj : ℝ := Real.sqrt (Sigma₀ l j j)
  have hσi_pos : 0 < σi := Real.sqrt_pos.mpr (hdiag_pos i)
  have hσj_pos : 0 < σj := Real.sqrt_pos.mpr (hdiag_pos j)
  set Y : Fin (n l) → Ω → ℝ := fun k ω ↦ X l k ω i / σi
  set Z : Fin (n l) → Ω → ℝ := fun k ω ↦ X l k ω j / σj
  have hY_sg : ∀ k, IsSubGaussianRV ℙ (Y k) K₁ := fun k ↦ hpop.2.2.2 l k i
  have hZ_sg : ∀ k, IsSubGaussianRV ℙ (Z k) K₁ := fun k ↦ hpop.2.2.2 l k j
  have hstd_sq : ∀ (r : V) (k : Fin (n l)),
      ∫ ω, (X l k ω r / Real.sqrt (Sigma₀ l r r)) ^ 2 ∂ℙ = 1 := fun r k ↦ by
    rw [show (fun ω ↦ (X l k ω r / Real.sqrt (Sigma₀ l r r)) ^ 2) =
        fun ω ↦ (X l k ω r * X l k ω r) / Sigma₀ l r r from by
      ext ω; rw [div_pow, Real.sq_sqrt (hdiag_pos r).le, sq],
      integral_div, hpop.2.2.1 l k r r, div_self (hdiag_pos r).ne']
  have hY2_int : ∀ k, ∫ ω, Y k ω ^ 2 ∂ℙ = 1 := hstd_sq i
  have hZ2_int : ∀ k, ∫ ω, Z k ω ^ 2 ∂ℙ = 1 := hstd_sq j
  let k₀ : Fin (n l) := ⟨0, hn l⟩
  have hK₁_ge : 1 ≤ K₁ := one_le_of_isSubGaussianRV (hY_sg k₀) (hY2_int k₀)
  set c : ℝ := Sigma₀ l i j / (σi * σj)
  have hc_abs : |c| ≤ 1 := by
    have hc_eq : ∫ ω, Y k₀ ω * Z k₀ ω ∂ℙ = c := by
      rw [show (fun ω ↦ Y k₀ ω * Z k₀ ω) = fun ω ↦ (X l k₀ ω i * X l k₀ ω j) / (σi * σj) by
        ext ω; dsimp only [Y, Z]; ring, integral_div, hpop.2.2.1 l k₀ i j]
    rw [← hc_eq]
    exact (abs_integral_mul_le_one (hY_sg k₀) (hZ_sg k₀) (hY2_int k₀) (hZ2_int k₀)).2
  set α : ℝ := (σi * σj) / M
  have hα_pos : 0 < α := div_pos (mul_pos hσi_pos hσj_pos) hM_pos
  have hα_le : α ≤ 1 := (div_le_one hM_pos).mpr (by
    have hsq : (σi * σj) ^ 2 ≤ M ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hdiag_pos i).le, Real.sq_sqrt (hdiag_pos j).le, sq]
      exact mul_le_mul hMi hMj (hdiag_pos j).le hM_pos.le
    nlinarith [mul_pos hσi_pos hσj_pos])
  set U : Fin (n l) → Ω → ℝ := fun k ω ↦ (X l k ω i * X l k ω j - Sigma₀ l i j) / M
  have hU_eq : ∀ k ω, U k ω = α * (Y k ω * Z k ω - c) := fun k ω ↦ by
    dsimp only [U, α, Y, Z, c]; field_simp [hM_pos.ne', hσi_pos.ne', hσj_pos.ne']
  have hU_indep : ProbabilityTheory.iIndepFun U ℙ :=
    (hindep l).comp (fun _ v ↦ (v i * v j - Sigma₀ l i j) / M) fun _ ↦ by fun_prop
  have hU_meas : ∀ k, AEStronglyMeasurable (U k) ℙ := fun k ↦ by
    rw [show U k = fun ω ↦ α * (Y k ω * Z k ω - c) from funext (hU_eq k)]
    exact (((hY_sg k).2.1.mul (hZ_sg k).2.1).sub aestronglyMeasurable_const).const_mul α
  have hU_mean : ∀ k, ∫ ω, U k ω ∂ℙ = 0 := fun k ↦ by
    have hYZ_int := (abs_integral_mul_le_one (hY_sg k) (hZ_sg k) (hY2_int k) (hZ2_int k)).1
    have hX_int : Integrable (fun ω ↦ X l k ω i * X l k ω j) ℙ := by
      rw [show (fun ω ↦ X l k ω i * X l k ω j) = fun ω ↦ (σi * σj) * (Y k ω * Z k ω) from by
        ext ω; dsimp only [Y, Z]; field_simp [hσi_pos.ne', hσj_pos.ne']]
      exact hYZ_int.const_mul (σi * σj)
    simp_rw [U]
    rw [integral_div, integral_sub hX_int (integrable_const _), hpop.2.2.1 l k i j,
      integral_const, probReal_univ, one_smul, sub_self, zero_div]
  have hU_norm : ∀ k, MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung 1) (U k) ℙ ≤
      ENNReal.ofReal (3 * K₁ ^ 2) := fun k ↦ by
    have hmono : MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung 1) (U k) ℙ ≤
        MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung 1)
          ((fun ω ↦ Y k ω * Z k ω) + (fun _ ↦ -c)) ℙ := by
      refine MeasureTheory.eLuxemburgNorm_mono_ae
        (ProbabilityTheory.isYoungFunction_expPowerYoung le_rfl).monotone (ae_of_all _ fun ω ↦ ?_)
      rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs,
        Pi.add_apply, hU_eq k ω, abs_mul, abs_of_pos hα_pos, ← sub_eq_add_neg]
      exact mul_le_of_le_one_left (abs_nonneg _) hα_le
    have hmul_norm : MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung 1)
        (fun ω ↦ Y k ω * Z k ω) ℙ ≤ ENNReal.ofReal (K₁ ^ 2) :=
      (ProbabilityTheory.eLuxemburgNorm_expPowerYoung_one_mul_le (hY_sg k).2.1
        (hZ_sg k).2.1).trans ((mul_le_mul'
          (eLuxemburgNorm_expPowerYoung_two_le_of_isSubGaussianRV (hY_sg k))
          (eLuxemburgNorm_expPowerYoung_two_le_of_isSubGaussianRV (hZ_sg k))).trans_eq
            (by rw [← ENNReal.ofReal_mul hK₁_pos.le, sq]))
    have hc_norm : MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung 1)
        (fun _ : Ω ↦ -c) ℙ ≤ ENNReal.ofReal (2 * K₁ ^ 2) := by
      refine (ProbabilityTheory.eLuxemburgNorm_expPowerYoung_one_const (-c)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hdiv : |-c| / Real.log 2 ≤ 2 := by
        rw [abs_neg, div_le_iff₀ (Real.log_pos one_lt_two)]; linarith [hc_abs, Real.log_two_gt_d9]
      nlinarith [one_le_pow₀ hK₁_ge (n := 2)]
    refine hmono.trans ((MeasureTheory.eLuxemburgNorm_add_le
      (ProbabilityTheory.isYoungFunction_expPowerYoung le_rfl) ((hY_sg k).2.1.mul (hZ_sg k).2.1)
      aestronglyMeasurable_const).trans ((add_le_add hmul_norm hc_norm).trans_eq (by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring)))
  set x : ℝ := (n l : ℝ) * δ ^ 2 / (128 * (1 + 12 * K₁ ^ 2) ^ 2 * M ^ 2)
  have hx_pos : 0 < x := by have : (0 : ℝ) < n l := Nat.cast_pos.mpr (hn l); positivity
  have hthresh := bernstein_subGaussian_threshold_lt (hn l) hK₁_ge hM_pos hδ (hδ_le l)
  have havg_eq : ∀ ω, (sampleCovMat (n l) (X l) ω i j - Sigma₀ l i j) / M =
      (n l : ℝ)⁻¹ * ∑ k : Fin (n l), U k ω := fun ω ↦ by
    have hn_ne : (n l : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hn l)).ne'
    rw [sampleCovMat_apply]
    simp only [U, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne, hM_pos.ne']
  have hsub : {ω | δ < |sampleCovMat (n l) (X l) ω i j - Sigma₀ l i j|} ⊆
      {ω | 12 * (3 * K₁ ^ 2) * (Real.sqrt (x / n l) + x / n l) <
        |(n l : ℝ)⁻¹ * ∑ k : Fin (n l), U k ω|} := fun ω hω ↦ by
    have hdiv : δ / M < |(sampleCovMat (n l) (X l) ω i j - Sigma₀ l i j) / M| := by
      rw [abs_div, abs_of_pos hM_pos]; exact div_lt_div_of_pos_right hω hM_pos
    rw [havg_eq ω] at hdiv; exact hthresh.trans hdiv
  have hbern := ProbabilityTheory.bernstein_orliczPsi1_tail (hn l) (by positivity : 0 < 3 * K₁ ^ 2)
    hx_pos hU_indep hU_meas hU_mean hU_norm
  refine (measureReal_mono hsub).trans (hbern.trans ?_)
  rw [show -x = -(n l : ℝ) * δ ^ 2 / (128 * (1 + 12 * K₁ ^ 2) ^ 2 * M ^ 2) by dsimp only [x]; ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _)

/-- Sub-Gaussian tail envelope function
$f(m, \delta) = \frac{1}{4} \exp\!\left(\frac{m \delta^2}{128 (1 + 12 K_1^2)^2 M^2}\right)$. -/
def subGaussianTailFun (K₁ M : ℝ) (m : ℕ) (δ : ℝ) : ℝ :=
  (1 / 4) * Real.exp ((m : ℝ) * δ ^ 2 / (128 * (1 + 12 * K₁ ^ 2) ^ 2 * M ^ 2))

/-- Definitional expansion of `subGaussianTailFun`. -/
lemma subGaussianTailFun_def (K₁ M : ℝ) (m : ℕ) (δ : ℝ) :
    subGaussianTailFun K₁ M m δ =
      (1 / 4) * Real.exp ((m : ℝ) * δ ^ 2 / (128 * (1 + 12 * K₁ ^ 2) ^ 2 * M ^ 2)) := rfl

/-- `subGaussianTailFun` is strictly positive everywhere. -/
lemma subGaussianTailFun_pos (K₁ M : ℝ) (m : ℕ) (δ : ℝ) :
    0 < subGaussianTailFun K₁ M m δ := by rw [subGaussianTailFun_def]; positivity

/-- Closed-form sub-Gaussian deviation inverse formula
$\delta_f(n, r) = 8\sqrt{2}(1 + 12 K_1^2) M \sqrt{\log(4 r) / n}$. -/
def subGaussianDeltaFormula (K₁ M : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  8 * Real.sqrt 2 * (1 + 12 * K₁ ^ 2) * M * Real.sqrt (Real.log (4 * r) / (n : ℝ))

/-- Definitional expansion of `subGaussianDeltaFormula`. -/
lemma subGaussianDeltaFormula_def (K₁ M : ℝ) (n : ℕ) (r : ℝ) :
    subGaussianDeltaFormula K₁ M n r =
      8 * Real.sqrt 2 * (1 + 12 * K₁ ^ 2) * M * Real.sqrt (Real.log (4 * r) / (n : ℝ)) := rfl

/-- Closed-form sub-Gaussian sample-size threshold formula
$n_f(\delta, r) = 128 (1 + 12 K_1^2)^2 M^2 \frac{\log(4 r)}{\delta^2}$. -/
def subGaussianNFormula (K₁ M δ r : ℝ) : ℝ :=
  128 * (1 + 12 * K₁ ^ 2) ^ 2 * M ^ 2 * (Real.log (4 * r) / δ ^ 2)

/-- Definitional expansion of `subGaussianNFormula`. -/
lemma subGaussianNFormula_def (K₁ M δ r : ℝ) :
    subGaussianNFormula K₁ M δ r =
      128 * (1 + 12 * K₁ ^ 2) ^ 2 * M ^ 2 * (Real.log (4 * r) / δ ^ 2) := rfl

lemma subGaussianTailFun_monotoneOn (K₁ M : ℝ) (m : ℕ) :
    MonotoneOn (subGaussianTailFun K₁ M m) (Set.Ioi 0) := fun _ hx _ _ hxy ↦ by
  rw [subGaussianTailFun_def, subGaussianTailFun_def]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by gcongr; exact (Set.mem_Ioi.mp hx).le)) (by norm_num)

lemma subGaussianTailFun_continuousOn (K₁ M : ℝ) (m : ℕ) :
    ContinuousOn (subGaussianTailFun K₁ M m) (Set.Ioi 0) :=
  Continuous.continuousOn (by
    change Continuous fun δ ↦
      (1 / 4 : ℝ) * Real.exp ((m : ℝ) * δ ^ 2 / (128 * (1 + 12 * K₁ ^ 2) ^ 2 * M ^ 2))
    fun_prop)

private lemma subGaussianDeltaFormula_sq {K₁ M : ℝ} {n : ℕ} {r : ℝ} (hr : 1 / 4 ≤ r) :
    (subGaussianDeltaFormula K₁ M n r) ^ 2 =
      128 * (1 + 12 * K₁ ^ 2) ^ 2 * M ^ 2 * (Real.log (4 * r) / (n : ℝ)) := by
  rw [subGaussianDeltaFormula_def, mul_pow,
    Real.sq_sqrt (div_nonneg (Real.log_nonneg (by linarith)) (Nat.cast_nonneg n))]
  rw [show (8 * Real.sqrt 2 * (1 + 12 * K₁ ^ 2) * M) ^ 2 =
      128 * (1 + 12 * K₁ ^ 2) ^ 2 * M ^ 2 by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring]

private lemma subGaussianTailFun_le_iff {K₁ M r : ℝ} (m : ℕ) (δ : ℝ) (hr : 0 < r) :
    subGaussianTailFun K₁ M m δ ≤ r ↔
      (m : ℝ) * δ ^ 2 / (128 * (1 + 12 * K₁ ^ 2) ^ 2 * M ^ 2) ≤ Real.log (4 * r) := by
  rw [subGaussianTailFun_def]
  calc (1 / 4 : ℝ) * Real.exp ((m : ℝ) * δ ^ 2 / (128 * (1 + 12 * K₁ ^ 2) ^ 2 * M ^ 2)) ≤ r
      ↔ Real.exp ((m : ℝ) * δ ^ 2 / (128 * (1 + 12 * K₁ ^ 2) ^ 2 * M ^ 2)) ≤
          Real.exp (Real.log (4 * r)) := by
        rw [Real.exp_log (by positivity)]; constructor <;> intro h <;> linarith
    _ ↔ _ := Real.exp_le_exp

/-- Exact evaluation of `tailDeviationDelta` for the sub-Gaussian tail profile. -/
theorem tailDeviationDelta_subGaussianTailFun {K₁ M r : ℝ} {n : ℕ}
    (hM : 0 < M) (hn : 0 < n) (hr : 0 < r) :
    tailDeviationDelta (subGaussianTailFun K₁ M) n r = subGaussianDeltaFormula K₁ M n r := by
  set C : ℝ := 128 * (1 + 12 * K₁ ^ 2) ^ 2 * M ^ 2
  have hC_pos : 0 < C := by positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases le_or_gt r (1 / 4) with hr_le | hr_gt
  · have hlog_le : Real.log (4 * r) ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
    have hsqrt0 : Real.sqrt (Real.log (4 * r) / (n : ℝ)) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hlog_le hn_pos.le)
    rw [subGaussianDeltaFormula_def, hsqrt0, mul_zero, tailDeviationDelta_def]
    have hemp : {δ : ℝ | 0 < δ ∧ subGaussianTailFun K₁ M n δ ≤ r} = ∅ := by
      ext δ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hδ hle
      have h1 := (subGaussianTailFun_le_iff n δ hr).mp hle
      have hpos : 0 < (n : ℝ) * δ ^ 2 / C := by positivity
      linarith
    rw [hemp, Real.sSup_empty]
  · set δs : ℝ := subGaussianDeltaFormula K₁ M n r
    have hlog_pos : 0 < Real.log (4 * r) := Real.log_pos (by linarith)
    have hδs_pos : 0 < δs := by dsimp only [δs, subGaussianDeltaFormula]; positivity
    have hδs_sq : δs ^ 2 = C * Real.log (4 * r) / (n : ℝ) := by
      simpa [δs, C, mul_div_assoc] using subGaussianDeltaFormula_sq hr_gt.le
    have hset_eq : {δ : ℝ | 0 < δ ∧ subGaussianTailFun K₁ M n δ ≤ r} = Set.Ioc 0 δs := by
      ext δ; simp only [Set.mem_ofPred_eq, Set.mem_Ioc]
      refine and_congr_right fun hδ ↦ ?_
      rw [subGaussianTailFun_le_iff n δ hr, div_le_iff₀ hC_pos, mul_comm (Real.log (4 * r)) C,
        ← le_div_iff₀' hn_pos, ← hδs_sq, sq_le_sq₀ hδ.le hδs_pos.le]
    rw [tailDeviationDelta_def, hset_eq]
    exact (isGreatest_Ioc hδs_pos).csSup_eq

/-- Exact evaluation of `sampleThresholdN` for the sub-Gaussian tail profile. -/
theorem sampleThresholdN_subGaussianTailFun {K₁ M δ r : ℝ}
    (hM : 0 < M) (hδ : 0 < δ) (hr : 1 / 4 ≤ r) :
    sampleThresholdN (subGaussianTailFun K₁ M) δ r =
      Nat.floor (subGaussianNFormula K₁ M δ r) := by
  set C : ℝ := 128 * (1 + 12 * K₁ ^ 2) ^ 2 * M ^ 2
  have hC_pos : 0 < C := by positivity
  have hlog_nn : 0 ≤ Real.log (4 * r) := Real.log_nonneg (by linarith)
  have hN_nn : 0 ≤ subGaussianNFormula K₁ M δ r := by rw [subGaussianNFormula_def]; positivity
  have hmem_iff : ∀ m : ℕ, subGaussianTailFun K₁ M m δ ≤ r ↔
      m ≤ Nat.floor (subGaussianNFormula K₁ M δ r) := fun m ↦ by
    calc subGaussianTailFun K₁ M m δ ≤ r
        ↔ (m : ℝ) * δ ^ 2 / C ≤ Real.log (4 * r) := subGaussianTailFun_le_iff m δ (by linarith)
      _ ↔ (m : ℝ) ≤ subGaussianNFormula K₁ M δ r := by
          rw [subGaussianNFormula_def, div_le_iff₀ hC_pos, ← le_div_iff₀ (sq_pos_of_pos hδ)]
          constructor <;> intro h <;> linarith [show C * (Real.log (4 * r) / δ ^ 2) =
            Real.log (4 * r) * C / δ ^ 2 by ring]
      _ ↔ m ≤ Nat.floor (subGaussianNFormula K₁ M δ r) := (Nat.le_floor_iff hN_nn).symm
  have hset_eq : {m : ℕ | subGaussianTailFun K₁ M m δ ≤ r} =
      Set.Iic (Nat.floor (subGaussianNFormula K₁ M δ r)) := by
    ext m; simp only [Set.mem_ofPred_eq, Set.mem_Iic, hmem_iff]
  rw [sampleThresholdN_def, hset_eq]
  exact isGreatest_Iic.csSup_eq

/-- Upper bound `(sampleThresholdN (subGaussianTailFun K₁ M) δ r : ℝ) ≤ subGaussianNFormula
K₁ M δ r`. -/
lemma coe_sampleThresholdN_subGaussianTailFun_le {K₁ M δ r : ℝ}
    (hM : 0 < M) (hδ : 0 < δ) (hr : 1 / 4 ≤ r) :
    (sampleThresholdN (subGaussianTailFun K₁ M) δ r : ℝ) ≤ subGaussianNFormula K₁ M δ r := by
  rw [sampleThresholdN_subGaussianTailFun hM hδ hr]
  have hlog_nn : 0 ≤ Real.log (4 * r) := Real.log_nonneg (by linarith)
  exact Nat.floor_le (by rw [subGaussianNFormula_def]; positivity)

/-- Boundedness above for `{m : ℕ | subGaussianTailFun K₁ M m δ ≤ r}` when `0 < r`. -/
lemma bddAbove_subGaussianTailFun_nat {K₁ M δ r : ℝ}
    (hM : 0 < M) (hδ : 0 < δ) (hr : 0 < r) :
    BddAbove {m : ℕ | subGaussianTailFun K₁ M m δ ≤ r} := by
  set C : ℝ := 128 * (1 + 12 * K₁ ^ 2) ^ 2 * M ^ 2
  have hC_pos : 0 < C := by positivity
  refine ⟨Nat.ceil (C * (Real.log (4 * r) / δ ^ 2)), fun m hm ↦ ?_⟩
  have hlog := (subGaussianTailFun_le_iff m δ hr).mp (Set.mem_ofPred_eq.mp hm)
  rw [div_le_iff₀ hC_pos] at hlog
  have hm_le : (m : ℝ) ≤ C * (Real.log (4 * r) / δ ^ 2) := by
    rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hδ)]; linarith
  exact Nat.cast_le.mp (hm_le.trans (Nat.le_ceil _))

/-- Boundedness above for `{δ : ℝ | 0 < δ ∧ subGaussianTailFun K₁ M n δ ≤ r}` when `0 < n` and
`0 < r`. -/
lemma bddAbove_subGaussianTailFun_delta {K₁ M r : ℝ} {n : ℕ}
    (hM : 0 < M) (hn : 0 < n) (hr : 0 < r) :
    BddAbove {δ : ℝ | 0 < δ ∧ subGaussianTailFun K₁ M n δ ≤ r} := by
  refine ⟨subGaussianDeltaFormula K₁ M n r, fun δ ⟨hδ_pos, hδ_le⟩ ↦ ?_⟩
  set C : ℝ := 128 * (1 + 12 * K₁ ^ 2) ^ 2 * M ^ 2
  have hC_pos : 0 < C := by positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog := (subGaussianTailFun_le_iff n δ hr).mp hδ_le
  rcases le_or_gt r (1 / 4) with hr_le | hr_gt
  · have hlog_le : Real.log (4 * r) ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
    have hpos : 0 < (n : ℝ) * δ ^ 2 / C := by positivity
    linarith
  · have hlog_pos : 0 < Real.log (4 * r) := Real.log_pos (by linarith)
    rw [div_le_iff₀ hC_pos] at hlog
    have hsq : δ ^ 2 ≤ (subGaussianDeltaFormula K₁ M n r) ^ 2 := by
      rw [subGaussianDeltaFormula_sq hr_gt.le, mul_div_assoc', le_div_iff₀ hn_pos]; linarith
    exact (sq_le_sq₀ hδ_pos.le (by rw [subGaussianDeltaFormula_def]; positivity)).mp hsq

/-- Per-population sup-norm concentration for `sampleCovMat` at $\delta_l = \delta_f(n_l,
p^\gamma)$. -/
theorem measureReal_entryMaxNorm_sampleCovariance_sub_gt_delta_le {Ω V ι : Type*}
    [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] [Fintype V] [Nonempty V]
    {n : ι → ℕ} {X : (l : ι) → Fin (n l) → Ω → (V → ℝ)} {Sigma₀ : ι → Matrix V V ℝ}
    {K₁ gamma : ℝ} (hn : ∀ l, 0 < n l)
    (hindep : ∀ l, ProbabilityTheory.iIndepFun (fun k ω ↦ X l k ω) ℙ)
    (hpop : IsSubGaussianPop ℙ n X Sigma₀ K₁) (hγ : 2 < gamma) (l : ι)
    (hδ_le : ∀ l₁, subGaussianDeltaFormula K₁
      (Finset.univ.sup' Finset.univ_nonempty (fun r ↦ Sigma₀ l r r)) (n l)
        ((Fintype.card V : ℝ) ^ gamma) ≤
      8 * (1 + 12 * K₁ ^ 2) * Finset.univ.sup' Finset.univ_nonempty (fun r ↦ Sigma₀ l₁ r r)) :
    ℙ.real {ω | subGaussianDeltaFormula K₁
        (Finset.univ.sup' Finset.univ_nonempty (fun r ↦ Sigma₀ l r r)) (n l)
          ((Fintype.card V : ℝ) ^ gamma) <
        Matrix.entryMaxNorm (sampleCovMat (n l) (X l) ω - Sigma₀ l)} ≤
      (Fintype.card V : ℝ) ^ (2 - gamma) := by
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun r ↦ Sigma₀ l r r)
  have hM_pos : 0 < M := (hpop.2.1 l (Classical.arbitrary V)).trans_le
    (Finset.le_sup' (fun r ↦ Sigma₀ l r r) (Finset.mem_univ _))
  have hp_ge : (1 : ℝ) ≤ Fintype.card V := Nat.one_le_cast.mpr Fintype.card_pos
  have hp_pos : (0 : ℝ) < Fintype.card V := zero_lt_one.trans_le hp_ge
  set r : ℝ := (Fintype.card V : ℝ) ^ gamma
  have hr_ge : 1 ≤ r := Real.one_le_rpow hp_ge (zero_lt_two.trans hγ).le
  set δl : ℝ := subGaussianDeltaFormula K₁ M (n l) r
  have hn_pos : (0 : ℝ) < n l := Nat.cast_pos.mpr (hn l)
  have hδl_pos : 0 < δl := by
    have hlog : 0 < Real.log (4 * r) := Real.log_pos (by linarith)
    dsimp only [δl, subGaussianDeltaFormula]; positivity
  have hsub : {ω | δl < Matrix.entryMaxNorm (sampleCovMat (n l) (X l) ω - Sigma₀ l)} ⊆
      ⋃ p ∈ (Finset.univ : Finset (V × V)),
        {ω | δl < |sampleCovMat (n l) (X l) ω p.1 p.2 - Sigma₀ l p.1 p.2|} := fun ω hω ↦ by
    obtain ⟨i, j, hij⟩ :=
      Matrix.exists_abs_entry_eq_entryMaxNorm (sampleCovMat (n l) (X l) ω - Sigma₀ l)
    refine Set.mem_iUnion₂.mpr ⟨(i, j), Finset.mem_univ _, ?_⟩
    change δl < |sampleCovMat (n l) (X l) ω i j - Sigma₀ l i j|
    rw [← Matrix.sub_apply, hij]; exact hω
  have hterm : ∀ p : V × V,
      ℙ.real {ω | δl < |sampleCovMat (n l) (X l) ω p.1 p.2 - Sigma₀ l p.1 p.2|} ≤ r⁻¹ := fun p ↦ by
    refine (subGaussian_sampleCovariance_tail hn hindep hpop l p.1 p.2 hδl_pos hδ_le).trans_eq ?_
    have hsq := subGaussianDeltaFormula_sq (K₁ := K₁) (M := M) (n := n l) (r := r) (by linarith)
    have hden_pos : 0 < 128 * (1 + 12 * K₁ ^ 2) ^ 2 * M ^ 2 := by positivity
    have harg : -(n l : ℝ) * δl ^ 2 / (128 * (1 + 12 * K₁ ^ 2) ^ 2 * M ^ 2) =
        -Real.log (4 * r) := by
      dsimp only [δl]; rw [hsq]; field_simp [hn_pos.ne', hden_pos.ne']
    rw [harg, Real.exp_neg, Real.exp_log (by linarith)]
    field_simp [(zero_lt_one.trans_le hr_ge).ne']
  calc ℙ.real {ω | δl < Matrix.entryMaxNorm (sampleCovMat (n l) (X l) ω - Sigma₀ l)}
      ≤ ℙ.real (⋃ p ∈ (Finset.univ : Finset (V × V)),
          {ω | δl < |sampleCovMat (n l) (X l) ω p.1 p.2 - Sigma₀ l p.1 p.2|}) :=
        measureReal_mono hsub (measure_ne_top ℙ _)
    _ ≤ ∑ p ∈ (Finset.univ : Finset (V × V)),
          ℙ.real {ω | δl < |sampleCovMat (n l) (X l) ω p.1 p.2 - Sigma₀ l p.1 p.2|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (V × V)), r⁻¹ := Finset.sum_le_sum fun p _ ↦ hterm p
    _ = (Fintype.card V : ℝ) ^ 2 * r⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, sq]
    _ = (Fintype.card V : ℝ) ^ (2 - gamma) := by
        dsimp only [r]; rw [Real.rpow_sub hp_pos, Real.rpow_two, div_eq_mul_inv]

/-- Multi-population sub-Gaussian sup-norm concentration at the uniform threshold $\delta =
\max_l \delta_f(n_l, p^\gamma)$. -/
theorem measureReal_entryMaxNorm_sampleCovariance_sub_gt_le {Ω V ι : Type*}
    [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] [Fintype V] [Nonempty V]
    [Fintype ι] [Nonempty ι]
    {n : ι → ℕ} {X : (l : ι) → Fin (n l) → Ω → (V → ℝ)} {Sigma₀ : ι → Matrix V V ℝ}
    {K₁ gamma : ℝ} (hn : ∀ l, 0 < n l)
    (hindep : ∀ l, ProbabilityTheory.iIndepFun (fun k ω ↦ X l k ω) ℙ)
    (hpop : IsSubGaussianPop ℙ n X Sigma₀ K₁) (hγ : 2 < gamma) (l : ι)
    (hδ_le : ∀ l₁, subGaussianDeltaFormula K₁
      (Finset.univ.sup' Finset.univ_nonempty (fun r ↦ Sigma₀ l r r)) (n l)
        ((Fintype.card V : ℝ) ^ gamma) ≤
      8 * (1 + 12 * K₁ ^ 2) * Finset.univ.sup' Finset.univ_nonempty (fun r ↦ Sigma₀ l₁ r r)) :
    ℙ.real {ω | Finset.univ.sup' Finset.univ_nonempty (fun l' ↦
        subGaussianDeltaFormula K₁
          (Finset.univ.sup' Finset.univ_nonempty (fun r ↦ Sigma₀ l' r r)) (n l')
          ((Fintype.card V : ℝ) ^ gamma)) <
        Matrix.entryMaxNorm (sampleCovMat (n l) (X l) ω - Sigma₀ l)} ≤
      (Fintype.card V : ℝ) ^ (2 - gamma) := by
  have hle_sup := Finset.le_sup' (fun l' ↦ subGaussianDeltaFormula K₁
    (Finset.univ.sup' Finset.univ_nonempty (fun r ↦ Sigma₀ l' r r)) (n l')
    ((Fintype.card V : ℝ) ^ gamma)) (Finset.mem_univ l)
  have hsub : {ω | Finset.univ.sup' Finset.univ_nonempty (fun l' ↦ subGaussianDeltaFormula K₁
        (Finset.univ.sup' Finset.univ_nonempty (fun r ↦ Sigma₀ l' r r)) (n l')
        ((Fintype.card V : ℝ) ^ gamma)) <
      Matrix.entryMaxNorm (sampleCovMat (n l) (X l) ω - Sigma₀ l)} ⊆
      {ω | subGaussianDeltaFormula K₁
        (Finset.univ.sup' Finset.univ_nonempty (fun r ↦ Sigma₀ l r r)) (n l)
        ((Fintype.card V : ℝ) ^ gamma) <
      Matrix.entryMaxNorm (sampleCovMat (n l) (X l) ω - Sigma₀ l)} :=
    fun _ hω ↦ hle_sup.trans_lt (Set.mem_ofPred_eq.mp hω)
  exact (measureReal_mono hsub).trans
    (measureReal_entryMaxNorm_sampleCovariance_sub_gt_delta_le hn hindep hpop hγ l hδ_le)

/-- A sub-Gaussian population satisfies `HasTailCondition` with common envelope
`subGaussianTailFun K₁ M_max`, where $M_{\max} = \max_{l, r} \Sigma_{l,rr}^0$, and
$v_{l0} = (8 (1 + 12 K_1^2) \max_r \Sigma_{l,rr}^0)^{-1}$. -/
theorem hasTailCondition_of_isSubGaussianPop {Ω V ι : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] [Fintype V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {n : ι → ℕ} {X : (l : ι) → Fin (n l) → Ω → (V → ℝ)} {Sigma₀ : ι → Matrix V V ℝ} {K₁ : ℝ}
    (hn : ∀ l, 0 < n l) (hindep : ∀ l, ProbabilityTheory.iIndepFun (fun k ω ↦ X l k ω) ℙ)
    (hpop : IsSubGaussianPop ℙ n X Sigma₀ K₁) :
    let Mmax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun l ↦
      Finset.univ.sup' Finset.univ_nonempty fun r ↦ Sigma₀ l r r
    HasTailCondition ℙ (fun l ω ↦ sampleCovMat (n l) (X l) ω) Sigma₀ n
      (subGaussianTailFun K₁ Mmax)
      (fun l₁ ↦ (8 * (1 + 12 * K₁ ^ 2) *
        Finset.univ.sup' Finset.univ_nonempty (fun r ↦ Sigma₀ l₁ r r))⁻¹) := by
  intro Mmax
  have hK₁ : 0 < K₁ := hpop.1
  have hM_pos : ∀ l₁, 0 < Finset.univ.sup' Finset.univ_nonempty fun r ↦ Sigma₀ l₁ r r := fun l₁ ↦ by
    obtain ⟨r₀⟩ := ‹Nonempty V›
    exact (hpop.2.1 l₁ r₀).trans_le (Finset.le_sup' (fun r ↦ Sigma₀ l₁ r r) (Finset.mem_univ r₀))
  refine ⟨fun l₁ ↦ inv_pos.mpr (by have := hM_pos l₁; positivity),
    fun _ m δ _ ↦ subGaussianTailFun_pos K₁ Mmax m δ, fun l i j δ hδ hδ_le ↦ ?_⟩
  set Ml : ℝ := Finset.univ.sup' Finset.univ_nonempty fun r ↦ Sigma₀ l r r
  have hMl_pos : 0 < Ml := hM_pos l
  have hMl_le : Ml ≤ Mmax := Finset.le_sup'
    (fun l' ↦ Finset.univ.sup' Finset.univ_nonempty fun r ↦ Sigma₀ l' r r) (Finset.mem_univ l)
  have hδ_bound : ∀ l₁, δ ≤ 8 * (1 + 12 * K₁ ^ 2) *
      Finset.univ.sup' Finset.univ_nonempty fun r ↦ Sigma₀ l₁ r r :=
    fun l₁ ↦ by simpa [inv_inv] using hδ_le l₁
  refine (subGaussian_sampleCovariance_tail hn hindep hpop l i j hδ hδ_bound).trans ?_
  rw [subGaussianTailFun_def, mul_inv, inv_div, div_one, ← Real.exp_neg]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  rw [show -(n l : ℝ) * δ ^ 2 / (128 * (1 + 12 * K₁ ^ 2) ^ 2 * Ml ^ 2) =
      -((n l : ℝ) * δ ^ 2 / (128 * (1 + 12 * K₁ ^ 2) ^ 2 * Ml ^ 2)) by ring]
  refine neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
  have hsq : Ml ^ 2 ≤ Mmax ^ 2 := pow_le_pow_left₀ hMl_pos.le hMl_le 2
  nlinarith [sq_nonneg (1 + 12 * K₁ ^ 2)]

end SampleCovarianceTail

/-! ### 4. High-Probability Sup-Norm Bounds Under General Tail Conditions -/

section GeneralSupNormBounds

/-- High-probability entrywise supremum-norm control for a single population under a general
tail condition: at $\delta_* = \delta_f(n_l, p^\gamma)$,
$\mathbb{P}(\|S_l - \Sigma_l^0\|_\infty \ge \delta_*) \le p^{2 - \gamma}$. -/
theorem measureReal_entryMaxNorm_sub_ge_tailDeviationDelta_le {Ω V ι : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] [Fintype V] [Nonempty V]
    {S : ι → Ω → Matrix V V ℝ} {Sigma₀ : ι → Matrix V V ℝ} {n : ι → ℕ}
    {f : ℕ → ℝ → ℝ} {v₀ : ι → ℝ} (htail : HasTailCondition ℙ S Sigma₀ n f v₀)
    (l : ι) (hS : AEMeasurable (S l) ℙ) {gamma : ℝ}
    (hcont : ContinuousOn (f (n l)) (Set.Ioi 0))
    (hmono : MonotoneOn (f (n l)) (Set.Ioi 0))
    (hδ_pos : 0 < tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma))
    (hδ_bdd : BddAbove {δ : ℝ | 0 < δ ∧ f (n l) δ ≤ (Fintype.card V : ℝ) ^ gamma})
    (hδ_le : ∀ l', tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma) ≤ (v₀ l')⁻¹) :
    ℙ.real {ω | tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma) ≤
        Matrix.entryMaxNorm (S l ω - Sigma₀ l)} ≤
      (Fintype.card V : ℝ) ^ (2 - gamma) := by
  set r : ℝ := (Fintype.card V : ℝ) ^ gamma
  set δs : ℝ := tailDeviationDelta f (n l) r
  have hp_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hf_eq : f (n l) δs = r := eval_tailDeviationDelta_eq hcont hmono hδ_pos hδ_bdd
  have hf_pos : 0 < f (n l) δs := htail.2.1 l (n l) δs hδ_pos
  obtain ⟨δseq, hseq_pos, hseq_lt, hseq_mono, htend_seq⟩ := exists_seq_lt_tendsto hδ_pos
  let E : ℕ → Set Ω := fun k ↦ {ω | δseq k < Matrix.entryMaxNorm (S l ω - Sigma₀ l)}
  have hE_eq_union : ∀ k : ℕ, E k = ⋃ p ∈ (Finset.univ : Finset (V × V)),
      {ω | δseq k < |S l ω p.1 p.2 - Sigma₀ l p.1 p.2|} := fun k ↦ by
    ext ω; dsimp only [E]
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left, Prod.exists]
    refine ⟨fun hω ↦ ?_, fun ⟨i, j, hij⟩ ↦ ?_⟩
    · obtain ⟨i, j, hij⟩ := Matrix.exists_abs_entry_eq_entryMaxNorm (S l ω - Sigma₀ l)
      exact ⟨i, j, by rw [← Matrix.sub_apply, hij]; exact hω⟩
    · have hle := Matrix.abs_entry_le_entryMaxNorm (S l ω - Sigma₀ l) i j
      rw [Matrix.sub_apply] at hle; exact hij.trans_le hle
  have hE_null : ∀ k : ℕ, NullMeasurableSet (E k) ℙ := fun k ↦ by
    rw [hE_eq_union k]
    refine NullMeasurableSet.biUnion (Finset.countable_toSet _) fun p _ ↦ nullMeasurableSet_lt
      aemeasurable_const (continuous_abs.measurable.comp_aemeasurable
        (((Matrix.measurable_apply (i := p.1) (j := p.2)).comp_aemeasurable hS).sub
          aemeasurable_const))
  have hE_inter : {ω | δs ≤ Matrix.entryMaxNorm (S l ω - Sigma₀ l)} = ⋂ k : ℕ, E k := by
    ext ω; simp only [E, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun hω k ↦ (hseq_lt k).trans_le hω, fun hω ↦
      le_of_tendsto_of_tendsto htend_seq tendsto_const_nhds
        (Eventually.of_forall fun k ↦ (hω k).le)⟩
  have htend_meas : Tendsto (fun k ↦ ℙ.real (E k)) atTop (𝓝 (ℙ.real (⋂ k : ℕ, E k))) := by
    have h1 := tendsto_measure_iInter_atTop hE_null
      (fun a b hab ω hω ↦ (hseq_mono hab).trans_lt (Set.mem_ofPred_eq.mp hω))
      ⟨0, measure_ne_top ℙ _⟩
    simpa only [Function.comp_def, measureReal_def] using
      (ENNReal.tendsto_toReal (measure_ne_top ℙ _)).comp h1
  have hE_le : ∀ k : ℕ, ℙ.real (E k) ≤ (Fintype.card V : ℝ) ^ 2 * (f (n l) (δseq k))⁻¹ := fun k ↦ by
    rw [hE_eq_union k]
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun p _ ↦ htail.2.2 l p.1 p.2 (δseq k) (hseq_pos k)
      fun l' ↦ (hseq_lt k).le.trans (hδ_le l')).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, sq]
  have htend_rhs : Tendsto (fun k ↦ (Fintype.card V : ℝ) ^ 2 * (f (n l) (δseq k))⁻¹) atTop
      (𝓝 ((Fintype.card V : ℝ) ^ 2 * (f (n l) δs)⁻¹)) :=
    tendsto_const_nhds.mul
      (((hcont.continuousAt (isOpen_Ioi.mem_nhds hδ_pos)).tendsto.comp htend_seq).inv₀ hf_pos.ne')
  have hlim := le_of_tendsto_of_tendsto htend_meas htend_rhs (Eventually.of_forall hE_le)
  rw [← hE_inter] at hlim
  refine hlim.trans_eq ?_
  rw [hf_eq]; dsimp only [r]; rw [Real.rpow_sub hp_pos, Real.rpow_two, div_eq_mul_inv]

/-- Joint union-bound sup-norm concentration across all populations $l \in \iota$ under
`HasTailCondition`:
$\mathbb{P}(\exists l,\ \|S_l - \Sigma_l^0\|_\infty \ge \delta_f(n_l, p^\gamma)) \le
|\iota|\, p^{2 - \gamma}$. -/
theorem measureReal_exists_entryMaxNorm_sub_ge_le {Ω V ι : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] [Fintype V] [Nonempty V] [Fintype ι]
    {S : ι → Ω → Matrix V V ℝ} {Sigma₀ : ι → Matrix V V ℝ} {n : ι → ℕ}
    {f : ℕ → ℝ → ℝ} {v₀ : ι → ℝ} (htail : HasTailCondition ℙ S Sigma₀ n f v₀)
    (hS : ∀ l, AEMeasurable (S l) ℙ) {gamma : ℝ}
    (hcont : ∀ l, ContinuousOn (f (n l)) (Set.Ioi 0))
    (hmono : ∀ l, MonotoneOn (f (n l)) (Set.Ioi 0))
    (hδ_pos : ∀ l, 0 < tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma))
    (hδ_bdd : ∀ l, BddAbove {δ : ℝ | 0 < δ ∧ f (n l) δ ≤ (Fintype.card V : ℝ) ^ gamma})
    (hδ_le : ∀ l l', tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma) ≤ (v₀ l')⁻¹) :
    ℙ.real {ω | ∃ l : ι, tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma) ≤
        Matrix.entryMaxNorm (S l ω - Sigma₀ l)} ≤
      (Fintype.card ι : ℝ) * (Fintype.card V : ℝ) ^ (2 - gamma) := by
  have hunion : {ω | ∃ l : ι, tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma) ≤
      Matrix.entryMaxNorm (S l ω - Sigma₀ l)} =
      ⋃ l ∈ (Finset.univ : Finset ι),
        {ω | tailDeviationDelta f (n l) ((Fintype.card V : ℝ) ^ gamma) ≤
          Matrix.entryMaxNorm (S l ω - Sigma₀ l)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left]
  rw [hunion]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun l _ ↦ measureReal_entryMaxNorm_sub_ge_tailDeviationDelta_le htail l
    (hS l) (hcont l) (hmono l) (hδ_pos l) (hδ_bdd l) (hδ_le l)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end GeneralSupNormBounds

end Papers.arxiv_2607_23577
