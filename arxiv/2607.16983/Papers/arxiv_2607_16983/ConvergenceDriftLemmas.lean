module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Ma, Shahryar Zehtabi, Yinan Zou,
   Taejoon Kim, Christopher G. Brinton, "Transmit Coefficients and Receive Combining Vector
   Design for OTA-FL with Imperfect CSI", arXiv:2607.16983 (v1),
   https://arxiv.org/abs/2607.16983. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_16983/README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2607_16983.ConvergenceErrorBounds
public import Papers.arxiv_2607_16983.SystemModel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected Cross-Term and Local Drift Bounds for OTA-FL

Formalization of the expected inner-product bound between the global gradient and the
network-averaged local SGD update, together with the cumulative local parameter drift bounds over
`I` local stochastic gradient steps, from Xiaoyan Ma, Shahryar Zehtabi, Yinan Zou, Taejoon Kim,
and Christopher G. Brinton, "Transmit Coefficients and Receive Combining Vector Design for OTA-FL
with Imperfect CSI", `arXiv:2607.16983v1`.

## Main declarations

* `lemma1_inner_grad_aggGrad_le`: expected inner-product upper bound between
  `gradient (globalLoss F) (w ω)` and `avgAggGrad (fun k ↦ aggLocalGrad I (g ω k))`.
* `lemma2_local_drift_sum_le_refined`: cumulative local parameter drift bound over `I` local SGD
  steps retaining the exact discrete sum factor `((I : ℝ) - 1) * (I : ℝ) * (2 * (I : ℝ) - 1)`.
* `lemma2_local_drift_sum_le`: cubic `I ^ 3` cumulative local parameter drift upper bound.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.16983v1`):
* Appendix A (Lemma 1 and Lemma 2): `lemma1_inner_grad_aggGrad_le`,
  `lemma2_local_drift_sum_le_refined`, and `lemma2_local_drift_sum_le`.

## Formalization Notes

None.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators InnerProductSpace MeasureTheory
open Filter Finset MeasureTheory

namespace Papers.arxiv_2607_16983

/-! ### 1. Cross-Term and Local Drift Bounds -/

section DriftLemmas

private lemma sum_range_cast_eq (I : ℕ) :
    ∑ i ∈ Finset.range I, (i : ℝ) = (I : ℝ) * ((I : ℝ) - 1) / 2 := by
  induction I with
  | zero => simp
  | succ I ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_sq_cast_eq (I : ℕ) :
    ∑ i ∈ Finset.range I, (i : ℝ) ^ 2 = ((I : ℝ) - 1) * (I : ℝ) * (2 * (I : ℝ) - 1) / 6 := by
  induction I with
  | zero => simp
  | succ I ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma prod_I_cubed_le {I : ℕ} (hI : 1 ≤ I) :
    ((I : ℝ) - 1) * (I : ℝ) * (2 * (I : ℝ) - 1) ≤ 2 * (I : ℝ) ^ 3 := by
  have : (1 : ℝ) ≤ (I : ℝ) := Nat.one_le_cast.mpr hI
  nlinarith

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (g : α → ℝ) :
    (∑ a ∈ s, g a) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, g a ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, Finset.card_insert_of_notMem hb]
    push_cast
    by_cases hs : s.card = 0
    · rw [Finset.card_eq_zero.mp hs]; simp
    · have : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
      nlinarith [sq_nonneg ((s.card : ℝ) * g b - ∑ a ∈ s, g a)]

private lemma norm_finsetSum_sq_le {α E : Type*} [SeminormedAddCommGroup E]
    (s : Finset α) (f : α → E) :
    ‖∑ a ∈ s, f a‖ ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, ‖f a‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2).trans
    (sq_sum_le_card_mul_sum_sq s (fun a ↦ ‖f a‖))

private lemma double_sum_norm_sq_le {K N I : ℕ} (hK : 0 < K)
    (v : Fin K → ℕ → EuclideanSpace ℝ (Fin N)) :
    ‖(K : ℝ)⁻¹ • ∑ k : Fin K, ∑ i ∈ Finset.range I, v k i‖ ^ 2 ≤
      ((I : ℝ) / (K : ℝ)) * ∑ k : Fin K, ∑ i ∈ Finset.range I, ‖v k i‖ ^ 2 := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (K : ℝ)⁻¹),
    mul_pow]
  have h1 := norm_finsetSum_sq_le Finset.univ (fun k : Fin K ↦ ∑ i ∈ Finset.range I, v k i)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have h2 : ∀ k : Fin K, ‖∑ i ∈ Finset.range I, v k i‖ ^ 2 ≤
      (I : ℝ) * ∑ i ∈ Finset.range I, ‖v k i‖ ^ 2 := fun k ↦ by
    simpa [Finset.card_range] using norm_finsetSum_sq_le (Finset.range I) (v k)
  calc ((K : ℝ)⁻¹) ^ 2 * ‖∑ k : Fin K, ∑ i ∈ Finset.range I, v k i‖ ^ 2
      ≤ ((K : ℝ)⁻¹) ^ 2 * ((K : ℝ) * ∑ k : Fin K,
          ((I : ℝ) * ∑ i ∈ Finset.range I, ‖v k i‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun k _ ↦ h2 k) (Nat.cast_nonneg K))) (sq_nonneg _)
    _ = ((I : ℝ) / (K : ℝ)) * ∑ k : Fin K, ∑ i ∈ Finset.range I, ‖v k i‖ ^ 2 := by
        rw [← Finset.mul_sum]
        field_simp

private lemma integral_add_four {Ω : Type*} [MeasureSpace Ω] {a b c d : Ω → ℝ}
    (ha : Integrable a) (hb : Integrable b) (hc : Integrable c) (hd : Integrable d) :
    ∫ ω, (a ω + b ω + c ω + d ω) = (∫ ω, a ω) + (∫ ω, b ω) + (∫ ω, c ω) + (∫ ω, d ω) := by
  have h1 := integral_add ((ha.add hb).add hc) hd
  have h2 := integral_add (ha.add hb) hc
  have h3 := integral_add ha hb
  dsimp only [Pi.add_apply] at h1 h2 h3
  rw [h1, h2, h3]

private lemma aestronglyMeasurable_finsetSum {Ω α E : Type*} [MeasureSpace Ω]
    [NormedAddCommGroup E] (s : Finset α) (f : α → Ω → E)
    (hf : ∀ a ∈ s, AEStronglyMeasurable (f a)) :
    AEStronglyMeasurable (fun ω ↦ ∑ a ∈ s, f a ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (aestronglyMeasurable_const (b := (0 : E)))
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integrable_norm_add_sq {Ω E : Type*} [MeasureSpace Ω] [NormedAddCommGroup E]
    {f g : Ω → E} (hf_m : AEStronglyMeasurable f) (hg_m : AEStronglyMeasurable g)
    (hf : Integrable (fun ω ↦ ‖f ω‖ ^ 2)) (hg : Integrable (fun ω ↦ ‖g ω‖ ^ 2)) :
    Integrable (fun ω ↦ ‖f ω + g ω‖ ^ 2) := by
  refine ((hf.add hg).const_mul 2).mono' (((hf_m.add hg_m).norm).pow 2)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f ω) (g ω)) 2
  nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖)]

private lemma integrable_norm_sub_sq {Ω E : Type*} [MeasureSpace Ω] [NormedAddCommGroup E]
    {f g : Ω → E} (hf_m : AEStronglyMeasurable f) (hg_m : AEStronglyMeasurable g)
    (hf : Integrable (fun ω ↦ ‖f ω‖ ^ 2)) (hg : Integrable (fun ω ↦ ‖g ω‖ ^ 2)) :
    Integrable (fun ω ↦ ‖f ω - g ω‖ ^ 2) := by
  simpa [sub_eq_add_neg] using integrable_norm_add_sq hf_m hg_m.neg hf (by simpa using hg)

private lemma integrable_norm_finsetSum_sq {Ω α E : Type*} [MeasureSpace Ω]
    [NormedAddCommGroup E] (s : Finset α) {f : α → Ω → E}
    (hf_m : ∀ a ∈ s, AEStronglyMeasurable (f a))
    (hf_sq : ∀ a ∈ s, Integrable (fun ω ↦ ‖f a ω‖ ^ 2)) :
    Integrable (fun ω ↦ ‖∑ a ∈ s, f a ω‖ ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact integrable_norm_add_sq (hf_m a (Finset.mem_insert_self a s))
      (aestronglyMeasurable_finsetSum s f fun b hb ↦ hf_m b (Finset.mem_insert_of_mem hb))
      (hf_sq a (Finset.mem_insert_self a s))
      (ih (fun b hb ↦ hf_m b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ hf_sq b (Finset.mem_insert_of_mem hb)))

private lemma integrable_inner_real {Ω : Type*} [MeasureSpace Ω] {N : ℕ}
    {u v : Ω → EuclideanSpace ℝ (Fin N)}
    (hu_m : AEStronglyMeasurable u) (hv_m : AEStronglyMeasurable v)
    (hu_sq : Integrable (fun ω ↦ ‖u ω‖ ^ 2)) (hv_sq : Integrable (fun ω ↦ ‖v ω‖ ^ 2)) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) := by
  refine (hu_sq.add hv_sq).mono' (continuous_inner.comp_aestronglyMeasurable (hu_m.prodMk hv_m))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs]
  have := abs_real_inner_le_norm (u ω) (v ω)
  nlinarith [sq_nonneg (‖u ω‖ - ‖v ω‖), norm_nonneg (u ω), norm_nonneg (v ω)]

private lemma integrable_localIterate {Ω : Type*} [MeasureSpace Ω] {N I : ℕ}
    {w : Ω → EuclideanSpace ℝ (Fin N)} {gk : Ω → ℕ → EuclideanSpace ℝ (Fin N)} (lam : ℝ)
    (hw_int : Integrable w) (hw_sq : Integrable (fun ω ↦ ‖w ω‖ ^ 2))
    (hgk_int : ∀ i ∈ Finset.range I, Integrable (fun ω ↦ gk ω i))
    (hgk_sq : ∀ i ∈ Finset.range I, Integrable (fun ω ↦ ‖gk ω i‖ ^ 2)) {i : ℕ} (hi : i ≤ I) :
    Integrable (fun ω ↦ w ω - localIterate (w ω) (gk ω) lam i) ∧
      Integrable (fun ω ↦ ‖w ω - localIterate (w ω) (gk ω) lam i‖ ^ 2) ∧
      Integrable (fun ω ↦ localIterate (w ω) (gk ω) lam i) ∧
      Integrable (fun ω ↦ ‖localIterate (w ω) (gk ω) lam i‖ ^ 2) := by
  have hSub := Finset.range_mono hi
  have hS1 := integrable_finsetSum (Finset.range i) fun q hq ↦ hgk_int q (hSub hq)
  have hS2 := integrable_norm_finsetSum_sq (Finset.range i)
    (fun q hq ↦ (hgk_int q (hSub hq)).aestronglyMeasurable) (fun q hq ↦ hgk_sq q (hSub hq))
  have hD1 : Integrable (fun ω ↦ w ω - localIterate (w ω) (gk ω) lam i) := by
    simp_rw [localIterate_sub_eq]
    exact hS1.smul lam
  have hD2 : Integrable (fun ω ↦ ‖w ω - localIterate (w ω) (gk ω) lam i‖ ^ 2) := by
    simp_rw [localIterate_sub_eq, norm_smul, mul_pow]
    exact hS2.const_mul (‖lam‖ ^ 2)
  refine ⟨hD1, hD2, ?_, ?_⟩
  · rw [show (fun ω ↦ localIterate (w ω) (gk ω) lam i) =
      fun ω ↦ w ω - (w ω - localIterate (w ω) (gk ω) lam i) from funext fun _ ↦ by abel_nf]
    exact hw_int.sub hD1
  · convert integrable_norm_sub_sq hw_int.aestronglyMeasurable hD1.aestronglyMeasurable
      hw_sq hD2 using 2 with ω
    abel_nf

private lemma integrable_noise_sq {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {N I : ℕ}
    {fk : EuclideanSpace ℝ (Fin N) → ℝ} {L : ℝ} (lam : ℝ) (hfk : IsLSmooth fk L)
    {w : Ω → EuclideanSpace ℝ (Fin N)} {gk : Ω → ℕ → EuclideanSpace ℝ (Fin N)}
    (hw_int : Integrable w) (hw_sq : Integrable (fun ω ↦ ‖w ω‖ ^ 2))
    (hgk_int : ∀ i ∈ Finset.range I, Integrable (fun ω ↦ gk ω i))
    (hgk_sq : ∀ i ∈ Finset.range I, Integrable (fun ω ↦ ‖gk ω i‖ ^ 2))
    {i : ℕ} (hi : i ∈ Finset.range I) :
    Integrable (fun ω ↦ ‖gk ω i - gradient fk (localIterate (w ω) (gk ω) lam i)‖ ^ 2) := by
  have hLoc := integrable_localIterate lam hw_int hw_sq hgk_int hgk_sq
    (Nat.le_of_lt (Finset.mem_range.mp hi))
  have hG := integrable_gradient_comp hfk hLoc.2.2.1 hLoc.2.2.2
  exact integrable_norm_sub_sq (hgk_int i hi).aestronglyMeasurable hG.1.aestronglyMeasurable
    (hgk_sq i hi) hG.2

/-- Expected inner-product bound between the global gradient `gradient (globalLoss F) (w ω)`
and the network-averaged accumulated local gradient vector over `I` local SGD steps. -/
theorem lemma1_inner_grad_aggGrad_le
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {K N I : ℕ} (hK : 0 < K) (hI : 0 < I)
    {F : Fin K → EuclideanSpace ℝ (Fin N) → ℝ} {L lam xi2 : ℝ}
    (hlam : 0 ≤ lam) (hSmooth : ∀ k : Fin K, IsLSmooth (F k) L)
    {w : Ω → EuclideanSpace ℝ (Fin N)}
    {g : Ω → Fin K → ℕ → EuclideanSpace ℝ (Fin N)}
    (hw_int : Integrable w) (hw_sq : Integrable (fun ω ↦ ‖w ω‖ ^ 2))
    (hg_int : ∀ k : Fin K, ∀ i ∈ Finset.range I, Integrable (fun ω ↦ g ω k i))
    (hg_sq : ∀ k : Fin K, ∀ i ∈ Finset.range I, Integrable (fun ω ↦ ‖g ω k i‖ ^ 2))
    (hVar : ∀ k : Fin K, ∀ i ∈ Finset.range I,
      ∫ ω, ‖g ω k i - gradient (F k) (localIterate (w ω) (g ω k) lam i)‖ ^ 2 ≤ xi2) :
    -lam * (∫ ω, ⟪gradient (globalLoss F) (w ω),
        avgAggGrad (fun k ↦ aggLocalGrad I (g ω k))⟫_ℝ) ≤
      -(lam * (I : ℝ) / 2) * (∫ ω, ‖gradient (globalLoss F) (w ω)‖ ^ 2) -
      (lam / (2 * (I : ℝ))) * (∫ ω, ‖avgAggGrad (fun k ↦ aggLocalGrad I (g ω k))‖ ^ 2) +
      (lam * L ^ 2 / (K : ℝ)) * (∑ k : Fin K, ∑ i ∈ Finset.range I,
        ∫ ω, ‖w ω - localIterate (w ω) (g ω k) lam i‖ ^ 2) +
      lam * (I : ℝ) * xi2 := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hI_ne : (I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hI.ne'
  have hGradGlob := integrable_gradient_comp (isLSmooth_globalLoss hK hSmooth) hw_int hw_sq
  let θ : Ω → EuclideanSpace ℝ (Fin N) := fun ω ↦ avgAggGrad (fun k ↦ aggLocalGrad I (g ω k))
  have hθ := integrable_avgAggGrad hg_int hg_sq
  have hIn := integrable_inner_real hGradGlob.1.aestronglyMeasurable hθ.1.aestronglyMeasurable
    hGradGlob.2 hθ.2
  have hLoc := fun (k : Fin K) {i : ℕ} (hi : i ∈ Finset.range I) ↦
    integrable_localIterate lam hw_int hw_sq (hg_int k) (hg_sq k)
      (Nat.le_of_lt (Finset.mem_range.mp hi))
  have hNoise := fun (k : Fin K) {i : ℕ} (hi : i ∈ Finset.range I) ↦
    integrable_noise_sq lam (hSmooth k) hw_int hw_sq (hg_int k) (hg_sq k) hi
  have hPt : ∀ ω, -lam * ⟪gradient (globalLoss F) (w ω), θ ω⟫_ℝ ≤
      -(lam * (I : ℝ) / 2) * ‖gradient (globalLoss F) (w ω)‖ ^ 2 +
      (-(lam / (2 * (I : ℝ))) * ‖θ ω‖ ^ 2) +
      (lam * L ^ 2 / (K : ℝ)) * ∑ k : Fin K, ∑ i ∈ Finset.range I,
        ‖w ω - localIterate (w ω) (g ω k) lam i‖ ^ 2 +
      (lam / (K : ℝ)) * ∑ k : Fin K, ∑ i ∈ Finset.range I,
        ‖g ω k i - gradient (F k) (localIterate (w ω) (g ω k) lam i)‖ ^ 2 := fun ω ↦ by
    let u := gradient (globalLoss F) (w ω)
    let Δ := (K : ℝ)⁻¹ • ∑ k : Fin K, ∑ i ∈ Finset.range I,
      (gradient (F k) (w ω) - gradient (F k) (localIterate (w ω) (g ω k) lam i))
    let ζ := (K : ℝ)⁻¹ • ∑ k : Fin K, ∑ i ∈ Finset.range I,
      (g ω k i - gradient (F k) (localIterate (w ω) (g ω k) lam i))
    have hPolar : -⟪u, θ ω⟫_ℝ = -((I : ℝ) / 2) * ‖u‖ ^ 2 - (1 / (2 * (I : ℝ))) * ‖θ ω‖ ^ 2 +
        (1 / (2 * (I : ℝ))) * ‖(I : ℝ) • u - θ ω‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg I),
        real_inner_smul_left]
      field_simp
      ring
    have hDecomp : (I : ℝ) • u - θ ω = Δ - ζ := by
      have hu : (I : ℝ) • u =
          (K : ℝ)⁻¹ • ∑ k : Fin K, ∑ _i ∈ Finset.range I, gradient (F k) (w ω) := by
        rw [show u = gradient (globalLoss F) (w ω) from rfl,
          gradient_globalLoss (fun k ↦ (hSmooth k).differentiable) (w ω),
          smul_comm, Finset.smul_sum]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ by simp [Nat.cast_smul_eq_nsmul]
      rw [hu]
      simp only [θ, avgAggGrad_def, aggLocalGrad_def, Δ, ζ, ← smul_sub,
        ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by abel_nf
    have hTwo : ‖(I : ℝ) • u - θ ω‖ ^ 2 ≤ 2 * ‖Δ‖ ^ 2 + 2 * ‖ζ‖ ^ 2 := by
      rw [hDecomp]
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le Δ ζ) 2
      nlinarith [sq_nonneg (‖Δ‖ - ‖ζ‖)]
    have hΔ : ‖Δ‖ ^ 2 ≤ ((I : ℝ) * L ^ 2 / (K : ℝ)) * ∑ k : Fin K, ∑ i ∈ Finset.range I,
        ‖w ω - localIterate (w ω) (g ω k) lam i‖ ^ 2 := by
      refine (double_sum_norm_sq_le hK _).trans ?_
      have hLip : ∑ k : Fin K, ∑ i ∈ Finset.range I,
          ‖gradient (F k) (w ω) - gradient (F k) (localIterate (w ω) (g ω k) lam i)‖ ^ 2 ≤
          L ^ 2 * ∑ k : Fin K, ∑ i ∈ Finset.range I,
            ‖w ω - localIterate (w ω) (g ω k) lam i‖ ^ 2 := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
        have hS := pow_le_pow_left₀ (norm_nonneg _)
          ((hSmooth k).lipschitz (w ω) (localIterate (w ω) (g ω k) lam i)) 2
        linarith [mul_pow L ‖w ω - localIterate (w ω) (g ω k) lam i‖ 2]
      exact (mul_le_mul_of_nonneg_left hLip (by positivity)).trans (by ring_nf; rfl)
    have hζ := double_sum_norm_sq_le (I := I) hK (fun k i ↦
      g ω k i - gradient (F k) (localIterate (w ω) (g ω k) lam i))
    have hComb : (1 / (2 * (I : ℝ))) * ‖(I : ℝ) • u - θ ω‖ ^ 2 ≤
        (L ^ 2 / (K : ℝ)) * ∑ k : Fin K, ∑ i ∈ Finset.range I,
          ‖w ω - localIterate (w ω) (g ω k) lam i‖ ^ 2 +
        (1 / (K : ℝ)) * ∑ k : Fin K, ∑ i ∈ Finset.range I,
          ‖g ω k i - gradient (F k) (localIterate (w ω) (g ω k) lam i)‖ ^ 2 := by
      have hInSum : ‖(I : ℝ) • u - θ ω‖ ^ 2 ≤
          2 * (((I : ℝ) * L ^ 2 / (K : ℝ)) * ∑ k : Fin K, ∑ i ∈ Finset.range I,
            ‖w ω - localIterate (w ω) (g ω k) lam i‖ ^ 2) +
          2 * (((I : ℝ) / (K : ℝ)) * ∑ k : Fin K, ∑ i ∈ Finset.range I,
            ‖g ω k i - gradient (F k) (localIterate (w ω) (g ω k) lam i)‖ ^ 2) := by
        linarith [hTwo, hΔ, hζ]
      exact (mul_le_mul_of_nonneg_left hInSum (by positivity)).trans (by field_simp; rfl)
    have hNeg : -⟪u, θ ω⟫_ℝ ≤ -((I : ℝ) / 2) * ‖u‖ ^ 2 - (1 / (2 * (I : ℝ))) * ‖θ ω‖ ^ 2 +
        (L ^ 2 / (K : ℝ)) * ∑ k : Fin K, ∑ i ∈ Finset.range I,
          ‖w ω - localIterate (w ω) (g ω k) lam i‖ ^ 2 +
        (1 / (K : ℝ)) * ∑ k : Fin K, ∑ i ∈ Finset.range I,
          ‖g ω k i - gradient (F k) (localIterate (w ω) (g ω k) lam i)‖ ^ 2 := by
      linarith [hPolar, hComb]
    have hMul := mul_le_mul_of_nonneg_left hNeg hlam
    dsimp only [u] at hMul
    rw [show -lam * ⟪gradient (globalLoss F) (w ω), θ ω⟫_ℝ =
      lam * -⟪gradient (globalLoss F) (w ω), θ ω⟫_ℝ by ring]
    exact hMul.trans (le_of_eq (by ring))
  have hDInt := integrable_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦
    integrable_finsetSum (Finset.range I) fun i hi ↦ (hLoc k hi).2.1
  have hNInt := integrable_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦
    integrable_finsetSum (Finset.range I) fun i hi ↦ hNoise k hi
  have hMono := integral_mono (hIn.const_mul (-lam))
    ((((hGradGlob.2.const_mul _).add (hθ.2.const_mul _)).add
      (hDInt.const_mul _)).add (hNInt.const_mul _)) hPt
  dsimp only [Pi.add_apply] at hMono
  rw [integral_const_mul, integral_add_four (hGradGlob.2.const_mul _) (hθ.2.const_mul _)
      (hDInt.const_mul _) (hNInt.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun k _ ↦ integrable_finsetSum _ fun i hi ↦ (hLoc k hi).2.1),
    integral_finsetSum _ (fun k _ ↦ integrable_finsetSum _ fun i hi ↦ hNoise k hi)] at hMono
  simp_rw [integral_finsetSum (Finset.range I) (fun i hi ↦ (hLoc _ hi).2.1),
    integral_finsetSum (Finset.range I) (fun i hi ↦ hNoise _ hi)] at hMono
  have hVarInner : ∀ k : Fin K, (∑ i ∈ Finset.range I,
      ∫ ω, ‖g ω k i - gradient (F k) (localIterate (w ω) (g ω k) lam i)‖ ^ 2) ≤ (I : ℝ) * xi2 :=
    fun k ↦ (Finset.sum_le_sum fun i hi ↦ hVar k i hi).trans (by simp)
  have hVarSum : (∑ k : Fin K, ∑ i ∈ Finset.range I,
      ∫ ω, ‖g ω k i - gradient (F k) (localIterate (w ω) (g ω k) lam i)‖ ^ 2) ≤
      (K : ℝ) * ((I : ℝ) * xi2) :=
    (Finset.sum_le_sum fun k _ ↦ hVarInner k).trans (by simp)
  have hVarAlg : (lam / (K : ℝ)) * ((K : ℝ) * ((I : ℝ) * xi2)) = lam * (I : ℝ) * xi2 := by
    field_simp
  have hVarScaled := (mul_le_mul_of_nonneg_left hVarSum
    (div_nonneg hlam (Nat.cast_nonneg K))).trans (le_of_eq hVarAlg)
  linarith

/-- Refined cumulative local drift bound over `I` local SGD steps retaining the exact quadratic
sum factor `((I : ℝ) - 1) * (I : ℝ) * (2 * (I : ℝ) - 1)` on the global gradient term. -/
theorem lemma2_local_drift_sum_le_refined
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {K N I : ℕ} (hI : 1 ≤ I) (k : Fin K)
    {F : Fin K → EuclideanSpace ℝ (Fin N) → ℝ} {L lam sigmaD2 xi2 : ℝ}
    (hL : 0 < L) (hlam : 0 ≤ lam) (hlam_le : lam ≤ 1 / Real.sqrt (6 * L ^ 2 * (I : ℝ) ^ 3))
    (hSmooth : ∀ j : Fin K, IsLSmooth (F j) L) (hHet : HasBoundedGradHeterogeneity F sigmaD2)
    {w : Ω → EuclideanSpace ℝ (Fin N)}
    {g : Ω → Fin K → ℕ → EuclideanSpace ℝ (Fin N)}
    (hw_int : Integrable w) (hw_sq : Integrable (fun ω ↦ ‖w ω‖ ^ 2))
    (hg_int : ∀ i ∈ Finset.range I, Integrable (fun ω ↦ g ω k i))
    (hg_sq : ∀ i ∈ Finset.range I, Integrable (fun ω ↦ ‖g ω k i‖ ^ 2))
    (hVar : ∀ i ∈ Finset.range I,
      ∫ ω, ‖g ω k i - gradient (F k) (localIterate (w ω) (g ω k) lam i)‖ ^ 2 ≤ xi2) :
    ∑ i ∈ Finset.range I, ∫ ω, ‖w ω - localIterate (w ω) (g ω k) lam i‖ ^ 2 ≤
      (4 * lam ^ 2 * xi2 * (I : ℝ) ^ 3) / 3 +
      4 * lam ^ 2 * sigmaD2 * (I : ℝ) ^ 3 +
      (8 / 7 : ℝ) * ((I : ℝ) - 1) * (I : ℝ) * (2 * (I : ℝ) - 1) * lam ^ 2 *
        ∫ ω, ‖gradient (globalLoss F) (w ω)‖ ^ 2 := by
  have hI_real : (1 : ℝ) ≤ (I : ℝ) := Nat.one_le_cast.mpr hI
  have hGradGlob := integrable_gradient_comp (isLSmooth_globalLoss k.pos hSmooth) hw_int hw_sq
  have hLoc := fun {i : ℕ} (hi : i ∈ Finset.range I) ↦
    integrable_localIterate lam hw_int hw_sq hg_int hg_sq (Nat.le_of_lt (Finset.mem_range.mp hi))
  have hNoise := fun {i : ℕ} (hi : i ∈ Finset.range I) ↦
    integrable_noise_sq lam (hSmooth k) hw_int hw_sq hg_int hg_sq hi
  have hHetInt : Integrable
      (fun ω ↦ ‖gradient (F k) (w ω) - gradient (globalLoss F) (w ω)‖ ^ 2) := by
    have hGF := integrable_gradient_comp (hSmooth k) hw_int hw_sq
    exact integrable_norm_sub_sq hGF.1.aestronglyMeasurable hGradGlob.1.aestronglyMeasurable
      hGF.2 hGradGlob.2
  have hHetExp : ∫ ω, ‖gradient (F k) (w ω) - gradient (globalLoss F) (w ω)‖ ^ 2 ≤ sigmaD2 := by
    simpa using integral_mono hHetInt (integrable_const sigmaD2) fun ω ↦
      ((hasBoundedGradHeterogeneity_iff _ _).mp hHet) k (w ω)
  let S : ℝ := ∑ q ∈ Finset.range I, ∫ ω, ‖w ω - localIterate (w ω) (g ω k) lam q‖ ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hStep : ∀ i ∈ Finset.range I, ∫ ω, ‖w ω - localIterate (w ω) (g ω k) lam i‖ ^ 2 ≤
      2 * lam ^ 2 * (i : ℝ) ^ 2 * xi2 + 6 * lam ^ 2 * L ^ 2 * (i : ℝ) * S +
      6 * lam ^ 2 * (i : ℝ) ^ 2 * sigmaD2 +
      6 * lam ^ 2 * (i : ℝ) ^ 2 * ∫ ω, ‖gradient (globalLoss F) (w ω)‖ ^ 2 := fun i hi ↦ by
    have hSub := Finset.range_mono (Nat.le_of_lt (Finset.mem_range.mp hi))
    have hPt : ∀ ω, ‖w ω - localIterate (w ω) (g ω k) lam i‖ ^ 2 ≤
        2 * lam ^ 2 * (i : ℝ) * ∑ q ∈ Finset.range i,
          ‖g ω k q - gradient (F k) (localIterate (w ω) (g ω k) lam q)‖ ^ 2 +
        6 * lam ^ 2 * L ^ 2 * (i : ℝ) * ∑ q ∈ Finset.range i,
          ‖w ω - localIterate (w ω) (g ω k) lam q‖ ^ 2 +
        6 * lam ^ 2 * (i : ℝ) ^ 2 *
          ‖gradient (F k) (w ω) - gradient (globalLoss F) (w ω)‖ ^ 2 +
        6 * lam ^ 2 * (i : ℝ) ^ 2 * ‖gradient (globalLoss F) (w ω)‖ ^ 2 := fun ω ↦ by
      let A := lam • ∑ q ∈ Finset.range i,
        (g ω k q - gradient (F k) (localIterate (w ω) (g ω k) lam q))
      let B := lam • ∑ q ∈ Finset.range i,
        (gradient (F k) (localIterate (w ω) (g ω k) lam q) - gradient (F k) (w ω))
      let C := (lam * (i : ℝ)) • (gradient (F k) (w ω) - gradient (globalLoss F) (w ω))
      let D := (lam * (i : ℝ)) • gradient (globalLoss F) (w ω)
      have hSplit : w ω - localIterate (w ω) (g ω k) lam i = A + B + C + D := by
        rw [localIterate_sub_eq,
          show C = lam • ∑ _q ∈ Finset.range i,
            (gradient (F k) (w ω) - gradient (globalLoss F) (w ω)) by
            simp [C, mul_smul, Nat.cast_smul_eq_nsmul, smul_sub],
          show D = lam • ∑ _q ∈ Finset.range i, gradient (globalLoss F) (w ω) by
            simp [D, mul_smul, Nat.cast_smul_eq_nsmul]]
        simp only [A, B, ← smul_add, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by abel_nf
      have hFour : ‖w ω - localIterate (w ω) (g ω k) lam i‖ ^ 2 ≤
          2 * ‖A‖ ^ 2 + 6 * ‖B‖ ^ 2 + 6 * ‖C‖ ^ 2 + 6 * ‖D‖ ^ 2 := by
        rw [hSplit]
        have hTri : ‖A + B + C + D‖ ≤ ‖A‖ + (‖B‖ + ‖C‖ + ‖D‖) :=
          (norm_add_le (A + B + C) D).trans (by
            linarith [norm_add_le (A + B) C, norm_add_le A B])
        have := pow_le_pow_left₀ (norm_nonneg _) hTri 2
        nlinarith [sq_nonneg (‖A‖ - (‖B‖ + ‖C‖ + ‖D‖)), sq_nonneg (‖B‖ - ‖C‖),
          sq_nonneg (‖B‖ - ‖D‖), sq_nonneg (‖C‖ - ‖D‖)]
      have hA : ‖A‖ ^ 2 ≤ lam ^ 2 * (i : ℝ) * ∑ q ∈ Finset.range i,
          ‖g ω k q - gradient (F k) (localIterate (w ω) (g ω k) lam q)‖ ^ 2 := by
        simp only [A, norm_smul, Real.norm_eq_abs, sq_abs, mul_pow]
        have hCS := norm_finsetSum_sq_le (Finset.range i)
          (fun q ↦ g ω k q - gradient (F k) (localIterate (w ω) (g ω k) lam q))
        rw [Finset.card_range] at hCS
        nlinarith [sq_nonneg lam]
      have hB : ‖B‖ ^ 2 ≤ lam ^ 2 * L ^ 2 * (i : ℝ) * ∑ q ∈ Finset.range i,
          ‖w ω - localIterate (w ω) (g ω k) lam q‖ ^ 2 := by
        simp only [B, norm_smul, Real.norm_eq_abs, sq_abs, mul_pow]
        have hCS := norm_finsetSum_sq_le (Finset.range i)
          (fun q ↦ gradient (F k) (localIterate (w ω) (g ω k) lam q) - gradient (F k) (w ω))
        rw [Finset.card_range] at hCS
        have hLip : ∑ q ∈ Finset.range i,
            ‖gradient (F k) (localIterate (w ω) (g ω k) lam q) - gradient (F k) (w ω)‖ ^ 2 ≤
            L ^ 2 * ∑ q ∈ Finset.range i, ‖w ω - localIterate (w ω) (g ω k) lam q‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun q _ ↦ ?_
          have h1 := (hSmooth k).lipschitz (localIterate (w ω) (g ω k) lam q) (w ω)
          rw [norm_sub_rev (localIterate (w ω) (g ω k) lam q) (w ω)] at h1
          have := pow_le_pow_left₀ (norm_nonneg _) h1 2
          linarith [mul_pow L ‖w ω - localIterate (w ω) (g ω k) lam q‖ 2]
        have := mul_le_mul_of_nonneg_left
          (hCS.trans (mul_le_mul_of_nonneg_left hLip (Nat.cast_nonneg i))) (sq_nonneg lam)
        linarith
      simp only [C, D, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hFour ⊢
      linarith
    have hI1 := integrable_finsetSum (Finset.range i) fun q hq ↦ hNoise (hSub hq)
    have hI2 := integrable_finsetSum (Finset.range i) fun q hq ↦ (hLoc (hSub hq)).2.1
    have hMono := integral_mono (hLoc hi).2.1
      ((((hI1.const_mul _).add (hI2.const_mul _)).add (hHetInt.const_mul _)).add
        (hGradGlob.2.const_mul _)) hPt
    dsimp only [Pi.add_apply] at hMono
    rw [integral_add_four (hI1.const_mul _) (hI2.const_mul _)
        (hHetInt.const_mul _) (hGradGlob.2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finsetSum _ (fun q hq ↦ hNoise (hSub hq)),
      integral_finsetSum _ (fun q hq ↦ (hLoc (hSub hq)).2.1)] at hMono
    have hSN : ∑ q ∈ Finset.range i,
        ∫ ω, ‖g ω k q - gradient (F k) (localIterate (w ω) (g ω k) lam q)‖ ^ 2 ≤ (i : ℝ) * xi2 :=
      (Finset.sum_le_sum fun q hq ↦ hVar q (hSub hq)).trans (by simp)
    have hSD : ∑ q ∈ Finset.range i, ∫ ω, ‖w ω - localIterate (w ω) (g ω k) lam q‖ ^ 2 ≤ S :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have := (mul_le_mul_of_nonneg_left hSN
      (by positivity : 0 ≤ 2 * lam ^ 2 * (i : ℝ))).trans (by ring_nf; rfl)
    have := mul_le_mul_of_nonneg_left hSD (by positivity : 0 ≤ 6 * lam ^ 2 * L ^ 2 * (i : ℝ))
    have := mul_le_mul_of_nonneg_left hHetExp (by positivity : 0 ≤ 6 * lam ^ 2 * (i : ℝ) ^ 2)
    linarith
  have hSumB : S ≤
      (lam ^ 2 * xi2 * ((I : ℝ) - 1) * (I : ℝ) * (2 * (I : ℝ) - 1)) / 3 +
      3 * L ^ 2 * lam ^ 2 * (I : ℝ) * ((I : ℝ) - 1) * S +
      lam ^ 2 * sigmaD2 * ((I : ℝ) - 1) * (I : ℝ) * (2 * (I : ℝ) - 1) +
      ((I : ℝ) - 1) * (I : ℝ) * (2 * (I : ℝ) - 1) * lam ^ 2 *
        ∫ ω, ‖gradient (globalLoss F) (w ω)‖ ^ 2 := by
    have hSum := Finset.sum_le_sum hStep
    change S ≤ _ at hSum
    have hMulSq : ∀ a b : ℝ, ∑ i ∈ Finset.range I, a * (i : ℝ) ^ 2 * b =
        a * b * (((I : ℝ) - 1) * (I : ℝ) * (2 * (I : ℝ) - 1) / 6) := fun a b ↦ by
      rw [show (fun i : ℕ ↦ a * (i : ℝ) ^ 2 * b) = fun i : ℕ ↦ (a * b) * (i : ℝ) ^ 2 from
        funext fun _ ↦ by ring, ← Finset.mul_sum, sum_range_sq_cast_eq]
    simp_rw [Finset.sum_add_distrib, hMulSq] at hSum
    have hLin : ∑ i ∈ Finset.range I, 6 * lam ^ 2 * L ^ 2 * (i : ℝ) * S =
        3 * L ^ 2 * lam ^ 2 * (I : ℝ) * ((I : ℝ) - 1) * S := by
      rw [show (fun i : ℕ ↦ 6 * lam ^ 2 * L ^ 2 * (i : ℝ) * S) =
        fun i : ℕ ↦ (6 * lam ^ 2 * L ^ 2 * S) * (i : ℝ) from funext fun _ ↦ by ring,
        ← Finset.mul_sum, sum_range_cast_eq]
      ring
    linarith
  have hDenPos : 0 < 6 * L ^ 2 * (I : ℝ) ^ 3 := by positivity
  have hLamSq : 6 * L ^ 2 * lam ^ 2 * (I : ℝ) ^ 3 ≤ 1 := by
    have hSq := pow_le_pow_left₀ hlam hlam_le 2
    rw [div_pow, one_pow, Real.sq_sqrt hDenPos.le, le_div_iff₀ hDenPos] at hSq
    linarith
  have hCoeff : 3 * L ^ 2 * lam ^ 2 * (I : ℝ) * ((I : ℝ) - 1) ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_right hLamSq (by linarith : 0 ≤ 4 * ((I : ℝ) - 1))
    have : 4 * ((I : ℝ) - 1) ≤ (I : ℝ) ^ 2 := by nlinarith [sq_nonneg ((I : ℝ) - 2)]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    exact le_of_mul_le_mul_right (by linarith) (by positivity : (0 : ℝ) < (I : ℝ) ^ 2)
  have h78 : (7 / 8 : ℝ) * S ≤
      (lam ^ 2 * xi2 * ((I : ℝ) - 1) * (I : ℝ) * (2 * (I : ℝ) - 1)) / 3 +
      lam ^ 2 * sigmaD2 * ((I : ℝ) - 1) * (I : ℝ) * (2 * (I : ℝ) - 1) +
      ((I : ℝ) - 1) * (I : ℝ) * (2 * (I : ℝ) - 1) * lam ^ 2 *
        ∫ ω, ‖gradient (globalLoss F) (w ω)‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hCoeff hS0
    linarith
  have hProd := prod_I_cubed_le hI
  have hxi0 : 0 ≤ xi2 :=
    (integral_nonneg fun _ ↦ sq_nonneg _).trans (hVar 0 (Finset.mem_range.mpr hI))
  have hsig0 : 0 ≤ sigmaD2 :=
    (sq_nonneg _).trans (((hasBoundedGradHeterogeneity_iff _ _).mp hHet) k 0)
  have hMul78 := mul_le_mul_of_nonneg_left h78 (by norm_num : (0 : ℝ) ≤ 8 / 7)
  have hS1 : S ≤
      (8 / 21 : ℝ) * lam ^ 2 * xi2 * (((I : ℝ) - 1) * (I : ℝ) * (2 * (I : ℝ) - 1)) +
      (8 / 7 : ℝ) * lam ^ 2 * sigmaD2 * (((I : ℝ) - 1) * (I : ℝ) * (2 * (I : ℝ) - 1)) +
      (8 / 7 : ℝ) * ((I : ℝ) - 1) * (I : ℝ) * (2 * (I : ℝ) - 1) * lam ^ 2 *
        ∫ ω, ‖gradient (globalLoss F) (w ω)‖ ^ 2 := by
    linarith [hMul78,
      show (8 / 7 : ℝ) * ((7 / 8 : ℝ) * S) = S by ring,
      show (8 / 7 : ℝ) * ((lam ^ 2 * xi2 * ((I : ℝ) - 1) * (I : ℝ) * (2 * (I : ℝ) - 1)) / 3 +
          lam ^ 2 * sigmaD2 * ((I : ℝ) - 1) * (I : ℝ) * (2 * (I : ℝ) - 1) +
          ((I : ℝ) - 1) * (I : ℝ) * (2 * (I : ℝ) - 1) * lam ^ 2 *
            ∫ ω, ‖gradient (globalLoss F) (w ω)‖ ^ 2) =
        (8 / 21 : ℝ) * lam ^ 2 * xi2 * (((I : ℝ) - 1) * (I : ℝ) * (2 * (I : ℝ) - 1)) +
        (8 / 7 : ℝ) * lam ^ 2 * sigmaD2 * (((I : ℝ) - 1) * (I : ℝ) * (2 * (I : ℝ) - 1)) +
        (8 / 7 : ℝ) * ((I : ℝ) - 1) * (I : ℝ) * (2 * (I : ℝ) - 1) * lam ^ 2 *
          ∫ ω, ‖gradient (globalLoss F) (w ω)‖ ^ 2 by ring]
  have hXi1 := mul_le_mul_of_nonneg_left hProd (by positivity : 0 ≤ (8 / 21 : ℝ) * lam ^ 2 * xi2)
  have hSig1 := mul_le_mul_of_nonneg_left hProd
    (by positivity : 0 ≤ (8 / 7 : ℝ) * lam ^ 2 * sigmaD2)
  have hXi2 : (8 / 21 : ℝ) * lam ^ 2 * xi2 * (2 * (I : ℝ) ^ 3) ≤
      (4 * lam ^ 2 * xi2 * (I : ℝ) ^ 3) / 3 := by
    rw [show (8 / 21 : ℝ) * lam ^ 2 * xi2 * (2 * (I : ℝ) ^ 3) =
        (16 / 21 : ℝ) * (lam ^ 2 * xi2 * (I : ℝ) ^ 3) by ring,
      show (4 * lam ^ 2 * xi2 * (I : ℝ) ^ 3) / 3 =
        (4 / 3 : ℝ) * (lam ^ 2 * xi2 * (I : ℝ) ^ 3) by ring]
    linarith [show (0 : ℝ) ≤ lam ^ 2 * xi2 * (I : ℝ) ^ 3 by positivity]
  have hSig2 : (8 / 7 : ℝ) * lam ^ 2 * sigmaD2 * (2 * (I : ℝ) ^ 3) ≤
      4 * lam ^ 2 * sigmaD2 * (I : ℝ) ^ 3 := by
    rw [show (8 / 7 : ℝ) * lam ^ 2 * sigmaD2 * (2 * (I : ℝ) ^ 3) =
        (16 / 7 : ℝ) * (lam ^ 2 * sigmaD2 * (I : ℝ) ^ 3) by ring,
      show 4 * lam ^ 2 * sigmaD2 * (I : ℝ) ^ 3 =
        4 * (lam ^ 2 * sigmaD2 * (I : ℝ) ^ 3) by ring]
    linarith [show (0 : ℝ) ≤ lam ^ 2 * sigmaD2 * (I : ℝ) ^ 3 by positivity]
  change S ≤ _
  linarith

/-- Cumulative local parameter drift bound over `I` local SGD steps in terms of `I ^ 3`. -/
theorem lemma2_local_drift_sum_le
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {K N I : ℕ} (hI : 1 ≤ I) (k : Fin K)
    {F : Fin K → EuclideanSpace ℝ (Fin N) → ℝ} {L lam sigmaD2 xi2 : ℝ}
    (hL : 0 < L) (hlam : 0 ≤ lam) (hlam_le : lam ≤ 1 / Real.sqrt (6 * L ^ 2 * (I : ℝ) ^ 3))
    (hSmooth : ∀ j : Fin K, IsLSmooth (F j) L) (hHet : HasBoundedGradHeterogeneity F sigmaD2)
    {w : Ω → EuclideanSpace ℝ (Fin N)}
    {g : Ω → Fin K → ℕ → EuclideanSpace ℝ (Fin N)}
    (hw_int : Integrable w) (hw_sq : Integrable (fun ω ↦ ‖w ω‖ ^ 2))
    (hg_int : ∀ i ∈ Finset.range I, Integrable (fun ω ↦ g ω k i))
    (hg_sq : ∀ i ∈ Finset.range I, Integrable (fun ω ↦ ‖g ω k i‖ ^ 2))
    (hVar : ∀ i ∈ Finset.range I,
      ∫ ω, ‖g ω k i - gradient (F k) (localIterate (w ω) (g ω k) lam i)‖ ^ 2 ≤ xi2) :
    ∑ i ∈ Finset.range I, ∫ ω, ‖w ω - localIterate (w ω) (g ω k) lam i‖ ^ 2 ≤
      (4 * lam ^ 2 * xi2 * (I : ℝ) ^ 3) / 3 +
      4 * lam ^ 2 * sigmaD2 * (I : ℝ) ^ 3 +
      4 * lam ^ 2 * (I : ℝ) ^ 3 * ∫ ω, ‖gradient (globalLoss F) (w ω)‖ ^ 2 := by
  have hRef := lemma2_local_drift_sum_le_refined hI k hL hlam hlam_le hSmooth hHet
    hw_int hw_sq hg_int hg_sq hVar
  have hG0 : 0 ≤ lam ^ 2 * ∫ ω, ‖gradient (globalLoss F) (w ω)‖ ^ 2 :=
    mul_nonneg (sq_nonneg lam) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hPoly : (8 / 7 : ℝ) * ((I : ℝ) - 1) * (I : ℝ) * (2 * (I : ℝ) - 1) ≤ 4 * (I : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_left (prod_I_cubed_le hI) (by norm_num : (0 : ℝ) ≤ 8 / 7)
    have : 0 ≤ (I : ℝ) ^ 3 := by positivity
    linarith
  have := mul_le_mul_of_nonneg_right hPoly hG0
  linarith

end DriftLemmas

end Papers.arxiv_2607_16983
