module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobrick, "Individual and Uniform
   Eventual Positivity of Self-Adjoint Semigroups", arXiv:2609.00425,
   https://arxiv.org/abs/2609.00425. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.HalfLineVolterra
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.Analysis.CompletelyMonotone.Basic
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Laplace
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Reciprocal
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Uniqueness

/-!
# Scalar Convolution Estimate and Volterra Resolvent

This module formalizes Appendix A (the scalar convolution estimate and Volterra resolvent equation)
of Alexander Dobrick, *Individual and Uniform Eventual Positivity of Self-Adjoint Semigroups*
(`arXiv:2609.00425`), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_00425.conv`, `Papers.arxiv_2609_00425.convPow`,
  `Papers.arxiv_2609_00425.laplaceTransform`: half-line convolution, iterated convolution powers,
  and the real Laplace transform.
- `Papers.arxiv_2609_00425.kappa`, `Papers.arxiv_2609_00425.kernelFun`,
  `Papers.arxiv_2609_00425.convResolvent`: the completely monotone kernel $k$ associated with
  frequencies $(d_j)_{j \in \mathbb{N}_0}$ and weights $(\pi_j)_{j \in \mathbb{N}_0}$, together
  with its Neumann convolution resolvent $\rho = \sum_{m=1}^\infty k^{\ast m}$.
- `Papers.arxiv_2609_00425.lemma_convolution`: continuity, complete monotonicity / antitonicity,
  and uniform boundedness $0 \le \rho(t) \le k(0)$ on $[0, \infty)$.
- `Papers.arxiv_2609_00425.proposition_volterra_resolvent` and
  `Papers.arxiv_2609_00425.volterra_resolvent_unique_everywhere`: existence and uniqueness of the
  locally integrable solution $y = f + \rho \ast f$ to the Volterra equation $y = f + k \ast y$.

## Source correspondence

Formalizes Appendix A of `final.tex` (lines 624–748), covering the
half-line convolution definitions, the scalar convolution bound for exponential-mixture kernels, and
the Volterra resolvent proposition.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_00425

/-! ### 1. Half-Line Convolution, Powers, and Laplace Transform -/

section Convolution

/-- Half-line convolution $(f \ast g)(t) = \int_0^t f(t - s) g(s)\,ds$. -/
def conv (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, f (t - s) * g s

/-- Function-level unfolding of `conv`. -/
theorem conv_def (f g : ℝ → ℝ) :
    conv f g = fun t ↦ ∫ s in (0 : ℝ)..t, f (t - s) * g s :=
  rfl

/-- Pointwise evaluation of `conv`. -/
@[simp, grind =]
theorem conv_apply (f g : ℝ → ℝ) (t : ℝ) :
    conv f g t = ∫ s in (0 : ℝ)..t, f (t - s) * g s :=
  rfl

/-- At $t = 0$, the half-line convolution vanishes. -/
theorem conv_zero (f g : ℝ → ℝ) : conv f g 0 = 0 := by
  simp [conv_apply]

/-- For $t \ge 0$, `conv f g t` coincides with `MeasureTheory.halfLineConv f g t`. -/
theorem conv_eq_halfLineConv (f g : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    conv f g t = halfLineConv f g t := by
  rw [halfLineConv_comm, halfLineConv_eq_intervalIntegral g f ht, conv_apply]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  ring

/-- Commutativity of `conv` for $t \ge 0$. -/
theorem conv_comm (f g : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) : conv f g t = conv g f t := by
  rw [conv_eq_halfLineConv f g ht, conv_eq_halfLineConv g f ht, halfLineConv_comm]

/-- Nonnegativity of `conv` on $[0, \infty)$ for functions nonnegative on $[0, \infty)$. -/
theorem conv_nonneg {f g : ℝ → ℝ} (hf : ∀ s ≥ 0, 0 ≤ f s) (hg : ∀ s ≥ 0, 0 ≤ g s)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ conv f g t := by
  rw [conv_eq_halfLineConv f g ht]
  exact halfLineConv_nonneg hf hg t

/-- `conv` on $[0, \infty)$ depends only on values on $[0, \infty)$. -/
theorem conv_congr {f₁ f₂ g₁ g₂ : ℝ → ℝ} (hf : EqOn f₁ f₂ (Ici 0))
    (hg : EqOn g₁ g₂ (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    conv f₁ g₁ t = conv f₂ g₂ t := by
  rw [conv_eq_halfLineConv f₁ g₁ ht, conv_eq_halfLineConv f₂ g₂ ht]
  exact halfLineConv_congr hf hg t

/-- Left scalar homogeneity of `conv`. -/
theorem conv_const_mul (c : ℝ) (f g : ℝ → ℝ) (t : ℝ) :
    conv (fun s ↦ c * f s) g t = c * conv f g t := by
  simp only [conv_apply, mul_assoc, intervalIntegral.integral_const_mul]

/-- Right scalar homogeneity of `conv`. -/
theorem conv_mul_const (c : ℝ) (f g : ℝ → ℝ) (t : ℝ) :
    conv f (fun s ↦ c * g s) t = c * conv f g t := by
  simp only [conv_apply]
  have h : (fun s ↦ f (t - s) * (c * g s)) = fun s ↦ c * (f (t - s) * g s) := by
    ext s; ring
  rw [h, intervalIntegral.integral_const_mul]

/-- Left additivity of `conv` when both integrands are interval integrable on $0..t$. -/
theorem conv_add_left {f₁ f₂ g : ℝ → ℝ} {t : ℝ}
    (h₁ : IntervalIntegrable (fun s ↦ f₁ (t - s) * g s) volume 0 t)
    (h₂ : IntervalIntegrable (fun s ↦ f₂ (t - s) * g s) volume 0 t) :
    conv (f₁ + f₂) g t = conv f₁ g t + conv f₂ g t := by
  simp only [conv_apply, Pi.add_apply, add_mul]
  exact intervalIntegral.integral_add h₁ h₂

/-- Right additivity of `conv` when both integrands are interval integrable on $0..t$. -/
theorem conv_add_right {f g₁ g₂ : ℝ → ℝ} {t : ℝ}
    (h₁ : IntervalIntegrable (fun s ↦ f (t - s) * g₁ s) volume 0 t)
    (h₂ : IntervalIntegrable (fun s ↦ f (t - s) * g₂ s) volume 0 t) :
    conv f (g₁ + g₂) t = conv f g₁ t + conv f g₂ t := by
  simp only [conv_apply, Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add h₁ h₂

/-- Auxiliary $n$-fold convolution power ($n = 0$ corresponds to $f^{\ast 1}$). -/
def convPowNat (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n + 1 => conv f (convPowNat f n)

/-- Iterated half-line convolution powers $f^{\ast m}$ for $m \in \mathbb{N}_+$. -/
def convPow (f : ℝ → ℝ) (m : ℕ+) (t : ℝ) : ℝ :=
  convPowNat f ((m : ℕ) - 1) t

/-- Definitional unfolding of `convPow`. -/
theorem convPow_def (f : ℝ → ℝ) (m : ℕ+) :
    convPow f m = fun t ↦ convPowNat f ((m : ℕ) - 1) t :=
  rfl

/-- Base case $f^{\ast 1} = f$. -/
@[simp, grind =]
theorem convPow_one (f : ℝ → ℝ) (t : ℝ) : convPow f 1 t = f t :=
  rfl

/-- Recursive step $f^{\ast (m + 1)} = f \ast f^{\ast m}$. -/
@[simp, grind =]
theorem convPow_succ (f : ℝ → ℝ) (m : ℕ+) (t : ℝ) :
    convPow f (m + 1) t = conv f (convPow f m) t := by
  have hm : ((m + 1 : ℕ+) : ℕ) - 1 = ((m : ℕ) - 1) + 1 := by
    have hpos : 0 < (m : ℕ) := m.pos
    rw [PNat.add_coe, PNat.one_coe]
    omega
  change convPowNat f (((m + 1 : ℕ+) : ℕ) - 1) t =
    conv f (fun s ↦ convPowNat f ((m : ℕ) - 1) s) t
  rw [hm, convPowNat]

private lemma convPowNat_nonneg {f : ℝ → ℝ} (hf : ∀ s ≥ 0, 0 ≤ f s) :
    ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → 0 ≤ convPowNat f n t
  | 0, _, ht => hf _ ht
  | n + 1, _, ht => conv_nonneg hf (fun _ hs ↦ convPowNat_nonneg hf n hs) ht

/-- Nonnegativity of `convPow` on $[0, \infty)$ for functions nonnegative on $[0, \infty)$. -/
theorem convPow_nonneg {f : ℝ → ℝ} (hf : ∀ s ≥ 0, 0 ≤ f s)
    (m : ℕ+) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ convPow f m t :=
  convPowNat_nonneg hf ((m : ℕ) - 1) ht

/-- Continuity of half-line convolution on $[0, \infty)$ for functions continuous on $[0, \infty)$.
-/
theorem conv_continuousOn_Ici {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0)) :
    ContinuousOn (conv f g) (Ici 0) := by
  let f₀ : ℝ → ℝ := fun u ↦ f (max 0 u)
  let g₀ : ℝ → ℝ := fun u ↦ g (max 0 u)
  have hf₀ : Continuous f₀ :=
    hf.comp_continuous (continuous_const.max continuous_id) fun _ ↦ mem_Ici.mpr (le_max_left _ _)
  have hg₀ : Continuous g₀ :=
    hg.comp_continuous (continuous_const.max continuous_id) fun _ ↦ mem_Ici.mpr (le_max_left _ _)
  have hcont₀ : Continuous (fun t : ℝ ↦ ∫ u in (0 : ℝ)..1, f₀ (t - t * u) * g₀ (t * u)) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t u ↦ f₀ (t - t * u) * g₀ (t * u)) ?_ 0 1
    exact (hf₀.comp (continuous_fst.sub (continuous_fst.mul continuous_snd))).mul
      (hg₀.comp (continuous_fst.mul continuous_snd))
  have hmul : Continuous (fun t : ℝ ↦ t * ∫ u in (0 : ℝ)..1, f₀ (t - t * u) * g₀ (t * u)) :=
    continuous_id.mul hcont₀
  refine hmul.continuousOn.congr fun t ht ↦ ?_
  have ht0 : 0 ≤ t := mem_Ici.mp ht
  have heq : conv f g t = ∫ s in (0 : ℝ)..t, f₀ (t - s) * g₀ s := by
    rw [conv_apply]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht0] at hs
    simp [f₀, g₀, max_eq_right (sub_nonneg.mpr hs.2), max_eq_right hs.1]
  rw [heq]
  rcases ht0.eq_or_lt with rfl | htpos
  · simp
  · have hsub : t * ∫ u in (0 : ℝ)..1, f₀ (t - t * u) * g₀ (t * u) =
        ∫ s in (0 : ℝ)..t, f₀ (t - s) * g₀ s := by
      have h := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
        (f := fun s ↦ f₀ (t - s) * g₀ s) t
      simpa using h
    exact hsub.symm

private lemma convPowNat_continuousOn_Ici {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    ∀ n : ℕ, ContinuousOn (convPowNat f n) (Ici 0)
  | 0 => hf
  | n + 1 => conv_continuousOn_Ici hf (convPowNat_continuousOn_Ici hf n)

/-- Continuity of `convPow` on $[0, \infty)$ for functions continuous on $[0, \infty)$. -/
theorem convPow_continuousOn_Ici {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (m : ℕ+) :
    ContinuousOn (convPow f m) (Ici 0) :=
  convPowNat_continuousOn_Ici hf ((m : ℕ) - 1)

private lemma integrable_prod_ite_mul {K : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {S : Set ℝ}
    (hK_meas : Measurable (Function.uncurry K)) {M : ℝ} (hK_le : ∀ t s, s ≤ t → ‖K t s‖ ≤ M)
    (hh : IntegrableOn h S volume) (h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) S volume) :
    Integrable (fun p : ℝ × ℝ ↦ (if p.2 ≤ p.1 then K p.1 p.2 else 0) * h p.2)
      ((volume.restrict S).prod (volume.restrict S)) := by
  have hbase : Integrable (fun p : ℝ × ℝ ↦ h p.2)
      ((volume.restrict S).prod (volume.restrict S)) := by
    simpa only [one_mul] using h1.mul_prod hh
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ (if p.2 ≤ p.1 then K p.1 p.2 else 0) * h p.2)
      ((volume.restrict S).prod (volume.restrict S)) :=
    ((Measurable.ite (measurableSet_le measurable_snd measurable_fst) hK_meas
      measurable_const).aestronglyMeasurable).mul hbase.aestronglyMeasurable
  refine (hbase.norm.const_mul (max M 0)).mono' hm (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  by_cases hp : p.2 ≤ p.1
  · simp only [hp, ↓reduceIte]; exact (hK_le p.1 p.2 hp).trans (le_max_left _ _)
  · simp [hp]

private lemma integrableOn_conv_Icc_of_continuousOn {g f : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) {T : ℝ} (hT : 0 ≤ T) (hf : IntegrableOn f (Icc 0 T) volume) :
    IntegrableOn (conv g f) (Icc 0 T) volume := by
  let clamp : ℝ → ℝ := fun u ↦ min T (max 0 u)
  have hcm : ∀ u, clamp u ∈ Icc 0 T := fun u ↦ ⟨le_min hT (le_max_left 0 u), min_le_left T _⟩
  let g₁ : ℝ → ℝ := fun u ↦ g (clamp u)
  have hg₁_cont : Continuous g₁ := hg.comp_continuous
    (continuous_const.min (continuous_const.max continuous_id)) fun u ↦ mem_Ici.mpr (hcm u).1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.mono Icc_subset_Ici_self)
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  let Φ : ℝ → ℝ → ℝ := fun t s ↦ (if s ≤ t then g₁ (t - s) else 0) * f s
  have hΦ_int : Integrable (Function.uncurry Φ) (μ.prod μ) :=
    integrable_prod_ite_mul (K := fun t s ↦ g₁ (t - s)) (M := M)
      (hg₁_cont.measurable.comp (measurable_fst.sub measurable_snd)) (fun t s _ ↦ hM _ (hcm _))
      hf (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hprod : IntegrableOn (fun t ↦ ∫ s, Φ t s ∂μ) (Icc 0 T) volume :=
    hΦ_int.integral_prod_left
  refine hprod.congr_fun (fun t ht ↦ ?_) measurableSet_Icc
  have hsub : Icc 0 t ⊆ Icc 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
  rw [conv_apply, intervalIntegral.integral_of_le ht.1, Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← Measure.restrict_restrict_of_subset hsub, ← integral_indicator measurableSet_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
  by_cases hst : s ≤ t
  · have hc : clamp (t - s) = t - s := by
      simp [clamp, max_eq_right (sub_nonneg.mpr hst),
        min_eq_right (by linarith [hs.1, ht.2] : t - s ≤ T)]
    have hm : s ∈ Icc 0 t := ⟨hs.1, hst⟩
    simp [Φ, hst, Set.indicator_of_mem hm, g₁, hc]
  · simp [Φ, hst]

/-- If $g$ is continuous on $[0, \infty)$ and $f \in L^1_{\mathrm{loc}}([0, \infty))$, then
$g \ast f$ is locally integrable on $[0, \infty)$. -/
theorem locallyIntegrableOn_conv_of_continuousOn {g f : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (hf : LocallyIntegrableOn f (Ici 0) volume) :
    LocallyIntegrableOn (conv g f) (Ici 0) volume := by
  intro t ht
  have ht0 : 0 ≤ t := mem_Ici.mp ht
  have hfIcc : IntegrableOn f (Icc 0 (t + 1)) volume :=
    (hf.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc
  refine ⟨Icc 0 (t + 1), ?_, integrableOn_conv_Icc_of_continuousOn hg (by linarith) hfIcc⟩
  exact mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, mem_Iio.mpr (by linarith),
    fun s hs ↦ ⟨mem_Ici.mp hs.2, (mem_Iio.mp hs.1).le⟩⟩

/-- Associativity $(k \ast g) \ast f = k \ast (g \ast f)$ on $[0, \infty)$ when $k, g$ are
continuous on $[0, \infty)$ and $f \in L^1_{\mathrm{loc}}([0, \infty))$. -/
theorem conv_assoc_of_continuousOn {k g f : ℝ → ℝ}
    (hk : ContinuousOn k (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hf : LocallyIntegrableOn f (Ici 0) volume) {t : ℝ} (ht : 0 ≤ t) :
    conv (conv k g) f t = conv k (conv g f) t := by
  have hfIcc : IntegrableOn f (Icc 0 t) volume :=
    (hf.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc
  let clamp : ℝ → ℝ := fun u ↦ min t (max 0 u)
  have hcm : ∀ u, clamp u ∈ Icc 0 t := fun u ↦ ⟨le_min ht (le_max_left 0 u), min_le_left t _⟩
  let k₁ : ℝ → ℝ := fun u ↦ k (clamp u)
  let g₁ : ℝ → ℝ := fun u ↦ g (clamp u)
  have hk₁_cont : Continuous k₁ := hk.comp_continuous
    (continuous_const.min (continuous_const.max continuous_id)) fun u ↦ mem_Ici.mpr (hcm u).1
  have hg₁_cont : Continuous g₁ := hg.comp_continuous
    (continuous_const.min (continuous_const.max continuous_id)) fun u ↦ mem_Ici.mpr (hcm u).1
  obtain ⟨Mk, hMk⟩ := isCompact_Icc.exists_bound_of_continuousOn (hk.mono Icc_subset_Ici_self)
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.mono Icc_subset_Ici_self)
  let μ : Measure ℝ := volume.restrict (Icc 0 t)
  let Ψ : ℝ → ℝ → ℝ := fun s u ↦ (if u ≤ s then k₁ (t - s) * g₁ (s - u) else 0) * f u
  have hΨ_int : Integrable (Function.uncurry Ψ) (μ.prod μ) :=
    integrable_prod_ite_mul (K := fun s u ↦ k₁ (t - s) * g₁ (s - u)) (M := max Mk 0 * max Mg 0)
      ((hk₁_cont.measurable.comp (measurable_const.sub measurable_fst)).mul
        (hg₁_cont.measurable.comp (measurable_fst.sub measurable_snd)))
      (fun s u _ ↦ by
        rw [norm_mul]
        exact mul_le_mul ((hMk _ (hcm _)).trans (le_max_left _ _))
          ((hMg _ (hcm _)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
      hfIcc (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hLHS : ∫ s, ∫ u, Ψ s u ∂μ ∂μ = conv k (conv g f) t := by
    rw [conv_apply, intervalIntegral.integral_of_le ht, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    have hk_eq : k₁ (t - s) = k (t - s) := by
      simp [k₁, clamp, max_eq_right (sub_nonneg.mpr hs.2),
        min_eq_right (by linarith [hs.1] : t - s ≤ t)]
    have hsub : Icc 0 s ⊆ Icc 0 t := fun u hu ↦ ⟨hu.1, hu.2.trans hs.2⟩
    conv_rhs =>
      rw [conv_apply, intervalIntegral.integral_of_le hs.1,
        Measure.restrict_congr_set Ioc_ae_eq_Icc, ← Measure.restrict_restrict_of_subset hsub,
        ← integral_indicator measurableSet_Icc, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
    by_cases hus : u ≤ s
    · have hg_eq : g₁ (s - u) = g (s - u) := by
        simp [g₁, clamp, max_eq_right (sub_nonneg.mpr hus),
          min_eq_right (by linarith [hu.1, hs.2] : s - u ≤ t)]
      have hm : u ∈ Icc 0 s := ⟨hu.1, hus⟩
      simp only [Ψ, hus, ↓reduceIte, hk_eq, hg_eq, Set.indicator_of_mem hm]; ring
    · simp [Ψ, hus]
  have hRHS : ∫ u, ∫ s, Ψ s u ∂μ ∂μ = conv (conv k g) f t := by
    rw [conv_apply, intervalIntegral.integral_of_le ht, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
    have hinner : ∫ s in Icc 0 t, Ψ s u = (∫ s in Icc u t, k (t - s) * g (s - u)) * f u := by
      have hsub : Icc u t ⊆ Icc 0 t := fun s hs ↦ ⟨hu.1.trans hs.1, hs.2⟩
      conv_rhs =>
        rw [← integral_mul_const, ← Measure.restrict_restrict_of_subset hsub,
          ← integral_indicator measurableSet_Icc]
      refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
      by_cases hus : u ≤ s
      · have hk_eq : k₁ (t - s) = k (t - s) := by
          simp [k₁, clamp, max_eq_right (sub_nonneg.mpr hs.2),
            min_eq_right (by linarith [hs.1] : t - s ≤ t)]
        have hg_eq : g₁ (s - u) = g (s - u) := by
          simp [g₁, clamp, max_eq_right (sub_nonneg.mpr hus),
            min_eq_right (by linarith [hs.2, hu.1] : s - u ≤ t)]
        have hm : s ∈ Icc u t := ⟨hus, hs.2⟩
        simp [Ψ, hus, hk_eq, hg_eq, Set.indicator_of_mem hm]
      · simp [Ψ, hus]
    have hshift : ∫ s in Icc u t, k (t - s) * g (s - u) = conv k g (t - u) := by
      conv_lhs =>
        rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hu.2]
      rw [conv_apply]
      have hcomp := intervalIntegral.integral_comp_add_right
        (fun s ↦ k (t - s) * g (s - u)) u (a := 0) (b := t - u)
      simp only [zero_add, sub_add_cancel] at hcomp
      rw [← hcomp]
      exact intervalIntegral.integral_congr fun v _ ↦ by ring_nf
    rw [hinner, hshift]
  rw [← hLHS, integral_integral_swap hΨ_int, hRHS]

/-- Real Laplace transform $\widehat{f}(\lambda) = \int_0^\infty e^{-\lambda t} f(t)\,dt$. -/
def laplaceTransform (f : ℝ → ℝ) (lam : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * f t

/-- Function-level unfolding of `laplaceTransform`. -/
theorem laplaceTransform_def (f : ℝ → ℝ) :
    laplaceTransform f = fun lam ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * f t :=
  rfl

/-- Pointwise evaluation of `laplaceTransform`. -/
@[simp, grind =]
theorem laplaceTransform_apply (f : ℝ → ℝ) (lam : ℝ) :
    laplaceTransform f lam = ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * f t :=
  rfl

/-- Multiplicativity of the Laplace transform under half-line convolution for nonnegative
measurable functions with convergent Laplace integrals. -/
theorem laplaceTransform_conv {f g : ℝ → ℝ} {lam : ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) (hg_nn : ∀ t ≥ 0, 0 ≤ g t)
    (hf_int : IntegrableOn (fun t ↦ Real.exp (-lam * t) * f t) (Ioi 0))
    (hg_int : IntegrableOn (fun t ↦ Real.exp (-lam * t) * g t) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-lam * t) * conv f g t) (Ioi 0) ∧
      laplaceTransform (conv f g) lam = laplaceTransform f lam * laplaceTransform g lam := by
  let F : ℝ → ℝ := fun t ↦ Real.exp (-lam * t) * f t
  let G : ℝ → ℝ := fun t ↦ Real.exp (-lam * t) * g t
  have hF_meas : Measurable F := by fun_prop
  have hG_meas : Measurable G := by fun_prop
  have hF_nn : ∀ t ≥ 0, 0 ≤ F t := fun t ht ↦ mul_nonneg (Real.exp_pos _).le (hf_nn t ht)
  have hG_nn : ∀ t ≥ 0, 0 ≤ G t := fun t ht ↦ mul_nonneg (Real.exp_pos _).le (hg_nn t ht)
  have hF_int : IntegrableOn F (Ici 0) := hf_int.congr_set_ae Ioi_ae_eq_Ici.symm
  have hG_int : IntegrableOn G (Ici 0) := hg_int.congr_set_ae Ioi_ae_eq_Ici.symm
  have hconv_eq : EqOn (fun t ↦ Real.exp (-lam * t) * conv f g t) (halfLineConv F G) (Ici 0) := by
    intro t ht
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    dsimp only
    rw [conv_apply, ← intervalIntegral.integral_const_mul, ← halfLineConv_comm,
      halfLineConv_eq_intervalIntegral G F ht0]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hexp : Real.exp (-lam * t) = Real.exp (-lam * (t - s)) * Real.exp (-lam * s) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [F, G]
    rw [hexp]; ring
  have h_int_Ici : IntegrableOn (fun t ↦ Real.exp (-lam * t) * conv f g t) (Ici 0) :=
    (integrableOn_halfLineConv_Ici hF_meas hG_meas hF_nn hG_nn hF_int hG_int).congr_fun
      (fun t ht ↦ (hconv_eq ht).symm) measurableSet_Ici
  refine ⟨h_int_Ici.congr_set_ae Ioi_ae_eq_Ici, ?_⟩
  rw [laplaceTransform_apply, Measure.restrict_congr_set Ioi_ae_eq_Ici,
    setIntegral_congr_fun measurableSet_Ici hconv_eq,
    setIntegral_Ici_halfLineConv hF_meas hG_meas hF_nn hG_nn hF_int hG_int,
    laplaceTransform_apply, laplaceTransform_apply,
    Measure.restrict_congr_set Ioi_ae_eq_Ici]

private lemma measurable_indicator_Ici_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) : Measurable ((Ici 0).indicator f) := by
  have hg : Continuous (fun t : ℝ ↦ f (max 0 t)) :=
    hf.comp_continuous (continuous_const.max continuous_id) fun _ ↦ mem_Ici.mpr (le_max_left _ _)
  have heq : (Ici (0 : ℝ)).indicator f = (Ici (0 : ℝ)).indicator (fun t ↦ f (max 0 t)) := by
    ext t; by_cases ht : 0 ≤ t <;> simp [ht, mem_Ici]
  rw [heq]; exact hg.measurable.indicator measurableSet_Ici

private lemma laplaceTransform_conv_of_continuousOn {f g : ℝ → ℝ} {lam : ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hg_cont : ContinuousOn g (Ici 0))
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) (hg_nn : ∀ t ≥ 0, 0 ≤ g t)
    (hf_int : IntegrableOn (fun t ↦ Real.exp (-lam * t) * f t) (Ioi 0))
    (hg_int : IntegrableOn (fun t ↦ Real.exp (-lam * t) * g t) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-lam * t) * conv f g t) (Ioi 0) ∧
      laplaceTransform (conv f g) lam = laplaceTransform f lam * laplaceTransform g lam := by
  let f₀ : ℝ → ℝ := (Ici 0).indicator f
  let g₀ : ℝ → ℝ := (Ici 0).indicator g
  have hf₀_int : IntegrableOn (fun t ↦ Real.exp (-lam * t) * f₀ t) (Ioi 0) :=
    hf_int.congr_fun (fun t ht ↦ by simp [f₀, Set.indicator_of_mem (Ioi_subset_Ici_self ht)])
      measurableSet_Ioi
  have hg₀_int : IntegrableOn (fun t ↦ Real.exp (-lam * t) * g₀ t) (Ioi 0) :=
    hg_int.congr_fun (fun t ht ↦ by simp [g₀, Set.indicator_of_mem (Ioi_subset_Ici_self ht)])
      measurableSet_Ioi
  obtain ⟨hint, heq⟩ := laplaceTransform_conv (measurable_indicator_Ici_of_continuousOn hf_cont)
    (measurable_indicator_Ici_of_continuousOn hg_cont)
    (fun t ht ↦ by simpa [f₀, Set.indicator_of_mem (mem_Ici.mpr ht)] using hf_nn t ht)
    (fun t ht ↦ by simpa [g₀, Set.indicator_of_mem (mem_Ici.mpr ht)] using hg_nn t ht)
    hf₀_int hg₀_int
  have hconv_eq : EqOn (conv f₀ g₀) (conv f g) (Ioi 0) := fun t ht ↦
    conv_congr (fun _ hs ↦ Set.indicator_of_mem hs f)
      (fun _ hs ↦ Set.indicator_of_mem hs g) (le_of_lt ht)
  refine ⟨hint.congr_fun (fun t ht ↦ by dsimp only; rw [hconv_eq ht]) measurableSet_Ioi, ?_⟩
  have hL : laplaceTransform (conv f g) lam = laplaceTransform (conv f₀ g₀) lam := by
    rw [laplaceTransform_apply, laplaceTransform_apply]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hconv_eq ht]
  have hfL : laplaceTransform f₀ lam = laplaceTransform f lam := by
    rw [laplaceTransform_apply, laplaceTransform_apply]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      simp [f₀, Set.indicator_of_mem (Ioi_subset_Ici_self ht)]
  have hgL : laplaceTransform g₀ lam = laplaceTransform g lam := by
    rw [laplaceTransform_apply, laplaceTransform_apply]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      simp [g₀, Set.indicator_of_mem (Ioi_subset_Ici_self ht)]
  rw [hL, heq, hfL, hgL]

private lemma laplaceTransform_convPowNat_of_continuousOn {f : ℝ → ℝ} {lam : ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_nn : ∀ t ≥ 0, 0 ≤ f t)
    (hf_int : IntegrableOn (fun t ↦ Real.exp (-lam * t) * f t) (Ioi 0)) :
    ∀ n : ℕ, IntegrableOn (fun t ↦ Real.exp (-lam * t) * convPowNat f n t) (Ioi 0) ∧
      laplaceTransform (convPowNat f n) lam = (laplaceTransform f lam) ^ (n + 1)
  | 0 => ⟨hf_int, by simp [convPowNat]⟩
  | n + 1 => by
    obtain ⟨hn_int, hn_eq⟩ := laplaceTransform_convPowNat_of_continuousOn hf_cont hf_nn hf_int n
    obtain ⟨h_int, h_eq⟩ := laplaceTransform_conv_of_continuousOn hf_cont
      (convPowNat_continuousOn_Ici hf_cont n) hf_nn (fun _ hs ↦ convPowNat_nonneg hf_nn n hs)
      hf_int hn_int
    refine ⟨h_int, ?_⟩
    change laplaceTransform (conv f (convPowNat f n)) lam = _
    rw [h_eq, hn_eq, ← pow_succ']

/-- Multiplicativity of the Laplace transform for convolution powers of continuous nonnegative
functions on $[0, \infty)$. -/
theorem laplaceTransform_convPow {f : ℝ → ℝ} {lam : ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_nn : ∀ t ≥ 0, 0 ≤ f t)
    (hf_int : IntegrableOn (fun t ↦ Real.exp (-lam * t) * f t) (Ioi 0)) (m : ℕ+) :
    IntegrableOn (fun t ↦ Real.exp (-lam * t) * convPow f m t) (Ioi 0) ∧
      laplaceTransform (convPow f m) lam = (laplaceTransform f lam) ^ (m : ℕ) := by
  have h := laplaceTransform_convPowNat_of_continuousOn hf_cont hf_nn hf_int ((m : ℕ) - 1)
  have hm : ((m : ℕ) - 1) + 1 = (m : ℕ) := Nat.sub_add_cancel m.pos
  rw [hm] at h; exact h

end Convolution

/-! ### 2. Exponential-Mixture Kernel and Scalar Convolution Estimate -/

section KernelAndResolvent

/-- Normalization constant $\kappa = \sum_{j=0}^\infty d_j \pi_j$ for the kernel. -/
def kappa (d π : ℕ → ℝ) : ℝ :=
  ∑' j : ℕ, d j * π j

/-- Definitional unfolding of `kappa`. -/
theorem kappa_def (d π : ℕ → ℝ) : kappa d π = ∑' j : ℕ, d j * π j :=
  rfl

/-- Under $d_j \ge 1$, $\pi_j > 0$, $\sum \pi_j = 1$, we have $1 \le \kappa$. -/
theorem one_le_kappa {d π : ℕ → ℝ} (hd : ∀ j, 1 ≤ d j) (hπ_pos : ∀ j, 0 < π j)
    (hπ_sum : HasSum π 1) (hdπ_sum : Summable (fun j ↦ d j * π j)) :
    1 ≤ kappa d π := by
  rw [kappa_def, ← hπ_sum.tsum_eq]
  exact hπ_sum.summable.tsum_le_tsum
    (fun j ↦ le_mul_of_one_le_left (hπ_pos j).le (hd j)) hdπ_sum

/-- Strict positivity $0 < \kappa$. -/
theorem kappa_pos {d π : ℕ → ℝ} (hd : ∀ j, 1 ≤ d j) (hπ_pos : ∀ j, 0 < π j)
    (hπ_sum : HasSum π 1) (hdπ_sum : Summable (fun j ↦ d j * π j)) :
    0 < kappa d π :=
  lt_of_lt_of_le zero_lt_one (one_le_kappa hd hπ_pos hπ_sum hdπ_sum)

/-- The exponential-mixture kernel $k(t) = \kappa^{-1} \sum_{j=0}^\infty d_j^2 \pi_j e^{-d_j t}$
for $t \ge 0$ (extended by $0$ on $(-\infty, 0)$). -/
def kernelFun (d π : ℕ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then (∑' j : ℕ, (d j) ^ 2 * π j * Real.exp (-d j * t)) / kappa d π else 0

/-- Definitional unfolding of `kernelFun`. -/
theorem kernelFun_def (d π : ℕ → ℝ) :
    kernelFun d π =
      fun t ↦ if 0 ≤ t then (∑' j : ℕ, (d j) ^ 2 * π j * Real.exp (-d j * t)) / kappa d π else 0 :=
  rfl

/-- Evaluation of `kernelFun` on $[0, \infty)$. -/
@[simp]
theorem kernelFun_apply_nonneg (d π : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    kernelFun d π t = (∑' j : ℕ, (d j) ^ 2 * π j * Real.exp (-d j * t)) / kappa d π := by
  simp [kernelFun, ht]

/-- Evaluation of `kernelFun` on $(-\infty, 0)$. -/
@[simp]
theorem kernelFun_apply_neg (d π : ℕ → ℝ) {t : ℝ} (ht : t < 0) : kernelFun d π t = 0 := by
  simp [kernelFun, not_le.mpr ht]

/-- Pointwise summability of the series defining `kernelFun` for $t \ge 0$. -/
theorem summable_kernelFun_series {d π : ℕ → ℝ} (hd : ∀ j, 1 ≤ d j) (hπ_pos : ∀ j, 0 < π j)
    (hd2π_sum : Summable (fun j ↦ (d j) ^ 2 * π j)) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun j : ℕ ↦ (d j) ^ 2 * π j * Real.exp (-d j * t)) :=
  hd2π_sum.of_nonneg_of_le (fun j ↦ by positivity [hπ_pos j]) fun j ↦
    mul_le_of_le_one_right (by positivity [hπ_pos j])
      (Real.exp_le_one_iff.mpr (by nlinarith [hd j]))

/-- Nonnegativity of `kernelFun` everywhere on $\mathbb{R}$. -/
theorem kernelFun_nonneg {d π : ℕ → ℝ} (hd : ∀ j, 1 ≤ d j) (hπ_pos : ∀ j, 0 < π j)
    (hπ_sum : HasSum π 1) (hdπ_sum : Summable (fun j ↦ d j * π j)) (t : ℝ) :
    0 ≤ kernelFun d π t := by
  by_cases ht : 0 ≤ t
  · rw [kernelFun_apply_nonneg d π ht]
    exact div_nonneg (tsum_nonneg fun j ↦ by positivity [hπ_pos j])
      (kappa_pos hd hπ_pos hπ_sum hdπ_sum).le
  · rw [kernelFun_apply_neg d π (not_le.mp ht)]

/-- Continuity of `kernelFun` on $[0, \infty)$. -/
theorem kernelFun_continuousOn_Ici {d π : ℕ → ℝ} (hd : ∀ j, 1 ≤ d j) (hπ_pos : ∀ j, 0 < π j)
    (hd2π_sum : Summable (fun j ↦ (d j) ^ 2 * π j)) : ContinuousOn (kernelFun d π) (Ici 0) := by
  have hsum_cont : ContinuousOn
      (fun t : ℝ ↦ ∑' j : ℕ, (d j) ^ 2 * π j * Real.exp (-d j * t)) (Ici 0) := by
    refine continuousOn_tsum (u := fun j ↦ (d j) ^ 2 * π j)
      (fun j ↦ Continuous.continuousOn (by fun_prop)) hd2π_sum fun j t ht ↦ ?_
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [hπ_pos j])]
    exact mul_le_of_le_one_right (by positivity [hπ_pos j])
      (Real.exp_le_one_iff.mpr (by nlinarith [hd j]))
  exact (hsum_cont.div_const (kappa d π)).congr fun t ht ↦
    kernelFun_apply_nonneg d π (mem_Ici.mp ht)

/-- Monotonicity (antitonicity) of `kernelFun` on $[0, \infty)$. -/
theorem kernelFun_antitoneOn {d π : ℕ → ℝ} (hd : ∀ j, 1 ≤ d j) (hπ_pos : ∀ j, 0 < π j)
    (hπ_sum : HasSum π 1) (hdπ_sum : Summable (fun j ↦ d j * π j))
    (hd2π_sum : Summable (fun j ↦ (d j) ^ 2 * π j)) :
    AntitoneOn (kernelFun d π) (Ici 0) := by
  intro s hs t ht hst
  rw [kernelFun_apply_nonneg d π (mem_Ici.mp hs), kernelFun_apply_nonneg d π (mem_Ici.mp ht)]
  refine div_le_div_of_nonneg_right ((summable_kernelFun_series hd hπ_pos hd2π_sum
    (mem_Ici.mp ht)).tsum_le_tsum (fun j ↦ mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [hd j])) (by positivity [hπ_pos j]))
    (summable_kernelFun_series hd hπ_pos hd2π_sum (mem_Ici.mp hs)))
    (kappa_pos hd hπ_pos hπ_sum hdπ_sum).le

/-- Upper bound $k(t) \le k(0)$ for $t \ge 0$. -/
theorem kernelFun_le_at_zero {d π : ℕ → ℝ} (hd : ∀ j, 1 ≤ d j) (hπ_pos : ∀ j, 0 < π j)
    (hπ_sum : HasSum π 1) (hdπ_sum : Summable (fun j ↦ d j * π j))
    (hd2π_sum : Summable (fun j ↦ (d j) ^ 2 * π j)) {t : ℝ} (ht : 0 ≤ t) :
    kernelFun d π t ≤ kernelFun d π 0 :=
  kernelFun_antitoneOn hd hπ_pos hπ_sum hdπ_sum hd2π_sum (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht

private lemma integrableOn_and_integral_eq_tsum_of_nonneg {S : Set ℝ} (hS : MeasurableSet S)
    {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} (hf_int : ∀ n, IntegrableOn (f n) S volume)
    (hf_nn : ∀ n x, x ∈ S → 0 ≤ f n x) (hF_meas : AEStronglyMeasurable F (volume.restrict S))
    (hF_nn : ∀ x ∈ S, 0 ≤ F x) (hF_sum : ∀ x ∈ S, F x = ∑' n : ℕ, f n x)
    (hF_summ_pt : ∀ x ∈ S, Summable (fun n : ℕ ↦ f n x))
    (hsumm_int : Summable (fun n : ℕ ↦ ∫ x in S, f n x)) :
    IntegrableOn F S volume ∧ ∫ x in S, F x = ∑' n : ℕ, ∫ x in S, f n x := by
  have hnn_ae : 0 ≤ᵐ[volume.restrict S] F := ae_restrict_of_forall_mem hS hF_nn
  have hlint : ∫⁻ x in S, ENNReal.ofReal (F x) =
      ENNReal.ofReal (∑' n : ℕ, ∫ x in S, f n x) := by
    have hcongr : ∫⁻ x in S, ENNReal.ofReal (F x) =
        ∫⁻ x in S, ∑' n : ℕ, ENNReal.ofReal (f n x) := by
      refine setLIntegral_congr_fun hS fun x hx ↦ ?_
      rw [hF_sum x hx]
      exact ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hf_nn n x hx) (hF_summ_pt x hx)
    rw [hcongr, lintegral_tsum (f := fun n x ↦ ENNReal.ofReal (f n x)) fun n ↦
      ENNReal.measurable_ofReal.comp_aemeasurable (hf_int n).aestronglyMeasurable.aemeasurable]
    have hts : ∀ n, ∫⁻ x in S, ENNReal.ofReal (f n x) = ENNReal.ofReal (∫ x in S, f n x) :=
      fun n ↦ (ofReal_integral_eq_lintegral_ofReal (hf_int n)
        (ae_restrict_of_forall_mem hS (hf_nn n))).symm
    simp_rw [hts]
    exact (ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ setIntegral_nonneg hS fun x hx ↦ hf_nn n x hx) hsumm_int).symm
  have hF_int : IntegrableOn F S volume :=
    ⟨hF_meas, (hasFiniteIntegral_iff_ofReal hnn_ae).2 (hlint ▸ ENNReal.ofReal_lt_top)⟩
  refine ⟨hF_int, ?_⟩
  have hofReal : ENNReal.ofReal (∫ x in S, F x) = ENNReal.ofReal (∑' n : ℕ, ∫ x in S, f n x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hF_int hnn_ae, hlint]
  exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg hS hF_nn)
    (tsum_nonneg fun n ↦ setIntegral_nonneg hS fun x hx ↦ hf_nn n x hx)).mp hofReal

/-- Integrability and exact Laplace integral of `kernelFun` for every $\lambda \ge 0$. -/
theorem integrableOn_and_integral_exp_neg_mul_kernelFun {d π : ℕ → ℝ}
    (hd : ∀ j, 1 ≤ d j) (hπ_pos : ∀ j, 0 < π j)
    (hπ_sum : HasSum π 1) (hdπ_sum : Summable (fun j ↦ d j * π j))
    (hd2π_sum : Summable (fun j ↦ (d j) ^ 2 * π j)) {lam : ℝ} (hlam : 0 ≤ lam) :
    IntegrableOn (fun t ↦ Real.exp (-lam * t) * kernelFun d π t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * kernelFun d π t =
        (∑' j : ℕ, (d j) ^ 2 * π j / (lam + d j)) / kappa d π := by
  have hκ_pos : 0 < kappa d π := kappa_pos hd hπ_pos hπ_sum hdπ_sum
  let c : ℕ → ℝ := fun j ↦ (d j) ^ 2 * π j / kappa d π
  have hc_nn : ∀ j, 0 ≤ c j := fun j ↦ div_nonneg (by positivity [hπ_pos j]) hκ_pos.le
  let F : ℕ → ℝ → ℝ := fun j t ↦ c j * Real.exp (-(lam + d j) * t)
  have hF_nn : ∀ j t, 0 ≤ F j t := fun j t ↦ mul_nonneg (hc_nn j) (Real.exp_pos _).le
  have hterm_eq : ∀ j t, Real.exp (-lam * t) * ((d j) ^ 2 * π j * Real.exp (-d j * t)) /
      kappa d π = F j t := fun j t ↦ by
    have hexp : Real.exp (-lam * t) * Real.exp (-d j * t) = Real.exp (-(lam + d j) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [F, c]
    calc Real.exp (-lam * t) * ((d j) ^ 2 * π j * Real.exp (-d j * t)) / kappa d π
        = ((d j) ^ 2 * π j / kappa d π) * (Real.exp (-lam * t) * Real.exp (-d j * t)) := by ring
      _ = c j * Real.exp (-(lam + d j) * t) := by rw [hexp]
  have hF_sum : ∀ t ∈ Ioi (0 : ℝ),
      Real.exp (-lam * t) * kernelFun d π t = ∑' j : ℕ, F j t := by
    intro t ht
    rw [kernelFun_apply_nonneg d π (le_of_lt ht), mul_div_assoc', ← tsum_mul_left, ← tsum_div_const]
    exact tsum_congr fun j ↦ hterm_eq j t
  have hterm_int : ∀ j : ℕ, IntegrableOn (F j) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), F j t = c j / (lam + d j) := by
    intro j
    have hneg : -(lam + d j) < 0 := by linarith [hd j]
    refine ⟨(integrableOn_exp_mul_Ioi hneg 0).const_mul (c j), ?_⟩
    rw [integral_const_mul, integral_exp_mul_Ioi hneg 0, mul_zero, Real.exp_zero]
    have hne : lam + d j ≠ 0 := by linarith [hd j]
    field_simp [hne]
  have hsum_bd : Summable (fun j : ℕ ↦ c j / (lam + d j)) := by
    refine (hdπ_sum.div_const (kappa d π)).of_nonneg_of_le
      (fun j ↦ div_nonneg (hc_nn j) (by linarith [hd j])) fun j ↦ ?_
    have hdj : 0 < d j := by linarith [hd j]
    have hdiv : (d j) ^ 2 / (lam + d j) ≤ d j := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    calc c j / (lam + d j) = ((d j) ^ 2 / (lam + d j)) * (π j / kappa d π) := by
          dsimp only [c]; ring
      _ ≤ d j * (π j / kappa d π) :=
          mul_le_mul_of_nonneg_right hdiv (div_nonneg (hπ_pos j).le hκ_pos.le)
      _ = d j * π j / kappa d π := by ring
  have hmeas : AEStronglyMeasurable (fun t ↦ Real.exp (-lam * t) * kernelFun d π t)
      (volume.restrict (Ioi 0)) :=
    ((Continuous.continuousOn (by fun_prop)).mul
      ((kernelFun_continuousOn_Ici hd hπ_pos hd2π_sum).mono
        Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
  obtain ⟨hint, heq⟩ := integrableOn_and_integral_eq_tsum_of_nonneg measurableSet_Ioi
    (fun j ↦ (hterm_int j).1) (fun j t _ ↦ hF_nn j t) hmeas
    (fun t _ ↦ mul_nonneg (Real.exp_pos _).le (kernelFun_nonneg hd hπ_pos hπ_sum hdπ_sum t))
    hF_sum (fun t ht ↦ ((summable_kernelFun_series hd hπ_pos hd2π_sum (le_of_lt ht)).mul_left
      (Real.exp (-lam * t)) |>.div_const (kappa d π)).congr fun j ↦ hterm_eq j t)
    (hsum_bd.congr fun j ↦ (hterm_int j).2.symm)
  refine ⟨hint, ?_⟩
  rw [heq]
  simp_rw [fun j ↦ (hterm_int j).2]
  have hce : (fun j : ℕ ↦ c j / (lam + d j)) =
      fun j : ℕ ↦ ((d j) ^ 2 * π j / (lam + d j)) / kappa d π := by
    ext j; dsimp only [c]; ring
  rw [hce, tsum_div_const]

/-- `kernelFun d π` is integrable on $(0, \infty)$. -/
theorem kernelFun_integrableOn_Ioi {d π : ℕ → ℝ} (hd : ∀ j, 1 ≤ d j) (hπ_pos : ∀ j, 0 < π j)
    (hπ_sum : HasSum π 1) (hdπ_sum : Summable (fun j ↦ d j * π j))
    (hd2π_sum : Summable (fun j ↦ (d j) ^ 2 * π j)) :
    IntegrableOn (kernelFun d π) (Ioi 0) := by
  simpa using (integrableOn_and_integral_exp_neg_mul_kernelFun hd hπ_pos hπ_sum hdπ_sum hd2π_sum
    le_rfl).1

/-- $\int_0^\infty k(t)\,dt = 1$. -/
theorem integral_kernelFun_Ioi_eq_one {d π : ℕ → ℝ} (hd : ∀ j, 1 ≤ d j) (hπ_pos : ∀ j, 0 < π j)
    (hπ_sum : HasSum π 1) (hdπ_sum : Summable (fun j ↦ d j * π j))
    (hd2π_sum : Summable (fun j ↦ (d j) ^ 2 * π j)) :
    ∫ t in Ioi (0 : ℝ), kernelFun d π t = 1 := by
  have h := (integrableOn_and_integral_exp_neg_mul_kernelFun hd hπ_pos hπ_sum hdπ_sum hd2π_sum
    le_rfl).2
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at h
  simp only [zero_add] at h
  rw [h]
  have hsum : ∑' j : ℕ, (d j) ^ 2 * π j / d j = kappa d π := by
    rw [kappa_def]
    refine tsum_congr fun j ↦ ?_
    have hdj : d j ≠ 0 := by linarith [hd j]
    field_simp [hdj]
  rw [hsum, div_self (kappa_pos hd hπ_pos hπ_sum hdπ_sum).ne']

/-- Exact Laplace transform of `kernelFun d π` for $\lambda \ge 0$. -/
theorem laplaceTransform_kernelFun {d π : ℕ → ℝ} (hd : ∀ j, 1 ≤ d j) (hπ_pos : ∀ j, 0 < π j)
    (hπ_sum : HasSum π 1) (hdπ_sum : Summable (fun j ↦ d j * π j))
    (hd2π_sum : Summable (fun j ↦ (d j) ^ 2 * π j)) {lam : ℝ} (hlam : 0 ≤ lam) :
    laplaceTransform (kernelFun d π) lam =
      (∑' j : ℕ, (d j) ^ 2 * π j / (lam + d j)) / kappa d π :=
  (integrableOn_and_integral_exp_neg_mul_kernelFun hd hπ_pos hπ_sum hdπ_sum hd2π_sum hlam).2

/-- Identity for $1 - \widehat{k}(\lambda)$ for $\lambda \ge 0$. -/
theorem one_sub_laplaceTransform_kernelFun {d π : ℕ → ℝ} (hd : ∀ j, 1 ≤ d j)
    (hπ_pos : ∀ j, 0 < π j) (hπ_sum : HasSum π 1) (hdπ_sum : Summable (fun j ↦ d j * π j))
    (hd2π_sum : Summable (fun j ↦ (d j) ^ 2 * π j)) {lam : ℝ} (hlam : 0 ≤ lam) :
    1 - laplaceTransform (kernelFun d π) lam =
      (lam / kappa d π) * ∑' j : ℕ, d j * π j / (lam + d j) := by
  have hκ_pos : 0 < kappa d π := kappa_pos hd hπ_pos hπ_sum hdπ_sum
  have hsumm₁ : Summable (fun j : ℕ ↦ (d j) ^ 2 * π j / (lam + d j)) := by
    refine hdπ_sum.of_nonneg_of_le (fun j ↦ by positivity [hπ_pos j, hd j]) fun j ↦ ?_
    have hdj : 0 < d j := by linarith [hd j]
    have hle : d j ≤ lam + d j := le_add_of_nonneg_left hlam
    rw [div_le_iff₀ (by linarith)]
    calc (d j) ^ 2 * π j = d j * π j * d j := by ring
      _ ≤ d j * π j * (lam + d j) :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg hdj.le (hπ_pos j).le)
  rw [laplaceTransform_kernelFun hd hπ_pos hπ_sum hdπ_sum hd2π_sum hlam]
  have h1 : (1 : ℝ) = kappa d π / kappa d π := (div_self hκ_pos.ne').symm
  conv_lhs => rw [h1, ← sub_div, kappa_def, ← hdπ_sum.tsum_sub hsumm₁]
  conv_rhs => rw [div_mul_eq_mul_div, ← tsum_mul_left]
  refine congrArg (· / kappa d π) (tsum_congr fun j ↦ ?_)
  have hne : lam + d j ≠ 0 := by linarith [hd j]
  field_simp [hne]
  ring

/-- For $\lambda > 0$, $0 \le \widehat{k}(\lambda) < 1$. -/
theorem laplaceTransform_kernelFun_lt_one {d π : ℕ → ℝ} (hd : ∀ j, 1 ≤ d j)
    (hπ_pos : ∀ j, 0 < π j) (hπ_sum : HasSum π 1) (hdπ_sum : Summable (fun j ↦ d j * π j))
    (hd2π_sum : Summable (fun j ↦ (d j) ^ 2 * π j)) {lam : ℝ} (hlam : 0 < lam) :
    laplaceTransform (kernelFun d π) lam < 1 := by
  rw [← sub_pos, one_sub_laplaceTransform_kernelFun hd hπ_pos hπ_sum hdπ_sum hd2π_sum hlam.le]
  have hκ_pos : 0 < kappa d π := kappa_pos hd hπ_pos hπ_sum hdπ_sum
  have hsumm : Summable (fun j : ℕ ↦ d j * π j / (lam + d j)) :=
    hdπ_sum.of_nonneg_of_le (fun j ↦ by positivity [hπ_pos j, hd j])
      fun j ↦ div_le_self (by positivity [hπ_pos j, hd j]) (by linarith [hd j])
  have hsum_pos : 0 < ∑' j : ℕ, d j * π j / (lam + d j) := by
    refine hsumm.tsum_pos (fun j ↦ by positivity [hπ_pos j, hd j]) 0 ?_
    have h0 : 0 < d 0 := by linarith [hd 0]
    exact div_pos (mul_pos h0 (hπ_pos 0)) (by linarith)
  exact mul_pos (div_pos hlam hκ_pos) hsum_pos

/-- Convolution resolvent $\rho(t) = \sum_{m=1}^\infty k^{\ast m}(t)$. -/
def convResolvent (k : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' m : ℕ+, convPow k m t

/-- Definitional unfolding of `convResolvent`. -/
theorem convResolvent_def (k : ℝ → ℝ) :
    convResolvent k = fun t ↦ ∑' m : ℕ+, convPow k m t :=
  rfl

/-- Pointwise evaluation of `convResolvent`. -/
@[simp, grind =]
theorem convResolvent_apply (k : ℝ → ℝ) (t : ℝ) :
    convResolvent k t = ∑' m : ℕ+, convPow k m t :=
  rfl

private def pnatEquivNat : ℕ+ ≃ ℕ where
  toFun m := (m : ℕ) - 1
  invFun n := ⟨n + 1, Nat.succ_pos n⟩
  left_inv m := PNat.eq (by simp [Nat.sub_add_cancel m.pos])
  right_inv n := by simp

private lemma convPowNat_kernelFun_le_pow {d π : ℕ → ℝ} (hd : ∀ j, 1 ≤ d j)
    (hπ_pos : ∀ j, 0 < π j) (hπ_sum : HasSum π 1) (hdπ_sum : Summable (fun j ↦ d j * π j))
    (hd2π_sum : Summable (fun j ↦ (d j) ^ 2 * π j)) :
    ∀ (n : ℕ) {t : ℝ}, 0 ≤ t →
      convPowNat (kernelFun d π) n t ≤
        (kernelFun d π 0) ^ (n + 1) * t ^ n / (n.factorial : ℝ)
  | 0, t, ht => by
    simp only [convPowNat, zero_add, pow_one, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
      div_one]
    exact kernelFun_le_at_zero hd hπ_pos hπ_sum hdπ_sum hd2π_sum ht
  | n + 1, t, ht => by
    have hk_nn : ∀ s ≥ 0, 0 ≤ kernelFun d π s :=
      fun s _ ↦ kernelFun_nonneg hd hπ_pos hπ_sum hdπ_sum s
    have hk_cont : ContinuousOn (kernelFun d π) (Ici 0) :=
      kernelFun_continuousOn_Ici hd hπ_pos hd2π_sum
    have hn_cont : ContinuousOn (convPowNat (kernelFun d π) n) (Ici 0) :=
      convPowNat_continuousOn_Ici hk_cont n
    have hK_nn : 0 ≤ kernelFun d π 0 := hk_nn 0 le_rfl
    change conv (kernelFun d π) (convPowNat (kernelFun d π) n) t ≤ _
    rw [conv_apply]
    have hmono : ∫ s in (0 : ℝ)..t, kernelFun d π (t - s) * convPowNat (kernelFun d π) n s ≤
        ∫ s in (0 : ℝ)..t,
          kernelFun d π 0 * ((kernelFun d π 0) ^ (n + 1) * s ^ n / (n.factorial : ℝ)) := by
      refine intervalIntegral.integral_mono_on ht ?_ ?_ fun s hs ↦ ?_
      · refine ContinuousOn.intervalIntegrable_of_Icc ht ?_
        have h1 : ContinuousOn (fun s ↦ kernelFun d π (t - s)) (Icc 0 t) :=
          hk_cont.comp (continuous_const.sub continuous_id).continuousOn
            fun s hs ↦ mem_Ici.mpr (sub_nonneg.mpr hs.2)
        have h2 : ContinuousOn (convPowNat (kernelFun d π) n) (Icc 0 t) :=
          hn_cont.mono fun s hs ↦ mem_Ici.mpr hs.1
        exact h1.mul h2
      · exact Continuous.intervalIntegrable (by fun_prop) 0 t
      · refine mul_le_mul (kernelFun_le_at_zero hd hπ_pos hπ_sum hdπ_sum hd2π_sum
            (sub_nonneg.mpr hs.2))
          (convPowNat_kernelFun_le_pow hd hπ_pos hπ_sum hdπ_sum hd2π_sum n hs.1)
          (convPowNat_nonneg hk_nn n hs.1) hK_nn
    refine hmono.trans_eq ?_
    have hrw : (fun s : ℝ ↦
        kernelFun d π 0 * ((kernelFun d π 0) ^ (n + 1) * s ^ n / (n.factorial : ℝ))) =
        fun s : ℝ ↦ ((kernelFun d π 0) ^ (n + 2) / (n.factorial : ℝ)) * s ^ n := by
      ext s; rw [pow_succ (kernelFun d π 0) (n + 1)]; ring
    rw [hrw, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
      sub_zero, Nat.factorial_succ]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hfac, hn1]

/-- Pointwise upper bound on convolution powers of `kernelFun`:
$0 \le k^{\ast m}(t) \le k(0)^m t^{m-1} / (m-1)!$ for $t \ge 0$ and $m \in \mathbb{N}_+$. -/
theorem convPow_kernelFun_le_pow {d π : ℕ → ℝ} (hd : ∀ j, 1 ≤ d j) (hπ_pos : ∀ j, 0 < π j)
    (hπ_sum : HasSum π 1) (hdπ_sum : Summable (fun j ↦ d j * π j))
    (hd2π_sum : Summable (fun j ↦ (d j) ^ 2 * π j)) (m : ℕ+) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ convPow (kernelFun d π) m t ∧
      convPow (kernelFun d π) m t ≤
        (kernelFun d π 0) ^ (m : ℕ) * t ^ ((m : ℕ) - 1) / (((m : ℕ) - 1).factorial : ℝ) := by
  refine ⟨convPow_nonneg (fun s _ ↦ kernelFun_nonneg hd hπ_pos hπ_sum hdπ_sum s) m ht, ?_⟩
  have h := convPowNat_kernelFun_le_pow hd hπ_pos hπ_sum hdπ_sum hd2π_sum ((m : ℕ) - 1) ht
  have hm : ((m : ℕ) - 1) + 1 = (m : ℕ) := Nat.sub_add_cancel m.pos
  rw [hm] at h
  exact h

private lemma convResolvent_eq_tsum_convPowNat (k : ℝ → ℝ) (t : ℝ) :
    convResolvent k t = ∑' n : ℕ, convPowNat k n t := by
  rw [convResolvent_apply, ← pnatEquivNat.symm.tsum_eq]
  rfl

private lemma summable_convPowNat_kernelFun {d π : ℕ → ℝ} (hd : ∀ j, 1 ≤ d j)
    (hπ_pos : ∀ j, 0 < π j) (hπ_sum : HasSum π 1) (hdπ_sum : Summable (fun j ↦ d j * π j))
    (hd2π_sum : Summable (fun j ↦ (d j) ^ 2 * π j)) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun n : ℕ ↦ convPowNat (kernelFun d π) n t) := by
  let K : ℝ := kernelFun d π 0
  have hsumm_nat : Summable (fun n : ℕ ↦ K * ((K * t) ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (K * t) : Summable _).mul_left K
  refine hsumm_nat.of_nonneg_of_le
    (fun n ↦ convPowNat_nonneg (fun s _ ↦ kernelFun_nonneg hd hπ_pos hπ_sum hdπ_sum s) n ht)
    fun n ↦ ?_
  refine (convPowNat_kernelFun_le_pow hd hπ_pos hπ_sum hdπ_sum hd2π_sum n ht).trans_eq ?_
  rw [pow_succ', mul_pow]
  ring

/-- Summability of the Neumann series defining `convResolvent (kernelFun d π)` for $t \ge 0$. -/
theorem summable_convPow_kernelFun {d π : ℕ → ℝ} (hd : ∀ j, 1 ≤ d j) (hπ_pos : ∀ j, 0 < π j)
    (hπ_sum : HasSum π 1) (hdπ_sum : Summable (fun j ↦ d j * π j))
    (hd2π_sum : Summable (fun j ↦ (d j) ^ 2 * π j)) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun m : ℕ+ ↦ convPow (kernelFun d π) m t) :=
  pnatEquivNat.summable_iff.mpr
    (summable_convPowNat_kernelFun hd hπ_pos hπ_sum hdπ_sum hd2π_sum ht)

/-- Nonnegativity of `convResolvent (kernelFun d π)` on $[0, \infty)$. -/
theorem convResolvent_kernelFun_nonneg {d π : ℕ → ℝ} (hd : ∀ j, 1 ≤ d j) (hπ_pos : ∀ j, 0 < π j)
    (hπ_sum : HasSum π 1) (hdπ_sum : Summable (fun j ↦ d j * π j))
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ convResolvent (kernelFun d π) t := by
  rw [convResolvent_apply]
  exact tsum_nonneg fun m ↦
    convPow_nonneg (fun s _ ↦ kernelFun_nonneg hd hπ_pos hπ_sum hdπ_sum s) m ht

/-- Value of `convResolvent (kernelFun d π)` at $t = 0$: $\rho(0) = k(0)$. -/
theorem convResolvent_kernelFun_at_zero {d π : ℕ → ℝ} :
    convResolvent (kernelFun d π) 0 = kernelFun d π 0 := by
  rw [convResolvent_apply, tsum_eq_single (1 : ℕ+) ?_, convPow_one]
  intro m hm
  have hm1 : 1 < (m : ℕ) := lt_of_le_of_ne m.pos (fun h ↦ hm (PNat.eq h.symm))
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (m : ℕ) - 1 ≠ 0)
  change convPowNat (kernelFun d π) ((m : ℕ) - 1) 0 = 0
  rw [hk, convPowNat]
  exact conv_zero _ _

/-- Continuity of `convResolvent (kernelFun d π)` on $[0, \infty)$. -/
theorem convResolvent_kernelFun_continuousOn_Ici {d π : ℕ → ℝ} (hd : ∀ j, 1 ≤ d j)
    (hπ_pos : ∀ j, 0 < π j) (hπ_sum : HasSum π 1) (hdπ_sum : Summable (fun j ↦ d j * π j))
    (hd2π_sum : Summable (fun j ↦ (d j) ^ 2 * π j)) :
    ContinuousOn (convResolvent (kernelFun d π)) (Ici 0) := by
  let K : ℝ := kernelFun d π 0
  have hK_nn : 0 ≤ K := kernelFun_nonneg hd hπ_pos hπ_sum hdπ_sum 0
  have hk_cont : ContinuousOn (kernelFun d π) (Ici 0) :=
    kernelFun_continuousOn_Ici hd hπ_pos hd2π_sum
  intro t ht
  have ht0 : 0 ≤ t := mem_Ici.mp ht
  let T : ℝ := t + 1
  have hsumm_u : Summable
      (fun m : ℕ+ ↦ K * ((K * T) ^ ((m : ℕ) - 1) / (((m : ℕ) - 1).factorial : ℝ))) :=
    pnatEquivNat.summable_iff.mpr
      ((Real.summable_pow_div_factorial (K * T) : Summable _).mul_left K)
  have hcont_Icc : ContinuousOn (convResolvent (kernelFun d π)) (Icc 0 T) := by
    refine (continuousOn_tsum
      (fun m ↦ (convPow_continuousOn_Ici hk_cont m).mono Icc_subset_Ici_self)
      hsumm_u fun m s hs ↦ ?_).congr fun s _ ↦ convResolvent_apply _ s
    obtain ⟨h0, hle⟩ := convPow_kernelFun_le_pow hd hπ_pos hπ_sum hdπ_sum hd2π_sum m hs.1
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    refine hle.trans ?_
    have hm1 : (m : ℕ) = ((m : ℕ) - 1) + 1 := (Nat.sub_add_cancel m.pos).symm
    have hpow : K ^ (m : ℕ) * s ^ ((m : ℕ) - 1) = K * (K * s) ^ ((m : ℕ) - 1) := by
      conv_lhs => rw [hm1, pow_succ', mul_assoc, Nat.add_sub_cancel, ← mul_pow]
    rw [hpow, mul_div_assoc]
    have hle' : (K * s) ^ ((m : ℕ) - 1) / (((m : ℕ) - 1).factorial : ℝ) ≤
        (K * T) ^ ((m : ℕ) - 1) / (((m : ℕ) - 1).factorial : ℝ) :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hK_nn hs.1) (mul_le_mul_of_nonneg_left hs.2 hK_nn) _)
        (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left hle' hK_nn
  have hnhds : Icc 0 T ∈ 𝓝[Ici 0] t := mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio,
    mem_Iio.mpr (by linarith), fun s hs ↦ ⟨mem_Ici.mp hs.2, (mem_Iio.mp hs.1).le⟩⟩
  exact (hcont_Icc.continuousWithinAt ⟨ht0, by linarith⟩).mono_of_mem_nhdsWithin hnhds

/-- Resolvent identity $\rho(t) = k(t) + (k \ast \rho)(t)$ for all $t \ge 0$. -/
theorem convResolvent_kernelFun_eq_add_conv {d π : ℕ → ℝ} (hd : ∀ j, 1 ≤ d j)
    (hπ_pos : ∀ j, 0 < π j) (hπ_sum : HasSum π 1) (hdπ_sum : Summable (fun j ↦ d j * π j))
    (hd2π_sum : Summable (fun j ↦ (d j) ^ 2 * π j)) {t : ℝ} (ht : 0 ≤ t) :
    convResolvent (kernelFun d π) t =
      kernelFun d π t + conv (kernelFun d π) (convResolvent (kernelFun d π)) t := by
  let k := kernelFun d π
  let ρ := convResolvent k
  have hk_nn : ∀ s ≥ 0, 0 ≤ k s := fun s _ ↦ kernelFun_nonneg hd hπ_pos hπ_sum hdπ_sum s
  have hk_cont : ContinuousOn k (Ici 0) := kernelFun_continuousOn_Ici hd hπ_pos hd2π_sum
  have hρ_cont : ContinuousOn ρ (Ici 0) :=
    convResolvent_kernelFun_continuousOn_Ici hd hπ_pos hπ_sum hdπ_sum hd2π_sum
  have hsplit : convResolvent (kernelFun d π) t =
      kernelFun d π t + ∑' n : ℕ, conv k (convPowNat k n) t := by
    rw [convResolvent_eq_tsum_convPowNat]
    have hsumm : Summable (fun n : ℕ ↦ convPowNat k n t) :=
      summable_convPowNat_kernelFun hd hπ_pos hπ_sum hdπ_sum hd2π_sum ht
    simpa [convPowNat, k] using hsumm.tsum_eq_zero_add
  rw [hsplit]
  congr 1
  have hconv_eq : ∀ n : ℕ, conv k (convPowNat k n) t =
      ∫ s in Ioc 0 t, k (t - s) * convPowNat k n s := fun n ↦ by
    rw [conv_apply, intervalIntegral.integral_of_le ht]
  have hconv_ρ : conv k ρ t = ∫ s in Ioc 0 t, k (t - s) * ρ s := by
    rw [conv_apply, intervalIntegral.integral_of_le ht]
  change ∑' n : ℕ, conv k (convPowNat k n) t = conv k ρ t
  rw [hconv_ρ]
  simp_rw [hconv_eq]
  have hk_sub : ContinuousOn (fun s ↦ k (t - s)) (Icc 0 t) :=
    hk_cont.comp (continuous_const.sub continuous_id).continuousOn
      fun s hs ↦ mem_Ici.mpr (sub_nonneg.mpr hs.2)
  have hterm_int : ∀ n : ℕ, IntegrableOn (fun s ↦ k (t - s) * convPowNat k n s) (Ioc 0 t) :=
    fun n ↦ (hk_sub.mul ((convPowNat_continuousOn_Ici hk_cont n).mono
      fun s hs ↦ mem_Ici.mpr hs.1)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hρ_int : IntegrableOn (fun s ↦ k (t - s) * ρ s) (Ioc 0 t) :=
    (hk_sub.mul (hρ_cont.mono fun s hs ↦ mem_Ici.mpr hs.1)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hterm_nn : ∀ n s, s ∈ Ioc 0 t → 0 ≤ k (t - s) * convPowNat k n s := fun n s hs ↦
    mul_nonneg (hk_nn _ (sub_nonneg.mpr hs.2)) (convPowNat_nonneg hk_nn n hs.1.le)
  have hsumm_Ioc : Summable (fun n : ℕ ↦ ∫ s in Ioc 0 t, k (t - s) * convPowNat k n s) := by
    let K := k 0
    have hK_nn : 0 ≤ K := hk_nn 0 le_rfl
    have hbd : Summable (fun n : ℕ ↦ (K * t) * (K * ((K * t) ^ n / (n.factorial : ℝ)))) :=
      ((Real.summable_pow_div_factorial (K * t) : Summable _).mul_left K).mul_left (K * t)
    refine hbd.of_nonneg_of_le
      (fun n ↦ setIntegral_nonneg measurableSet_Ioc fun s hs ↦ hterm_nn n s hs) fun n ↦ ?_
    have hmono : ∫ s in Ioc 0 t, k (t - s) * convPowNat k n s ≤
        ∫ _ in Ioc 0 t, K * (K ^ (n + 1) * t ^ n / (n.factorial : ℝ)) := by
      refine setIntegral_mono_on (hterm_int n) (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc fun s hs ↦ ?_
      have hpow_le : (kernelFun d π 0) ^ (n + 1) * s ^ n / (n.factorial : ℝ) ≤
          K ^ (n + 1) * t ^ n / (n.factorial : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hs.1.le hs.2 _) (pow_nonneg hK_nn _)) (Nat.cast_nonneg _)
      exact mul_le_mul (kernelFun_le_at_zero hd hπ_pos hπ_sum hdπ_sum hd2π_sum
          (sub_nonneg.mpr hs.2))
        ((convPowNat_kernelFun_le_pow hd hπ_pos hπ_sum hdπ_sum hd2π_sum n hs.1.le).trans hpow_le)
        (convPowNat_nonneg hk_nn n hs.1.le) hK_nn
    refine hmono.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal ht, pow_succ', mul_pow]
    ring
  exact (integrableOn_and_integral_eq_tsum_of_nonneg measurableSet_Ioc hterm_int hterm_nn
    hρ_int.aestronglyMeasurable
    (fun s hs ↦ mul_nonneg (hk_nn _ (sub_nonneg.mpr hs.2))
      (convResolvent_kernelFun_nonneg hd hπ_pos hπ_sum hdπ_sum hs.1.le))
    (fun s hs ↦ by
      dsimp only [ρ]
      rw [convResolvent_eq_tsum_convPowNat,
        (summable_convPowNat_kernelFun hd hπ_pos hπ_sum hdπ_sum hd2π_sum hs.1.le).tsum_mul_left])
    (fun s hs ↦ (summable_convPowNat_kernelFun hd hπ_pos hπ_sum hdπ_sum hd2π_sum
      hs.1.le).mul_left _)
    hsumm_Ioc).2.symm

/-- Laplace transform of `convResolvent (kernelFun d π)` for $\lambda > 0$:
$\widehat{\rho}(\lambda) = \widehat{k}(\lambda) / (1 - \widehat{k}(\lambda))$. -/
theorem laplaceTransform_convResolvent_kernelFun {d π : ℕ → ℝ} (hd : ∀ j, 1 ≤ d j)
    (hπ_pos : ∀ j, 0 < π j) (hπ_sum : HasSum π 1) (hdπ_sum : Summable (fun j ↦ d j * π j))
    (hd2π_sum : Summable (fun j ↦ (d j) ^ 2 * π j)) {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun t ↦ Real.exp (-lam * t) * convResolvent (kernelFun d π) t) (Ioi 0) ∧
      laplaceTransform (convResolvent (kernelFun d π)) lam =
        laplaceTransform (kernelFun d π) lam / (1 - laplaceTransform (kernelFun d π) lam) := by
  let k := kernelFun d π
  let ρ := convResolvent k
  have hk_nn : ∀ t ≥ 0, 0 ≤ k t := fun t _ ↦ kernelFun_nonneg hd hπ_pos hπ_sum hdπ_sum t
  have hk_cont : ContinuousOn k (Ici 0) := kernelFun_continuousOn_Ici hd hπ_pos hd2π_sum
  have hk_int : IntegrableOn (fun t ↦ Real.exp (-lam * t) * k t) (Ioi 0) :=
    (integrableOn_and_integral_exp_neg_mul_kernelFun hd hπ_pos hπ_sum hdπ_sum hd2π_sum
      hlam.le).1
  have hpow := laplaceTransform_convPowNat_of_continuousOn hk_cont hk_nn hk_int
  let r : ℝ := laplaceTransform k lam
  have hr_nn : 0 ≤ r := setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (Real.exp_pos _).le (hk_nn t (le_of_lt ht))
  have hr_lt : r < 1 := laplaceTransform_kernelFun_lt_one hd hπ_pos hπ_sum hdπ_sum hd2π_sum hlam
  have hgeom : HasSum (fun n : ℕ ↦ r ^ (n + 1)) (r / (1 - r)) := by
    have h := (hasSum_geometric_of_lt_one hr_nn hr_lt).mul_left r
    simpa only [← pow_succ', div_eq_mul_inv] using h
  have hmeas : AEStronglyMeasurable (fun t ↦ Real.exp (-lam * t) * ρ t)
      (volume.restrict (Ioi 0)) :=
    ((Continuous.continuousOn (by fun_prop)).mul
      ((convResolvent_kernelFun_continuousOn_Ici hd hπ_pos hπ_sum hdπ_sum hd2π_sum).mono
        Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
  obtain ⟨hint, heq⟩ := integrableOn_and_integral_eq_tsum_of_nonneg measurableSet_Ioi
    (fun n ↦ (hpow n).1)
    (fun n t ht ↦ mul_nonneg (Real.exp_pos _).le (convPowNat_nonneg hk_nn n ht.le))
    hmeas
    (fun t ht ↦ mul_nonneg (Real.exp_pos _).le
      (convResolvent_kernelFun_nonneg hd hπ_pos hπ_sum hdπ_sum ht.le))
    (fun t ht ↦ by
      dsimp only [ρ]
      rw [convResolvent_eq_tsum_convPowNat,
        (summable_convPowNat_kernelFun hd hπ_pos hπ_sum hdπ_sum hd2π_sum ht.le).tsum_mul_left])
    (fun t ht ↦ (summable_convPowNat_kernelFun hd hπ_pos hπ_sum hdπ_sum hd2π_sum
      ht.le).mul_left _)
    (hgeom.summable.congr fun n ↦ ((hpow n).2).symm)
  refine ⟨hint, ?_⟩
  rw [laplaceTransform_apply, heq]
  simp_rw [← laplaceTransform_apply, fun n ↦ (hpow n).2]
  exact hgeom.tsum_eq

/-- The convolution resolvent $\rho$ of `kernelFun d π` is continuous on $[0, \infty)$ and
completely monotone on $(0, \infty)$. -/
theorem convResolvent_kernelFun_isContinuousCompletelyMonotoneOnIoi {d π : ℕ → ℝ}
    (hd : ∀ j, 1 ≤ d j) (hπ_pos : ∀ j, 0 < π j) (hπ_sum : HasSum π 1)
    (hdπ_sum : Summable (fun j ↦ d j * π j)) (hd2π_sum : Summable (fun j ↦ (d j) ^ 2 * π j)) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (convResolvent (kernelFun d π)) := by
  let k := kernelFun d π
  let ρ := convResolvent k
  have hκ_pos : 0 < kappa d π := kappa_pos hd hπ_pos hπ_sum hdπ_sum
  let h : ℝ → ℝ := fun lam ↦ ∑' j : ℕ, d j * π j / (lam + d j)
  let pt : ℕ → ℝ≥0 := fun j ↦ ⟨d j, by linarith [hd j]⟩
  let μ : Measure ℝ≥0 := Measure.sum fun j : ℕ ↦ ENNReal.ofReal (d j * π j) • Measure.dirac (pt j)
  have hμ_zero : μ {0} = 0 := by
    rw [Measure.sum_apply _ (measurableSet_singleton (0 : ℝ≥0))]
    have hzero_term : ∀ j : ℕ,
        (ENNReal.ofReal (d j * π j) • Measure.dirac (pt j)) ({0} : Set ℝ≥0) = 0 := by
      intro j
      have hne : pt j ≠ 0 := by
        intro heq
        have hval : d j = 0 := by
          change NNReal.toReal (pt j) = NNReal.toReal 0
          exact congrArg NNReal.toReal heq
        linarith [hd j]
      simp [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ≥0)), hne.symm]
    simp_rw [hzero_term, tsum_zero]
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hsum_univ : (∑' j : ℕ, (ENNReal.ofReal (d j * π j) • Measure.dirac (pt j)) univ) =
        ENNReal.ofReal (kappa d π) := by
      simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, kappa_def]
      exact (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity [hπ_pos j, hd j]) hdπ_sum).symm
    exact hsum_univ ▸ ENNReal.ofReal_lt_top
  have hμ_wt : Integrable TauCeti.stieltjesWeight μ := TauCeti.integrable_stieltjesWeight μ
  have h_stieltjes : TauCeti.IsStieltjesFunction h := by
    refine TauCeti.isStieltjesFunction_iff.mpr ⟨0, 0, μ, TauCeti.representsStieltjes_iff.mpr
      ⟨hμ_zero, hμ_wt, fun lam hlam ↦ ?_⟩⟩
    simp only [NNReal.coe_zero, zero_div, add_zero, zero_add]
    have hsumm : Summable (fun j : ℕ ↦ d j * π j / (lam + d j)) :=
      hdπ_sum.of_nonneg_of_le (fun j ↦ by positivity [hπ_pos j, hd j])
        fun j ↦ div_le_self (by positivity [hπ_pos j, hd j]) (by linarith [hd j])
    have hlint : ∫⁻ x : ℝ≥0, ENNReal.ofReal (lam + (x : ℝ))⁻¹ ∂μ = ENNReal.ofReal (h lam) := by
      rw [lintegral_sum_measure]
      have hmeas : Measurable (fun x : ℝ≥0 ↦ ENNReal.ofReal (lam + (x : ℝ))⁻¹) :=
        ENNReal.measurable_ofReal.comp ((measurable_const.add measurable_coe_nnreal_real).inv)
      have hterm : ∀ j : ℕ, ∫⁻ x : ℝ≥0, ENNReal.ofReal (lam + (x : ℝ))⁻¹
          ∂(ENNReal.ofReal (d j * π j) • Measure.dirac (pt j)) =
          ENNReal.ofReal (d j * π j / (lam + d j)) := fun j ↦ by
        rw [lintegral_smul_measure, lintegral_dirac' (pt j) hmeas, smul_eq_mul]
        change ENNReal.ofReal (d j * π j) * ENNReal.ofReal (lam + d j)⁻¹ =
          ENNReal.ofReal (d j * π j / (lam + d j))
        rw [← ENNReal.ofReal_mul (by positivity [hπ_pos j, hd j]), div_eq_mul_inv]
      simp_rw [hterm]
      exact (ENNReal.ofReal_tsum_of_nonneg
        (fun j ↦ by positivity [hπ_pos j, hd j]) hsumm).symm
    have hofReal : ENNReal.ofReal (∫ x : ℝ≥0, (lam + (x : ℝ))⁻¹ ∂μ) = ENNReal.ofReal (h lam) := by
      rw [ofReal_integral_eq_lintegral_ofReal (TauCeti.integrable_inv_add hμ_wt hlam)
        (.of_forall fun _ ↦ by positivity), hlint]
    exact ((ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ by positivity)
      (tsum_nonneg fun j ↦ by positivity [hπ_pos j, hd j])).mp hofReal).symm
  obtain ⟨g₁, hg₁, hg₁_eq⟩ :=
    TauCeti.isStieltjesFunction_iff_exists_isCompleteBernsteinFunction_eqOn_mul.mp h_stieltjes
  let F : ℝ → ℝ := fun lam ↦ (1 - laplaceTransform k lam)⁻¹
  have hF_stieltjes : TauCeti.IsStieltjesFunction F := by
    refine (hg₁.isStieltjesFunction_inv.smul hκ_pos.le).congr fun lam hlam ↦ ?_
    have hlam0 : 0 < lam := mem_Ioi.mp hlam
    dsimp only [F, Pi.smul_apply, smul_eq_mul]
    rw [one_sub_laplaceTransform_kernelFun hd hπ_pos hπ_sum hdπ_sum hd2π_sum hlam0.le,
      hg₁_eq hlam]
    dsimp only [h]
    field_simp [hκ_pos.ne']
  obtain ⟨a, b, ν, hν⟩ := TauCeti.isStieltjesFunction_iff.mp hF_stieltjes
  have hlim_k : Tendsto (laplaceTransform k) atTop (𝓝 0) := by
    let C : ℝ := (∑' j : ℕ, (d j) ^ 2 * π j) / kappa d π
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := C)).div_atTop tendsto_id) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
      exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦
        mul_nonneg (Real.exp_pos _).le (kernelFun_nonneg hd hπ_pos hπ_sum hdπ_sum t)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      rw [laplaceTransform_kernelFun hd hπ_pos hπ_sum hdπ_sum hd2π_sum hlam.le]
      have hs1 : Summable (fun j : ℕ ↦ (d j) ^ 2 * π j / (lam + d j)) :=
        (hd2π_sum.div_const lam).of_nonneg_of_le
          (fun j ↦ div_nonneg (by positivity [hπ_pos j]) (by linarith [hd j]))
          fun j ↦ div_le_div_of_nonneg_left (by positivity [hπ_pos j]) hlam (by linarith [hd j])
      have htsum : ∑' j : ℕ, (d j) ^ 2 * π j / (lam + d j) ≤ ∑' j : ℕ, (d j) ^ 2 * π j / lam :=
        hs1.tsum_le_tsum (fun j ↦ div_le_div_of_nonneg_left (by positivity [hπ_pos j])
          hlam (by linarith [hd j])) (hd2π_sum.div_const lam)
      rw [tsum_div_const] at htsum
      calc (∑' j : ℕ, (d j) ^ 2 * π j / (lam + d j)) / kappa d π
          ≤ ((∑' j : ℕ, (d j) ^ 2 * π j) / lam) / kappa d π :=
            div_le_div_of_nonneg_right htsum hκ_pos.le
        _ = C / lam := by dsimp only [C]; ring
  have hlim_F1 : Tendsto F atTop (𝓝 1) := by
    have hsub : Tendsto (fun lam ↦ 1 - laplaceTransform k lam) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hlim_k
    simpa [F] using hsub.inv₀ (by norm_num)
  have hlim_Fb : Tendsto F atTop (𝓝 (b : ℝ)) := by
    have h1 := (((tendsto_const_nhds (x := (a : ℝ))).div_atTop tendsto_id).add_const (b : ℝ)).add
      (TauCeti.tendsto_integral_inv_add_atTop_nhds_zero hν.integrable_weight)
    have hlim_eq : Tendsto (fun lam : ℝ ↦ (a : ℝ) / lam + (b : ℝ) +
        ∫ x : ℝ≥0, (lam + (x : ℝ))⁻¹ ∂ν) atTop (𝓝 (b : ℝ)) := by
      simpa using h1
    refine hlim_eq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact (hν.eq_div_add_add_integral_inv_add hlam).symm
  have hb1 : (b : ℝ) = 1 := tendsto_nhds_unique hlim_Fb hlim_F1
  have hrep_sub : TauCeti.RepresentsStieltjes ν a 0
      (fun lam ↦ laplaceTransform k lam / (1 - laplaceTransform k lam)) := by
    refine TauCeti.representsStieltjes_iff.mpr
      ⟨hν.measure_singleton_zero, hν.integrable_weight, fun lam hlam ↦ ?_⟩
    have hne : 1 - laplaceTransform k lam ≠ 0 :=
      sub_ne_zero.mpr (laplaceTransform_kernelFun_lt_one hd hπ_pos hπ_sum hdπ_sum hd2π_sum hlam).ne'
    have hF_eq : laplaceTransform k lam / (1 - laplaceTransform k lam) = F lam - 1 := by
      dsimp only [F]; field_simp [hne]; ring
    rw [hF_eq, hν.eq_div_add_add_integral_inv_add hlam, hb1]
    simp only [NNReal.coe_zero, add_zero]; ring
  obtain ⟨g, hg_cm, hg_int, hg_eq⟩ := hrep_sub.exists_isCompletelyMonotoneOnIoi
  have h_eqOn_Ioi : EqOn ρ g (Ioi 0) := by
    refine _root_.eq_of_laplace_eq_of_continuousOn
      ((convResolvent_kernelFun_continuousOn_Ici hd hπ_pos hπ_sum hdπ_sum hd2π_sum).mono
        Ioi_subset_Ici_self)
      hg_cm.contDiffOn.continuousOn (s₀ := 1) ?_ ?_ ?_
    · exact (laplaceTransform_convResolvent_kernelFun hd hπ_pos hπ_sum hdπ_sum hd2π_sum
        one_pos).1.congr_fun (fun t _ ↦ by dsimp only [ρ]; rw [neg_mul, one_mul]) measurableSet_Ioi
    · simpa [neg_mul] using hg_int 1 one_pos
    · intro lam hlam
      have hlam_pos : 0 < lam := lt_of_lt_of_le one_pos hlam
      have hL1 := (laplaceTransform_convResolvent_kernelFun hd hπ_pos hπ_sum hdπ_sum hd2π_sum
        hlam_pos).2
      rw [laplaceTransform_apply] at hL1
      have hcongr : ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * ρ t =
          ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * ρ t :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [neg_mul]
      rw [hcongr, hL1, hg_eq lam hlam_pos]; simp only [NNReal.coe_zero, zero_add]
  exact TauCeti.isContinuousCompletelyMonotoneOnIoi_iff.mpr
    ⟨convResolvent_kernelFun_continuousOn_Ici hd hπ_pos hπ_sum hdπ_sum hd2π_sum,
      hg_cm.congr h_eqOn_Ioi⟩

/-- **Scalar convolution estimate** for exponential-mixture kernels.
For frequencies $d_j \ge 1$ and positive weights $\pi_j > 0$ with $\sum_j \pi_j = 1$,
$\sum_j d_j \pi_j < \infty$, and $\sum_j d_j^2 \pi_j < \infty$, the convolution resolvent
$\rho = \sum_{m=1}^\infty k^{\ast m}$ of $k(t) = \kappa^{-1} \sum_j d_j^2 \pi_j e^{-d_j t}$
is well-defined, continuous and nonincreasing on $[0, \infty)$, completely monotone on
$(0, \infty)$, and satisfies $0 \le \rho(t) \le k(0)$ for all $t \ge 0$ (in particular $\rho$ is
bounded on $[0, \infty)$). -/
theorem lemma_convolution {d π : ℕ → ℝ} (hd : ∀ j, 1 ≤ d j) (hπ_pos : ∀ j, 0 < π j)
    (hπ_sum : HasSum π 1) (hdπ_sum : Summable (fun j ↦ d j * π j))
    (hd2π_sum : Summable (fun j ↦ (d j) ^ 2 * π j)) :
    (∀ t ≥ 0, Summable (fun m : ℕ+ ↦ convPow (kernelFun d π) m t)) ∧
      ContinuousOn (convResolvent (kernelFun d π)) (Ici 0) ∧
      TauCeti.IsCompletelyMonotoneOnIoi (convResolvent (kernelFun d π)) ∧
      AntitoneOn (convResolvent (kernelFun d π)) (Ici 0) ∧
      (∀ t ≥ 0, 0 ≤ convResolvent (kernelFun d π) t ∧
        convResolvent (kernelFun d π) t ≤ kernelFun d π 0) ∧
      BddAbove (convResolvent (kernelFun d π) '' Ici 0) := by
  have hccm := convResolvent_kernelFun_isContinuousCompletelyMonotoneOnIoi hd hπ_pos hπ_sum
    hdπ_sum hd2π_sum
  refine ⟨fun t ht ↦ summable_convPow_kernelFun hd hπ_pos hπ_sum hdπ_sum hd2π_sum ht,
    hccm.continuousOn, hccm.isCompletelyMonotoneOnIoi, hccm.antitoneOn, fun t ht ↦ ?_, ?_⟩
  · exact ⟨convResolvent_kernelFun_nonneg hd hπ_pos hπ_sum hdπ_sum ht,
      (hccm.le_apply_zero ht).trans_eq convResolvent_kernelFun_at_zero⟩
  · refine ⟨kernelFun d π 0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (hccm.le_apply_zero (mem_Ici.mp ht)).trans_eq convResolvent_kernelFun_at_zero

end KernelAndResolvent

/-! ### 3. Volterra Resolvent Equation -/

section VolterraResolvent

private lemma intervalIntegrable_mul_of_continuousOn_Ici {g z : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) {t : ℝ} (ht : 0 ≤ t) (hz : IntegrableOn z (Icc 0 t) volume) :
    IntervalIntegrable (fun s ↦ g (t - s) * z s) volume 0 t := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.mono Icc_subset_Ici_self)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have h1 : ContinuousOn (fun s ↦ g (t - s)) (Ioc 0 t) :=
    hg.comp (continuous_const.sub continuous_id).continuousOn
      fun s hs ↦ mem_Ici.mpr (sub_nonneg.mpr hs.2)
  exact (hz.mono_set Ioc_subset_Icc_self).bdd_mul (c := max M 0)
    (h1.aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
      (hM _ ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩).trans (le_max_left _ _))

private lemma integral_Ioc_abs_conv_le {g w : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (hg_nn : ∀ s ≥ 0, 0 ≤ g s) {T : ℝ} (hT : 0 ≤ T) (hw : IntegrableOn w (Icc 0 T) volume) :
    ∫ t in Ioc 0 T, |conv g w t| ≤ (∫ u in Ioc 0 T, g u) * ∫ s in Ioc 0 T, |w s| := by
  let clamp : ℝ → ℝ := fun u ↦ min T (max 0 u)
  have hcm : ∀ u, clamp u ∈ Icc 0 T := fun u ↦ ⟨le_min hT (le_max_left 0 u), min_le_left T _⟩
  let g₁ : ℝ → ℝ := fun u ↦ g (clamp u)
  have hg₁_cont : Continuous g₁ := hg.comp_continuous
    (continuous_const.min (continuous_const.max continuous_id)) fun u ↦ mem_Ici.mpr (hcm u).1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.mono Icc_subset_Ici_self)
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  have hwIoc : IntegrableOn w (Ioc 0 T) volume := hw.mono_set Ioc_subset_Icc_self
  let Φ : ℝ → ℝ → ℝ := fun t s ↦ (if s ≤ t then g₁ (t - s) else 0) * |w s|
  have hΦ_int : Integrable (Function.uncurry Φ) (μ.prod μ) :=
    integrable_prod_ite_mul (K := fun t s ↦ g₁ (t - s)) (M := M)
      (hg₁_cont.measurable.comp (measurable_fst.sub measurable_snd))
      (fun t s _ ↦ hM _ (hcm _)) hwIoc.norm (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  have hconv_int : IntegrableOn (fun t ↦ |conv g w t|) (Ioc 0 T) volume :=
    ((integrableOn_conv_Icc_of_continuousOn hg hT hw).mono_set Ioc_subset_Icc_self).norm
  have hpt : ∀ t ∈ Ioc 0 T, |conv g w t| ≤ ∫ s, Φ t s ∂μ := by
    intro t ht
    rw [conv_apply, intervalIntegral.integral_of_le ht.1.le, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    have hsub : Ioc 0 t ⊆ Ioc 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
    conv_lhs => rw [← Measure.restrict_restrict_of_subset hsub,
      ← integral_indicator (measurableSet_Ioc : MeasurableSet (Ioc 0 t))]
    change ∫ s in Ioc 0 T, (Ioc 0 t).indicator (fun s ↦ ‖g (t - s) * w s‖) s =
      ∫ s in Ioc 0 T, Φ t s
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    by_cases hst : s ≤ t
    · have hm : s ∈ Ioc 0 t := ⟨hs.1, hst⟩
      have hc : clamp (t - s) = t - s := by
        simp [clamp, max_eq_right (sub_nonneg.mpr hst),
          min_eq_right (by linarith [hs.1, ht.2] : t - s ≤ T)]
      simp only [Φ, hst, ↓reduceIte, Set.indicator_of_mem hm, g₁, hc, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (hg_nn _ (sub_nonneg.mpr hst))]
    · simp [Φ, hst]
  have hle1 : ∫ t in Ioc 0 T, |conv g w t| ≤ ∫ t, ∫ s, Φ t s ∂μ ∂μ :=
    setIntegral_mono_on hconv_int hΦ_int.integral_prod_left measurableSet_Ioc hpt
  have hgIoc : IntegrableOn g (Ioc 0 T) volume :=
    ((hg.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hle2 : ∫ s, ∫ t, Φ t s ∂μ ∂μ ≤ ∫ s in Ioc 0 T, (∫ u in Ioc 0 T, g u) * |w s| := by
    refine setIntegral_mono_on hΦ_int.integral_prod_right (hwIoc.norm.const_mul _)
      measurableSet_Ioc fun s hs ↦ ?_
    have hinner : ∫ t in Ioc 0 T, Φ t s = (∫ t in Ioc s T, g (t - s)) * |w s| := by
      have hsub : Icc s T ⊆ Ioc 0 T := fun t ht ↦ ⟨lt_of_lt_of_le hs.1 ht.1, ht.2⟩
      conv_rhs =>
        rw [← integral_mul_const, Measure.restrict_congr_set Ioc_ae_eq_Icc,
          ← Measure.restrict_restrict_of_subset hsub, ← integral_indicator measurableSet_Icc]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      by_cases hst : s ≤ t
      · have hm : t ∈ Icc s T := ⟨hst, ht.2⟩
        have hc : clamp (t - s) = t - s := by
          simp [clamp, max_eq_right (sub_nonneg.mpr hst),
            min_eq_right (by linarith [hs.1, ht.2] : t - s ≤ T)]
        simp [Φ, hst, g₁, hc, Set.indicator_of_mem hm]
      · simp [Φ, hst]
    have hshift : ∫ t in Ioc s T, g (t - s) = ∫ u in Ioc 0 (T - s), g u := by
      rw [← intervalIntegral.integral_of_le hs.2,
        ← intervalIntegral.integral_of_le (sub_nonneg.mpr hs.2),
        intervalIntegral.integral_comp_sub_right g s, sub_self]
    have hsub_u : Ioc 0 (T - s) ⊆ Ioc 0 T := fun u hu ↦ ⟨hu.1, by linarith [hu.2, hs.1]⟩
    have hmono_u : ∫ u in Ioc 0 (T - s), g u ≤ ∫ u in Ioc 0 T, g u :=
      setIntegral_mono_set hgIoc
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ hg_nn u hu.1.le)
        hsub_u.eventuallySubset
    rw [hinner, hshift]; exact mul_le_mul_of_nonneg_right hmono_u (abs_nonneg _)
  calc ∫ t in Ioc 0 T, |conv g w t|
      ≤ ∫ t, ∫ s, Φ t s ∂μ ∂μ := hle1
    _ = ∫ s, ∫ t, Φ t s ∂μ ∂μ := integral_integral_swap hΦ_int
    _ ≤ ∫ s in Ioc 0 T, (∫ u in Ioc 0 T, g u) * |w s| := hle2
    _ = (∫ u in Ioc 0 T, g u) * ∫ s in Ioc 0 T, |w s| := integral_const_mul _ _

private lemma integral_Ioc_convPowNat_kernelFun_le {d π : ℕ → ℝ} (hd : ∀ j, 1 ≤ d j)
    (hπ_pos : ∀ j, 0 < π j) (hπ_sum : HasSum π 1) (hdπ_sum : Summable (fun j ↦ d j * π j))
    (hd2π_sum : Summable (fun j ↦ (d j) ^ 2 * π j)) (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ u in Ioc 0 T, convPowNat (kernelFun d π) n u ≤
      (kernelFun d π 0 * T) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hk_cont : ContinuousOn (kernelFun d π) (Ici 0) :=
    kernelFun_continuousOn_Ici hd hπ_pos hd2π_sum
  have hn_int : IntegrableOn (convPowNat (kernelFun d π) n) (Ioc 0 T) volume :=
    ((convPowNat_continuousOn_Ici hk_cont n).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hmono : ∫ u in Ioc 0 T, convPowNat (kernelFun d π) n u ≤
      ∫ u in Ioc 0 T, (kernelFun d π 0) ^ (n + 1) * u ^ n / (n.factorial : ℝ) :=
    setIntegral_mono_on hn_int (Continuous.integrableOn_Icc (by fun_prop) |>.mono_set
      Ioc_subset_Icc_self) measurableSet_Ioc fun u hu ↦
      convPowNat_kernelFun_le_pow hd hπ_pos hπ_sum hdπ_sum hd2π_sum n hu.1.le
  refine hmono.trans_eq ?_
  rw [← intervalIntegral.integral_of_le hT]
  have hrw : (fun u : ℝ ↦ (kernelFun d π 0) ^ (n + 1) * u ^ n / (n.factorial : ℝ)) =
      fun u : ℝ ↦ ((kernelFun d π 0) ^ (n + 1) / (n.factorial : ℝ)) * u ^ n := by ext u; ring
  rw [hrw, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
    sub_zero, Nat.factorial_succ]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast; rw [mul_pow]; field_simp [hfac, hn1]

private lemma conv_ae_congr_right {k w₁ w₂ : ℝ → ℝ}
    (hw : w₁ =ᵐ[volume.restrict (Ici 0)] w₂) {t : ℝ} (ht : 0 ≤ t) :
    conv k w₁ t = conv k w₂ t := by
  rw [conv_apply, intervalIntegral.integral_of_le ht,
    conv_apply, intervalIntegral.integral_of_le ht]
  refine integral_congr_ae ?_
  have hsub : volume.restrict (Ioc 0 t) ≤ volume.restrict (Ici 0) :=
    Measure.restrict_mono (Ioc_subset_Icc_self.trans Icc_subset_Ici_self) le_rfl
  filter_upwards [ae_mono hsub hw] with s hs; rw [hs]

/-- **Volterra resolvent equation** on the half-line $[0, \infty)$.
Under the hypotheses of `lemma_convolution`, for every $f \in L^1_{\mathrm{loc}}([0, \infty))$,
the function $y = f + \rho \ast f$ belongs to $L^1_{\mathrm{loc}}([0, \infty))$, solves
$y(t) = f(t) + (k \ast y)(t)$ for all $t \ge 0$, and is the unique locally integrable solution on
$[0, \infty)$ up to null sets. -/
theorem proposition_volterra_resolvent {d π : ℕ → ℝ} (hd : ∀ j, 1 ≤ d j) (hπ_pos : ∀ j, 0 < π j)
    (hπ_sum : HasSum π 1) (hdπ_sum : Summable (fun j ↦ d j * π j))
    (hd2π_sum : Summable (fun j ↦ (d j) ^ 2 * π j)) {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Ici 0) volume) :
    let k := kernelFun d π
    let ρ := convResolvent k
    let y : ℝ → ℝ := fun t ↦ f t + conv ρ f t
    LocallyIntegrableOn y (Ici 0) volume ∧
      (∀ t ≥ 0, y t = f t + conv k y t) ∧
      (∀ y' : ℝ → ℝ, LocallyIntegrableOn y' (Ici 0) volume →
        (∀ᵐ t ∂(volume.restrict (Ici 0)), y' t = f t + conv k y' t) →
        ∀ᵐ t ∂(volume.restrict (Ici 0)), y' t = y t) := by
  dsimp only
  let k := kernelFun d π
  let ρ := convResolvent k
  let y : ℝ → ℝ := fun t ↦ f t + conv ρ f t
  have hk_cont : ContinuousOn k (Ici 0) := kernelFun_continuousOn_Ici hd hπ_pos hd2π_sum
  have hρ_cont : ContinuousOn ρ (Ici 0) :=
    convResolvent_kernelFun_continuousOn_Ici hd hπ_pos hπ_sum hdπ_sum hd2π_sum
  have hk_nn : ∀ s ≥ 0, 0 ≤ k s := fun s _ ↦ kernelFun_nonneg hd hπ_pos hπ_sum hdπ_sum s
  have hy_loc : LocallyIntegrableOn y (Ici 0) volume :=
    hf.add (locallyIntegrableOn_conv_of_continuousOn hρ_cont hf)
  have hy_sol : ∀ t ≥ 0, y t = f t + conv k y t := by
    intro t ht
    have hfIcc : IntegrableOn f (Icc 0 t) volume :=
      (hf.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc
    have hint_k_f := intervalIntegrable_mul_of_continuousOn_Ici hk_cont ht hfIcc
    have hint_kρ_f := intervalIntegrable_mul_of_continuousOn_Ici
      (conv_continuousOn_Ici hk_cont hρ_cont) ht hfIcc
    have hint_k_ρf := intervalIntegrable_mul_of_continuousOn_Ici hk_cont ht
      (integrableOn_conv_Icc_of_continuousOn hρ_cont ht hfIcc)
    have hsplit_ρ : conv ρ f t = conv (k + conv k ρ) f t := by
      rw [conv_apply, conv_apply]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht] at hs; dsimp only [ρ, k]
      rw [Pi.add_apply, convResolvent_kernelFun_eq_add_conv hd hπ_pos hπ_sum hdπ_sum hd2π_sum
        (sub_nonneg.mpr hs.2)]
    change f t + conv ρ f t = f t + conv k (f + conv ρ f) t
    rw [conv_add_right hint_k_f hint_k_ρf, ← conv_assoc_of_continuousOn hk_cont hρ_cont hf ht,
      ← conv_add_left hint_k_f hint_kρ_f, ← hsplit_ρ]
  refine ⟨hy_loc, hy_sol, ?_⟩
  intro y' hy'_loc hy'_ae
  let w : ℝ → ℝ := fun t ↦ y' t - y t
  have hw_loc : LocallyIntegrableOn w (Ici 0) volume := hy'_loc.sub hy_loc
  have hw_ae : w =ᵐ[volume.restrict (Ici 0)] conv k w := by
    filter_upwards [hy'_ae, ae_restrict_mem measurableSet_Ici] with t ht_eq ht0
    have h0 : 0 ≤ t := mem_Ici.mp ht0
    have hint_k : ∀ z : ℝ → ℝ, LocallyIntegrableOn z (Ici 0) volume →
        IntervalIntegrable (fun s ↦ k (t - s) * z s) volume 0 t := fun z hz ↦
      intervalIntegrable_mul_of_continuousOn_Ici hk_cont h0
        ((hz.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
    have hsub_conv : conv k y' t - conv k y t = conv k w t := by
      simp only [conv_apply, w, mul_sub]
      exact (intervalIntegral.integral_sub (hint_k y' hy'_loc) (hint_k y hy_loc)).symm
    dsimp only [w]; rw [ht_eq, hy_sol t h0]; linarith [hsub_conv]
  have hiter : ∀ n : ℕ, ∀ t ≥ 0, conv k w t = conv (convPowNat k n) w t := by
    intro n
    induction n with
    | zero => intro t _; rfl
    | succ n ih =>
      intro t ht
      change conv k w t = conv (conv k (convPowNat k n)) w t
      rw [conv_assoc_of_continuousOn hk_cont (convPowNat_continuousOn_Ici hk_cont n) hw_loc ht]
      exact conv_ae_congr_right
        (hw_ae.trans (ae_restrict_of_forall_mem measurableSet_Ici fun s hs ↦ ih s (mem_Ici.mp hs)))
        ht
  have hw_Ioc_zero : ∀ N : ℕ, w =ᵐ[volume.restrict (Ioc 0 ((N : ℝ) + 1))] 0 := by
    intro N
    let T : ℝ := (N : ℝ) + 1
    have hT : 0 ≤ T := by positivity
    have hwIcc : IntegrableOn w (Icc 0 T) volume :=
      (hw_loc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc
    have hlim : Tendsto (fun n : ℕ ↦ (k 0 * T) ^ (n + 1) / ((n + 1).factorial : ℝ))
        atTop (𝓝 0) :=
      (Real.summable_pow_div_factorial (k 0 * T) : Summable _).tendsto_atTop_zero.comp
        (tendsto_add_atTop_nat 1)
    obtain ⟨n, hn⟩ := (hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    have hwae_n : w =ᵐ[volume.restrict (Ioc 0 T)] conv (convPowNat k n) w := by
      have hsub : volume.restrict (Ioc 0 T) ≤ volume.restrict (Ici 0) :=
        Measure.restrict_mono (Ioc_subset_Icc_self.trans Icc_subset_Ici_self) le_rfl
      filter_upwards [ae_mono hsub hw_ae, ae_restrict_mem measurableSet_Ioc] with t ht hm
      exact ht.trans (hiter n t hm.1.le)
    have hint_eq : ∫ t in Ioc 0 T, |w t| = ∫ t in Ioc 0 T, |conv (convPowNat k n) w t| :=
      integral_congr_ae (hwae_n.mono fun t ht ↦ congrArg abs ht)
    have hbound : ∫ t in Ioc 0 T, |w t| ≤ (1 / 2) * ∫ s in Ioc 0 T, |w s| := by
      conv_lhs => rw [hint_eq]
      refine (integral_Ioc_abs_conv_le (convPowNat_continuousOn_Ici hk_cont n)
        (fun s hs ↦ convPowNat_nonneg hk_nn n hs) hT hwIcc).trans ?_
      exact mul_le_mul_of_nonneg_right
        ((integral_Ioc_convPowNat_kernelFun_le hd hπ_pos hπ_sum hdπ_sum hd2π_sum n hT).trans hn)
        (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _)
    have hzero : ∫ t in Ioc 0 T, |w t| = 0 :=
      le_antisymm (by linarith) (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _)
    have hzero_ae : (fun t ↦ |w t|) =ᵐ[volume.restrict (Ioc 0 T)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ abs_nonneg _)
        (hwIcc.mono_set Ioc_subset_Icc_self).norm).mp hzero
    filter_upwards [hzero_ae] with t ht; exact abs_eq_zero.mp ht
  have hw_Ioi : w =ᵐ[volume.restrict (Ioi 0)] 0 := by
    have hall : ∀ᵐ t ∂volume, ∀ N : ℕ, t ∈ Ioc 0 ((N : ℝ) + 1) → w t = 0 :=
      ae_all_iff.mpr fun N ↦ (ae_restrict_iff' measurableSet_Ioc).mp (hw_Ioc_zero N)
    change ∀ᵐ t ∂volume.restrict (Ioi 0), w t = 0
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hall] with t ht h0
    obtain ⟨N, hN⟩ := exists_nat_gt t; exact ht N ⟨h0, by linarith⟩
  have hw_Ici : w =ᵐ[volume.restrict (Ici 0)] 0 := by
    rwa [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  filter_upwards [hw_Ici] with t ht; exact sub_eq_zero.mp ht

/-- Pointwise uniqueness on $[0, \infty)$ for continuous/everywhere solutions of the Volterra
equation $y' = f + k \ast y'$ with $y' \in L^1_{\mathrm{loc}}([0, \infty))$. -/
theorem volterra_resolvent_unique_everywhere {d π : ℕ → ℝ} (hd : ∀ j, 1 ≤ d j)
    (hπ_pos : ∀ j, 0 < π j) (hπ_sum : HasSum π 1) (hdπ_sum : Summable (fun j ↦ d j * π j))
    (hd2π_sum : Summable (fun j ↦ (d j) ^ 2 * π j)) {f y' : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Ici 0) volume)
    (hy' : LocallyIntegrableOn y' (Ici 0) volume)
    (hsol : ∀ t ≥ 0, y' t = f t + conv (kernelFun d π) y' t) :
    ∀ t ≥ 0, y' t = f t + conv (convResolvent (kernelFun d π)) f t := by
  obtain ⟨_, hy_sol, huniq⟩ :=
    proposition_volterra_resolvent hd hπ_pos hπ_sum hdπ_sum hd2π_sum hf
  have hae : y' =ᵐ[volume.restrict (Ici 0)]
      fun t ↦ f t + conv (convResolvent (kernelFun d π)) f t :=
    huniq y' hy' (ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦ hsol t (mem_Ici.mp ht))
  intro t ht
  rw [hsol t ht, conv_ae_congr_right hae ht]
  exact (hy_sol t ht).symm

end VolterraResolvent

end Papers.arxiv_2609_00425

end
