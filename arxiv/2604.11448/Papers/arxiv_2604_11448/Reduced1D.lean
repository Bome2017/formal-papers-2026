module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "$p$-variational capacity
   of interior condensers and geometric reduction by a fixed phase", arXiv:2604.11448v1,
   https://arxiv.org/abs/2604.11448v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_11448/README.md.
-/

public import Papers.arxiv_2604_11448.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.Coarea.Integral

/-!
# One-Dimensional Reduction of Phase-Induced $p$-Variational Capacity

Formalization of the one-dimensional reduced variational problem associated with a fixed
Lipschitz phase $\theta : \overline{\Omega} \to \mathbb{R}$ on a bounded open set
$\Omega \subset \mathbb{R}^n$, including the truncated Lipschitz composition chain rule, the
rigorous fibered coarea energy identity, the explicit formula and optimal profile for
$\mathrm{cap}_{p,\theta}(a,b)$, weight-vanishing collapse, and Lipschitz approximation.

## Main declarations

- `IsW11On.ae_hasDerivAt`, `IsW11On.integral_deriv_eq_sub`, `IsW11On.of_lipschitzOnWith`:
  fundamental calculus properties of $W^{1,1}(a, b)$ profiles.
- `truncatedProfile`, `lipschitzWith_truncatedProfile`, `mem_w1p_comp_phase_and_gradient_ae`:
  truncated extension $\widetilde{v}$ and $W^{1,p}(\Omega)$ Sobolev-Lipschitz chain rule.
- `dirichletEnergy_comp_phase_eq_reducedEnergy`: rigorous coarea identity equating the
  $n$-dimensional $p$-Dirichlet energy of $\widetilde{v} \circ \theta$ with
  $\mathcal{E}_{p,\theta}(v; a, b)$.
- `reducedCapacity_eq_rpow_reducedResistance`, `optimalProfile_isW11On_and_minimizes`:
  structure theorem $\mathrm{cap}_{p,\theta}(a,b) = R_{p,\theta}(a,b)^{1-p}$ and optimality of
  $v_*(t) = R_{p,\theta}(a,t)/R_{p,\theta}(a,b)$ in the transmissive regime.
- `reducedCapacity_eq_zero_of_ae_on_pos_measure_energyWeight_eq_zero`,
  `reducedCapacity_eq_sInf_lipschitz`: weight-vanishing collapse and Lipschitz approximation for
  $\mathrm{cap}_{p,\theta}(a, b)$.

## Source correspondence

- `00_intro_capacidad_fase.tex` (Theorem 1.1).
- `20_reduccion_1d_capacidad.tex` (Lemma 3.2, Proposition 3.3, Remark 3.5, Lemma 3.6).
-/

public section

namespace Papers.arxiv_2604_11448

open scoped ENNReal NNReal Topology intervalIntegral
open MeasureTheory Set Filter TopologicalSpace TauCeti

section W11Calculus

/-- Every $v \in W^{1,1}(a, b)$ is classically differentiable almost everywhere on $(a, b)$, with
classical derivative equal almost everywhere to its integrable weak derivative. -/
theorem IsW11On.ae_hasDerivAt {a b : ℝ} {v : ℝ → ℝ} (hv : IsW11On a b v) (hab : a ≤ b) :
    ∃ v' : ℝ → ℝ, IntegrableOn v' (Ioo a b) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt v (v' t) t) ∧
      (deriv v =ᵐ[volume.restrict (Ioo a b)] v') := by
  rw [isW11On_def] at hv
  rcases hv with ⟨hv_cont, v', hv'_int, hv'_weak⟩
  have hae := hv'_weak.ae_hasDerivAt (hv_cont.mono Ioo_subset_Icc_self) EventuallyEq.rfl hab
  have hae_ioo : ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt v (v' t) t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae] with t ht ht_mem
    exact ht (uIoc_of_le hab ▸ Ioo_subset_Ioc_self ht_mem)
  refine ⟨v', hv'_int, hae_ioo, ?_⟩
  filter_upwards [hae_ioo] with t ht
  exact ht.deriv

/-- Fundamental theorem of calculus on $[a, b]$ for $v \in W^{1,1}(a, b)$: for all
$s, t \in [a, b]$, $\int_s^t v'(r)\,\mathrm{d}r = v(t) - v(s)$. -/
theorem IsW11On.integral_deriv_eq_sub {a b : ℝ} {v : ℝ → ℝ} (hv : IsW11On a b v) (hab : a ≤ b)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ∫ r in s..t, deriv v r = v t - v s := by
  rw [isW11On_def] at hv
  rcases hv with ⟨hv_cont, v', hv'_int, hv'_weak⟩
  have hae := hv'_weak.ae_hasDerivAt (hv_cont.mono Ioo_subset_Icc_self) EventuallyEq.rfl hab
  have hvv' : deriv v =ᵐ[volume.restrict (Ioo a b)] v' := by
    change ∀ᵐ r ∂volume.restrict (Ioo a b), deriv v r = v' r
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae] with r hr hr_mem
    exact (hr (uIoc_of_le hab ▸ Ioo_subset_Ioc_self hr_mem)).deriv
  have hftc : ∫ r in s..t, v' r = v t - v s :=
    hv'_weak.integral_eq_sub hv'_int hv_cont EventuallyEq.rfl hs ht
  have huIoc : uIoc s t ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)
  have hae_icc : deriv v =ᵐ[volume.restrict (Icc a b)] v' := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hvv'
  have hae_uioc : deriv v =ᵐ[volume.restrict (uIoc s t)] v' :=
    ae_restrict_of_ae_restrict_of_subset huIoc hae_icc
  rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae_uioc), hftc]

/-- Every function $v : \mathbb{R} \to \mathbb{R}$ that is Lipschitz on $[a, b]$ belongs to
$W^{1,1}(a, b)$. -/
theorem IsW11On.of_lipschitzOnWith {a b : ℝ} {K : ℝ≥0} {v : ℝ → ℝ}
    (hv : LipschitzOnWith K v (Icc a b)) :
    IsW11On a b v := by
  rw [isW11On_def]
  have hv_ioo : LipschitzOnWith K v (Ioo a b) := hv.mono Ioo_subset_Icc_self
  refine ⟨hv.continuousOn, deriv v, ?_, ?_⟩
  · have hmeas : AEStronglyMeasurable (deriv v) (volume.restrict (Ioo a b)) :=
      (measurable_deriv v).aestronglyMeasurable
    have hbound : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖deriv v t‖ ≤ (K : ℝ) := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun t ht => ?_
      exact norm_deriv_le_of_lipschitzOn (isOpen_Ioo.mem_nhds ht) hv_ioo
    exact Integrable.of_bound hmeas (K : ℝ) hbound
  · let Ω₀ : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
    have hloc : LocallyLipschitzOn (Ω₀ : Set ℝ) v :=
      fun _ _ => ⟨K, (Ω₀ : Set ℝ), self_mem_nhdsWithin, hv_ioo⟩
    have hfderiv := hloc.hasWeakFDerivOn_fderiv (μ := volume)
    have hline := hasWeakFDerivOn_iff.mp hfderiv 1
    simpa [Ω₀, fderiv_apply_one_eq_deriv] using hline

end W11Calculus

section TruncatedExtension

variable {n : ℕ}

/-- The truncated extension $\widetilde{v} : \mathbb{R} \to \mathbb{R}$ of a profile
$v : [a, b] \to \mathbb{R}$, equal to $0$ for $t \le a$, $v(t)$ for $a < t < b$, and $1$ for
$t \ge b$. -/
@[expose] noncomputable def truncatedProfile (a b : ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ a then 0 else if t < b then v t else 1

theorem truncatedProfile_def (a b : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    truncatedProfile a b v t = if t ≤ a then 0 else if t < b then v t else 1 :=
  rfl

@[simp]
theorem truncatedProfile_of_le {a b : ℝ} (v : ℝ → ℝ) {t : ℝ} (ht : t ≤ a) :
    truncatedProfile a b v t = 0 := by
  rw [truncatedProfile_def]
  exact ite_eq_left_iff.mpr fun h => absurd ht h

@[simp]
theorem truncatedProfile_of_mem_Ioo {a b : ℝ} (v : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioo a b) :
    truncatedProfile a b v t = v t := by
  rw [truncatedProfile_def, ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr ht.1))]
  exact ite_eq_left_iff.mpr fun h => absurd ht.2 h

@[simp]
theorem truncatedProfile_of_ge {a b : ℝ} (hab : a < b) (v : ℝ → ℝ) {t : ℝ} (ht : b ≤ t) :
    truncatedProfile a b v t = 1 := by
  rw [truncatedProfile_def,
    ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr (lt_of_lt_of_le hab ht)))]
  exact ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr ht)

private theorem truncatedProfile_eq_comp_clamp {a b : ℝ} (hab : a < b) {v : ℝ → ℝ}
    (hva : v a = 0) (hvb : v b = 1) (t : ℝ) :
    truncatedProfile a b v t = v (max a (min b t)) := by
  by_cases hta : t ≤ a
  · rw [truncatedProfile_of_le v hta, min_eq_right (le_trans hta hab.le), max_eq_left hta, hva]
  · push Not at hta
    by_cases htb : t < b
    · rw [truncatedProfile_of_mem_Ioo v ⟨hta, htb⟩, min_eq_right htb.le, max_eq_right hta.le]
    · push Not at htb
      rw [truncatedProfile_of_ge hab v htb, min_eq_left htb, max_eq_right hab.le, hvb]

/-- If $v : [a, b] \to \mathbb{R}$ is $K$-Lipschitz with $v(a) = 0$ and $v(b) = 1$, then its
truncated extension $\widetilde{v}$ is globally $K$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_truncatedProfile {a b : ℝ} (hab : a < b) {K : ℝ≥0} {v : ℝ → ℝ}
    (hv : LipschitzOnWith K v (Icc a b)) (hva : v a = 0) (hvb : v b = 1) :
    LipschitzWith K (truncatedProfile a b v) := by
  have hclamp_lip : LipschitzWith 1 (fun t : ℝ => max a (min b t)) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro s t
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    refine (abs_max_sub_max_le_max a (min b s) a (min b t)).trans ?_
    rw [sub_self, abs_zero]
    refine max_le (abs_nonneg _) ?_
    rcases le_total b s with hbs | hsb <;> rcases le_total b t with hbt | htb
    · simp [min_eq_left hbs, min_eq_left hbt]
    · rw [min_eq_left hbs, min_eq_right htb, abs_le]
      constructor <;> linarith [le_abs_self (s - t), neg_abs_le (s - t)]
    · rw [min_eq_right hsb, min_eq_left hbt, abs_le]
      constructor <;> linarith [le_abs_self (s - t), neg_abs_le (s - t)]
    · simp [min_eq_right hsb, min_eq_right htb]
  have hclamp_mem : ∀ t : ℝ, max a (min b t) ∈ Icc a b := fun t =>
    ⟨le_max_left a _, max_le hab.le (min_le_left b t)⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro s t
  rw [truncatedProfile_eq_comp_clamp hab hva hvb s, truncatedProfile_eq_comp_clamp hab hva hvb t]
  calc
    dist (v (max a (min b s))) (v (max a (min b t)))
      ≤ K * dist (max a (min b s)) (max a (min b t)) :=
        hv.dist_le_mul _ (hclamp_mem s) _ (hclamp_mem t)
    _ ≤ K * (1 * dist s t) := by
        gcongr
        exact hclamp_lip.dist_le_mul s t
    _ = K * dist s t := by ring

private theorem deriv_truncatedProfile_of_lt {a b : ℝ} (v : ℝ → ℝ) {t : ℝ} (ht : t < a) :
    deriv (truncatedProfile a b v) t = 0 := by
  have hev : truncatedProfile a b v =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact truncatedProfile_of_le v hs.le
  rw [hev.deriv_eq, deriv_const]

private theorem deriv_truncatedProfile_of_gt {a b : ℝ} (hab : a < b) (v : ℝ → ℝ) {t : ℝ}
    (ht : b < t) :
    deriv (truncatedProfile a b v) t = 0 := by
  have hev : truncatedProfile a b v =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact truncatedProfile_of_ge hab v hs.le
  rw [hev.deriv_eq, deriv_const]

private theorem deriv_truncatedProfile_of_mem_Ioo {a b : ℝ} (v : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ Ioo a b) :
    deriv (truncatedProfile a b v) t = deriv v t := by
  have hev : truncatedProfile a b v =ᶠ[𝓝 t] v := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact truncatedProfile_of_mem_Ioo v hs
  rw [hev.deriv_eq]

private theorem differentiableAt_of_comp_hasDerivAt_one {g : ℝ → ℝ} {t₀ : ℝ}
    (hg : HasDerivAt g 1 t₀) (hg_cont : ∀ᶠ t in 𝓝 t₀, ContinuousAt g t)
    {f : ℝ → ℝ} (hfg : DifferentiableAt ℝ (f ∘ g) t₀) :
    DifferentiableAt ℝ f (g t₀) := by
  set c : ℝ := deriv (f ∘ g) t₀
  have hf_deriv : HasDerivAt f c (g t₀) := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have h1 : Asymptotics.IsLittleO (𝓝 0) (fun h => g (t₀ + h) - g t₀ - h) (fun h => h) := by
      simpa using hasDerivAt_iff_isLittleO_nhds_zero.mp hg
    have h2 : Asymptotics.IsLittleO (𝓝 0)
        (fun h => f (g (t₀ + h)) - f (g t₀) - c * h) (fun h => h) := by
      have hd := hasDerivAt_iff_isLittleO_nhds_zero.mp hfg.hasDerivAt
      simpa [c, Function.comp_apply, mul_comm] using hd
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have h1a := h1.def (by norm_num : (0 : ℝ) < 1 / 2)
    have h1b := h1.def (div_pos hε (by positivity : (0 : ℝ) < 4 * (|c| + 1)))
    have h2a := h2.def (div_pos hε (by norm_num : (0 : ℝ) < 4))
    have hg_cont0 : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt g (t₀ + t) := by
      have hmap : Tendsto (fun t : ℝ => t₀ + t) (𝓝 0) (𝓝 (t₀ + 0)) :=
        (continuous_const.add continuous_id).tendsto 0
      rw [add_zero] at hmap
      exact hmap.eventually hg_cont
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.eventually_nhds_iff_ball.mp (h1a.and (h1b.and (h2a.and hg_cont0)))
    refine Metric.eventually_nhds_iff_ball.mpr ⟨δ / 4, by linarith, fun h hh => ?_⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hmem_ball : ∀ s ∈ Icc (-2 * |h|) (2 * |h|), s ∈ Metric.ball (0 : ℝ) δ := fun s hs => by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      have hs_abs : |s| ≤ 2 * |h| := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
      linarith
    have hcont : ContinuousOn (fun s => g (t₀ + s) - g t₀) (Icc (-2 * |h|) (2 * |h|)) := by
      refine ContinuousOn.sub ?_ continuousOn_const
      intro s hs
      exact ((hδ s (hmem_ball s hs)).2.2.2.comp (by fun_prop)).continuousWithinAt
    have hle_left : g (t₀ + (-2 * |h|)) - g t₀ ≤ h := by
      have hest := (hδ (-2 * |h|) (hmem_ball _ (left_mem_Icc.mpr (by linarith [abs_nonneg h])))).1
      simp only [Real.norm_eq_abs] at hest
      have habs_s : abs (-2 * |h|) = 2 * |h| := by
        rw [abs_mul, abs_neg, abs_of_pos two_pos, abs_abs]
      rw [habs_s] at hest
      linarith [(abs_le.mp hest).2, neg_abs_le h]
    have hge_right : h ≤ g (t₀ + 2 * |h|) - g t₀ := by
      have hest := (hδ (2 * |h|) (hmem_ball _ (right_mem_Icc.mpr (by linarith [abs_nonneg h])))).1
      simp only [Real.norm_eq_abs] at hest
      have habs_s : abs (2 * |h|) = 2 * |h| := by
        rw [abs_mul, abs_of_pos two_pos, abs_abs]
      rw [habs_s] at hest
      linarith [(abs_le.mp hest).1, le_abs_self h]
    obtain ⟨t, ht_icc, ht_eq⟩ := intermediate_value_Icc (by linarith [abs_nonneg h]) hcont
      ⟨hle_left, hge_right⟩
    have ht_abs : |t| ≤ 2 * |h| := abs_le.mpr ⟨by linarith [ht_icc.1], ht_icc.2⟩
    have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := hmem_ball t ht_icc
    obtain ⟨_, htb, htc, _⟩ := hδ t ht_ball
    simp only [Real.norm_eq_abs] at htb htc
    have hgt : g (t₀ + t) = g t₀ + h := by linarith
    have hth_eq : g (t₀ + t) - g t₀ - t = h - t := by linarith
    rw [hth_eq, abs_sub_comm] at htb
    have h_c_bound : |c| * |t - h| ≤ (ε / 2) * |h| := by
      have h1_mul : |c| * |t - h| ≤ |c| * (ε / (4 * (|c| + 1)) * |t|) :=
        mul_le_mul_of_nonneg_left htb (abs_nonneg c)
      have h2_mul : |c| * (ε / (4 * (|c| + 1)) * |t|) ≤ (ε / 4) * |t| := by
        have hfrac : |c| / (|c| + 1) ≤ 1 := by
          rw [div_le_one (by linarith [abs_nonneg c])]
          linarith
        have hrew : |c| * (ε / (4 * (|c| + 1)) * |t|) =
            (|c| / (|c| + 1)) * ((ε / 4) * |t|) := by
          field_simp
        calc
          |c| * (ε / (4 * (|c| + 1)) * |t|)
            = (|c| / (|c| + 1)) * ((ε / 4) * |t|) := hrew
          _ ≤ 1 * ((ε / 4) * |t|) := by gcongr
          _ = (ε / 4) * |t| := one_mul _
      have ht_half : (ε / 4) * |t| ≤ (ε / 2) * |h| := by
        nlinarith
      exact h1_mul.trans (h2_mul.trans ht_half)
    have h_fg_bound : |f (g (t₀ + t)) - f (g t₀) - c * t| ≤ (ε / 2) * |h| := by
      nlinarith
    simp only [smul_eq_mul, Real.norm_eq_abs, ← hgt]
    calc
      |f (g (t₀ + t)) - f (g t₀) - h * c|
        = |(f (g (t₀ + t)) - f (g t₀) - c * t) + c * (t - h)| := by ring_nf
      _ ≤ |f (g (t₀ + t)) - f (g t₀) - c * t| + |c * (t - h)| := abs_add_le _ _
      _ = |f (g (t₀ + t)) - f (g t₀) - c * t| + |c| * |t - h| := by rw [abs_mul]
      _ ≤ (ε / 2) * |h| + (ε / 2) * |h| := add_le_add h_fg_bound h_c_bound
      _ = ε * |h| := by ring
  exact hf_deriv.differentiableAt

private theorem gradient_comp_lipschitz_ae {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {Kθ : ℝ≥0} (hθ : LipschitzOnWith Kθ θ (Ω : Set _))
    {f : ℝ → ℝ} {Kf : ℝ≥0} (hf : LipschitzWith Kf f) :
    ∀ᵐ x ∂volume.restrict (Ω : Set _),
      _root_.gradient (f ∘ θ) x = deriv f (θ x) • _root_.gradient θ x := by
  have hcomp_lip : LipschitzOnWith (Kf * Kθ) (f ∘ θ) (Ω : Set _) :=
    hf.comp_lipschitzOnWith hθ
  have hloc_u : LocallyLipschitzOn (Ω : Set _) (f ∘ θ) :=
    fun _ _ => ⟨Kf * Kθ, (Ω : Set _), self_mem_nhdsWithin, hcomp_lip⟩
  have hloc_θ : LocallyLipschitzOn (Ω : Set _) θ :=
    fun _ _ => ⟨Kθ, (Ω : Set _), self_mem_nhdsWithin, hθ⟩
  have hdiff_u := hloc_u.ae_differentiableAt_of_mem (μ := volume) Ω.isOpen
  have hdiff_θ := hloc_θ.ae_differentiableAt_of_mem (μ := volume) Ω.isOpen
  rw [ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [hdiff_u, hdiff_θ] with x hxu hxθ hxΩ
  have hu_at : DifferentiableAt ℝ (f ∘ θ) x := hxu hxΩ
  have hθ_at : DifferentiableAt ℝ θ x := hxθ hxΩ
  by_cases hgrad0 : fderiv ℝ θ x = 0
  · have hgθ0 : _root_.gradient θ x = 0 := by
      simp only [_root_.gradient, hgrad0, map_zero]
    have hfu0 : HasFDerivAt (f ∘ θ) (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have hθo : Asymptotics.IsLittleO (𝓝 (0 : EuclideanSpace ℝ (Fin n)))
          (fun y : EuclideanSpace ℝ (Fin n) => θ (x + y) - θ x)
          (fun y : EuclideanSpace ℝ (Fin n) => y) := by
        have hd := hasFDerivAt_iff_isLittleO_nhds_zero.mp hθ_at.hasFDerivAt
        simpa [hgrad0] using hd
      have hbound : Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℝ (Fin n)))
          (fun y => f (θ (x + y)) - f (θ x) - (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) y)
          (fun y => θ (x + y) - θ x) := by
        rw [Asymptotics.isBigO_iff]
        refine ⟨(Kf : ℝ), Eventually.of_forall fun y => ?_⟩
        simp only [zero_apply, sub_zero, Real.norm_eq_abs, ← Real.dist_eq]
        exact hf.dist_le_mul _ _
      exact hbound.trans_isLittleO hθo
    have hgfu0 : _root_.gradient (f ∘ θ) x = 0 := by
      simp only [_root_.gradient, hfu0.fderiv, map_zero]
    rw [hgfu0, hgθ0, smul_zero]
  · obtain ⟨w, hw⟩ := ContinuousLinearMap.exists_ne_zero hgrad0
    set w₁ : EuclideanSpace ℝ (Fin n) := (fderiv ℝ θ x w)⁻¹ • w
    have hw₁ : fderiv ℝ θ x w₁ = 1 := by
      simp [w₁, map_smul, smul_eq_mul, inv_mul_cancel₀ hw]
    let g : ℝ → ℝ := fun t => θ (x + t • w₁)
    have hline_at : HasDerivAt (fun t : ℝ => x + t • w₁) w₁ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w₁).const_add x
    have hx0 : x + (0 : ℝ) • w₁ = x := by simp
    have hg : HasDerivAt g 1 0 := by
      have hθ_at0 : HasFDerivAt θ (fderiv ℝ θ x) (x + (0 : ℝ) • w₁) := by
        rw [hx0]
        exact hθ_at.hasFDerivAt
      have hc : HasDerivAt (θ ∘ fun t : ℝ => x + t • w₁) 1 0 := by
        simpa [hw₁] using hθ_at0.comp_hasDerivAt 0 hline_at
      exact hc
    have hg_cont : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt g t := by
      have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • w₁ ∈ (Ω : Set _) :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
          (by simpa using Ω.isOpen.mem_nhds hxΩ)
      filter_upwards [hmem] with t ht
      have h1 : ContinuousAt θ (x + t • w₁) := hθ.continuousOn.continuousAt (Ω.isOpen.mem_nhds ht)
      have h2 : ContinuousAt (fun s : ℝ => x + s • w₁) t := by fun_prop
      exact ContinuousAt.comp (g := θ) (f := fun s : ℝ => x + s • w₁) h1 h2
    have hfg : DifferentiableAt ℝ (f ∘ g) 0 := by
      have heq : f ∘ g = (f ∘ θ) ∘ fun t : ℝ => x + t • w₁ := rfl
      have hu_at0 : DifferentiableAt ℝ (f ∘ θ) (x + (0 : ℝ) • w₁) := by
        rw [hx0]
        exact hu_at
      rw [heq]
      exact hu_at0.comp 0 hline_at.differentiableAt
    have hf_at : DifferentiableAt ℝ f (θ x) := by
      simpa [g] using differentiableAt_of_comp_hasDerivAt_one hg hg_cont hfg
    have hfderiv_eq : fderiv ℝ (f ∘ θ) x = deriv f (θ x) • fderiv ℝ θ x :=
      (hf_at.hasDerivAt.comp_hasFDerivAt x hθ_at.hasFDerivAt).fderiv
    simp only [_root_.gradient, hfderiv_eq, map_smul]

/-- **Truncated extension and Lipschitz composition**
(`\label{lem:extension-truncada-composicion}`):
for a Lipschitz phase $\theta$ on $\overline{\Omega}$ and a Lipschitz profile
$v : [a, b] \to \mathbb{R}$ with $v(a) = 0$ and $v(b) = 1$, the composition
$u = \widetilde{v} \circ \theta$ belongs to $W^{1,p}(\Omega)$ and satisfies
$\nabla u(x) = \widetilde{v}'(\theta(x))\,\nabla\theta(x)$ for almost every $x \in \Omega$. -/
theorem mem_w1p_comp_phase_and_gradient_ae {p : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    [Fact (1 ≤ ENNReal.ofReal p)]
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {Kθ : ℝ≥0}
    (hθ : LipschitzOnWith Kθ θ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {a b : ℝ} (hab : a < b) {v : ℝ → ℝ} {Kv : ℝ≥0}
    (hv : LipschitzOnWith Kv v (Icc a b)) (hva : v a = 0) (hvb : v b = 1) :
    ∃ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω (ENNReal.ofReal p),
      (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        (fun x => truncatedProfile a b v (θ x)) ∧
      (W1p.gradient u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        =ᵐ[volume.restrict (Ω : Set _)]
        (fun x => deriv (truncatedProfile a b v) (θ x) • _root_.gradient θ x) := by
  have hfin_Ω : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact hΩ.measure_lt_top
  set vtilde := truncatedProfile a b v
  have hvtilde_lip : LipschitzWith Kv vtilde := lipschitzWith_truncatedProfile hab hv hva hvb
  have hθ_Ω : LipschitzOnWith Kθ θ (Ω : Set _) := hθ.mono subset_closure
  have hu_lip : LipschitzOnWith (Kv * Kθ) (vtilde ∘ θ) (Ω : Set _) :=
    hvtilde_lip.comp_lipschitzOnWith hθ_Ω
  have hu_bound : ∀ x : EuclideanSpace ℝ (Fin n), ‖vtilde (θ x)‖ ≤ (Kv : ℝ) * (b - a) := by
    intro x
    dsimp only [vtilde]
    rw [truncatedProfile_eq_comp_clamp hab hva hvb (θ x), Real.norm_eq_abs, ← sub_zero (v _),
      ← hva, ← Real.dist_eq]
    have hmem : max a (min b (θ x)) ∈ Icc a b :=
      ⟨le_max_left a _, max_le hab.le (min_le_left b _)⟩
    calc
      dist (v (max a (min b (θ x)))) (v a)
        ≤ Kv * dist (max a (min b (θ x))) a := hv.dist_le_mul _ hmem a (left_mem_Icc.mpr hab.le)
      _ ≤ (Kv : ℝ) * (b - a) := by
        gcongr
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hmem.1)]
        linarith [hmem.2]
  have hu_memLp : MemLp (fun x => vtilde (θ x)) (ENNReal.ofReal p) (volume.restrict (Ω : Set _)) :=
    MemLp.of_bound (hu_lip.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet)
      ((Kv : ℝ) * (b - a)) (Eventually.of_forall hu_bound)
  have hg_bound : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      ‖_root_.gradient (vtilde ∘ θ) x‖ ≤ ((Kv * Kθ : ℝ≥0) : ℝ) := by
    rw [ae_restrict_iff' Ω.isOpen.measurableSet]
    refine Eventually.of_forall fun x hxΩ => ?_
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    exact norm_fderiv_le_of_lipschitzOn ℝ (Ω.isOpen.mem_nhds hxΩ) hu_lip
  have hg_memLp : MemLp (_root_.gradient (vtilde ∘ θ)) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set _)) :=
    MemLp.of_bound (TauCeti.measurable_gradient (vtilde ∘ θ)).aestronglyMeasurable
      ((Kv * Kθ : ℝ≥0) : ℝ) hg_bound
  have hweak : HasWeakFDerivOn volume Ω (hu_memLp.toLp (fun x => vtilde (θ x)))
      (fun x => innerSL ℝ (hg_memLp.toLp (_root_.gradient (vtilde ∘ θ)) x)) := by
    have hloc : LocallyLipschitzOn (Ω : Set (EuclideanSpace ℝ (Fin n))) (vtilde ∘ θ) :=
      fun _ _ => ⟨Kv * Kθ, (Ω : Set _), self_mem_nhdsWithin, hu_lip⟩
    have hw := hloc.hasWeakFDerivOn_fderiv (μ := volume)
    refine (hw.congr_ae hu_memLp.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg_memLp.coeFn_toLp] with x hx
    rw [hx]
    ext y
    simp [_root_.gradient, innerSL_apply_apply]
  refine ⟨W1p.mk _ _ hweak, ?_, ?_⟩
  · rw [W1p.value_mk]
    exact hu_memLp.coeFn_toLp
  · rw [W1p.gradient_mk]
    filter_upwards [hg_memLp.coeFn_toLp, gradient_comp_lipschitz_ae hθ_Ω hvtilde_lip] with x hx1 hx2
    rw [hx1, hx2]

end TruncatedExtension

section FiberedEnergyIdentity

variable {n : ℕ}

private theorem energyWeight_eq_setLIntegral_regularPhaseSet {p : ℝ} (hp : 1 < p)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (θ : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    energyWeight p Ω θ t =
      ∫⁻ x in regularPhaseSet Ω θ ∩ θ ⁻¹' {t},
        ENNReal.ofReal (‖_root_.gradient θ x‖ ^ (p - 1)) ∂μHE[n - 1] := by
  rw [energyWeight_def]
  have hp1 : p - 1 ≠ 0 := by linarith
  have hreg_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | _root_.gradient θ x ≠ 0} :=
    (measurableSet_singleton 0).compl.preimage (TauCeti.measurable_gradient θ)
  let μ₀ : Measure (EuclideanSpace ℝ (Fin n)) := μHE[n - 1].restrict (levelFiber Ω θ t)
  have hsplit := lintegral_add_compl
    (fun x : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (‖_root_.gradient θ x‖ ^ (p - 1)))
    hreg_meas (μ := μ₀)
  have hcompl_zero :
      ∫⁻ x in {x : EuclideanSpace ℝ (Fin n) | _root_.gradient θ x ≠ 0}ᶜ,
        ENNReal.ofReal (‖_root_.gradient θ x‖ ^ (p - 1)) ∂μ₀ = 0 := by
    refine setLIntegral_eq_zero hreg_meas.compl fun x hx => ?_
    simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_not] at hx
    simp [hx, Real.zero_rpow hp1]
  have hset_eq : {x : EuclideanSpace ℝ (Fin n) | _root_.gradient θ x ≠ 0} ∩ levelFiber Ω θ t =
      regularPhaseSet Ω θ ∩ θ ⁻¹' {t} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_levelFiber_iff, mem_regularPhaseSet_iff,
      mem_preimage, mem_singleton_iff]
    tauto
  rw [hcompl_zero, add_zero, Measure.restrict_restrict hreg_meas, hset_eq] at hsplit
  exact hsplit.symm

private theorem differentiableAt_of_fderiv_ne_zero {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : fderiv ℝ f x ≠ 0) :
    DifferentiableAt ℝ f x := by
  by_contra hnd
  exact h (fderiv_zero_of_not_differentiableAt hnd)

private theorem aemeasurable_energyWeight {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) :
    AEMeasurable (energyWeight p Ω θ) volume := by
  have heq : energyWeight p Ω θ = fun t =>
      ∫⁻ x in regularPhaseSet Ω θ ∩ θ ⁻¹' {t},
        ENNReal.ofReal (‖_root_.gradient θ x‖ ^ (p - 1)) ∂μHE[n - 1] :=
    funext (energyWeight_eq_setLIntegral_regularPhaseSet hp Ω θ)
  rw [heq]
  have hR_meas : MeasurableSet (regularPhaseSet Ω θ) := by
    rw [regularPhaseSet_def]
    exact hΩ.inter ((measurableSet_singleton 0).compl.preimage (TauCeti.measurable_gradient θ))
  have hd : ∀ x ∈ regularPhaseSet Ω θ,
      HasFDerivWithinAt θ (fderiv ℝ θ x) (regularPhaseSet Ω θ) x := by
    intro x hx
    have hne : fderiv ℝ θ x ≠ 0 := by
      intro h0
      exact (mem_regularPhaseSet_iff.mp hx).2 (by simp [_root_.gradient, h0])
    exact (differentiableAt_of_fderiv_ne_zero hne).hasFDerivAt.hasFDerivWithinAt
  have hg : Measurable (fun x : EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal (‖_root_.gradient θ x‖ ^ (p - 1))) :=
    ((TauCeti.measurable_gradient θ).norm.pow_const (p - 1)).ennreal_ofReal
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ ℝ = n - 1 := by
    simp
  simpa [hdim] using
    aemeasurable_setLIntegral_fiber_of_hasFDerivWithinAt volume hR_meas.nullMeasurableSet hd hg

/-- **Rigorous fibered energy identity for Lipschitz profiles**
(`\label{prop:identidad-rigurosa-energia-fibrada}`): if $\theta$ is Lipschitz on
$\overline{\Omega}$, $v : [a, b] \to \mathbb{R}$ is Lipschitz with $v(a) = 0$ and $v(b) = 1$, and
$u \in W^{1,p}(\Omega)$ agrees a.e. in $\Omega$ with $\widetilde{v} \circ \theta$, then
$\int_\Omega |\nabla u(x)|^p\,\mathrm{d}x = \mathcal{E}_{p,\theta}(v; a, b)$. -/
theorem dirichletEnergy_comp_phase_eq_reducedEnergy {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {Kθ : ℝ≥0}
    (hθ : LipschitzOnWith Kθ θ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {a b : ℝ} (hab : a < b) {v : ℝ → ℝ} {Kv : ℝ≥0}
    (hv : LipschitzOnWith Kv v (Icc a b)) (hva : v a = 0) (hvb : v b = 1)
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω (ENNReal.ofReal p))
    (hu_val : (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] (fun x => truncatedProfile a b v (θ x))) :
    dirichletEnergy p u = reducedEnergy p (Ω : Set _) θ v a b := by
  have hp0 : p ≠ 0 := by linarith
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hp1_ne : p - 1 ≠ 0 := hp1_pos.ne'
  set vtilde := truncatedProfile a b v
  have hvtilde_lip : LipschitzWith Kv vtilde := lipschitzWith_truncatedProfile hab hv hva hvb
  have hθ_Ω : LipschitzOnWith Kθ θ (Ω : Set _) := hθ.mono subset_closure
  have hcomp_lip : LipschitzOnWith (Kv * Kθ) (vtilde ∘ θ) (Ω : Set _) :=
    hvtilde_lip.comp_lipschitzOnWith hθ_Ω
  have hloc : LocallyLipschitzOn (Ω : Set (EuclideanSpace ℝ (Fin n))) (vtilde ∘ θ) :=
    fun _ _ => ⟨Kv * Kθ, (Ω : Set _), self_mem_nhdsWithin, hcomp_lip⟩
  have hw1 : HasWeakFDerivOn volume Ω (vtilde ∘ θ) (fun x => innerSL ℝ (W1p.gradient u x)) :=
    (W1p.hasWeakFDerivOn u).congr_ae hu_val
  have hw2 : HasWeakFDerivOn volume Ω (vtilde ∘ θ) (fderiv ℝ (vtilde ∘ θ)) :=
    hloc.hasWeakFDerivOn_fderiv (μ := volume)
  have hu_grad : (W1p.gradient u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[volume.restrict (Ω : Set _)]
      (fun x => deriv vtilde (θ x) • _root_.gradient θ x) := by
    filter_upwards [hw1.ae_eq hw2, gradient_comp_lipschitz_ae hθ_Ω hvtilde_lip] with x hfd hcomp_g
    let d := W1p.gradient u x - _root_.gradient (vtilde ∘ θ) x
    have hdiff0 : ‖d‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, sub_eq_zero]
      have h1 : inner ℝ (W1p.gradient u x) d = fderiv ℝ (vtilde ∘ θ) x d := by
        simpa [innerSL_apply_apply] using DFunLike.congr_fun hfd d
      have h2 : inner ℝ (_root_.gradient (vtilde ∘ θ) x) d = fderiv ℝ (vtilde ∘ θ) x d := by
        simp only [_root_.gradient, InnerProductSpace.toDual_symm_apply]
      exact h1.trans h2.symm
    have hgrad_u : W1p.gradient u x = _root_.gradient (vtilde ∘ θ) x :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))
    exact hgrad_u.trans hcomp_g
  have hdir_ae : dirichletEnergy p u =
      ∫⁻ x in (Ω : Set _),
        ENNReal.ofReal (‖deriv vtilde (θ x) • _root_.gradient θ x‖ ^ p) := by
    rw [dirichletEnergy_def]
    refine lintegral_congr_ae ?_
    filter_upwards [hu_grad] with x hx
    rw [hx]
  let R := regularPhaseSet (Ω : Set _) θ
  have hR_meas : MeasurableSet R := by
    dsimp only [R]
    rw [regularPhaseSet_def]
    exact Ω.isOpen.measurableSet.inter
      ((measurableSet_singleton 0).compl.preimage (TauCeti.measurable_gradient θ))
  let θ₀ : EuclideanSpace ℝ (Fin n) → ℝ :=
    Function.extend Subtype.val ((Ω : Set (EuclideanSpace ℝ (Fin n))).domRestrict θ)
      (fun _ => (0 : ℝ))
  have hθ₀_eq : ∀ x ∈ (Ω : Set _), θ₀ x = θ x := by
    intro x hx
    exact Subtype.coe_injective.extend_apply
      ((Ω : Set (EuclideanSpace ℝ (Fin n))).domRestrict θ) (fun _ => (0 : ℝ)) ⟨x, hx⟩
  have hθ₀_meas : Measurable θ₀ := by
    classical
    intro B hB
    have hpre : θ₀ ⁻¹' B =
        Subtype.val '' (((Ω : Set (EuclideanSpace ℝ (Fin n))).domRestrict θ) ⁻¹' B) ∪
          if (0 : ℝ) ∈ B then (Ω : Set _)ᶜ else ∅ := by
      ext x
      by_cases hx : x ∈ (Ω : Set _)
      · have hext := Subtype.coe_injective.extend_apply
          ((Ω : Set (EuclideanSpace ℝ (Fin n))).domRestrict θ) (fun _ => (0 : ℝ)) ⟨x, hx⟩
        simp only [θ₀, mem_preimage, hext, Set.domRestrict_apply, mem_union, mem_image,
          Subtype.exists, exists_and_right, exists_eq_right, hx, exists_true_left,
          mem_ite_empty_right, mem_compl_iff, not_true_eq_false, and_false, or_false]
      · have hno : ¬ ∃ a : (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (a : EuclideanSpace ℝ (Fin n)) = x := fun ⟨a, ha⟩ => hx (ha ▸ a.2)
        have hext := Function.extend_apply'
          ((Ω : Set (EuclideanSpace ℝ (Fin n))).domRestrict θ) (fun _ => (0 : ℝ)) x hno
        simp only [θ₀, mem_preimage, hext, mem_union, mem_image, Subtype.exists,
          exists_and_right, exists_eq_right, hx, mem_ite_empty_right, mem_compl_iff,
          not_false_eq_true, and_true]
        tauto
    rw [hpre]
    have hcont_sub : Continuous ((Ω : Set (EuclideanSpace ℝ (Fin n))).domRestrict θ) :=
      continuousOn_iff_continuous_domRestrict.mp (hθ.mono subset_closure).continuousOn
    refine ((MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet).measurableSet_image.mpr
      (hcont_sub.measurable hB)).union ?_
    split_ifs
    · exact Ω.isOpen.measurableSet.compl
    · exact MeasurableSet.empty
  let g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (|deriv vtilde (θ₀ x)| ^ p * ‖_root_.gradient θ x‖ ^ (p - 1))
  have hg_meas : Measurable g :=
    (((measurable_deriv vtilde).comp hθ₀_meas).norm.pow_const p |>.mul
      ((TauCeti.measurable_gradient θ).norm.pow_const (p - 1))).ennreal_ofReal
  have hdom_eq :
      (∫⁻ x in (Ω : Set _),
        ENNReal.ofReal (‖deriv vtilde (θ x) • _root_.gradient θ x‖ ^ p)) =
      ∫⁻ x in R, ENNReal.ofReal (fderiv ℝ θ x).adjoint.normDet * g x := by
    have hreg_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | _root_.gradient θ x ≠ 0} :=
      (measurableSet_singleton 0).compl.preimage (TauCeti.measurable_gradient θ)
    have hsplit := lintegral_add_compl
      (fun x : EuclideanSpace ℝ (Fin n) =>
        ENNReal.ofReal (‖deriv vtilde (θ x) • _root_.gradient θ x‖ ^ p))
      hreg_meas (μ := volume.restrict (Ω : Set _))
    have hcompl0 :
        ∫⁻ x in {x : EuclideanSpace ℝ (Fin n) | _root_.gradient θ x ≠ 0}ᶜ,
          ENNReal.ofReal (‖deriv vtilde (θ x) • _root_.gradient θ x‖ ^ p)
            ∂(volume.restrict (Ω : Set _)) = 0 := by
      refine setLIntegral_eq_zero hreg_meas.compl fun x hx => ?_
      simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_not] at hx
      simp [hx, Real.zero_rpow hp0]
    have hsetR : {x : EuclideanSpace ℝ (Fin n) | _root_.gradient θ x ≠ 0} ∩ (Ω : Set _) = R := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, R, mem_regularPhaseSet_iff]
      exact and_comm
    rw [hcompl0, add_zero, Measure.restrict_restrict hreg_meas, hsetR] at hsplit
    rw [← hsplit]
    refine setLIntegral_congr_fun hR_meas fun x hx => ?_
    obtain ⟨hxΩ, hgθ_ne⟩ := mem_regularPhaseSet_iff.mp hx
    have hnorm_pos : 0 < ‖_root_.gradient θ x‖ := norm_pos_iff.mpr hgθ_ne
    have hdet : (fderiv ℝ θ x).adjoint.normDet = ‖_root_.gradient θ x‖ := by
      rw [ContinuousLinearMap.normDet_adjoint_eq_norm, TauCeti.norm_gradient_eq_norm_fderiv]
    rw [hdet, ← ENNReal.ofReal_mul (norm_nonneg _), norm_smul, Real.norm_eq_abs,
      Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
    congr 1
    change |deriv vtilde (θ x)| ^ p * ‖_root_.gradient θ x‖ ^ p =
      ‖_root_.gradient θ x‖ * (|deriv vtilde (θ₀ x)| ^ p * ‖_root_.gradient θ x‖ ^ (p - 1))
    rw [hθ₀_eq x hxΩ]
    have hp_split : ‖_root_.gradient θ x‖ ^ p =
        ‖_root_.gradient θ x‖ * ‖_root_.gradient θ x‖ ^ (p - 1) := by
      calc
        ‖_root_.gradient θ x‖ ^ p
          = ‖_root_.gradient θ x‖ ^ ((1 : ℝ) + (p - 1)) := by ring_nf
        _ = ‖_root_.gradient θ x‖ ^ (1 : ℝ) * ‖_root_.gradient θ x‖ ^ (p - 1) :=
            Real.rpow_add hnorm_pos 1 (p - 1)
        _ = ‖_root_.gradient θ x‖ * ‖_root_.gradient θ x‖ ^ (p - 1) := by simp
    rw [hp_split]
    ring
  have hd : ∀ x ∈ R, DifferentiableAt ℝ θ x := by
    intro x hx
    have hne : fderiv ℝ θ x ≠ 0 := by
      intro h0
      exact (mem_regularPhaseSet_iff.mp hx).2 (by simp [_root_.gradient, h0])
    exact differentiableAt_of_fderiv_ne_zero hne
  have hsurj : ∀ x ∈ R, Function.Surjective (fderiv ℝ θ x) := by
    intro x hx
    have hne : fderiv ℝ θ x ≠ 0 := by
      intro h0
      exact (mem_regularPhaseSet_iff.mp hx).2 (by simp [_root_.gradient, h0])
    exact surjective_of_ne_zero_of_finrank_eq_one (Module.finrank_self ℝ)
      (f := (fderiv ℝ θ x).toLinearMap)
      ((ContinuousLinearMap.coe_injective.ne_iff' ContinuousLinearMap.toLinearMap_zero).2 hne)
  have hcoarea := lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
    hR_meas.nullMeasurableSet hd hsurj hg_meas
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ ℝ = n - 1 := by
    simp
  rw [hdim] at hcoarea
  have hfiber_eq : ∀ t : ℝ,
      (∫⁻ x in R ∩ θ ⁻¹' {t}, g x ∂μHE[n - 1]) =
        ENNReal.ofReal (|deriv vtilde t| ^ p) * energyWeight p (Ω : Set _) θ t := by
    intro t
    have hfib_sub : R ∩ θ ⁻¹' {t} ⊆ (Ω : Set _) := fun _ hx => (mem_regularPhaseSet_iff.mp hx.1).1
    have hfib_t : ∀ x ∈ R ∩ θ ⁻¹' {t}, θ x = t := fun _ hx => hx.2
    have hR_fib : MeasurableSet (R ∩ θ ⁻¹' {t}) := by
      have hR_fib_eq : R ∩ θ ⁻¹' {t} = (Ω : Set _) ∩ θ₀ ⁻¹' {t} ∩
          {x : EuclideanSpace ℝ (Fin n) | _root_.gradient θ x ≠ 0} := by
        ext x
        simp only [R, mem_inter_iff, mem_regularPhaseSet_iff, mem_preimage, mem_singleton_iff,
          mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hxΩ, hgne⟩, hxt⟩
          exact ⟨⟨hxΩ, (hθ₀_eq x hxΩ).trans hxt⟩, hgne⟩
        · rintro ⟨⟨hxΩ, hxt⟩, hgne⟩
          exact ⟨⟨hxΩ, hgne⟩, (hθ₀_eq x hxΩ).symm.trans hxt⟩
      rw [hR_fib_eq]
      exact (Ω.isOpen.measurableSet.inter (hθ₀_meas (measurableSet_singleton t))).inter
        ((measurableSet_singleton 0).compl.preimage (TauCeti.measurable_gradient θ))
    have hcongr :
        (∫⁻ x in R ∩ θ ⁻¹' {t}, g x ∂μHE[n - 1]) =
        ∫⁻ x in R ∩ θ ⁻¹' {t},
          ENNReal.ofReal (|deriv vtilde t| ^ p) *
            ENNReal.ofReal (‖_root_.gradient θ x‖ ^ (p - 1)) ∂μHE[n - 1] := by
      refine setLIntegral_congr_fun hR_fib fun x hx => ?_
      change ENNReal.ofReal (|deriv vtilde (θ₀ x)| ^ p * ‖_root_.gradient θ x‖ ^ (p - 1)) = _
      rw [hθ₀_eq x (hfib_sub hx), hfib_t x hx,
        ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [hcongr, lintegral_const_mul',
      energyWeight_eq_setLIntegral_regularPhaseSet hp (Ω : Set _) θ t]
    exact ENNReal.ofReal_ne_top
  rw [hdir_ae, hdom_eq, hcoarea]
  simp_rw [hfiber_eq]
  rw [reducedEnergy_def]
  have hcompl_ioo :
      ∫⁻ t in (Ioo a b)ᶜ,
        ENNReal.ofReal (|deriv vtilde t| ^ p) * energyWeight p (Ω : Set _) θ t = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    change ∀ᵐ t ∂volume.restrict (Ioo a b)ᶜ,
      ENNReal.ofReal (|deriv vtilde t| ^ p) * energyWeight p (Ω : Set _) θ t = 0
    rw [ae_restrict_iff' measurableSet_Ioo.compl]
    have hne_a : ∀ᵐ t : ℝ, t ≠ a := ae_iff.mpr (by simp)
    have hne_b : ∀ᵐ t : ℝ, t ≠ b := ae_iff.mpr (by simp)
    filter_upwards [hne_a, hne_b] with t hta htb ht_not
    simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt] at ht_not
    have hderiv0 : deriv vtilde t = 0 := by
      rcases ht_not with ha | hb
      · exact deriv_truncatedProfile_of_lt v (lt_of_le_of_ne ha hta)
      · exact deriv_truncatedProfile_of_gt hab v (lt_of_le_of_ne hb htb.symm)
    simp [hderiv0, Real.zero_rpow hp0]
  have hsplit := lintegral_add_compl
    (fun t : ℝ => ENNReal.ofReal (|deriv vtilde t| ^ p) * energyWeight p (Ω : Set _) θ t)
    (measurableSet_Ioo (a := a) (b := b)) (μ := volume)
  calc
    ∫⁻ t : ℝ, ENNReal.ofReal (|deriv vtilde t| ^ p) * energyWeight p (Ω : Set _) θ t
      = (∫⁻ t in Ioo a b, ENNReal.ofReal (|deriv vtilde t| ^ p) * energyWeight p (Ω : Set _) θ t) +
          (∫⁻ t in (Ioo a b)ᶜ,
            ENNReal.ofReal (|deriv vtilde t| ^ p) * energyWeight p (Ω : Set _) θ t) :=
        hsplit.symm
    _ = ∫⁻ t in Ioo a b,
          ENNReal.ofReal (|deriv vtilde t| ^ p) * energyWeight p (Ω : Set _) θ t := by
        rw [hcompl_ioo, add_zero]
    _ = ∫⁻ t in Ioo a b, ENNReal.ofReal (|deriv v t| ^ p) * energyWeight p (Ω : Set _) θ t := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        rw [deriv_truncatedProfile_of_mem_Ioo v ht]

end FiberedEnergyIdentity

section StructureTheorem

variable {n : ℕ}

private lemma aemeasurable_resistanceIntegrand {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) :
    AEMeasurable (fun t : ℝ => (energyWeight p Ω θ t) ^ (-(1 / (p - 1)))) volume :=
  (aemeasurable_energyWeight hp hΩ θ).pow_const _

private theorem reducedResistance_le_rpow_reducedEnergy {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) {a b : ℝ} (hab : a < b)
    {v : ℝ → ℝ} (hv : IsW11On a b v) (hva : v a = 0) (hvb : v b = 1) :
    (reducedResistance p Ω θ a b) ^ (1 - p) ≤ reducedEnergy p Ω θ v a b := by
  by_cases hE_top : reducedEnergy p Ω θ v a b = ⊤
  · rw [hE_top]
    exact le_top
  by_cases hR_top : reducedResistance p Ω θ a b = ⊤
  · rw [hR_top, ENNReal.top_rpow_of_neg (by linarith : 1 - p < 0)]
    exact bot_le
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  set q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq_pos : 0 < q := hpq.symm.pos
  have hpq_rel : 1 / q * p = p - 1 := by
    have hinv := hpq.inv_add_inv_eq_one
    field_simp at hinv ⊢
    linarith
  have hq_exp : -(1 / (p - 1)) * (1 / q) = -(1 / p) := by
    dsimp only [q]
    field_simp
  let A : ℝ → ℝ≥0∞ := energyWeight p Ω θ
  let B : ℝ → ℝ≥0∞ := fun t => (A t) ^ (-(1 / (p - 1)))
  have hA_meas : AEMeasurable A (volume.restrict (Ioo a b)) :=
    (aemeasurable_energyWeight hp hΩ θ).restrict
  have hB_meas : AEMeasurable B (volume.restrict (Ioo a b)) :=
    (aemeasurable_resistanceIntegrand hp hΩ θ).restrict
  obtain ⟨v', hv'_int, _, hvv'⟩ := hv.ae_hasDerivAt hab.le
  have hv_meas : AEMeasurable (deriv v) (volume.restrict (Ioo a b)) :=
    hv'_int.aestronglyMeasurable.aemeasurable.congr hvv'.symm
  have hB_lt_top : ∀ᵐ t ∂volume.restrict (Ioo a b), B t < ⊤ := by
    refine ae_lt_top' hB_meas ?_
    rw [← reducedResistance_def]
    exact hR_top
  have hE_integrand_meas :
      AEMeasurable (fun t => ENNReal.ofReal (|deriv v t| ^ p) * A t)
        (volume.restrict (Ioo a b)) :=
    (hv_meas.norm.pow_const p).ennreal_ofReal.mul hA_meas
  have hE_lt_top :
      ∀ᵐ t ∂volume.restrict (Ioo a b), ENNReal.ofReal (|deriv v t| ^ p) * A t < ⊤ := by
    refine ae_lt_top' hE_integrand_meas ?_
    rw [← reducedEnergy_def]
    exact hE_top
  let f : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal |deriv v t| * (A t) ^ (1 / p)
  let g : ℝ → ℝ≥0∞ := fun t => (B t) ^ (1 / q)
  have hf_meas : AEMeasurable f (volume.restrict (Ioo a b)) :=
    hv_meas.norm.ennreal_ofReal.mul (hA_meas.pow_const _)
  have hg_meas : AEMeasurable g (volume.restrict (Ioo a b)) := hB_meas.pow_const _
  have hpointwise :
      (fun t => ENNReal.ofReal |deriv v t|) ≤ᵐ[volume.restrict (Ioo a b)] f * g := by
    filter_upwards [hB_lt_top, hE_lt_top] with t htB htE
    by_cases hdv : |deriv v t| = 0
    · simp [hdv]
    · have hdv_pos : 0 < |deriv v t| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hdv)
      have hA0 : A t ≠ 0 := by
        intro h0
        have htop : B t = ⊤ := by
          change (A t) ^ (-(1 / (p - 1))) = ⊤
          rw [h0, ENNReal.zero_rpow_of_neg (by linarith [one_div_pos.mpr hp1_pos])]
        exact htB.ne htop
      have hA_top : A t ≠ ⊤ := by
        intro htop
        have hne0 : ENNReal.ofReal (|deriv v t| ^ p) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hdv_pos p)).ne'
        have hprod_top : ENNReal.ofReal (|deriv v t| ^ p) * A t = ⊤ := by
          rw [htop, ENNReal.mul_top hne0]
        exact htE.ne hprod_top
      have hcancel : (A t) ^ (1 / p) * (B t) ^ (1 / q) = 1 := by
        calc
          (A t) ^ (1 / p) * (B t) ^ (1 / q)
            = (A t) ^ (1 / p) * (A t) ^ (-(1 / (p - 1)) * (1 / q)) := by
                dsimp only [B]
                rw [← ENNReal.rpow_mul]
          _ = (A t) ^ (1 / p) * (A t) ^ (-(1 / p)) := by rw [hq_exp]
          _ = (A t) ^ (1 / p + -(1 / p)) :=
                (ENNReal.rpow_add _ _ hA0 hA_top).symm
          _ = 1 := by simp
      change ENNReal.ofReal |deriv v t| ≤
        (ENNReal.ofReal |deriv v t| * (A t) ^ (1 / p)) * (B t) ^ (1 / q)
      rw [mul_assoc, hcancel, mul_one]
  have hone_le :
      (1 : ℝ≥0∞) ≤ ∫⁻ t in Ioo a b, ENNReal.ofReal |deriv v t| := by
    have hftc := hv.integral_deriv_eq_sub hab.le (left_mem_Icc.mpr hab.le)
      (right_mem_Icc.mpr hab.le)
    rw [hva, hvb, sub_zero, intervalIntegral.integral_of_le hab.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
    have habs_ge : (1 : ℝ) ≤ ∫ t in Ioo a b, |deriv v t| := by
      calc
        (1 : ℝ) = ‖(1 : ℝ)‖ := by norm_num
        _ = ‖∫ t in Ioo a b, deriv v t‖ := by rw [← hftc]
        _ ≤ ∫ t in Ioo a b, ‖deriv v t‖ := norm_integral_le_integral_norm _
        _ = ∫ t in Ioo a b, |deriv v t| := by simp [Real.norm_eq_abs]
    have hint_abs : IntegrableOn (fun t => |deriv v t|) (Ioo a b) :=
      (hv'_int.congr_fun_ae hvv'.symm).norm
    calc
      (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (∫ t in Ioo a b, |deriv v t|) := ENNReal.ofReal_le_ofReal habs_ge
      _ = ∫⁻ t in Ioo a b, ENNReal.ofReal |deriv v t| :=
          ofReal_integral_eq_lintegral_ofReal hint_abs
            (Eventually.of_forall fun _ => abs_nonneg _)
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo a b)) hpq hf_meas hg_meas
  have hf_pow :
      (∫⁻ t in Ioo a b, f t ^ p) = reducedEnergy p Ω θ v a b := by
    rw [reducedEnergy_def]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    dsimp only [f]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  have hg_pow :
      (∫⁻ t in Ioo a b, g t ^ q) = reducedResistance p Ω θ a b := by
    rw [reducedResistance_def]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    dsimp only [g, B]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
  have hprod_ge :
      (1 : ℝ≥0∞) ≤
        reducedEnergy p Ω θ v a b * (reducedResistance p Ω θ a b) ^ (p - 1) := by
    have h1 := hone_le.trans ((lintegral_mono_ae hpointwise).trans hholder)
    rw [hf_pow, hg_pow] at h1
    have h2 := ENNReal.rpow_le_rpow h1 hp_pos.le
    rw [ENNReal.one_rpow, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
      ← ENNReal.rpow_mul, hpq_rel] at h2
    exact h2
  have hR_pos : 0 < reducedResistance p Ω θ a b := by
    by_contra hR0
    rw [not_lt, nonpos_iff_eq_zero] at hR0
    rw [hR0, ENNReal.zero_rpow_of_pos hp1_pos, mul_zero] at hprod_ge
    exact not_le.mpr zero_lt_one hprod_ge
  have hRp_pos : 0 < (reducedResistance p Ω θ a b) ^ (p - 1) :=
    ENNReal.rpow_pos hR_pos hR_top
  have hRp_top : (reducedResistance p Ω θ a b) ^ (p - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp1_pos.le hR_top
  calc
    (reducedResistance p Ω θ a b) ^ (1 - p)
      = (reducedResistance p Ω θ a b) ^ (-(p - 1)) := by ring_nf
    _ = ((reducedResistance p Ω θ a b) ^ (p - 1))⁻¹ := by
        rw [ENNReal.rpow_neg]
    _ = 1 * ((reducedResistance p Ω θ a b) ^ (p - 1))⁻¹ := (one_mul _).symm
    _ ≤ (reducedEnergy p Ω θ v a b * (reducedResistance p Ω θ a b) ^ (p - 1)) *
          ((reducedResistance p Ω θ a b) ^ (p - 1))⁻¹ := by
        gcongr
    _ = reducedEnergy p Ω θ v a b := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hRp_pos.ne' hRp_top, mul_one]

private theorem exists_lipschitzOnWith_reducedEnergy_tendsto {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) {a b : ℝ} (hab : a < b)
    (hR_pos : 0 < reducedResistance p Ω θ a b) :
    ∃ (I : ℕ → ℝ≥0∞) (K₀ : ℕ),
      Tendsto I atTop (𝓝 (reducedResistance p Ω θ a b)) ∧
      ∀ k : ℕ, K₀ ≤ k → 0 < I k ∧ I k < ⊤ ∧
        ∃ (K : ℝ≥0) (v : ℝ → ℝ), LipschitzOnWith K v (Icc a b) ∧ v a = 0 ∧ v b = 1 ∧
          reducedEnergy p Ω θ v a b ≤ (I k) ^ (1 - p) := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  let A : ℝ → ℝ≥0∞ := energyWeight p Ω θ
  let B : ℝ → ℝ≥0∞ := fun t => (A t) ^ (-(1 / (p - 1)))
  have hB_meas : AEMeasurable B (volume.restrict (Ioo a b)) :=
    (aemeasurable_resistanceIntegrand hp hΩ θ).restrict
  let Bk : ℕ → ℝ → ℝ≥0∞ := fun k t => min (B t) ((k + 1 : ℕ) : ℝ≥0∞)
  let I : ℕ → ℝ≥0∞ := fun k => ∫⁻ t in Ioo a b, Bk k t
  have hBk_mono : Monotone Bk := by
    intro i j hij t
    exact min_le_min_left _ (Nat.cast_le.mpr (Nat.add_le_add_right hij 1))
  have hBk_sup : ∀ t : ℝ, (⨆ k : ℕ, Bk k t) = B t := by
    intro t
    apply le_antisymm
    · exact iSup_le fun _ => min_le_left _ _
    · by_cases hBt : B t = ⊤
      · rw [hBt]
        refine le_of_tendsto' (x := (atTop : Filter ℕ))
          (ENNReal.tendsto_nhds_top_iff_nnreal.mpr ?_) fun k => le_iSup (fun j => Bk j t) k
        intro C
        refine Filter.eventually_atTop.mpr ⟨Nat.ceil C, fun k hk => ?_⟩
        dsimp only [Bk]
        rw [hBt, min_eq_right le_top]
        have hC_lt : (C : ℝ≥0∞) < ((k + 1 : ℕ) : ℝ≥0∞) := by
          rw [← ENNReal.coe_natCast, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_natCast]
          exact lt_of_le_of_lt (Nat.le_ceil (C : ℝ)) (Nat.cast_lt.mpr (Nat.lt_succ_of_le hk))
        exact hC_lt
      · rcases exists_nat_gt ((B t).toNNReal : ℝ) with ⟨N, hN⟩
        have hleN : B t ≤ ((N + 1 : ℕ) : ℝ≥0∞) := by
          calc
            B t = ENNReal.ofReal ((B t).toNNReal : ℝ) := by
                rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal hBt]
            _ ≤ ENNReal.ofReal (N : ℝ) := ENNReal.ofReal_le_ofReal hN.le
            _ = (N : ℝ≥0∞) := ENNReal.ofReal_natCast N
            _ ≤ ((N + 1 : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr (Nat.le_succ N)
        exact le_trans (le_min le_rfl hleN) (le_iSup (fun k => Bk k t) N)
  have hI_sup : (⨆ k : ℕ, I k) = reducedResistance p Ω θ a b := by
    dsimp only [I]
    rw [← lintegral_iSup' (fun k => hB_meas.min aemeasurable_const)
      (Eventually.of_forall fun t i j hij => hBk_mono hij t), reducedResistance_def]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => hBk_sup t
  have hI_tendsto : Tendsto I atTop (𝓝 (reducedResistance p Ω θ a b)) := by
    rw [← hI_sup]
    exact tendsto_atTop_iSup fun i j hij => lintegral_mono fun t => hBk_mono hij t
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hI_tendsto).1 0 hR_pos)
  refine ⟨I, K₀, hI_tendsto, fun k hk => ?_⟩
  have hIk_pos : 0 < I k := hK₀ k hk
  have hIk_lt_top : I k < ⊤ := by
    calc
      I k ≤ ∫⁻ _ in Ioo a b, ((k + 1 : ℕ) : ℝ≥0∞) :=
        lintegral_mono fun _ => min_le_right _ _
      _ = ((k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (b - a) := by
        rw [setLIntegral_const, Real.volume_Ioo]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top
  let bk : ℝ → ℝ := fun t => (Bk k t).toReal
  have hbk_nonneg : ∀ t, 0 ≤ bk t := fun _ => ENNReal.toReal_nonneg
  have hbk_le : ∀ t, bk t ≤ (k + 1 : ℕ) := fun t => by
    have hle : Bk k t ≤ ((k + 1 : ℕ) : ℝ≥0∞) := min_le_right _ _
    have htr := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hle
    rw [ENNReal.toReal_natCast] at htr
    exact htr
  have hBk_eq_ofReal : ∀ t, ENNReal.ofReal (bk t) = Bk k t := fun t =>
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (min_le_right _ _))
  have hbk_int : IntegrableOn bk (Ioo a b) := by
    have hm : AEStronglyMeasurable bk (volume.restrict (Ioo a b)) :=
      (hB_meas.min aemeasurable_const).ennreal_toReal.aestronglyMeasurable
    exact Integrable.of_bound hm ((k + 1 : ℕ) : ℝ)
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hbk_nonneg t)]; exact hbk_le t)
  have hbk_int_icc : IntegrableOn bk (Icc a b) := by
    rwa [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  let ck : ℝ := ∫ t in a..b, bk t
  have hck_eq : ck = (I k).toReal := by
    have h1 : ENNReal.ofReal ck = I k := by
      dsimp only [ck]
      rw [intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ofReal_integral_eq_lintegral_ofReal hbk_int (Eventually.of_forall hbk_nonneg)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => hBk_eq_ofReal t
    rw [← h1, ENNReal.toReal_ofReal]
    dsimp only [ck]
    rw [intervalIntegral.integral_of_le hab.le]
    exact integral_nonneg fun _ => hbk_nonneg _
  have hck_pos : 0 < ck := by
    rw [hck_eq]
    exact ENNReal.toReal_pos hIk_pos.ne' hIk_lt_top.ne
  let K : ℝ≥0 := ⟨ck⁻¹ * ((k + 1 : ℕ) : ℝ), by positivity⟩
  let vk : ℝ → ℝ := fun t => ck⁻¹ * ∫ s in a..t, bk s
  have hvk_lip : LipschitzOnWith K vk (Icc a b) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    change |ck⁻¹ * (∫ r in a..s, bk r) - ck⁻¹ * (∫ r in a..t, bk r)| ≤
      (ck⁻¹ * ((k + 1 : ℕ) : ℝ)) * |s - t|
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hck_pos), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hck_pos.le)
    have hint_ta : IntervalIntegrable bk volume t a :=
      (hbk_int_icc.mono_set (uIcc_subset_Icc ht (left_mem_Icc.mpr hab.le))).intervalIntegrable
    have hint_as : IntervalIntegrable bk volume a s :=
      (hbk_int_icc.mono_set (uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hs)).intervalIntegrable
    have hsub_eq : (∫ r in a..s, bk r) - (∫ r in a..t, bk r) = ∫ r in t..s, bk r := by
      rw [sub_eq_neg_add, ← intervalIntegral.integral_symm,
        intervalIntegral.integral_add_adjacent_intervals hint_ta hint_as]
    rw [hsub_eq, ← Real.norm_eq_abs]
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := s)
      (C := ((k + 1 : ℕ) : ℝ)) fun r _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hbk_nonneg r)]
        exact hbk_le r
    simpa [Real.norm_eq_abs] using hnorm_le
  have hvka : vk a = 0 := by simp [vk]
  have hvkb : vk b = 1 := by
    simp [vk, ck, inv_mul_cancel₀ hck_pos.ne']
  have hvk_weak :
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ vk (fun t => ck⁻¹ * bk t) 1 := by
    have hw := (TauCeti.hasWeakLineDerivOn_intervalIntegral_left
      (a := a) (b := b) (u' := bk) hbk_int).const_smul ck⁻¹
    have hfn_eq : (ck⁻¹ • fun t => ∫ s in a..t, bk s) = vk := funext fun _ => rfl
    have hder_eq : (ck⁻¹ • bk) = (fun t => ck⁻¹ * bk t) := funext fun _ => rfl
    rwa [hfn_eq, hder_eq] at hw
  have hvk_deriv_ae :
      deriv vk =ᵐ[volume.restrict (Ioo a b)] fun t => ck⁻¹ * bk t := by
    have hae := hvk_weak.ae_hasDerivAt
      ((hvk_lip.continuousOn).mono Ioo_subset_Icc_self) EventuallyEq.rfl hab.le
    change ∀ᵐ t ∂volume.restrict (Ioo a b), deriv vk t = ck⁻¹ * bk t
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae] with t ht ht_mem
    exact (ht (uIoc_of_le hab.le ▸ Ioo_subset_Ioc_self ht_mem)).deriv
  have hvk_energy : reducedEnergy p Ω θ vk a b ≤ (I k) ^ (1 - p) := by
    rw [reducedEnergy_def]
    have hIk_pow_ne_top : (I k) ^ (-p) ≠ ⊤ := by
      rw [ENNReal.rpow_neg]
      exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos hIk_pos hIk_lt_top.ne).ne'
    have hcongr :
        (∫⁻ t in Ioo a b, ENNReal.ofReal (|deriv vk t| ^ p) * A t) =
        ∫⁻ t in Ioo a b, (I k) ^ (-p) * ((Bk k t) ^ p * A t) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hvk_deriv_ae] with t ht
      rw [ht, abs_mul, abs_of_pos (inv_pos.mpr hck_pos), abs_of_nonneg (hbk_nonneg t),
        Real.mul_rpow (inv_nonneg.mpr hck_pos.le) (hbk_nonneg t),
        ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hck_pos.le) p),
        ← ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hck_pos.le) hp_pos.le,
        ENNReal.ofReal_inv_of_pos hck_pos, hck_eq, ENNReal.ofReal_toReal hIk_lt_top.ne,
        ← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul, neg_one_mul,
        ← ENNReal.ofReal_rpow_of_nonneg (hbk_nonneg t) hp_pos.le, hBk_eq_ofReal t, mul_assoc]
    rw [hcongr, lintegral_const_mul' _ _ hIk_pow_ne_top]
    have hpt_le : ∀ t : ℝ, (Bk k t) ^ p * A t ≤ Bk k t := by
      intro t
      by_cases hle : B t ≤ ((k + 1 : ℕ) : ℝ≥0∞)
      · have hBk_eq : Bk k t = B t := min_eq_left hle
        rw [hBk_eq]
        by_cases hAt_top : A t = ⊤
        · have hBt0 : B t = 0 := by
            dsimp only [B]
            rw [hAt_top, ENNReal.top_rpow_of_neg (by linarith [one_div_pos.mpr hp1_pos])]
          rw [hBt0, ENNReal.zero_rpow_of_pos hp_pos, zero_mul]
        · have hAt0 : A t ≠ 0 := by
            intro h0
            have hBt_top : B t = ⊤ := by
              dsimp only [B]
              rw [h0, ENNReal.zero_rpow_of_neg (by linarith [one_div_pos.mpr hp1_pos])]
            rw [hBt_top] at hle
            exact not_le.mpr (ENNReal.natCast_lt_top (k + 1)) hle
          have heq_B : (B t) ^ p * A t = B t := by
            calc
              (B t) ^ p * A t
                = (A t) ^ (-(1 / (p - 1)) * p) * (A t) ^ (1 : ℝ) := by
                    dsimp only [B]
                    rw [← ENNReal.rpow_mul, ENNReal.rpow_one]
              _ = (A t) ^ (-(1 / (p - 1)) * p + 1) :=
                    (ENNReal.rpow_add _ _ hAt0 hAt_top).symm
              _ = (A t) ^ (-(1 / (p - 1))) := by
                    congr 1
                    field_simp
                    ring
              _ = B t := rfl
          exact heq_B.le
      · push Not at hle
        have hBk_eq : Bk k t = ((k + 1 : ℕ) : ℝ≥0∞) := min_eq_right hle.le
        rw [hBk_eq]
        set c : ℝ≥0∞ := ((k + 1 : ℕ) : ℝ≥0∞)
        have hc_pos : 0 < c := Nat.cast_pos.mpr (Nat.succ_pos k)
        have hc_top : c ≠ ⊤ := ENNReal.natCast_ne_top _
        have hA_le : A t ≤ c ^ (-(p - 1)) := by
          have h1 : (B t) ^ (-(p - 1)) ≤ c ^ (-(p - 1)) := by
            rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
            exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hle.le hp1_pos.le)
          have hB_inv : (B t) ^ (-(p - 1)) = A t := by
            dsimp only [B]
            rw [← ENNReal.rpow_mul]
            have hexp : -(1 / (p - 1)) * -(p - 1) = 1 := by field_simp
            rw [hexp, ENNReal.rpow_one]
          rwa [hB_inv] at h1
        calc
          c ^ p * A t ≤ c ^ p * c ^ (-(p - 1)) := by gcongr
          _ = c ^ (p + -(p - 1)) := (ENNReal.rpow_add _ _ hc_pos.ne' hc_top).symm
          _ = c ^ (1 : ℝ) := by congr 1; ring
          _ = c := ENNReal.rpow_one c
    calc
      (I k) ^ (-p) * ∫⁻ t in Ioo a b, (Bk k t) ^ p * A t
        ≤ (I k) ^ (-p) * ∫⁻ t in Ioo a b, Bk k t := by
            gcongr with t
            exact hpt_le t
      _ = (I k) ^ (-p) * (I k) ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
      _ = (I k) ^ (-p + 1) := (ENNReal.rpow_add _ _ hIk_pos.ne' hIk_lt_top.ne).symm
      _ = (I k) ^ (1 - p) := by congr 1; ring
  exact ⟨hIk_pos, hIk_lt_top, K, vk, hvk_lip, hvka, hvkb, hvk_energy⟩

/-- **Explicit formula for the reduced capacity**
(`\label{thm:estructura-problema-reducido}`, `\eqref{eq:capacidad-en-terminos-resistencia}`):
for every $p > 1$, every measurable set $\Omega \subset \mathbb{R}^n$, every phase
$\theta : \mathbb{R}^n \to \mathbb{R}$, and every $a < b$,
$$\mathrm{cap}_{p,\theta}(a, b) = R_{p,\theta}(a, b)^{1-p} =
\left(\int_a^b A_{p,\theta}(t)^{-\frac{1}{p-1}}\,\mathrm{d}t\right)^{1-p}.$$ -/
theorem reducedCapacity_eq_rpow_reducedResistance {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) {a b : ℝ} (hab : a < b) :
    reducedCapacity p Ω θ a b = (reducedResistance p Ω θ a b) ^ (1 - p) := by
  have hp1_pos : 0 < p - 1 := by linarith
  have hp1_neg : 1 - p < 0 := by linarith
  apply le_antisymm
  · by_cases hR0 : reducedResistance p Ω θ a b = 0
    · rw [hR0, ENNReal.zero_rpow_of_neg hp1_neg]
      exact le_top
    have hR_pos : 0 < reducedResistance p Ω θ a b := pos_iff_ne_zero.mpr hR0
    obtain ⟨I, K₀, hI_tendsto, hI_seq⟩ :=
      exists_lipschitzOnWith_reducedEnergy_tendsto hp hΩ θ hab hR_pos
    have hI_shift :
        Tendsto (fun k => I (k + K₀)) atTop (𝓝 (reducedResistance p Ω θ a b)) :=
      hI_tendsto.comp (tendsto_add_atTop_nat K₀)
    have hlim_rpow :
        Tendsto (fun k => (I (k + K₀)) ^ (1 - p)) atTop
          (𝓝 ((reducedResistance p Ω θ a b) ^ (1 - p))) :=
      hI_shift.ennrpow_const (1 - p)
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_rpow fun k => ?_
    obtain ⟨hIk_pos, hIk_top, K, v, hv_lip, hva, hvb, hv_en⟩ :=
      hI_seq (k + K₀) (Nat.le_add_left K₀ k)
    have hIk_pow_top : (I (k + K₀)) ^ (1 - p) ≠ ⊤ := by
      rw [show (1 : ℝ) - p = -(p - 1) by ring, ENNReal.rpow_neg]
      exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos hIk_pos hIk_top.ne).ne'
    have hcap_le : reducedCapacity p Ω θ a b ≤ reducedEnergy p Ω θ v a b := by
      rw [reducedCapacity_def]
      exact sInf_le ⟨v, IsW11On.of_lipschitzOnWith hv_lip, hva, hvb,
        lt_of_le_of_lt hv_en (lt_top_iff_ne_top.mpr hIk_pow_top), rfl⟩
    exact hcap_le.trans hv_en
  · rw [reducedCapacity_def]
    refine le_sInf ?_
    rintro c ⟨v, hv, hva, hvb, _, rfl⟩
    exact reducedResistance_le_rpow_reducedEnergy hp hΩ θ hab hv hva hvb

/-- **Explicit optimal profile in the transmissive regime**
(`\label{thm:estructura-problema-reducido}`, `\eqref{eq:formula-explicita-perfil-optimo}`):
when $0 < R_{p,\theta}(a, b) < \infty$, the profile
$v_*(t) = R_{p,\theta}(a, t) / R_{p,\theta}(a, b)$ belongs to $W^{1,1}(a, b)$, satisfies
$v_*(a) = 0$ and $v_*(b) = 1$, and attains the minimum energy
$\mathcal{E}_{p,\theta}(v_*; a, b) = \mathrm{cap}_{p,\theta}(a, b) = R_{p,\theta}(a, b)^{1-p}$. -/
theorem optimalProfile_isW11On_and_minimizes {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) {a b : ℝ} (hab : a < b)
    (hR_pos : 0 < reducedResistance p Ω θ a b)
    (hR_top : reducedResistance p Ω θ a b < ⊤) :
    IsW11On a b (optimalProfile p Ω θ a b) ∧
      optimalProfile p Ω θ a b a = 0 ∧
      optimalProfile p Ω θ a b b = 1 ∧
      reducedEnergy p Ω θ (optimalProfile p Ω θ a b) a b = reducedCapacity p Ω θ a b := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  let A : ℝ → ℝ≥0∞ := energyWeight p Ω θ
  let B : ℝ → ℝ≥0∞ := fun t => (A t) ^ (-(1 / (p - 1)))
  have hB_meas : AEMeasurable B (volume.restrict (Ioo a b)) :=
    (aemeasurable_resistanceIntegrand hp hΩ θ).restrict
  have hB_lt_top : ∀ᵐ t ∂volume.restrict (Ioo a b), B t < ⊤ := by
    refine ae_lt_top' hB_meas ?_
    rw [← reducedResistance_def]
    exact hR_top.ne
  let bfun : ℝ → ℝ := fun t => (B t).toReal
  have hbfun_nonneg : ∀ t, 0 ≤ bfun t := fun _ => ENNReal.toReal_nonneg
  have hB_eq_ofReal :
      (fun t => ENNReal.ofReal (bfun t)) =ᵐ[volume.restrict (Ioo a b)] B := by
    filter_upwards [hB_lt_top] with t ht
    exact ENNReal.ofReal_toReal ht.ne
  have hbfun_int : IntegrableOn bfun (Ioo a b) := by
    refine ⟨hB_meas.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => hbfun_nonneg _)]
    have hcongr : (∫⁻ t in Ioo a b, ENNReal.ofReal (bfun t)) = reducedResistance p Ω θ a b := by
      rw [lintegral_congr_ae hB_eq_ofReal, reducedResistance_def]
    rw [hcongr]
    exact hR_top
  have hbfun_int_icc : IntegrableOn bfun (Icc a b) := by
    rwa [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  set R : ℝ := (reducedResistance p Ω θ a b).toReal
  have hR_real_pos : 0 < R := ENNReal.toReal_pos hR_pos.ne' hR_top.ne
  have hR_ofReal : ENNReal.ofReal R = reducedResistance p Ω θ a b :=
    ENNReal.ofReal_toReal hR_top.ne
  have hvstar_eq : ∀ t ∈ Icc a b,
      optimalProfile p Ω θ a b t = R⁻¹ * ∫ s in a..t, bfun s := by
    intro t ht
    rw [optimalProfile_def]
    change (reducedResistance p Ω θ a t).toReal / R = R⁻¹ * ∫ s in a..t, bfun s
    rw [div_eq_inv_mul]
    refine congrArg (R⁻¹ * ·) ?_
    have hIoo_sub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2
    have hB_eq_at :
        (fun s => ENNReal.ofReal (bfun s)) =ᵐ[volume.restrict (Ioo a t)] B :=
      ae_restrict_of_ae_restrict_of_subset hIoo_sub hB_eq_ofReal
    have hbfun_int_at : Integrable bfun (volume.restrict (Ioo a t)) :=
      hbfun_int.mono_set hIoo_sub
    have hres_eq : reducedResistance p Ω θ a t = ENNReal.ofReal (∫ s in a..t, bfun s) := by
      rw [reducedResistance_def, ← lintegral_congr_ae hB_eq_at,
        intervalIntegral.integral_of_le ht.1, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ofReal_integral_eq_lintegral_ofReal hbfun_int_at
          (Eventually.of_forall (by intro s; simp [hbfun_nonneg]))]
    rw [hres_eq, ENNReal.toReal_ofReal]
    rw [intervalIntegral.integral_of_le ht.1]
    exact integral_nonneg (f := bfun) hbfun_nonneg
  have hvstar_cont : ContinuousOn (optimalProfile p Ω θ a b) (Icc a b) := by
    have hprim : ContinuousOn (fun t => R⁻¹ * ∫ s in a..t, bfun s) (Icc a b) := by
      rw [← uIcc_of_le hab.le]
      rw [← uIcc_of_le hab.le] at hbfun_int_icc
      exact continuousOn_const.mul (intervalIntegral.continuousOn_primitive_interval hbfun_int_icc)
    exact hprim.congr hvstar_eq
  have hvstar_weak :
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (optimalProfile p Ω θ a b) (fun t => R⁻¹ * bfun t) 1 := by
    have hw := (TauCeti.hasWeakLineDerivOn_intervalIntegral_left
      (a := a) (b := b) (u' := bfun) hbfun_int).const_smul R⁻¹
    have hder_eq : (R⁻¹ • bfun) = (fun t => R⁻¹ * bfun t) := funext fun _ => rfl
    rw [hder_eq] at hw
    have hae_eq : (R⁻¹ • fun t => ∫ s in a..t, bfun s) =ᵐ[volume.restrict (Ioo a b)]
        optimalProfile p Ω θ a b := by
      change ∀ᵐ t ∂volume.restrict (Ioo a b),
        (R⁻¹ • fun s => ∫ r in a..s, bfun r) t = optimalProfile p Ω θ a b t
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun t ht => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      exact (hvstar_eq t (Ioo_subset_Icc_self ht)).symm
    exact hw.congr_ae hae_eq
  have hvstar_w11 : IsW11On a b (optimalProfile p Ω θ a b) := by
    rw [isW11On_def]
    exact ⟨hvstar_cont, fun t => R⁻¹ * bfun t, hbfun_int.const_mul R⁻¹, hvstar_weak⟩
  have hvstar_a : optimalProfile p Ω θ a b a = 0 := by
    rw [hvstar_eq a (left_mem_Icc.mpr hab.le)]
    simp
  have hvstar_b : optimalProfile p Ω θ a b b = 1 := by
    rw [optimalProfile_def, div_self hR_real_pos.ne']
  have hvstar_deriv_ae :
      deriv (optimalProfile p Ω θ a b) =ᵐ[volume.restrict (Ioo a b)] fun t => R⁻¹ * bfun t := by
    have hae := hvstar_weak.ae_hasDerivAt
      (hvstar_cont.mono Ioo_subset_Icc_self) EventuallyEq.rfl hab.le
    change ∀ᵐ t ∂volume.restrict (Ioo a b), deriv (optimalProfile p Ω θ a b) t = R⁻¹ * bfun t
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae] with t ht ht_mem
    exact (ht (uIoc_of_le hab.le ▸ Ioo_subset_Ioc_self ht_mem)).deriv
  have hvstar_energy :
      reducedEnergy p Ω θ (optimalProfile p Ω θ a b) a b = reducedCapacity p Ω θ a b := by
    rw [reducedEnergy_def, reducedCapacity_eq_rpow_reducedResistance hp hΩ θ hab]
    have hR_pow_ne_top : (reducedResistance p Ω θ a b) ^ (-p) ≠ ⊤ := by
      rw [ENNReal.rpow_neg]
      exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos hR_pos hR_top.ne).ne'
    have hcongr :
        (∫⁻ t in Ioo a b, ENNReal.ofReal (|deriv (optimalProfile p Ω θ a b) t| ^ p) * A t) =
        ∫⁻ t in Ioo a b, (reducedResistance p Ω θ a b) ^ (-p) * B t := by
      refine lintegral_congr_ae ?_
      filter_upwards [hvstar_deriv_ae, hB_lt_top, hB_eq_ofReal] with t hdt htB hBt_ofReal
      rw [hdt, abs_mul, abs_of_pos (inv_pos.mpr hR_real_pos), abs_of_nonneg (hbfun_nonneg t),
        Real.mul_rpow (inv_nonneg.mpr hR_real_pos.le) (hbfun_nonneg t),
        ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hR_real_pos.le) p),
        ← ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hR_real_pos.le) hp_pos.le,
        ENNReal.ofReal_inv_of_pos hR_real_pos, hR_ofReal,
        ← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul, neg_one_mul,
        ← ENNReal.ofReal_rpow_of_nonneg (hbfun_nonneg t) hp_pos.le, hBt_ofReal, mul_assoc]
      congr 1
      by_cases hBt0 : B t = 0
      · rw [hBt0, ENNReal.zero_rpow_of_pos hp_pos, zero_mul]
      · have hAt0 : A t ≠ 0 := by
          intro h0
          have htop : B t = ⊤ := by
            dsimp only [B]
            rw [h0, ENNReal.zero_rpow_of_neg (by linarith [one_div_pos.mpr hp1_pos])]
          exact htB.ne htop
        have hAt_top : A t ≠ ⊤ := by
          intro htop
          have h0 : B t = 0 := by
            dsimp only [B]
            rw [htop, ENNReal.top_rpow_of_neg (by linarith [one_div_pos.mpr hp1_pos])]
          exact hBt0 h0
        calc
          (B t) ^ p * A t
            = (A t) ^ (-(1 / (p - 1)) * p) * (A t) ^ (1 : ℝ) := by
                dsimp only [B]
                rw [← ENNReal.rpow_mul, ENNReal.rpow_one]
          _ = (A t) ^ (-(1 / (p - 1)) * p + 1) :=
                (ENNReal.rpow_add _ _ hAt0 hAt_top).symm
          _ = B t := by
                dsimp only [B]
                congr 1
                field_simp
                ring
    rw [hcongr, lintegral_const_mul' _ _ hR_pow_ne_top]
    change (reducedResistance p Ω θ a b) ^ (-p) * reducedResistance p Ω θ a b = _
    calc
      (reducedResistance p Ω θ a b) ^ (-p) * reducedResistance p Ω θ a b
        = (reducedResistance p Ω θ a b) ^ (-p) * (reducedResistance p Ω θ a b) ^ (1 : ℝ) := by
            rw [ENNReal.rpow_one]
      _ = (reducedResistance p Ω θ a b) ^ (-p + 1) :=
            (ENNReal.rpow_add _ _ hR_pos.ne' hR_top.ne).symm
      _ = (reducedResistance p Ω θ a b) ^ (1 - p) := by congr 1; ring
  exact ⟨hvstar_w11, hvstar_a, hvstar_b, hvstar_energy⟩

/-- **Collapse of reduced capacity when the energy weight vanishes on a set of positive measure**
(`\label{rem:anulacion-peso-colapso-capacidad-reducida}`): if $A_{p,\theta}(t) = 0$ almost
everywhere on a measurable subset $S \subseteq (a, b)$ of positive Lebesgue measure, then
$R_{p,\theta}(a, b) = +\infty$ and $\mathrm{cap}_{p,\theta}(a, b) = 0$. -/
theorem reducedCapacity_eq_zero_of_ae_on_pos_measure_energyWeight_eq_zero {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) {a b : ℝ} (hab : a < b)
    {S : Set ℝ} (hS_sub : S ⊆ Ioo a b) (hS_pos : 0 < volume S)
    (hA0 : ∀ᵐ t ∂volume.restrict S, energyWeight p Ω θ t = 0) :
    reducedResistance p Ω θ a b = ⊤ ∧ reducedCapacity p Ω θ a b = 0 := by
  have hp1_pos : 0 < p - 1 := by linarith
  have hp1_neg : -(1 / (p - 1)) < 0 := by linarith [one_div_pos.mpr hp1_pos]
  have hR_top : reducedResistance p Ω θ a b = ⊤ := by
    rw [eq_top_iff, reducedResistance_def]
    calc
      ⊤ = ∫⁻ _ in S, (⊤ : ℝ≥0∞) := by
          rw [setLIntegral_const, ENNReal.top_mul hS_pos.ne']
      _ = ∫⁻ t in S, (energyWeight p Ω θ t) ^ (-(1 / (p - 1))) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hA0] with t ht
          rw [ht, ENNReal.zero_rpow_of_neg hp1_neg]
      _ ≤ ∫⁻ t in Ioo a b, (energyWeight p Ω θ t) ^ (-(1 / (p - 1))) :=
          lintegral_mono_set hS_sub
  refine ⟨hR_top, ?_⟩
  rw [reducedCapacity_eq_rpow_reducedResistance hp hΩ θ hab, hR_top,
    ENNReal.top_rpow_of_neg (by linarith : 1 - p < 0)]

/-- **Lipschitz approximation in the reduced problem**
(`\label{lem:aproximacion-lipschitz-problema-reducido}`): restricting the admissible class in
$\mathrm{cap}_{p,\theta}(a, b)$ from $W^{1,1}(a, b)$ to Lipschitz profiles on $[a, b]$ does not
change the infimum. -/
theorem reducedCapacity_eq_sInf_lipschitz {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) {a b : ℝ} (hab : a < b) :
    reducedCapacity p Ω θ a b =
      sInf { c : ℝ≥0∞ | ∃ (K : ℝ≥0) (w : ℝ → ℝ),
        LipschitzOnWith K w (Icc a b) ∧ w a = 0 ∧ w b = 1 ∧
        reducedEnergy p Ω θ w a b < ⊤ ∧ c = reducedEnergy p Ω θ w a b } := by
  have hp1_pos : 0 < p - 1 := by linarith
  have hp1_neg : 1 - p < 0 := by linarith
  apply le_antisymm
  · rw [reducedCapacity_def]
    refine sInf_le_sInf ?_
    rintro c ⟨K, w, hw_lip, hwa, hwb, hw_fin, rfl⟩
    exact ⟨w, IsW11On.of_lipschitzOnWith hw_lip, hwa, hwb, hw_fin, rfl⟩
  · rw [reducedCapacity_eq_rpow_reducedResistance hp hΩ θ hab]
    by_cases hR0 : reducedResistance p Ω θ a b = 0
    · rw [hR0, ENNReal.zero_rpow_of_neg hp1_neg]
      exact le_top
    have hR_pos : 0 < reducedResistance p Ω θ a b := pos_iff_ne_zero.mpr hR0
    obtain ⟨I, K₀, hI_tendsto, hI_seq⟩ :=
      exists_lipschitzOnWith_reducedEnergy_tendsto hp hΩ θ hab hR_pos
    have hI_shift :
        Tendsto (fun k => I (k + K₀)) atTop (𝓝 (reducedResistance p Ω θ a b)) :=
      hI_tendsto.comp (tendsto_add_atTop_nat K₀)
    have hlim_rpow :
        Tendsto (fun k => (I (k + K₀)) ^ (1 - p)) atTop
          (𝓝 ((reducedResistance p Ω θ a b) ^ (1 - p))) :=
      hI_shift.ennrpow_const (1 - p)
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_rpow fun k => ?_
    obtain ⟨hIk_pos, hIk_top, K, w, hw_lip, hwa, hwb, hw_en⟩ :=
      hI_seq (k + K₀) (Nat.le_add_left K₀ k)
    have hIk_pow_top : (I (k + K₀)) ^ (1 - p) ≠ ⊤ := by
      rw [show (1 : ℝ) - p = -(p - 1) by ring, ENNReal.rpow_neg]
      exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos hIk_pos hIk_top.ne).ne'
    have hsInf_le :
        sInf { c : ℝ≥0∞ | ∃ (K : ℝ≥0) (w : ℝ → ℝ),
          LipschitzOnWith K w (Icc a b) ∧ w a = 0 ∧ w b = 1 ∧
          reducedEnergy p Ω θ w a b < ⊤ ∧ c = reducedEnergy p Ω θ w a b } ≤
          reducedEnergy p Ω θ w a b :=
      sInf_le ⟨K, w, hw_lip, hwa, hwb,
        lt_of_le_of_lt hw_en (lt_top_iff_ne_top.mpr hIk_pow_top), rfl⟩
    exact hsInf_le.trans hw_en

end StructureTheorem

end Papers.arxiv_2604_11448
