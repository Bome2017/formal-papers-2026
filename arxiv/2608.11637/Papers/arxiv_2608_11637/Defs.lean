module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wu, Wei Xu, "Uniform Local Asymptotics
   for Lévy Processes with Subexponential Jumps", arXiv:2608.11637,
   https://arxiv.org/abs/2608.11637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.ORegularVariation
public import PaperLib.Probability.LevyProcess.Basic

/-!
# Centered Heavy-Tailed Lévy Processes and Local Subexponential Assumptions

Foundational definitions and basic API for `arXiv:2608.11637` (*Uniform Local Asymptotics for
Lévy Processes with Subexponential Jumps*, Hao Wu and Wei Xu):
- `localWindow`: the half-open/infinite local target window $x + \varDelta_\delta = (x, x + \delta]$
  for $\delta \in (0, \infty)$ and $(x, \infty)$ for $\delta = \infty$.
- `IsCenteredLevyProcess`: one-dimensional centered càdlàg Lévy process $X = \{X_t : t \ge 0\}$
  with diffusion coefficient $\sigma \ge 0$, Lévy measure $\nu$ satisfying
  $\int_{\mathbb{R}} (|y| \wedge y^2)\,\nu(dy) < \infty$, zero mean, and centered Lévy–Khintchine
  characteristic function.
- `SatisfiesFluctuationScale`, `SatisfiesLocalHeavyTail`, `SatisfiesMainCondition`:
  Condition 1.1 (`\label{MainCondition01}`, `\label{eqn.Con01}`, `\label{eqn.Con02}`), together
  with the Section 2 scale normalization `IsNormalizedScale` and eventual-modification bridge
  `exists_isNormalizedScale_eventuallyEq`.

## Main declarations

- `Papers.«arxiv-2608.11637».localWindow`
- `Papers.«arxiv-2608.11637».IsCenteredLevyProcess`
- `Papers.«arxiv-2608.11637».SatisfiesFluctuationScale`
- `Papers.«arxiv-2608.11637».SatisfiesLocalHeavyTail`
- `Papers.«arxiv-2608.11637».SatisfiesMainCondition`
- `Papers.«arxiv-2608.11637».IsNormalizedScale`
- `Papers.«arxiv-2608.11637».exists_isNormalizedScale_eventuallyEq`

## Source correspondence

- `26LocalProbSub1001.tex` (`arXiv:2608.11637`), Section 1.1 (lines 193–246):
  `\label{MainCondition01}`, `\label{eqn.Con01}`, `\label{eqn.Con02}`, and Section 2 standing
  normalization (lines 375–378).
-/

public section
noncomputable section

namespace Papers.arxiv_2608_11637

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Asymptotics

/-! ### 1. Shifted Local Target Window $x + \varDelta_\delta$ -/

/-- Shifted local window $x + \varDelta_\delta$ for $\delta \in [0, \infty]$: equals $(x, \infty)$
when $\delta = \infty$ and $(x, x + \delta]$ when $\delta < \infty$. -/
def localWindow (x : ℝ) (δ : ℝ≥0∞) : Set ℝ :=
  if δ = ∞ then Ioi x else Ioc x (x + δ.toReal)

lemma localWindow_def (x : ℝ) (δ : ℝ≥0∞) :
    localWindow x δ = if δ = ∞ then Ioi x else Ioc x (x + δ.toReal) := by
  by_cases hδ : δ = ∞ <;> simp [localWindow, hδ]

@[simp, grind =]
theorem localWindow_top (x : ℝ) : localWindow x ∞ = Ioi x := by
  simp [localWindow]

theorem localWindow_of_ne_top (x : ℝ) {δ : ℝ≥0∞} (hδ : δ ≠ ∞) :
    localWindow x δ = Ioc x (x + δ.toReal) := by
  simp [localWindow, hδ]

@[simp, grind =]
theorem localWindow_ofReal (x : ℝ) (d : ℝ) :
    localWindow x (ENNReal.ofReal d) = Ioc x (x + max d 0) := by
  rcases le_total 0 d with hd | hd
  · simp [localWindow, ENNReal.toReal_ofReal hd, max_eq_left hd]
  · simp [localWindow, ENNReal.ofReal_of_nonpos hd, max_eq_right hd]

theorem localWindow_ofReal_of_nonneg (x : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    localWindow x (ENNReal.ofReal d) = Ioc x (x + d) := by
  rw [localWindow_ofReal, max_eq_left hd]

@[simp, grind =]
theorem localWindow_zero (x : ℝ) : localWindow x 0 = ∅ := by
  simp [localWindow]

theorem measurableSet_localWindow (x : ℝ) (δ : ℝ≥0∞) : MeasurableSet (localWindow x δ) := by
  by_cases hδ : δ = ∞
  · simp [localWindow, hδ]
  · rw [localWindow_of_ne_top x hδ]; exact measurableSet_Ioc

theorem localWindow_subset_Ioi (x : ℝ) (δ : ℝ≥0∞) : localWindow x δ ⊆ Ioi x := by
  by_cases hδ : δ = ∞
  · simp [localWindow, hδ]
  · rw [localWindow_of_ne_top x hδ]; exact Ioc_subset_Ioi_self

theorem localWindow_mono (x : ℝ) {δ₁ δ₂ : ℝ≥0∞} (h : δ₁ ≤ δ₂) :
    localWindow x δ₁ ⊆ localWindow x δ₂ := by
  by_cases h₂ : δ₂ = ∞
  · rw [h₂, localWindow_top]; exact localWindow_subset_Ioi x δ₁
  · have h₁ : δ₁ ≠ ∞ := ne_top_of_le_ne_top h₂ h
    rw [localWindow_of_ne_top x h₁, localWindow_of_ne_top x h₂]
    exact Ioc_subset_Ioc_right (add_le_add_right (ENNReal.toReal_mono h₂ h) x)

theorem measure_localWindow_mono (μ : Measure ℝ) (x : ℝ) {δ₁ δ₂ : ℝ≥0∞} (h : δ₁ ≤ δ₂) :
    μ (localWindow x δ₁) ≤ μ (localWindow x δ₂) :=
  measure_mono (localWindow_mono x h)

theorem measureReal_localWindow_mono {μ : Measure ℝ} {x : ℝ} (hfin : μ (Ioi x) ≠ ∞)
    {δ₁ δ₂ : ℝ≥0∞} (h : δ₁ ≤ δ₂) :
    μ.real (localWindow x δ₁) ≤ μ.real (localWindow x δ₂) :=
  measureReal_mono (localWindow_mono x h)
    (ne_top_of_le_ne_top hfin (measure_mono (localWindow_subset_Ioi x δ₂)))

/-! ### 2. Centered One-Dimensional Lévy Processes -/

/-- A one-dimensional càdlàg Lévy process $X = \{X_t : t \ge 0\}$ on $(\Omega, \mathbf{P})$ is
**centered with diffusion $\sigma$ and Lévy measure $\nu$** if $\sigma \ge 0$, $\nu$ is a Lévy
measure satisfying $\int_{\mathbb{R}} \min(|y|, y^2)\,\nu(dy) < \infty$, $X_1$ is integrable with
$\mathbf{E}[X_1] = 0$, and for every $t \ge 0$ and $z \in \mathbb{R}$,
$\mathbf{E}[e^{i z X_t}] = \exp\bigl(t (-\frac{\sigma^2}{2} z^2 +
\int_{\mathbb{R}} (e^{i z y} - 1 - i z y)\,\nu(dy))\bigr)$. -/
def IsCenteredLevyProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ → Ω → ℝ)
    (σ : ℝ) (ν : Measure ℝ) : Prop :=
  IsLevyProcess P X ∧ 0 ≤ σ ∧ IsLevyMeasure ν ∧
    Integrable (fun y : ℝ ↦ min |y| (y ^ 2)) ν ∧
    Integrable (X 1) P ∧ ∫ ω, X 1 ω ∂P = 0 ∧
    ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ z : ℝ,
      ∫ ω, Complex.exp ((z * X t ω : ℝ) * Complex.I) ∂P =
        Complex.exp ((t : ℂ) * (-((σ ^ 2 / 2 * z ^ 2 : ℝ) : ℂ) +
          ∫ y, (Complex.exp ((z * y : ℝ) * Complex.I) - 1 -
            ((z * y : ℝ) * Complex.I)) ∂ν))

@[simp, grind =]
lemma isCenteredLevyProcess_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {σ : ℝ} {ν : Measure ℝ} :
    IsCenteredLevyProcess P X σ ν ↔
      IsLevyProcess P X ∧ 0 ≤ σ ∧ IsLevyMeasure ν ∧
        Integrable (fun y : ℝ ↦ min |y| (y ^ 2)) ν ∧
        Integrable (X 1) P ∧ ∫ ω, X 1 ω ∂P = 0 ∧
        ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ z : ℝ,
          ∫ ω, Complex.exp ((z * X t ω : ℝ) * Complex.I) ∂P =
            Complex.exp ((t : ℂ) * (-((σ ^ 2 / 2 * z ^ 2 : ℝ) : ℂ) +
              ∫ y, (Complex.exp ((z * y : ℝ) * Complex.I) - 1 -
                ((z * y : ℝ) * Complex.I)) ∂ν)) := Iff.rfl

lemma isCenteredLevyProcess_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ → Ω → ℝ) (σ : ℝ) (ν : Measure ℝ) :
    IsCenteredLevyProcess P X σ ν ↔
      (IsLevyProcess P X ∧ 0 ≤ σ ∧ IsLevyMeasure ν ∧
        Integrable (fun y : ℝ ↦ min |y| (y ^ 2)) ν ∧
        Integrable (X 1) P ∧ ∫ ω, X 1 ω ∂P = 0 ∧
        ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ z : ℝ,
          ∫ ω, Complex.exp ((z * X t ω : ℝ) * Complex.I) ∂P =
            Complex.exp ((t : ℂ) * (-((σ ^ 2 / 2 * z ^ 2 : ℝ) : ℂ) +
              ∫ y, (Complex.exp ((z * y : ℝ) * Complex.I) - 1 -
                ((z * y : ℝ) * Complex.I)) ∂ν))) := Iff.rfl

section CenteredLevyAPI

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ} {σ : ℝ} {ν : Measure ℝ}

theorem IsCenteredLevyProcess.isLevyProcess (h : IsCenteredLevyProcess P X σ ν) :
    IsLevyProcess P X := h.1

theorem IsCenteredLevyProcess.sigma_nonneg (h : IsCenteredLevyProcess P X σ ν) : 0 ≤ σ := h.2.1

theorem IsCenteredLevyProcess.isLevyMeasure (h : IsCenteredLevyProcess P X σ ν) :
    IsLevyMeasure ν := h.2.2.1

theorem IsCenteredLevyProcess.integrable_min_abs_sq (h : IsCenteredLevyProcess P X σ ν) :
    Integrable (fun y : ℝ ↦ min |y| (y ^ 2)) ν := h.2.2.2.1

theorem IsCenteredLevyProcess.integrable_one (h : IsCenteredLevyProcess P X σ ν) :
    Integrable (X 1) P := h.2.2.2.2.1

theorem IsCenteredLevyProcess.integral_one_eq_zero (h : IsCenteredLevyProcess P X σ ν) :
    ∫ ω, X 1 ω ∂P = 0 := h.2.2.2.2.2.1

theorem IsCenteredLevyProcess.charFun_eval (h : IsCenteredLevyProcess P X σ ν) {t : ℝ}
    (ht : 0 ≤ t) (z : ℝ) :
    ∫ ω, Complex.exp ((z * X t ω : ℝ) * Complex.I) ∂P =
      Complex.exp ((t : ℂ) * (-((σ ^ 2 / 2 * z ^ 2 : ℝ) : ℂ) +
        ∫ y, (Complex.exp ((z * y : ℝ) * Complex.I) - 1 -
          ((z * y : ℝ) * Complex.I)) ∂ν)) := h.2.2.2.2.2.2 ht z

theorem IsCenteredLevyProcess.isProbabilityMeasure (h : IsCenteredLevyProcess P X σ ν) :
    IsProbabilityMeasure P := h.isLevyProcess.isProbabilityMeasure

theorem IsCenteredLevyProcess.measure_Ioi_lt_top (h : IsCenteredLevyProcess P X σ ν)
    {r : ℝ} (hr : 0 < r) : ν (Ioi r) < ∞ := by
  have hsub : Ioi r ⊆ {y : ℝ | r ≤ ‖y‖} := fun y hy ↦ by
    change r ≤ ‖y‖
    rw [Real.norm_eq_abs, abs_of_pos (hr.trans hy)]
    exact hy.le
  exact (measure_mono hsub).trans_lt (h.isLevyMeasure.measure_norm_ge_lt_top hr)

theorem IsCenteredLevyProcess.integrableOn_abs_norm_ge_one (h : IsCenteredLevyProcess P X σ ν) :
    IntegrableOn (fun y : ℝ ↦ |y|) {y : ℝ | 1 ≤ |y|} ν := by
  have hm : MeasurableSet {y : ℝ | 1 ≤ |y|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  refine h.integrable_min_abs_sq.integrableOn.congr_fun (fun y hy ↦ ?_) hm
  have hy1 : 1 ≤ |y| := hy
  exact min_eq_left (by rw [← sq_abs]; nlinarith)

theorem IsCenteredLevyProcess.integrableOn_id_Ioi_one (h : IsCenteredLevyProcess P X σ ν) :
    IntegrableOn (id : ℝ → ℝ) (Ioi 1) ν := by
  have hsub : Ioi (1 : ℝ) ⊆ {y : ℝ | 1 ≤ |y|} := fun y hy ↦ by
    change 1 ≤ |y|
    rw [abs_of_pos (zero_lt_one.trans hy)]
    exact hy.le
  exact (h.integrableOn_abs_norm_ge_one.mono_set hsub).congr_fun
    (fun y hy ↦ abs_of_pos (zero_lt_one.trans hy)) measurableSet_Ioi

theorem IsCenteredLevyProcess.integrableOn_abs_Iic_neg (h : IsCenteredLevyProcess P X σ ν)
    {a : ℝ} (ha : 1 ≤ a) : IntegrableOn (fun y : ℝ ↦ |y|) (Iic (-a)) ν := by
  have hsub : Iic (-a) ⊆ {y : ℝ | 1 ≤ |y|} := fun y (hy : y ≤ -a) ↦ by
    change 1 ≤ |y|
    rw [abs_of_neg (by linarith)]
    linarith
  exact h.integrableOn_abs_norm_ge_one.mono_set hsub

end CenteredLevyAPI

/-! ### 3. Condition 1.1 (`MainCondition01`) and Scale Normalization -/

/-- **Condition 1.1(2)** (Fluctuation scale, `\label{eqn.Con01}`): $b$ is positive, eventually
non-decreasing, O-regularly varying, satisfies $\liminf_{t \to \infty} b(t)/t^{1/\alpha} > 0$,
$\limsup_{t \to \infty} b(t)/t = 0$, and
$\limsup_{K \to \infty} \limsup_{t \to \infty} \mathbf{P}(|X_t| \ge K b(t)) = 0$. -/
def SatisfiesFluctuationScale {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ → Ω → ℝ) (α : ℝ) (b : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 < b t) ∧ (∃ t₀ : ℝ, MonotoneOn b (Ici t₀)) ∧
    Asymptotics.IsORegularlyVarying b ∧
    (0 : EReal) < liminf (fun t : ℝ ↦ ((b t / t ^ (1 / α) : ℝ) : EReal)) atTop ∧
    limsup (fun t : ℝ ↦ ((b t / t : ℝ) : EReal)) atTop = 0 ∧
    limsup (fun K : ℝ ↦ limsup (fun t : ℝ ↦ P {ω | K * b t ≤ |X t ω|}) atTop) atTop = 0

@[simp, grind =]
lemma satisfiesFluctuationScale_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {α : ℝ} {b : ℝ → ℝ} :
    SatisfiesFluctuationScale P X α b ↔
      (∀ t : ℝ, 0 < b t) ∧ (∃ t₀ : ℝ, MonotoneOn b (Ici t₀)) ∧
        Asymptotics.IsORegularlyVarying b ∧
        (0 : EReal) < liminf (fun t : ℝ ↦ ((b t / t ^ (1 / α) : ℝ) : EReal)) atTop ∧
        limsup (fun t : ℝ ↦ ((b t / t : ℝ) : EReal)) atTop = 0 ∧
        limsup (fun K : ℝ ↦ limsup (fun t : ℝ ↦ P {ω | K * b t ≤ |X t ω|}) atTop) atTop = 0 :=
  Iff.rfl

lemma satisfiesFluctuationScale_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ → Ω → ℝ) (α : ℝ) (b : ℝ → ℝ) :
    SatisfiesFluctuationScale P X α b ↔
      ((∀ t : ℝ, 0 < b t) ∧ (∃ t₀ : ℝ, MonotoneOn b (Ici t₀)) ∧
        Asymptotics.IsORegularlyVarying b ∧
        (0 : EReal) < liminf (fun t : ℝ ↦ ((b t / t ^ (1 / α) : ℝ) : EReal)) atTop ∧
        limsup (fun t : ℝ ↦ ((b t / t : ℝ) : EReal)) atTop = 0 ∧
        limsup (fun K : ℝ ↦ limsup (fun t : ℝ ↦ P {ω | K * b t ≤ |X t ω|}) atTop) atTop = 0) :=
  Iff.rfl

section FluctuationScaleAPI

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ} {α : ℝ} {b : ℝ → ℝ}

theorem SatisfiesFluctuationScale.pos (h : SatisfiesFluctuationScale P X α b) (t : ℝ) :
    0 < b t := h.1 t

theorem SatisfiesFluctuationScale.exists_monotoneOn (h : SatisfiesFluctuationScale P X α b) :
    ∃ t₀ : ℝ, MonotoneOn b (Ici t₀) := h.2.1

theorem SatisfiesFluctuationScale.isORegularlyVarying (h : SatisfiesFluctuationScale P X α b) :
    Asymptotics.IsORegularlyVarying b := h.2.2.1

theorem SatisfiesFluctuationScale.exists_rpow_le (h : SatisfiesFluctuationScale P X α b) :
    ∃ c > 0, ∀ᶠ t in atTop, c * t ^ (1 / α) ≤ b t := by
  obtain ⟨c, hc0, hclt⟩ := EReal.exists_between_coe_real h.2.2.2.1
  have hc_pos : 0 < c := by exact_mod_cast hc0
  refine ⟨c, hc_pos, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_lt_of_lt_liminf hclt] with t ht hlt
  have hlt' : c < b t / t ^ (1 / α) := EReal.coe_lt_coe_iff.mp hlt
  exact (le_div_iff₀ (Real.rpow_pos_of_pos ht _)).mp hlt'.le

theorem SatisfiesFluctuationScale.tendsto_div_id_zero (h : SatisfiesFluctuationScale P X α b) :
    Tendsto (fun t : ℝ ↦ b t / t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hls : limsup (fun t : ℝ ↦ ((b t / t : ℝ) : EReal)) atTop < (ε : EReal) := by
    rw [h.2.2.2.2.1]; exact_mod_cast hε
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hls)
  refine ⟨max T 1, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right T 1).trans ht)
  have hbt_nn : 0 ≤ b t / t := div_nonneg (h.pos t).le ht_pos.le
  have hlt : b t / t < ε := EReal.coe_lt_coe_iff.mp (hT t ((le_max_left T 1).trans ht))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hbt_nn]
  exact hlt

theorem SatisfiesFluctuationScale.tendsto_atTop (h : SatisfiesFluctuationScale P X α b)
    (hα : 0 < α) : Tendsto b atTop atTop := by
  obtain ⟨c, hc, hev⟩ := h.exists_rpow_le
  exact tendsto_atTop_mono' atTop hev
    ((tendsto_rpow_atTop (one_div_pos.mpr hα)).const_mul_atTop hc)

theorem SatisfiesFluctuationScale.eventually_prob_lt (h : SatisfiesFluctuationScale P X α b)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ t : ℝ in atTop, P {ω | K * b t ≤ |X t ω|} < ε := by
  have hls : limsup (fun K : ℝ ↦ limsup (fun t : ℝ ↦ P {ω | K * b t ≤ |X t ω|}) atTop) atTop <
      ε := by rw [h.2.2.2.2.2]; exact hε
  filter_upwards [eventually_lt_of_limsup_lt hls] with K hK
  exact eventually_lt_of_limsup_lt hK

end FluctuationScaleAPI

/-- **Condition 1.1(3)** (Local heavy-tail and insensitivity, `\label{eqn.Con02}`): for every
$\delta > 0$, $x \mapsto \nu((x, x + \delta])$ belongs to $\mathcal{AD}$,
$x \mapsto x^\alpha \nu((x, x + \delta])$ belongs to $\mathcal{S}d \cup \mathcal{OR}$, and
$\limsup_{x \to \infty} \sup_{|y| \le b(x)}
|\nu((x - y, x - y + \delta]) / \nu((x, x + \delta]) - 1| = 0$.
-/
def SatisfiesLocalHeavyTail (ν : Measure ℝ) (α : ℝ) (b : ℝ → ℝ) : Prop :=
  ∀ δ > (0 : ℝ),
    Asymptotics.IsAlmostDecreasing (fun x : ℝ ↦ ν.real (Ioc x (x + δ))) ∧
      (Asymptotics.IsSubexponentialDensity (fun x : ℝ ↦ x ^ α * ν.real (Ioc x (x + δ))) ∨
        Asymptotics.IsORegularlyVarying (fun x : ℝ ↦ x ^ α * ν.real (Ioc x (x + δ)))) ∧
      limsup (fun x : ℝ ↦ ⨆ y ∈ Icc (-b x) (b x),
        ‖ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) - 1‖ₑ) atTop = 0

@[simp, grind =]
lemma satisfiesLocalHeavyTail_iff {ν : Measure ℝ} {α : ℝ} {b : ℝ → ℝ} :
    SatisfiesLocalHeavyTail ν α b ↔
      ∀ δ > (0 : ℝ),
        Asymptotics.IsAlmostDecreasing (fun x : ℝ ↦ ν.real (Ioc x (x + δ))) ∧
          (Asymptotics.IsSubexponentialDensity (fun x : ℝ ↦ x ^ α * ν.real (Ioc x (x + δ))) ∨
            Asymptotics.IsORegularlyVarying (fun x : ℝ ↦ x ^ α * ν.real (Ioc x (x + δ)))) ∧
          limsup (fun x : ℝ ↦ ⨆ y ∈ Icc (-b x) (b x),
            ‖ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) - 1‖ₑ) atTop = 0 :=
  Iff.rfl

lemma satisfiesLocalHeavyTail_def (ν : Measure ℝ) (α : ℝ) (b : ℝ → ℝ) :
    SatisfiesLocalHeavyTail ν α b ↔
      (∀ δ > (0 : ℝ),
        Asymptotics.IsAlmostDecreasing (fun x : ℝ ↦ ν.real (Ioc x (x + δ))) ∧
          (Asymptotics.IsSubexponentialDensity (fun x : ℝ ↦ x ^ α * ν.real (Ioc x (x + δ))) ∨
            Asymptotics.IsORegularlyVarying (fun x : ℝ ↦ x ^ α * ν.real (Ioc x (x + δ)))) ∧
          limsup (fun x : ℝ ↦ ⨆ y ∈ Icc (-b x) (b x),
            ‖ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) - 1‖ₑ) atTop = 0) :=
  Iff.rfl

section LocalHeavyTailAPI

variable {ν : Measure ℝ} {α : ℝ} {b : ℝ → ℝ}

theorem SatisfiesLocalHeavyTail.isAlmostDecreasing (h : SatisfiesLocalHeavyTail ν α b)
    {δ : ℝ} (hδ : 0 < δ) :
    Asymptotics.IsAlmostDecreasing (fun x : ℝ ↦ ν.real (Ioc x (x + δ))) :=
  (h δ hδ).1

theorem SatisfiesLocalHeavyTail.subexp_or_orv (h : SatisfiesLocalHeavyTail ν α b)
    {δ : ℝ} (hδ : 0 < δ) :
    Asymptotics.IsSubexponentialDensity (fun x : ℝ ↦ x ^ α * ν.real (Ioc x (x + δ))) ∨
      Asymptotics.IsORegularlyVarying (fun x : ℝ ↦ x ^ α * ν.real (Ioc x (x + δ))) :=
  (h δ hδ).2.1

theorem SatisfiesLocalHeavyTail.eventually_measureReal_pos (h : SatisfiesLocalHeavyTail ν α b)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in atTop, 0 < ν.real (Ioc x (x + δ)) := by
  have hpos_prod : ∀ᶠ x in atTop, 0 < x ^ α * ν.real (Ioc x (x + δ)) := by
    rcases h.subexp_or_orv hδ with hsd | hor
    · exact hsd.2.1
    · exact hor.eventually_pos
  filter_upwards [eventually_gt_atTop (0 : ℝ), hpos_prod] with x hx hp
  exact pos_of_mul_pos_right hp (Real.rpow_pos_of_pos hx α).le

theorem SatisfiesLocalHeavyTail.eventually_insensitivity_lt (h : SatisfiesLocalHeavyTail ν α b)
    {δ : ℝ} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ y ∈ Icc (-b x) (b x),
      |ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) - 1| < ε := by
  have hls : limsup (fun x : ℝ ↦ ⨆ y ∈ Icc (-b x) (b x),
      ‖ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) - 1‖ₑ) atTop <
      ENNReal.ofReal ε := by
    rw [(h δ hδ).2.2]; exact ENNReal.ofReal_pos.mpr hε
  filter_upwards [eventually_lt_of_limsup_lt hls] with x hx y hy
  have hle : ‖ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) - 1‖ₑ ≤
      ⨆ z ∈ Icc (-b x) (b x),
        ‖ν.real (Ioc (x - z) (x - z + δ)) / ν.real (Ioc x (x + δ)) - 1‖ₑ :=
    le_biSup (fun z ↦ ‖ν.real (Ioc (x - z) (x - z + δ)) / ν.real (Ioc x (x + δ)) - 1‖ₑ) hy
  have hlt := hle.trans_lt hx
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff hε] at hlt

end LocalHeavyTailAPI

/-- **Condition 1.1** (`\label{MainCondition01}`): combined one-sided $\alpha$-moment ($\alpha \in
(1, 2]$), fluctuation scale $b \in \mathcal{OR}$, and local heavy-tail/insensitivity assumptions on
$(X, \nu)$. -/
def SatisfiesMainCondition {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ → Ω → ℝ) (α : ℝ) (b : ℝ → ℝ) (ν : Measure ℝ) : Prop :=
  α ∈ Ioc (1 : ℝ) 2 ∧ Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P ∧
    SatisfiesFluctuationScale P X α b ∧ SatisfiesLocalHeavyTail ν α b

@[simp, grind =]
lemma satisfiesMainCondition_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {α : ℝ} {b : ℝ → ℝ} {ν : Measure ℝ} :
    SatisfiesMainCondition P X α b ν ↔
      α ∈ Ioc (1 : ℝ) 2 ∧ Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P ∧
        SatisfiesFluctuationScale P X α b ∧ SatisfiesLocalHeavyTail ν α b := Iff.rfl

lemma satisfiesMainCondition_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ → Ω → ℝ) (α : ℝ) (b : ℝ → ℝ) (ν : Measure ℝ) :
    SatisfiesMainCondition P X α b ν ↔
      (α ∈ Ioc (1 : ℝ) 2 ∧ Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P ∧
        SatisfiesFluctuationScale P X α b ∧ SatisfiesLocalHeavyTail ν α b) := Iff.rfl

/-- Section 2 standing normalization on the fluctuation scale: $b(0) = 1$ and $b$ is
non-decreasing on $[0, \infty)$. -/
def IsNormalizedScale (b : ℝ → ℝ) : Prop :=
  b 0 = 1 ∧ MonotoneOn b (Ici 0)

@[simp, grind =]
lemma isNormalizedScale_iff {b : ℝ → ℝ} :
    IsNormalizedScale b ↔ b 0 = 1 ∧ MonotoneOn b (Ici 0) := Iff.rfl

lemma isNormalizedScale_def (b : ℝ → ℝ) :
    IsNormalizedScale b ↔ (b 0 = 1 ∧ MonotoneOn b (Ici 0)) := Iff.rfl

theorem IsNormalizedScale.zero_eq {b : ℝ → ℝ} (h : IsNormalizedScale b) : b 0 = 1 := h.1

theorem IsNormalizedScale.monotoneOn {b : ℝ → ℝ} (h : IsNormalizedScale b) :
    MonotoneOn b (Ici 0) := h.2

theorem IsNormalizedScale.one_le {b : ℝ → ℝ} (h : IsNormalizedScale b) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ b t := by
  rw [← h.1]; exact h.2 (mem_Ici.mpr le_rfl) ht ht

theorem IsNormalizedScale.pos_of_nonneg {b : ℝ → ℝ} (h : IsNormalizedScale b) {t : ℝ}
    (ht : 0 ≤ t) : 0 < b t :=
  lt_of_lt_of_le zero_lt_one (h.one_le ht)

/-- Any scale function $b$ satisfying `SatisfiesFluctuationScale` ($\alpha > 0$) can be modified on
a bounded interval to a scale $\tilde{b}$ satisfying `IsNormalizedScale` with
$\tilde{b} =ᶠ[atTop] b$, preserving both `SatisfiesFluctuationScale` and
`SatisfiesLocalHeavyTail`. -/
theorem exists_isNormalizedScale_eventuallyEq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {α : ℝ} {b : ℝ → ℝ} {ν : Measure ℝ} (hα : 0 < α)
    (hb : SatisfiesFluctuationScale P X α b) :
    ∃ b' : ℝ → ℝ, IsNormalizedScale b' ∧ b' =ᶠ[atTop] b ∧
      SatisfiesFluctuationScale P X α b' ∧
      (SatisfiesLocalHeavyTail ν α b → SatisfiesLocalHeavyTail ν α b') := by
  obtain ⟨t₀, hmono₀⟩ := hb.exists_monotoneOn
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp ((hb.tendsto_atTop hα).eventually_ge_atTop 1)
  let T := max 1 (max t₀ t₁)
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbT_ge1 : 1 ≤ b T := ht₁ T (((le_max_right t₀ t₁).trans (le_max_right 1 _)))
  let b' : ℝ → ℝ := fun t ↦ if t < T then 1 else b t
  have hev : b' =ᶠ[atTop] b := by
    filter_upwards [eventually_ge_atTop T] with t ht
    simp [b', not_lt.mpr ht]
  have hnorm : IsNormalizedScale b' := by
    refine ⟨by simp [b', hT_pos], fun x _ y _ hxy ↦ ?_⟩
    dsimp only [b']
    split_ifs with hx hy hy'
    · exact le_rfl
    · exact hbT_ge1.trans (hmono₀ ((le_max_left t₀ t₁).trans (le_max_right 1 _))
        (((le_max_left t₀ t₁).trans (le_max_right 1 _)).trans (not_lt.mp hy)) (not_lt.mp hy))
    · exact absurd (hxy.trans_lt hy') hx
    · exact hmono₀ (((le_max_left t₀ t₁).trans (le_max_right 1 _)).trans (not_lt.mp hx))
        (((le_max_left t₀ t₁).trans (le_max_right 1 _)).trans (not_lt.mp hy')) hxy
  have hb'_pos : ∀ t : ℝ, 0 < b' t := fun t ↦ by
    dsimp only [b']
    split_ifs
    · exact zero_lt_one
    · exact hb.pos t
  refine ⟨b', hnorm, hev, ⟨hb'_pos, ⟨0, hnorm.2⟩, hb.isORegularlyVarying.congr hev.symm,
      ?_, ?_, ?_⟩, fun hloc δ hδ ↦ ⟨(hloc δ hδ).1, (hloc δ hδ).2.1, ?_⟩⟩
  · rw [liminf_congr (hev.mono fun t ht ↦ by rw [ht])]
    exact hb.2.2.2.1
  · rw [limsup_congr (hev.mono fun t ht ↦ by rw [ht])]
    exact hb.2.2.2.2.1
  · have hcongr : ∀ K : ℝ, limsup (fun t : ℝ ↦ P {ω | K * b' t ≤ |X t ω|}) atTop =
        limsup (fun t : ℝ ↦ P {ω | K * b t ≤ |X t ω|}) atTop := fun K ↦
      limsup_congr (hev.mono fun t ht ↦ by rw [ht])
    simp_rw [hcongr]
    exact hb.2.2.2.2.2
  · rw [limsup_congr (hev.mono fun x hx ↦ by rw [hx])]
    exact (hloc δ hδ).2.2

end Papers.arxiv_2608_11637
