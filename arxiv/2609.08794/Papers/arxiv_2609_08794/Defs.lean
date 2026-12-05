module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Virginia Worf, "MA(1)
   processes with Laplace innovations conditioned to stay positive", arXiv:2609.08794v1,
   https://arxiv.org/abs/2609.08794v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.WithDensity
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Kernel.ClosedClass.Invariance
public import TauCeti.Probability.Process.MarkovChain

/-!
# Core Model Definitions for MA(1) Processes with Laplace Innovations

Defines the asymmetric Laplace innovation density and distribution, the MA(1) process and its
associated Markov chain on canonical trajectory space `ℕ → ℝ`, persistence probabilities and their
generating functions, the right and left eigenfunction equations, the Doob $h$-transform reduced
transition kernel, and the finite-dimensional distribution convergence predicate.

## Main declarations

- `laplaceDensity`, `laplaceLaw`: asymmetric Laplace density $\phi_\xi$ and probability law.
- `survivalSet`, `ma1Pair`, `ma1Process`, `survivalEvent`: MA(1) process $(Z_i)$, Markov chain
  $(M_i)$, survival set $S$, and survival events $\Omega_n$.
- `ma1ChainLawStarted`, `ma1ChainLaw`: Markov chain trajectory laws $\mathbb{P}_y$ and $\mathbb{P}$.
- `persistenceProbStarted`, `persistenceProb`: persistence probabilities $p_n^{\xi, y}(\theta)$ and
  $p_n^\xi(\theta)$.
- `persistenceGF`, `persistenceGFUncond`: generating functions $\hat{P}_{\xi, y, \theta}(z)$ and
  $\hat{P}_{\xi, \theta}(z)$.
- `IsRightEigenfunction`, `IsLeftEigenfunctionOn`: right and left eigenfunction equations.
- `reducedLimKernel`, `reducedLimKernelOn`: Doob $h$-transform reduced transition kernel $p'$.
- `HasLimitingCondChain`: convergence of conditioned finite-dimensional distributions to the
  limiting Markov chain $M'$.

## Source correspondence

Corresponds to Section 1.1 (Model and notation) and equations `(def_lim_process)`,
`(eq_eigenfunction)`, and `(eq_left_eigenfunction)` of `arXiv:2609.08794`.
-/

public section

namespace Papers.arxiv_2609_08794

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

/-! ### Asymmetric Laplace density and law -/

/-- Asymmetric Laplace density $\phi_\xi(x) = \xi e^x \mathbf{1}_{x < 0} +
(1 - \xi) e^{-x} \mathbf{1}_{x > 0}$ for asymmetry parameter $\xi \in [0, 1]$. -/
noncomputable def laplaceDensity (ξ x : ℝ) : ℝ :=
  if x < 0 then ξ * Real.exp x else if 0 < x then (1 - ξ) * Real.exp (-x) else 0

lemma laplaceDensity_def (ξ x : ℝ) :
    laplaceDensity ξ x =
      if x < 0 then ξ * Real.exp x else if 0 < x then (1 - ξ) * Real.exp (-x) else 0 := by
  unfold laplaceDensity; rfl

@[simp]
lemma laplaceDensity_of_neg (ξ : ℝ) {x : ℝ} (hx : x < 0) :
    laplaceDensity ξ x = ξ * Real.exp x := by
  simp [laplaceDensity, hx]

@[simp]
lemma laplaceDensity_of_pos (ξ : ℝ) {x : ℝ} (hx : 0 < x) :
    laplaceDensity ξ x = (1 - ξ) * Real.exp (-x) := by
  simp [laplaceDensity, not_lt_of_gt hx, hx]

@[simp]
lemma laplaceDensity_zero (ξ : ℝ) : laplaceDensity ξ 0 = 0 := by
  simp [laplaceDensity]

lemma laplaceDensity_neg_arg (ξ x : ℝ) :
    laplaceDensity ξ (-x) = laplaceDensity (1 - ξ) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hnx : 0 < -x := neg_pos.mpr hx
    simp [laplaceDensity_of_pos, laplaceDensity_of_neg, hx, hnx]
  · simp
  · have hnx : -x < 0 := neg_lt_zero.mpr hx
    simp [laplaceDensity_of_pos, laplaceDensity_of_neg, hx, hnx]

lemma laplaceDensity_nonneg {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (x : ℝ) :
    0 ≤ laplaceDensity ξ x := by
  unfold laplaceDensity
  split_ifs
  · exact mul_nonneg hξ0 (Real.exp_pos x).le
  · exact mul_nonneg (sub_nonneg.mpr hξ1) (Real.exp_pos (-x)).le
  · exact le_rfl

lemma laplaceDensity_pos {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {x : ℝ} (hx : x ≠ 0) :
    0 < laplaceDensity ξ x := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [laplaceDensity_of_neg _ h]
    exact mul_pos hξ0 (Real.exp_pos x)
  · rw [laplaceDensity_of_pos _ h]
    exact mul_pos (sub_pos.mpr hξ1) (Real.exp_pos (-x))

lemma measurable_laplaceDensity (ξ : ℝ) : Measurable (laplaceDensity ξ) := by
  unfold laplaceDensity
  exact Measurable.ite measurableSet_Iio
    (measurable_const.mul Real.measurable_exp)
    (Measurable.ite measurableSet_Ioi
      (measurable_const.mul (Real.measurable_exp.comp measurable_neg))
      measurable_const)

lemma integrableOn_laplaceDensity_Iio (ξ : ℝ) :
    IntegrableOn (laplaceDensity ξ) (Iio 0) volume := by
  have h_eq : EqOn (laplaceDensity ξ) (fun x ↦ ξ * Real.exp x) (Iio 0) :=
    fun x hx ↦ laplaceDensity_of_neg ξ hx
  refine IntegrableOn.congr_fun ?_ h_eq.symm measurableSet_Iio
  exact ((integrableOn_exp_Iic 0).mono_set Iio_subset_Iic_self).const_mul ξ

lemma integrableOn_laplaceDensity_Ioi (ξ : ℝ) :
    IntegrableOn (laplaceDensity ξ) (Ioi 0) volume := by
  have h_eq : EqOn (laplaceDensity ξ) (fun x ↦ (1 - ξ) * Real.exp (-x)) (Ioi 0) :=
    fun x hx ↦ laplaceDensity_of_pos ξ hx
  refine IntegrableOn.congr_fun ?_ h_eq.symm measurableSet_Ioi
  exact (integrableOn_exp_neg_Ioi 0).const_mul (1 - ξ)

private lemma iio_union_ioi_ae_eq_univ :
    (Iio (0 : ℝ) ∪ Ioi 0) =ᵐ[volume] (univ : Set ℝ) := by
  have h1 : (Iio (0 : ℝ) ∪ Ioi 0) = ({0} : Set ℝ)ᶜ := by
    ext x
    simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
    exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, fun h ↦ lt_or_gt_of_ne h⟩
  rw [h1]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
  exact ⟨fun _ ↦ mem_univ x, fun _ ↦ hx⟩

lemma integrable_laplaceDensity (ξ : ℝ) : Integrable (laplaceDensity ξ) volume := by
  rw [← integrableOn_univ, ← integrableOn_congr_set_ae iio_union_ioi_ae_eq_univ]
  exact (integrableOn_laplaceDensity_Iio ξ).union (integrableOn_laplaceDensity_Ioi ξ)

lemma integral_exp_Iio (a : ℝ) : ∫ x in Iio a, Real.exp x = Real.exp a := by
  have h_ae : Iio a =ᵐ[volume] Iic a := Iio_ae_eq_Iic
  rw [setIntegral_congr_set h_ae, integral_exp_Iic]

lemma integral_laplaceDensity_Iio (ξ : ℝ) :
    ∫ x in Iio 0, laplaceDensity ξ x = ξ := by
  have h_eq : EqOn (laplaceDensity ξ) (fun x ↦ ξ * Real.exp x) (Iio 0) :=
    fun x hx ↦ laplaceDensity_of_neg ξ hx
  rw [setIntegral_congr_fun measurableSet_Iio h_eq, integral_const_mul, integral_exp_Iio,
    Real.exp_zero, mul_one]

lemma integral_laplaceDensity_Ioi_zero (ξ : ℝ) :
    ∫ x in Ioi 0, laplaceDensity ξ x = 1 - ξ := by
  have h_eq : EqOn (laplaceDensity ξ) (fun x ↦ (1 - ξ) * Real.exp (-x)) (Ioi 0) :=
    fun x hx ↦ laplaceDensity_of_pos ξ hx
  rw [setIntegral_congr_fun measurableSet_Ioi h_eq, integral_const_mul, integral_exp_neg_Ioi,
    neg_zero, Real.exp_zero, mul_one]

lemma integral_laplaceDensity_eq_one (ξ : ℝ) : ∫ x, laplaceDensity ξ x = 1 := by
  rw [← setIntegral_univ, ← setIntegral_congr_set iio_union_ioi_ae_eq_univ,
    setIntegral_union (disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_gt hx2 hx1) measurableSet_Ioi
      (integrableOn_laplaceDensity_Iio ξ) (integrableOn_laplaceDensity_Ioi ξ),
    integral_laplaceDensity_Iio, integral_laplaceDensity_Ioi_zero]
  ring

lemma integral_laplaceDensity_Ioi_of_nonneg (ξ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in Ioi a, laplaceDensity ξ x = (1 - ξ) * Real.exp (-a) := by
  have h_eq : EqOn (laplaceDensity ξ) (fun x ↦ (1 - ξ) * Real.exp (-x)) (Ioi a) :=
    fun x hx ↦ laplaceDensity_of_pos ξ (lt_of_le_of_lt ha hx)
  rw [setIntegral_congr_fun measurableSet_Ioi h_eq, integral_const_mul, integral_exp_neg_Ioi]

lemma integral_laplaceDensity_Ioi_of_nonpos (ξ : ℝ) {a : ℝ} (ha : a ≤ 0) :
    ∫ x in Ioi a, laplaceDensity ξ x = ξ * (1 - Real.exp a) + (1 - ξ) := by
  have hsplit : Ioi a =ᵐ[volume] (Ioo a 0 ∪ Ioi 0) := by
    have hdiff : Ioi a \ {0} = Ioo a 0 ∪ Ioi 0 := by
      ext x
      simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff, mem_union, mem_Ioo]
      constructor
      · rintro ⟨hax, hx0⟩
        rcases lt_or_gt_of_ne hx0 with h | h
        · exact Or.inl ⟨hax, h⟩
        · exact Or.inr h
      · rintro (⟨hax, hx0⟩ | hx0)
        · exact ⟨hax, ne_of_lt hx0⟩
        · exact ⟨lt_of_le_of_lt ha hx0, ne_of_gt hx0⟩
    rw [← hdiff]
    exact (sdiff_ae_eq_self.mpr (measure_mono_null (inter_subset_right)
      (measure_singleton 0))).symm
  have hIoo : IntegrableOn (laplaceDensity ξ) (Ioo a 0) volume :=
    (integrableOn_laplaceDensity_Iio ξ).mono_set Ioo_subset_Iio_self
  have hdisj : Disjoint (Ioo a 0) (Ioi 0) :=
    disjoint_left.mpr fun x (hx1 : a < x ∧ x < 0) (hx2 : 0 < x) ↦ not_lt_of_gt hx2 hx1.2
  rw [setIntegral_congr_set hsplit,
    setIntegral_union hdisj measurableSet_Ioi hIoo (integrableOn_laplaceDensity_Ioi ξ),
    integral_laplaceDensity_Ioi_zero]
  have h_eq : EqOn (laplaceDensity ξ) (fun x ↦ ξ * Real.exp x) (Ioo a 0) :=
    fun x hx ↦ laplaceDensity_of_neg ξ hx.2
  have hIoo_eq : Ioo a 0 =ᵐ[volume] Ioc a 0 := Ioo_ae_eq_Ioc
  rw [setIntegral_congr_fun measurableSet_Ioo h_eq, setIntegral_congr_set hIoo_eq,
    integral_const_mul, ← intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ Real.hasDerivAt_exp x) (Real.continuous_exp.intervalIntegrable a 0),
    Real.exp_zero]

lemma lintegral_laplaceDensity_eq_one {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (laplaceDensity ξ x) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_laplaceDensity ξ)
    (ae_of_all _ (laplaceDensity_nonneg hξ0 hξ1)), integral_laplaceDensity_eq_one,
    ENNReal.ofReal_one]

/-- The asymmetric Laplace innovation probability law with density `laplaceDensity ξ`. -/
noncomputable def laplaceLaw (ξ : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (laplaceDensity ξ x))

lemma laplaceLaw_def (ξ : ℝ) :
    laplaceLaw ξ = volume.withDensity (fun x ↦ ENNReal.ofReal (laplaceDensity ξ x)) := by
  unfold laplaceLaw; rfl

lemma isProbabilityMeasure_laplaceLaw {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) :
    IsProbabilityMeasure (laplaceLaw ξ) := by
  refine ⟨?_⟩
  rw [laplaceLaw_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_laplaceDensity_eq_one hξ0 hξ1]

lemma laplaceLaw_map_neg (ξ : ℝ) : (laplaceLaw ξ).map Neg.neg = laplaceLaw (1 - ξ) := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, laplaceLaw_def, laplaceLaw_def,
    withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
  have hpres := Measure.measurePreserving_neg (volume : Measure ℝ)
  rw [← hpres.setLIntegral_comp_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
    (fun x ↦ ENNReal.ofReal (laplaceDensity (1 - ξ) x)) s]
  refine setLIntegral_congr_fun (measurable_neg hs) ?_
  intro x _
  simp [laplaceDensity_neg_arg]

lemma laplaceLaw_zero : laplaceLaw 0 = ProbabilityTheory.expMeasure 1 := by
  rw [laplaceLaw_def, TauCeti.Probability.expMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
  simp only [mem_compl_iff, mem_singleton_iff] at hx
  rcases lt_or_gt_of_ne hx with h | h
  · simp [laplaceDensity_of_neg, h, exponentialPDF_of_neg h]
  · simp [laplaceDensity_of_pos, h, exponentialPDF_of_nonneg h.le]

lemma laplaceLaw_one : laplaceLaw 1 = (ProbabilityTheory.expMeasure 1).map Neg.neg := by
  rw [← laplaceLaw_zero, laplaceLaw_map_neg, sub_zero]

lemma lintegral_laplaceLaw (ξ : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(laplaceLaw ξ) = ∫⁻ x, ENNReal.ofReal (laplaceDensity ξ x) * f x := by
  rw [laplaceLaw_def, lintegral_withDensity_eq_lintegral_mul _
    ((measurable_laplaceDensity ξ).ennreal_ofReal) hf]
  rfl

lemma integral_laplaceLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (f : ℝ → E) :
    ∫ x, f x ∂(laplaceLaw ξ) = ∫ x, laplaceDensity ξ x • f x := by
  rw [laplaceLaw_def, integral_withDensity_eq_integral_toReal_smul
    ((measurable_laplaceDensity ξ).ennreal_ofReal) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1; ext x
  rw [ENNReal.toReal_ofReal (laplaceDensity_nonneg hξ0 hξ1 x)]

lemma integrable_laplaceLaw_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) {f : ℝ → E} :
    Integrable f (laplaceLaw ξ) ↔ Integrable (fun x ↦ laplaceDensity ξ x • f x) volume := by
  have h1 : (fun x ↦ ENNReal.ofReal (laplaceDensity ξ x)) =
      fun x ↦ ((Real.toNNReal (laplaceDensity ξ x) : NNReal) : ℝ≥0∞) := by
    ext x; rfl
  rw [laplaceLaw_def, h1, integrable_withDensity_iff_integrable_smul₀
    ((measurable_laplaceDensity ξ).real_toNNReal.aemeasurable)]
  refine integrable_congr (ae_of_all _ fun x ↦ ?_)
  simp [NNReal.smul_def, Real.coe_toNNReal _ (laplaceDensity_nonneg hξ0 hξ1 x)]

lemma integral_laplaceDensity_reflect {ξ : ℝ} (f : ℝ → ℝ) :
    ∫ x, f (-x) * laplaceDensity ξ x = ∫ z, f z * laplaceDensity (1 - ξ) z := by
  have hpres := Measure.measurePreserving_neg (volume : Measure ℝ)
  have h1 := hpres.integral_comp (Homeomorph.neg ℝ).measurableEmbedding
    (fun z ↦ f z * laplaceDensity (1 - ξ) z)
  simpa [Function.comp_def, laplaceDensity_neg_arg] using h1

/-! ### MA(1) process, survival events, and Markov chain trajectory laws -/

/-- The survival region $S = \{(x_2, x_1) \in \mathbb{R}^2 \mid x_2 > \theta x_1\}$. -/
def survivalSet (θ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | θ * p.2 < p.1}

lemma survivalSet_def (θ : ℝ) : survivalSet θ = {p : ℝ × ℝ | θ * p.2 < p.1} := by
  unfold survivalSet; rfl

@[simp]
lemma mem_survivalSet_iff (θ : ℝ) (p : ℝ × ℝ) : p ∈ survivalSet θ ↔ θ * p.2 < p.1 := by
  rw [survivalSet_def]; rfl

lemma measurableSet_survivalSet (θ : ℝ) : MeasurableSet (survivalSet θ) :=
  measurableSet_lt (measurable_const.mul measurable_snd) measurable_fst

/-- The pair-valued Markov chain $M_0 = (X_1, 0)$ and $M_i = (X_{i+1}, X_i)$ for $i \ge 1$ on
trajectory space `ℕ → ℝ` (where `ω 0 = X_1` and `ω i = X_{i+1}`). -/
def ma1Pair (i : ℕ) (ω : ℕ → ℝ) : ℝ × ℝ :=
  if i = 0 then (ω 0, 0) else (ω i, ω (i - 1))

lemma ma1Pair_def (i : ℕ) (ω : ℕ → ℝ) :
    ma1Pair i ω = if i = 0 then (ω 0, 0) else (ω i, ω (i - 1)) := by
  unfold ma1Pair; rfl

@[simp]
lemma ma1Pair_zero (ω : ℕ → ℝ) : ma1Pair 0 ω = (ω 0, 0) := by
  simp [ma1Pair_def]

@[simp]
lemma ma1Pair_succ (i : ℕ) (ω : ℕ → ℝ) : ma1Pair (i + 1) ω = (ω (i + 1), ω i) := by
  simp [ma1Pair_def]

lemma measurable_ma1Pair (i : ℕ) : Measurable (ma1Pair i) := by
  cases i with
  | zero =>
    have : ma1Pair 0 = fun ω ↦ (ω 0, (0 : ℝ)) := by ext ω <;> simp
    rw [this]; exact (measurable_pi_apply 0).prodMk measurable_const
  | succ k =>
    have : ma1Pair (k + 1) = fun ω ↦ (ω (k + 1), ω k) := by ext ω <;> simp
    rw [this]; exact (measurable_pi_apply (k + 1)).prodMk (measurable_pi_apply k)

/-- The MA(1) process $Z_0 = X_1$, $Z_i = X_{i+1} - \theta X_i$ for $i \ge 1$. -/
def ma1Process (θ : ℝ) (i : ℕ) (ω : ℕ → ℝ) : ℝ :=
  if i = 0 then ω 0 else ω i - θ * ω (i - 1)

lemma ma1Process_def (θ : ℝ) (i : ℕ) (ω : ℕ → ℝ) :
    ma1Process θ i ω = if i = 0 then ω 0 else ω i - θ * ω (i - 1) := by
  unfold ma1Process; rfl

@[simp]
lemma ma1Process_zero (θ : ℝ) (ω : ℕ → ℝ) : ma1Process θ 0 ω = ω 0 := by
  simp [ma1Process_def]

@[simp]
lemma ma1Process_succ (θ : ℝ) (i : ℕ) (ω : ℕ → ℝ) :
    ma1Process θ (i + 1) ω = ω (i + 1) - θ * ω i := by
  simp [ma1Process_def]

/-- The positivity survival event $\Omega_n = \bigcap_{i=1}^n \{M_i \in S\}$ on `ℕ → ℝ`. -/
def survivalEvent (θ : ℝ) (n : ℕ) : Set (ℕ → ℝ) :=
  {ω : ℕ → ℝ | ∀ i ∈ Finset.Icc 1 n, ma1Pair i ω ∈ survivalSet θ}

lemma survivalEvent_def (θ : ℝ) (n : ℕ) :
    survivalEvent θ n = {ω : ℕ → ℝ | ∀ i ∈ Finset.Icc 1 n, ma1Pair i ω ∈ survivalSet θ} := by
  unfold survivalEvent; rfl

@[simp]
lemma mem_survivalEvent_iff (θ : ℝ) (n : ℕ) (ω : ℕ → ℝ) :
    ω ∈ survivalEvent θ n ↔ ∀ i ∈ Finset.Icc 1 n, θ * ω (i - 1) < ω i := by
  simp only [survivalEvent_def, mem_ofPred_eq, mem_survivalSet_iff, Finset.mem_Icc]
  refine forall_congr' fun i ↦ imp_congr_right fun hi ↦ ?_
  have hi0 : i ≠ 0 := Nat.one_le_iff_ne_zero.mp hi.1
  simp [ma1Pair_def, hi0]

@[simp]
lemma survivalEvent_zero (θ : ℝ) : survivalEvent θ 0 = univ := by
  ext ω; simp [survivalEvent_def]

lemma survivalEvent_succ (θ : ℝ) (n : ℕ) :
    survivalEvent θ (n + 1) =
      {ω : ℕ → ℝ | θ * ω 0 < ω 1} ∩ (fun ω k ↦ ω (k + 1)) ⁻¹' survivalEvent θ n := by
  ext ω
  simp only [mem_survivalEvent_iff, mem_inter_iff, mem_ofPred_eq, mem_preimage, Finset.mem_Icc]
  constructor
  · intro h
    refine ⟨h 1 ⟨le_rfl, Nat.succ_pos n⟩, fun i hi ↦ ?_⟩
    have := h (i + 1) ⟨Nat.le_succ_of_le hi.1, Nat.succ_le_succ hi.2⟩
    simpa [Nat.add_sub_cancel, Nat.sub_add_cancel hi.1] using this
  · rintro ⟨h1, hrest⟩ i ⟨hi1, hin⟩
    rcases eq_or_lt_of_le hi1 with rfl | hgt
    · exact h1
    · have hi' : 1 ≤ i - 1 ∧ i - 1 ≤ n := ⟨Nat.le_sub_of_add_le hgt, Nat.sub_le_of_le_add hin⟩
      have := hrest (i - 1) hi'
      simpa [Nat.sub_add_cancel hi1, Nat.sub_add_cancel hi'.1] using this

lemma measurableSet_survivalEvent (θ : ℝ) (n : ℕ) : MeasurableSet (survivalEvent θ n) := by
  have : survivalEvent θ n = ⋂ i ∈ Finset.Icc 1 n, (ma1Pair i) ⁻¹' survivalSet θ := by
    ext ω; simp [survivalEvent_def]
  rw [this]
  exact Finset.measurableSet_biInter (Finset.Icc 1 n) fun i _ ↦
    (measurable_ma1Pair i) (measurableSet_survivalSet θ)

/-- The Markov chain law $\mathbb{P}_y$ with deterministic initial value $X_1 = y$ and i.i.d.
innovations $X_2, X_3, \dots \sim \phi_\xi$. Totalized to `0` outside $\xi \in [0, 1]$. -/
noncomputable def ma1ChainLawStarted (ξ y : ℝ) : Measure (ℕ → ℝ) := by
  classical
  exact if h : IsProbabilityMeasure (laplaceLaw ξ) then
    TauCeti.Probability.markovChainLaw (Measure.dirac y) (Kernel.const ℝ (laplaceLaw ξ))
  else 0

/-- The Markov chain law $\mathbb{P}$ with i.i.d. innovations $X_1, X_2, \dots \sim \phi_\xi$.
Totalized to `0` outside $\xi \in [0, 1]$. -/
noncomputable def ma1ChainLaw (ξ : ℝ) : Measure (ℕ → ℝ) := by
  classical
  exact if h : IsProbabilityMeasure (laplaceLaw ξ) then
    TauCeti.Probability.markovChainLaw (laplaceLaw ξ) (Kernel.const ℝ (laplaceLaw ξ))
  else 0

lemma ma1ChainLawStarted_eq_markovChainLaw {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (y : ℝ) :
    have : IsProbabilityMeasure (laplaceLaw ξ) := isProbabilityMeasure_laplaceLaw hξ0 hξ1
    ma1ChainLawStarted ξ y =
      TauCeti.Probability.markovChainLaw (Measure.dirac y) (Kernel.const ℝ (laplaceLaw ξ)) := by
  have hprob : IsProbabilityMeasure (laplaceLaw ξ) := isProbabilityMeasure_laplaceLaw hξ0 hξ1
  simp [ma1ChainLawStarted, hprob]

lemma ma1ChainLaw_eq_markovChainLaw {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) :
    have : IsProbabilityMeasure (laplaceLaw ξ) := isProbabilityMeasure_laplaceLaw hξ0 hξ1
    ma1ChainLaw ξ =
      TauCeti.Probability.markovChainLaw (laplaceLaw ξ) (Kernel.const ℝ (laplaceLaw ξ)) := by
  have hprob : IsProbabilityMeasure (laplaceLaw ξ) := isProbabilityMeasure_laplaceLaw hξ0 hξ1
  simp [ma1ChainLaw, hprob]

lemma isProbabilityMeasure_ma1ChainLawStarted {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (y : ℝ) :
    IsProbabilityMeasure (ma1ChainLawStarted ξ y) := by
  have : IsProbabilityMeasure (laplaceLaw ξ) := isProbabilityMeasure_laplaceLaw hξ0 hξ1
  rw [ma1ChainLawStarted_eq_markovChainLaw hξ0 hξ1 y]
  infer_instance

lemma isProbabilityMeasure_ma1ChainLaw {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) :
    IsProbabilityMeasure (ma1ChainLaw ξ) := by
  have : IsProbabilityMeasure (laplaceLaw ξ) := isProbabilityMeasure_laplaceLaw hξ0 hξ1
  rw [ma1ChainLaw_eq_markovChainLaw hξ0 hξ1]
  infer_instance

/-! ### Persistence probabilities and generating functions -/

/-- Started persistence probability $p_n^{\xi, y}(\theta) = \mathbb{P}_y(\Omega_n)$. -/
noncomputable def persistenceProbStarted (ξ θ y : ℝ) (n : ℕ) : ℝ :=
  (ma1ChainLawStarted ξ y (survivalEvent θ n)).toReal

/-- Unconditional persistence probability $p_n^\xi(\theta) = \mathbb{P}(\Omega_n)$. -/
noncomputable def persistenceProb (ξ θ : ℝ) (n : ℕ) : ℝ :=
  (ma1ChainLaw ξ (survivalEvent θ n)).toReal

lemma persistenceProbStarted_def (ξ θ y : ℝ) (n : ℕ) :
    persistenceProbStarted ξ θ y n = (ma1ChainLawStarted ξ y (survivalEvent θ n)).toReal := by
  unfold persistenceProbStarted; rfl

lemma persistenceProb_def (ξ θ : ℝ) (n : ℕ) :
    persistenceProb ξ θ n = (ma1ChainLaw ξ (survivalEvent θ n)).toReal := by
  unfold persistenceProb; rfl

lemma persistenceProbStarted_nonneg (ξ θ y : ℝ) (n : ℕ) :
    0 ≤ persistenceProbStarted ξ θ y n :=
  ENNReal.toReal_nonneg

lemma persistenceProb_nonneg (ξ θ : ℝ) (n : ℕ) :
    0 ≤ persistenceProb ξ θ n :=
  ENNReal.toReal_nonneg

lemma persistenceProbStarted_le_one {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (θ y : ℝ) (n : ℕ) :
    persistenceProbStarted ξ θ y n ≤ 1 := by
  have := isProbabilityMeasure_ma1ChainLawStarted hξ0 hξ1 y
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

lemma persistenceProb_le_one {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (θ : ℝ) (n : ℕ) :
    persistenceProb ξ θ n ≤ 1 := by
  have := isProbabilityMeasure_ma1ChainLaw hξ0 hξ1
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

@[simp]
lemma persistenceProbStarted_zero {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (θ y : ℝ) :
    persistenceProbStarted ξ θ y 0 = 1 := by
  have := isProbabilityMeasure_ma1ChainLawStarted hξ0 hξ1 y
  simp [persistenceProbStarted_def]

@[simp]
lemma persistenceProb_zero {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (θ : ℝ) :
    persistenceProb ξ θ 0 = 1 := by
  have := isProbabilityMeasure_ma1ChainLaw hξ0 hξ1
  simp [persistenceProb_def]

lemma measurable_persistenceProbStarted {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (θ : ℝ) (n : ℕ) :
    Measurable fun y : ℝ ↦ persistenceProbStarted ξ θ y n := by
  have : IsProbabilityMeasure (laplaceLaw ξ) := isProbabilityMeasure_laplaceLaw hξ0 hξ1
  have h1 : Measurable fun y : ℝ ↦
      TauCeti.Probability.markovChainLaw (Measure.dirac y) (Kernel.const ℝ (laplaceLaw ξ))
        (survivalEvent θ n) :=
    (Measure.measurable_coe (measurableSet_survivalEvent θ n)).comp
      (Kernel.measurable_markovChainLaw_dirac (κ := Kernel.const ℝ (laplaceLaw ξ)))
  have h2 : (fun y : ℝ ↦ persistenceProbStarted ξ θ y n) = fun y ↦
      (TauCeti.Probability.markovChainLaw (Measure.dirac y) (Kernel.const ℝ (laplaceLaw ξ))
        (survivalEvent θ n)).toReal := by
    ext y; rw [persistenceProbStarted_def, ma1ChainLawStarted_eq_markovChainLaw hξ0 hξ1 y]
  rw [h2]
  exact ENNReal.measurable_toReal.comp h1

/-- Generating function
$\hat{P}_{\xi, y, \theta}(z) = \sum_{n=0}^\infty p_n^{\xi, y}(\theta) z^n$. -/
noncomputable def persistenceGF (ξ θ y : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (persistenceProbStarted ξ θ y n : ℂ) * z ^ n

/-- Unconditional generating function
$\hat{P}_{\xi, \theta}(z) = \sum_{n=0}^\infty p_n^\xi(\theta) z^n$. -/
noncomputable def persistenceGFUncond (ξ θ : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (persistenceProb ξ θ n : ℂ) * z ^ n

lemma persistenceGF_def (ξ θ y : ℝ) (z : ℂ) :
    persistenceGF ξ θ y z = ∑' n : ℕ, (persistenceProbStarted ξ θ y n : ℂ) * z ^ n := by
  unfold persistenceGF; rfl

lemma persistenceGFUncond_def (ξ θ : ℝ) (z : ℂ) :
    persistenceGFUncond ξ θ z = ∑' n : ℕ, (persistenceProb ξ θ n : ℂ) * z ^ n := by
  unfold persistenceGFUncond; rfl

lemma persistenceGF_zero {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (θ y : ℝ) :
    persistenceGF ξ θ y 0 = 1 := by
  rw [persistenceGF_def, tsum_eq_single 0]
  · simp [persistenceProbStarted_zero hξ0 hξ1]
  · intro n hn; simp [zero_pow hn]

lemma summable_persistenceGF_of_norm_lt_one {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (θ y : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ (persistenceProbStarted ξ θ y n : ℂ) * z ^ n := by
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ ‖z‖ ^ n)
    (summable_geometric_of_lt_one (norm_nonneg z) hz) (fun n ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (persistenceProbStarted_nonneg _ _ _ _),
    norm_pow]
  calc persistenceProbStarted ξ θ y n * ‖z‖ ^ n
      ≤ 1 * ‖z‖ ^ n := mul_le_mul_of_nonneg_right
        (persistenceProbStarted_le_one hξ0 hξ1 θ y n) (pow_nonneg (norm_nonneg z) n)
    _ = ‖z‖ ^ n := one_mul _

/-! ### Eigenfunction equations, Doob $h$-transform kernel, and limiting chain -/

/-- The right eigenfunction equation
$\lambda h(x) = \int_{\{y > \theta x\}} h(y) \phi_\xi(y)\, \mathrm{d}y$
for all $x \in \mathbb{R}$. -/
def IsRightEigenfunction (θ ξ lam : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, lam * h x = ∫ y in Ioi (θ * x), h y * laplaceDensity ξ y

lemma isRightEigenfunction_def (θ ξ lam : ℝ) (h : ℝ → ℝ) :
    IsRightEigenfunction θ ξ lam h ↔
      ∀ x : ℝ, lam * h x = ∫ y in Ioi (θ * x), h y * laplaceDensity ξ y := by
  unfold IsRightEigenfunction; rfl

/-- The left eigenfunction equation on a state space $\Omega$:
$\lambda \tilde{h}(y) = \int_{\Omega \cap \{x : y > \theta x\}} \tilde{h}(x) \phi_\xi(x)\,
\mathrm{d}x$ for all $y \in \Omega$. -/
def IsLeftEigenfunctionOn (Ω : Set ℝ) (θ ξ lam : ℝ) (htilde : ℝ → ℝ) : Prop :=
  ∀ y ∈ Ω, lam * htilde y = ∫ x in Ω ∩ {x : ℝ | θ * x < y}, htilde x * laplaceDensity ξ x

lemma isLeftEigenfunctionOn_def (Ω : Set ℝ) (θ ξ lam : ℝ) (htilde : ℝ → ℝ) :
    IsLeftEigenfunctionOn Ω θ ξ lam htilde ↔
      ∀ y ∈ Ω,
        lam * htilde y = ∫ x in Ω ∩ {x : ℝ | θ * x < y}, htilde x * laplaceDensity ξ x := by
  unfold IsLeftEigenfunctionOn; rfl

/-- Transition density of the Doob $h$-transform reduced kernel $p'(x_1, \mathrm{d}x_2) =
\mathbf{1}_S(x_2, x_1) \frac{h(x_2)}{h(x_1)} \frac{1}{\lambda} \phi_\xi(x_2)\, \mathrm{d}x_2$. -/
noncomputable def doobKernelDensity (θ ξ : ℝ) (h : ℝ → ℝ) (lam : ℝ) (x₁ x₂ : ℝ) : ℝ≥0∞ :=
  if θ * x₁ < x₂ then ENNReal.ofReal (h x₂ / h x₁ * (1 / lam) * laplaceDensity ξ x₂) else 0

lemma doobKernelDensity_def (θ ξ : ℝ) (h : ℝ → ℝ) (lam : ℝ) (x₁ x₂ : ℝ) :
    doobKernelDensity θ ξ h lam x₁ x₂ =
      if θ * x₁ < x₂ then ENNReal.ofReal (h x₂ / h x₁ * (1 / lam) * laplaceDensity ξ x₂)
      else 0 := by
  unfold doobKernelDensity; rfl

lemma measurable_doobKernelDensity {θ ξ lam : ℝ} {h : ℝ → ℝ} (hh : Measurable h) :
    Measurable (Function.uncurry (doobKernelDensity θ ξ h lam)) := by
  unfold Function.uncurry doobKernelDensity
  refine Measurable.ite (measurableSet_lt (measurable_const.mul measurable_fst) measurable_snd) ?_
    measurable_const
  exact (((hh.comp measurable_snd).div (hh.comp measurable_fst)).mul measurable_const |>.mul
    ((measurable_laplaceDensity ξ).comp measurable_snd)).ennreal_ofReal

/-- The Doob $h$-transform reduced transition kernel $p'$ on $\mathbb{R}$. -/
noncomputable def reducedLimKernel (θ ξ : ℝ) (h : ℝ → ℝ) (lam : ℝ) : Kernel ℝ ℝ :=
  Kernel.withDensity (Kernel.const ℝ volume) (doobKernelDensity θ ξ h lam)

lemma reducedLimKernel_def (θ ξ : ℝ) (h : ℝ → ℝ) (lam : ℝ) :
    reducedLimKernel θ ξ h lam =
      Kernel.withDensity (Kernel.const ℝ volume) (doobKernelDensity θ ξ h lam) := by
  unfold reducedLimKernel; rfl

lemma reducedLimKernel_apply {θ ξ lam : ℝ} {h : ℝ → ℝ} (hh : Measurable h) (x : ℝ) :
    reducedLimKernel θ ξ h lam x = volume.withDensity (doobKernelDensity θ ξ h lam x) := by
  rw [reducedLimKernel_def, Kernel.withDensity_apply _ (measurable_doobKernelDensity hh),
    Kernel.const_apply]

lemma reducedLimKernel_apply_set {θ ξ lam : ℝ} {h : ℝ → ℝ} (hh : Measurable h)
    (x : ℝ) (s : Set ℝ) :
    reducedLimKernel θ ξ h lam x s = ∫⁻ y in s, doobKernelDensity θ ξ h lam x y := by
  rw [reducedLimKernel_def, Kernel.withDensity_apply' _ (measurable_doobKernelDensity hh),
    Kernel.const_apply]

/-- The Doob $h$-transform reduced transition kernel restricted to a measurable state space
$\Omega \subseteq \mathbb{R}$. -/
noncomputable def reducedLimKernelOn (Ω : Set ℝ) (hΩ : MeasurableSet Ω)
    (θ ξ : ℝ) (h : ℝ → ℝ) (lam : ℝ) : Kernel Ω Ω :=
  (reducedLimKernel θ ξ h lam).subtype hΩ

lemma reducedLimKernelOn_def (Ω : Set ℝ) (hΩ : MeasurableSet Ω)
    (θ ξ : ℝ) (h : ℝ → ℝ) (lam : ℝ) :
    reducedLimKernelOn Ω hΩ θ ξ h lam = (reducedLimKernel θ ξ h lam).subtype hΩ := by
  unfold reducedLimKernelOn; rfl

lemma reducedLimKernelOn_apply (Ω : Set ℝ) (hΩ : MeasurableSet Ω)
    (θ ξ : ℝ) (h : ℝ → ℝ) (lam : ℝ) (x : Ω) :
    reducedLimKernelOn Ω hΩ θ ξ h lam x = (reducedLimKernel θ ξ h lam x).comap Subtype.val := by
  rw [reducedLimKernelOn_def, Kernel.subtype_apply]

lemma reducedLimKernelOn_apply_set (Ω : Set ℝ) (hΩ : MeasurableSet Ω)
    (θ ξ : ℝ) (h : ℝ → ℝ) (lam : ℝ) (x : Ω) (s : Set Ω) :
    reducedLimKernelOn Ω hΩ θ ξ h lam x s = reducedLimKernel θ ξ h lam x (Subtype.val '' s) := by
  rw [reducedLimKernelOn_def, Kernel.subtype_apply']

/-- Convergence of the finite-dimensional distributions of the conditioned pair chain
$(M_k)_{1 \le k \le m}$ under $\mathbb{P}_y(\cdot \mid \Omega_n)$ to the time-homogeneous
Markov chain $M'$ on $\Omega$ with reduced transition kernel `κ'`. -/
def HasLimitingCondChain (Ω : Set ℝ) (θ ξ : ℝ) (κ' : Kernel Ω Ω) [IsMarkovKernel κ'] : Prop :=
  ∀ (y : Ω) (m : ℕ) (A : Set (Fin m → ℝ × ℝ)), MeasurableSet A →
    Tendsto
      (fun n : ℕ ↦
        (ProbabilityTheory.cond (ma1ChainLawStarted ξ y.1) (survivalEvent θ n)).map
          (fun ω (k : Fin m) ↦ ma1Pair (k.1 + 1) ω) A)
      atTop
      (𝓝 (((TauCeti.Probability.markovChainLaw (Measure.dirac y) κ').map
          (fun ω (k : Fin m) ↦ ma1Pair (k.1 + 1) (fun j ↦ (ω j : ℝ)))) A))

lemma hasLimitingCondChain_def (Ω : Set ℝ) (θ ξ : ℝ) (κ' : Kernel Ω Ω) [IsMarkovKernel κ'] :
    HasLimitingCondChain Ω θ ξ κ' ↔
      ∀ (y : Ω) (m : ℕ) (A : Set (Fin m → ℝ × ℝ)), MeasurableSet A →
        Tendsto
          (fun n : ℕ ↦
            (ProbabilityTheory.cond (ma1ChainLawStarted ξ y.1) (survivalEvent θ n)).map
              (fun ω (k : Fin m) ↦ ma1Pair (k.1 + 1) ω) A)
          atTop
          (𝓝 (((TauCeti.Probability.markovChainLaw (Measure.dirac y) κ').map
              (fun ω (k : Fin m) ↦ ma1Pair (k.1 + 1) (fun j ↦ (ω j : ℝ)))) A)) := by
  unfold HasLimitingCondChain; rfl

end Papers.arxiv_2609_08794
