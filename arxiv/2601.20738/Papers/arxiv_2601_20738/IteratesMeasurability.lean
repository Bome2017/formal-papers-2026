module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawit Kiros Redie, Reza Arablouei, Stefan
   Werner, "SA-PEF: Step-Ahead Partial Error Feedback for Efficient Federated Learning",
   arXiv:2601.20738 (v1), https://arxiv.org/abs/2601.20738. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20738.Algorithm

/-!
# Measurability, $L^2(\mu; E)$ Closure, and Smooth Objective Integrability for SA-PEF

Filtration strong measurability and $L^2(\mu; E)$ closure across the local SGD trajectory,
accumulated updates, pre-compression updates, residuals, virtual iterates, and multi-round SA-PEF
rollout, together with quadratic-growth $L^1(\mu)$ integrability of $L$-smooth objectives composed
with $L^2(\mu; E)$ random iterates from `arXiv:2601.20738v1`.

## Main declarations

* `Papers.arxiv_2601_20738.stronglyMeasurable_globalGrad`,
  `Papers.arxiv_2601_20738.memLp_globalGrad`,
  `Papers.arxiv_2601_20738.integrable_norm_globalGrad_sq`: measurability and $L^2(\mu; E)$
  membership of the federated global gradient along random iterates.
* `Papers.arxiv_2601_20738.stronglyMeasurable_avgResidual`,
  `Papers.arxiv_2601_20738.memLp_avgResidual`,
  `Papers.arxiv_2601_20738.integrable_avgResidualEnergy`,
  `Papers.arxiv_2601_20738.integral_avgResidualEnergy_eq`,
  `Papers.arxiv_2601_20738.stronglyMeasurable_virtualIterate`,
  `Papers.arxiv_2601_20738.memLp_virtualIterate`: measurability and integrability of averaged
  residuals, residual energy, and virtual iterates.
* `Papers.arxiv_2601_20738.stronglyMeasurable_localIter`,
  `Papers.arxiv_2601_20738.memLp_localIter`,
  `Papers.arxiv_2601_20738.stronglyMeasurable_gradF_localIter`,
  `Papers.arxiv_2601_20738.memLp_gradF_localIter`,
  `Papers.arxiv_2601_20738.stronglyMeasurable_localAccUpdate`,
  `Papers.arxiv_2601_20738.memLp_localAccUpdate`,
  `Papers.arxiv_2601_20738.stronglyMeasurable_preCompUpdate`,
  `Papers.arxiv_2601_20738.memLp_preCompUpdate`,
  `Papers.arxiv_2601_20738.stronglyMeasurable_avgLocalUpdate`,
  `Papers.arxiv_2601_20738.memLp_avgLocalUpdate`,
  `Papers.arxiv_2601_20738.stronglyMeasurable_nextResidual`,
  `Papers.arxiv_2601_20738.memLp_nextResidual`,
  `Papers.arxiv_2601_20738.stronglyMeasurable_nextGlobalModel`,
  `Papers.arxiv_2601_20738.memLp_nextGlobalModel`: one-round measurability and $L^2(\mu; E)$
  propagation under `IsLocalStochasticNoise` and `IsRandomContractiveCompressor`.
* `Papers.arxiv_2601_20738.stronglyMeasurable_sapefModel`,
  `Papers.arxiv_2601_20738.memLp_sapefModel`,
  `Papers.arxiv_2601_20738.stronglyMeasurable_sapefResidual`,
  `Papers.arxiv_2601_20738.memLp_sapefResidual`,
  `Papers.arxiv_2601_20738.stronglyMeasurable_sapefVirtualIterate`,
  `Papers.arxiv_2601_20738.memLp_sapefVirtualIterate`: multi-round SA-PEF rollout measurability
  and $L^2(\mu; E)$ closure.
* `Papers.arxiv_2601_20738.integrable_hasLipschitzGrad_comp`,
  `Papers.arxiv_2601_20738.integrable_globalObj_comp`: $L^1(\mu)$ integrability of $L$-smooth
  objectives evaluated along $L^2(\mu; E)$ random iterates.

## Source correspondence

From `iclr2026_conference.tex` (`arXiv:2601.20738v1`):
* `\label{alg:sa_pef}`, and
  Appendix A.1: filtration adaptation, $L^2(\mu; E)$ propagation, and
  integrability of $f(x_r)$ across communication rounds.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for paper-wide errata notes).
-/

public section
noncomputable section
open Filter Finset MeasureTheory Metric Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2601_20738

section MeasurabilityAndL2

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}

private lemma continuous_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ} {gradF : E → E}
    (hf : TauCeti.HasLipschitzGrad L f gradF) : Continuous gradF := by
  have hlip : LipschitzWith (Real.toNNReal L) gradF := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    rw [Real.coe_toNNReal L hf.nonneg]
    exact hf.lipschitz x y
  exact hlip.continuous

private lemma stronglyMeasurable_comp_hasLipschitzGrad {m : MeasurableSpace Ω}
    {L : ℝ} {f : E → ℝ} {gradF : E → E}
    (hf : TauCeti.HasLipschitzGrad L f gradF) {u : Ω → E} (hu : StronglyMeasurable[m] u) :
    StronglyMeasurable[m] (fun ω ↦ gradF (u ω)) :=
  (continuous_of_hasLipschitzGrad hf).comp_stronglyMeasurable hu

private lemma memLp_comp_hasLipschitzGrad {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (hm : m ≤ mΩ) {μ : Measure Ω} [IsProbabilityMeasure μ] {L : ℝ} {f : E → ℝ} {gradF : E → E}
    (hf : TauCeti.HasLipschitzGrad L f gradF) {u : Ω → E}
    (hu_meas : StronglyMeasurable[m] u) (hu_L2 : MemLp u 2 μ) :
    MemLp (fun ω ↦ gradF (u ω)) 2 μ := by
  have hsub_meas : StronglyMeasurable[m] (fun ω ↦ gradF (u ω) - gradF 0) :=
    (stronglyMeasurable_comp_hasLipschitzGrad hf hu_meas).sub stronglyMeasurable_const
  have hsub_L2 : MemLp (fun ω ↦ gradF (u ω) - gradF 0) 2 μ :=
    MemLp.of_le_mul hu_L2 (hsub_meas.mono hm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by simpa [sub_zero] using hf.lipschitz (u ω) 0)
  have hconst_L2 : MemLp (fun _ : Ω ↦ gradF 0) 2 μ := memLp_const (gradF 0)
  convert hsub_L2.add hconst_L2 using 1
  ext ω; exact (sub_add_cancel (gradF (u ω)) (gradF 0)).symm

private lemma integrable_finset_sum_real [MeasurableSpace Ω] {ι : Type*} {μ : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    convert h1.add h2 using 1
    ext ω; exact Finset.sum_insert ha

private lemma integral_finset_sum_real [MeasurableSpace Ω] {ι : Type*} {μ : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ ω, (∑ i ∈ s, g i ω) ∂μ = ∑ i ∈ s, ∫ ω, g i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 : ∀ i ∈ s, Integrable (g i) μ := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 (integrable_finset_sum_real s h2), ih h2]

/-- If $w$ is `m`-strongly measurable and each client objective $f_k$ is $L$-smooth with gradient
`gradF k`, then $\omega \mapsto \nabla f(w(\omega))$ is `m`-strongly measurable. -/
theorem stronglyMeasurable_globalGrad {m : MeasurableSpace Ω} {L : ℝ}
    {f : Fin K → E → ℝ} {gradF : Fin K → E → E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    {w : Ω → E} (hw : StronglyMeasurable[m] w) :
    StronglyMeasurable[m] (fun ω ↦ globalGrad gradF (w ω)) := by
  have hsum : StronglyMeasurable[m] (fun ω ↦ ∑ k : Fin K, gradF k (w ω)) := by
    rw [show (fun ω ↦ ∑ k : Fin K, gradF k (w ω)) =
      ∑ k : Fin K, (fun ω ↦ gradF k (w ω)) by ext ω; simp]
    exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
      stronglyMeasurable_comp_hasLipschitzGrad (hf k) hw
  simp_rw [globalGrad_apply]
  exact hsum.const_smul (K : ℝ)⁻¹

/-- If $w \in L^2(\mu; E)$ is `m`-strongly measurable ($m \le m_\Omega$) and each client objective
$f_k$ is $L$-smooth, then $\omega \mapsto \nabla f(w(\omega))$ belongs to $L^2(\mu; E)$. -/
theorem memLp_globalGrad {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L : ℝ}
    {f : Fin K → E → ℝ} {gradF : Fin K → E → E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    {w : Ω → E} (hw_meas : StronglyMeasurable[m] w) (hw_L2 : MemLp w 2 μ) :
    MemLp (fun ω ↦ globalGrad gradF (w ω)) 2 μ := by
  have hsum : MemLp (fun ω ↦ ∑ k : Fin K, gradF k (w ω)) 2 μ := by
    simpa using memLp_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦
      memLp_comp_hasLipschitzGrad hm (hf k) hw_meas hw_L2
  simp_rw [globalGrad_apply]
  exact hsum.const_smul (K : ℝ)⁻¹

/-- If $w \in L^2(\mu; E)$ is `m`-strongly measurable ($m \le m_\Omega$) and each client objective
$f_k$ is $L$-smooth, then $\omega \mapsto \|\nabla f(w(\omega))\|^2$ is $\mu$-integrable. -/
theorem integrable_norm_globalGrad_sq {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L : ℝ}
    {f : Fin K → E → ℝ} {gradF : Fin K → E → E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    {w : Ω → E} (hw_meas : StronglyMeasurable[m] w) (hw_L2 : MemLp w 2 μ) :
    Integrable (fun ω ↦ ‖globalGrad gradF (w ω)‖ ^ 2) μ :=
  (memLp_globalGrad hm hf hw_meas hw_L2).integrable_norm_pow (by norm_num)

/-- Strong measurability of the client-averaged residual $\bar{e}_r$. -/
theorem stronglyMeasurable_avgResidual {m : MeasurableSpace Ω} {e : Fin K → Ω → E}
    (he : ∀ k : Fin K, StronglyMeasurable[m] (e k)) :
    StronglyMeasurable[m] (avgResidual e) := by
  have hsum : StronglyMeasurable[m] (fun ω ↦ ∑ k : Fin K, e k ω) := by
    rw [show (fun ω ↦ ∑ k : Fin K, e k ω) = ∑ k : Fin K, e k by ext ω; simp]
    exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦ he k
  rw [show avgResidual e = (K : ℝ)⁻¹ • fun ω ↦ ∑ k : Fin K, e k ω from
    funext fun ω ↦ avgResidual_def e ω]
  exact hsum.const_smul (K : ℝ)⁻¹

/-- $L^2(\mu; E)$ membership of the client-averaged residual $\bar{e}_r$. -/
theorem memLp_avgResidual [MeasurableSpace Ω] {μ : Measure Ω} {e : Fin K → Ω → E}
    (he : ∀ k : Fin K, MemLp (e k) 2 μ) :
    MemLp (avgResidual e) 2 μ := by
  have hsum : MemLp (fun ω ↦ ∑ k : Fin K, e k ω) 2 μ := by
    simpa using memLp_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦ he k
  rw [show avgResidual e = (K : ℝ)⁻¹ • fun ω ↦ ∑ k : Fin K, e k ω from
    funext fun ω ↦ avgResidual_def e ω]
  exact hsum.const_smul (K : ℝ)⁻¹

omit [InnerProductSpace ℝ E] in
/-- Integrability of the average residual energy $\bar{E}_r(\omega) = \frac{1}{K}\sum_{k=1}^K
\|e_r^{(k)}(\omega)\|^2$ when each client residual $e_r^{(k)}$ belongs to $L^2(\mu; E)$. -/
theorem integrable_avgResidualEnergy [MeasurableSpace Ω] {μ : Measure Ω} {e : Fin K → Ω → E}
    (he : ∀ k : Fin K, MemLp (e k) 2 μ) :
    Integrable (avgResidualEnergy e) μ := by
  have hsum : Integrable (fun ω ↦ ∑ k : Fin K, ‖e k ω‖ ^ 2) μ :=
    integrable_finset_sum_real Finset.univ fun k _ ↦ (he k).integrable_norm_pow (by norm_num)
  rw [show avgResidualEnergy e = fun ω ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, ‖e k ω‖ ^ 2 from
    funext fun ω ↦ avgResidualEnergy_def e ω]
  exact hsum.const_mul (K : ℝ)⁻¹

omit [InnerProductSpace ℝ E] in
/-- Identity $\int \bar{E}_r(\omega)\,d\mu(\omega) = \frac{1}{K}\sum_{k=1}^K \int
\|e_r^{(k)}(\omega)\|^2\,d\mu(\omega)$ for $L^2(\mu; E)$ client residuals. -/
theorem integral_avgResidualEnergy_eq [MeasurableSpace Ω] {μ : Measure Ω} {e : Fin K → Ω → E}
    (he : ∀ k : Fin K, MemLp (e k) 2 μ) :
    ∫ ω, avgResidualEnergy e ω ∂μ = (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, ‖e k ω‖ ^ 2 ∂μ := by
  simp only [avgResidualEnergy_def]
  rw [integral_const_mul,
    integral_finset_sum_real Finset.univ fun k _ ↦ (he k).integrable_norm_pow (by norm_num)]

/-- Strong measurability of the virtual iterate $x_r = w_r - \eta \bar{e}_r$. -/
theorem stronglyMeasurable_virtualIterate {m : MeasurableSpace Ω}
    {w : Ω → E} {e : Fin K → Ω → E} (hw : StronglyMeasurable[m] w)
    (he : ∀ k : Fin K, StronglyMeasurable[m] (e k)) (η : ℝ) :
    StronglyMeasurable[m] (virtualIterate w e η) := by
  rw [show virtualIterate w e η = w - η • avgResidual e from
    funext fun ω ↦ virtualIterate_def w e η ω]
  exact hw.sub ((stronglyMeasurable_avgResidual he).const_smul η)

/-- $L^2(\mu; E)$ membership of the virtual iterate $x_r = w_r - \eta \bar{e}_r$. -/
theorem memLp_virtualIterate [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → E} {e : Fin K → Ω → E}
    (hw : MemLp w 2 μ) (he : ∀ k : Fin K, MemLp (e k) 2 μ) (η : ℝ) :
    MemLp (virtualIterate w e η) 2 μ := by
  rw [show virtualIterate w e η = w - η • avgResidual e from
    funext fun ω ↦ virtualIterate_def w e η ω]
  exact hw.sub ((memLp_avgResidual he).const_smul η)

/-- Each local SGD iterate $w_{r+1/2, t}^{(k)}$ is strongly measurable with respect to the
inner-loop filtration $\mathcal{F}_t$. -/
theorem stronglyMeasurable_localIter [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    {L σ : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    {w : Ω → E} {e : Fin K → Ω → E} (hw : StronglyMeasurable[ℱ 0] w)
    (he : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k))
    (α_r η_r : ℝ) (k : Fin K) (t : ℕ) :
    StronglyMeasurable[ℱ t] (localIter gradF ξ w e α_r η_r k t) := by
  induction t with
  | zero =>
    rw [show localIter gradF ξ w e α_r η_r k 0 = w - α_r • e k from
      funext fun ω ↦ localIter_zero gradF ξ w e α_r η_r k ω]
    exact hw.sub ((he k).const_smul α_r)
  | succ t ih =>
    have hwt := ih.mono (ℱ.mono (Nat.le_succ t))
    have hgrad := (stronglyMeasurable_comp_hasLipschitzGrad (hf k) ih).mono (ℱ.mono (Nat.le_succ t))
    have hnoise := (hξ.isMartingaleDifference k).stronglyMeasurable_succ t
    rw [show localIter gradF ξ w e α_r η_r k (t + 1) =
        localIter gradF ξ w e α_r η_r k t -
          η_r • ((fun ω ↦ gradF k (localIter gradF ξ w e α_r η_r k t ω)) + ξ k t) from
      funext fun ω ↦ localIter_succ gradF ξ w e α_r η_r k t ω]
    exact hwt.sub ((hgrad.add hnoise).const_smul η_r)

/-- Each local SGD iterate $w_{r+1/2, t}^{(k)}$ belongs to $L^2(\mu; E)$. -/
theorem memLp_localIter [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {L σ : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    {w : Ω → E} {e : Fin K → Ω → E} (hw_meas : StronglyMeasurable[ℱ 0] w)
    (hw_L2 : MemLp w 2 μ) (he_meas : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k))
    (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ)
    (α_r η_r : ℝ) (k : Fin K) (t : ℕ) :
    MemLp (localIter gradF ξ w e α_r η_r k t) 2 μ := by
  induction t with
  | zero =>
    rw [show localIter gradF ξ w e α_r η_r k 0 = w - α_r • e k from
      funext fun ω ↦ localIter_zero gradF ξ w e α_r η_r k ω]
    exact hw_L2.sub ((he_L2 k).const_smul α_r)
  | succ t ih =>
    have hwt_meas := stronglyMeasurable_localIter hf hξ hw_meas he_meas α_r η_r k t
    have hgrad_L2 := memLp_comp_hasLipschitzGrad (ℱ.le t) (hf k) hwt_meas ih
    rw [show localIter gradF ξ w e α_r η_r k (t + 1) =
        localIter gradF ξ w e α_r η_r k t -
          η_r • ((fun ω ↦ gradF k (localIter gradF ξ w e α_r η_r k t ω)) + ξ k t) from
      funext fun ω ↦ localIter_succ gradF ξ w e α_r η_r k t ω]
    exact ih.sub ((hgrad_L2.add (hξ.memLp k t)).const_smul η_r)

/-- The local gradient $\omega \mapsto \nabla f_k(w_{r+1/2, t}^{(k)}(\omega))$ is strongly
$\mathcal{F}_t$-measurable. -/
theorem stronglyMeasurable_gradF_localIter [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ}
    {μ : Measure Ω} {L σ : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    {w : Ω → E} {e : Fin K → Ω → E} (hw : StronglyMeasurable[ℱ 0] w)
    (he : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k))
    (α_r η_r : ℝ) (k : Fin K) (t : ℕ) :
    StronglyMeasurable[ℱ t] (fun ω ↦ gradF k (localIter gradF ξ w e α_r η_r k t ω)) :=
  stronglyMeasurable_comp_hasLipschitzGrad (hf k)
    (stronglyMeasurable_localIter hf hξ hw he α_r η_r k t)

/-- The local gradient $\omega \mapsto \nabla f_k(w_{r+1/2, t}^{(k)}(\omega))$ belongs to
$L^2(\mu; E)$. -/
theorem memLp_gradF_localIter [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {L σ : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    {w : Ω → E} {e : Fin K → Ω → E} (hw_meas : StronglyMeasurable[ℱ 0] w)
    (hw_L2 : MemLp w 2 μ) (he_meas : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k))
    (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ)
    (α_r η_r : ℝ) (k : Fin K) (t : ℕ) :
    MemLp (fun ω ↦ gradF k (localIter gradF ξ w e α_r η_r k t ω)) 2 μ :=
  memLp_comp_hasLipschitzGrad (ℱ.le t) (hf k)
    (stronglyMeasurable_localIter hf hξ hw_meas he_meas α_r η_r k t)
    (memLp_localIter hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r k t)

/-- The accumulated local update $g_r^{(k)}$ is strongly $\mathcal{F}_T$-measurable. -/
theorem stronglyMeasurable_localAccUpdate [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ}
    {μ : Measure Ω} {L σ : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    {w : Ω → E} {e : Fin K → Ω → E} (hw : StronglyMeasurable[ℱ 0] w)
    (he : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k))
    (α_r η_r : ℝ) (T : ℕ) (k : Fin K) :
    StronglyMeasurable[ℱ T] (localAccUpdate gradF ξ w e α_r η_r T k) := by
  rw [show localAccUpdate gradF ξ w e α_r η_r T k =
      localIter gradF ξ w e α_r η_r k 0 - localIter gradF ξ w e α_r η_r k T from
    funext fun ω ↦ localAccUpdate_def gradF ξ w e α_r η_r T k ω]
  exact ((stronglyMeasurable_localIter hf hξ hw he α_r η_r k 0).mono (ℱ.mono (Nat.zero_le T))).sub
    (stronglyMeasurable_localIter hf hξ hw he α_r η_r k T)

/-- The accumulated local update $g_r^{(k)}$ belongs to $L^2(\mu; E)$. -/
theorem memLp_localAccUpdate [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {L σ : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    {w : Ω → E} {e : Fin K → Ω → E} (hw_meas : StronglyMeasurable[ℱ 0] w)
    (hw_L2 : MemLp w 2 μ) (he_meas : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k))
    (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ)
    (α_r η_r : ℝ) (T : ℕ) (k : Fin K) :
    MemLp (localAccUpdate gradF ξ w e α_r η_r T k) 2 μ := by
  rw [show localAccUpdate gradF ξ w e α_r η_r T k =
      localIter gradF ξ w e α_r η_r k 0 - localIter gradF ξ w e α_r η_r k T from
    funext fun ω ↦ localAccUpdate_def gradF ξ w e α_r η_r T k ω]
  exact (memLp_localIter hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r k 0).sub
    (memLp_localIter hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r k T)

/-- The pre-compression update $u_{r+1}^{(k)} = (1 - \alpha_r)e_r^{(k)} + g_r^{(k)}$ is strongly
$\mathcal{F}_T$-measurable. -/
theorem stronglyMeasurable_preCompUpdate [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ}
    {μ : Measure Ω} {L σ : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    {w : Ω → E} {e : Fin K → Ω → E} (hw : StronglyMeasurable[ℱ 0] w)
    (he : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k))
    (α_r η_r : ℝ) (T : ℕ) (k : Fin K) :
    StronglyMeasurable[ℱ T] (preCompUpdate gradF ξ w e α_r η_r T k) := by
  rw [show preCompUpdate gradF ξ w e α_r η_r T k =
      (1 - α_r) • e k + localAccUpdate gradF ξ w e α_r η_r T k from
    funext fun ω ↦ preCompUpdate_def gradF ξ w e α_r η_r T k ω]
  exact (((he k).const_smul (1 - α_r)).mono (ℱ.mono (Nat.zero_le T))).add
    (stronglyMeasurable_localAccUpdate hf hξ hw he α_r η_r T k)

/-- The pre-compression update $u_{r+1}^{(k)}$ belongs to $L^2(\mu; E)$. -/
theorem memLp_preCompUpdate [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {L σ : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    {w : Ω → E} {e : Fin K → Ω → E} (hw_meas : StronglyMeasurable[ℱ 0] w)
    (hw_L2 : MemLp w 2 μ) (he_meas : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k))
    (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ)
    (α_r η_r : ℝ) (T : ℕ) (k : Fin K) :
    MemLp (preCompUpdate gradF ξ w e α_r η_r T k) 2 μ := by
  rw [show preCompUpdate gradF ξ w e α_r η_r T k =
      (1 - α_r) • e k + localAccUpdate gradF ξ w e α_r η_r T k from
    funext fun ω ↦ preCompUpdate_def gradF ξ w e α_r η_r T k ω]
  exact ((he_L2 k).const_smul (1 - α_r)).add
    (memLp_localAccUpdate hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r T k)

/-- The client-averaged local update $\bar{g}_r$ is strongly $\mathcal{F}_T$-measurable. -/
theorem stronglyMeasurable_avgLocalUpdate [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ}
    {μ : Measure Ω} {L σ : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    {w : Ω → E} {e : Fin K → Ω → E} (hw : StronglyMeasurable[ℱ 0] w)
    (he : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k))
    (α_r η_r : ℝ) (T : ℕ) :
    StronglyMeasurable[ℱ T] (avgLocalUpdate gradF ξ w e α_r η_r T) := by
  have hsum : StronglyMeasurable[ℱ T]
      (fun ω ↦ ∑ k : Fin K, localAccUpdate gradF ξ w e α_r η_r T k ω) := by
    rw [show (fun ω ↦ ∑ k : Fin K, localAccUpdate gradF ξ w e α_r η_r T k ω) =
      ∑ k : Fin K, localAccUpdate gradF ξ w e α_r η_r T k by ext ω; simp]
    exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
      stronglyMeasurable_localAccUpdate hf hξ hw he α_r η_r T k
  rw [show avgLocalUpdate gradF ξ w e α_r η_r T =
      (K : ℝ)⁻¹ • fun ω ↦ ∑ k : Fin K, localAccUpdate gradF ξ w e α_r η_r T k ω from
    funext fun ω ↦ avgLocalUpdate_def gradF ξ w e α_r η_r T ω]
  exact hsum.const_smul (K : ℝ)⁻¹

/-- The client-averaged local update $\bar{g}_r$ belongs to $L^2(\mu; E)$. -/
theorem memLp_avgLocalUpdate [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {L σ : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    {w : Ω → E} {e : Fin K → Ω → E} (hw_meas : StronglyMeasurable[ℱ 0] w)
    (hw_L2 : MemLp w 2 μ) (he_meas : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k))
    (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ)
    (α_r η_r : ℝ) (T : ℕ) :
    MemLp (avgLocalUpdate gradF ξ w e α_r η_r T) 2 μ := by
  have hsum : MemLp (fun ω ↦ ∑ k : Fin K, localAccUpdate gradF ξ w e α_r η_r T k ω) 2 μ := by
    simpa using memLp_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦
      memLp_localAccUpdate hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r T k
  rw [show avgLocalUpdate gradF ξ w e α_r η_r T =
      (K : ℝ)⁻¹ • fun ω ↦ ∑ k : Fin K, localAccUpdate gradF ξ w e α_r η_r T k ω from
    funext fun ω ↦ avgLocalUpdate_def gradF ξ w e α_r η_r T ω]
  exact hsum.const_smul (K : ℝ)⁻¹

/-- Under a filtration-adapted $\delta$-contractive compressor family $C$ from $\mathcal{F}_T$ to
$m_1$ with $\mathcal{F}_T \le m_1$, the updated residual $e_{r+1}^{(k)}$ is strongly
$m_1$-measurable. -/
theorem stronglyMeasurable_nextResidual {m₁ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {T : ℕ} (hℱm₁ : ℱ T ≤ m₁) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ δ : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    {C : Fin K → Ω → E → E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    (hC : ∀ k : Fin K, IsRandomContractiveCompressor δ (ℱ T) m₁ μ (C k))
    {w : Ω → E} {e : Fin K → Ω → E} (hw_meas : StronglyMeasurable[ℱ 0] w)
    (hw_L2 : MemLp w 2 μ) (he_meas : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k))
    (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ)
    (α_r η_r : ℝ) (k : Fin K) :
    StronglyMeasurable[m₁] (nextResidual gradF ξ w e α_r η_r T C k) := by
  have hu_meas := stronglyMeasurable_preCompUpdate hf hξ hw_meas he_meas α_r η_r T k
  have hu_L2 := memLp_preCompUpdate hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r T k
  rw [show nextResidual gradF ξ w e α_r η_r T C k =
      preCompUpdate gradF ξ w e α_r η_r T k -
        fun ω ↦ C k ω (preCompUpdate gradF ξ w e α_r η_r T k ω) from
    funext fun ω ↦ nextResidual_def gradF ξ w e α_r η_r T C k ω]
  exact (hu_meas.mono hℱm₁).sub ((hC k).stronglyMeasurable_comp hu_meas hu_L2)

/-- Under a filtration-adapted $\delta$-contractive compressor family $C$, the updated residual
$e_{r+1}^{(k)}$ belongs to $L^2(\mu; E)$. -/
theorem memLp_nextResidual {m₁ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {T : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ δ : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    {C : Fin K → Ω → E → E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    (hC : ∀ k : Fin K, IsRandomContractiveCompressor δ (ℱ T) m₁ μ (C k))
    {w : Ω → E} {e : Fin K → Ω → E} (hw_meas : StronglyMeasurable[ℱ 0] w)
    (hw_L2 : MemLp w 2 μ) (he_meas : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k))
    (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ)
    (α_r η_r : ℝ) (k : Fin K) :
    MemLp (nextResidual gradF ξ w e α_r η_r T C k) 2 μ := by
  have hu_meas := stronglyMeasurable_preCompUpdate hf hξ hw_meas he_meas α_r η_r T k
  have hu_L2 := memLp_preCompUpdate hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r T k
  rw [show nextResidual gradF ξ w e α_r η_r T C k =
      preCompUpdate gradF ξ w e α_r η_r T k -
        fun ω ↦ C k ω (preCompUpdate gradF ξ w e α_r η_r T k ω) from
    funext fun ω ↦ nextResidual_def gradF ξ w e α_r η_r T C k ω]
  exact hu_L2.sub ((hC k).memLp_comp hu_meas hu_L2)

/-- Under a filtration-adapted $\delta$-contractive compressor family $C$ from $\mathcal{F}_T$ to
$m_1$ with $\mathcal{F}_T \le m_1$, the next global model $w_{r+1}$ is strongly
$m_1$-measurable. -/
theorem stronglyMeasurable_nextGlobalModel {m₁ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {T : ℕ} (hℱm₁ : ℱ T ≤ m₁) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ δ : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    {C : Fin K → Ω → E → E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    (hC : ∀ k : Fin K, IsRandomContractiveCompressor δ (ℱ T) m₁ μ (C k))
    {w : Ω → E} {e : Fin K → Ω → E} (hw_meas : StronglyMeasurable[ℱ 0] w)
    (hw_L2 : MemLp w 2 μ) (he_meas : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k))
    (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ)
    (α_r η_r η : ℝ) :
    StronglyMeasurable[m₁] (nextGlobalModel gradF ξ w e α_r η_r T C η) := by
  have h0m₁ : ℱ 0 ≤ m₁ := (ℱ.mono (Nat.zero_le T)).trans hℱm₁
  have hsum : StronglyMeasurable[m₁]
      (fun ω ↦ ∑ k : Fin K, C k ω (preCompUpdate gradF ξ w e α_r η_r T k ω)) := by
    rw [show (fun ω ↦ ∑ k : Fin K, C k ω (preCompUpdate gradF ξ w e α_r η_r T k ω)) =
      ∑ k : Fin K, (fun ω ↦ C k ω (preCompUpdate gradF ξ w e α_r η_r T k ω)) by ext ω; simp]
    exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
      (hC k).stronglyMeasurable_comp
        (stronglyMeasurable_preCompUpdate hf hξ hw_meas he_meas α_r η_r T k)
        (memLp_preCompUpdate hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r T k)
  rw [show nextGlobalModel gradF ξ w e α_r η_r T C η =
      w - η • (K : ℝ)⁻¹ • fun ω ↦ ∑ k : Fin K, C k ω (preCompUpdate gradF ξ w e α_r η_r T k ω)
    from funext fun ω ↦ by simp only [nextGlobalModel_def, serverAggUpdate_def, Pi.sub_apply,
      Pi.smul_apply]]
  exact (hw_meas.mono h0m₁).sub ((hsum.const_smul (K : ℝ)⁻¹).const_smul η)

/-- Under a filtration-adapted $\delta$-contractive compressor family $C$, the next global model
$w_{r+1}$ belongs to $L^2(\mu; E)$. -/
theorem memLp_nextGlobalModel {m₁ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {T : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ δ : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    {C : Fin K → Ω → E → E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    (hC : ∀ k : Fin K, IsRandomContractiveCompressor δ (ℱ T) m₁ μ (C k))
    {w : Ω → E} {e : Fin K → Ω → E} (hw_meas : StronglyMeasurable[ℱ 0] w)
    (hw_L2 : MemLp w 2 μ) (he_meas : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k))
    (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ)
    (α_r η_r η : ℝ) :
    MemLp (nextGlobalModel gradF ξ w e α_r η_r T C η) 2 μ := by
  have hsum : MemLp (fun ω ↦ ∑ k : Fin K, C k ω (preCompUpdate gradF ξ w e α_r η_r T k ω)) 2 μ := by
    simpa using memLp_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦
      (hC k).memLp_comp (stronglyMeasurable_preCompUpdate hf hξ hw_meas he_meas α_r η_r T k)
        (memLp_preCompUpdate hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r T k)
  rw [show nextGlobalModel gradF ξ w e α_r η_r T C η =
      w - η • (K : ℝ)⁻¹ • fun ω ↦ ∑ k : Fin K, C k ω (preCompUpdate gradF ξ w e α_r η_r T k ω)
    from funext fun ω ↦ by simp only [nextGlobalModel_def, serverAggUpdate_def, Pi.sub_apply,
      Pi.smul_apply]]
  exact hw_L2.sub ((hsum.const_smul (K : ℝ)⁻¹).const_smul η)

private lemma sapefState_measurable_and_memLp [mΩ : MeasurableSpace Ω] {ℱ : ℕ → Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ δ : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E}
    {ξ : ℕ → Fin K → ℕ → Ω → E} {C : ℕ → Fin K → Ω → E → E}
    {α ηLoc : ℕ → ℝ} {η : ℝ} {T : ℕ} {w₀ : E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hℱ : ∀ r : ℕ, (ℱ r) T ≤ (ℱ (r + 1)) 0)
    (hξ : ∀ r : ℕ, IsLocalStochasticNoise (ℱ r) μ σ (ξ r))
    (hC : ∀ r : ℕ, ∀ k : Fin K,
      IsRandomContractiveCompressor δ ((ℱ r) T) ((ℱ (r + 1)) 0) μ (C r k))
    (r : ℕ) :
    StronglyMeasurable[(ℱ r) 0] (sapefModel gradF ξ C α ηLoc η T w₀ r) ∧
    MemLp (sapefModel gradF ξ C α ηLoc η T w₀ r) 2 μ ∧
    (∀ k : Fin K, StronglyMeasurable[(ℱ r) 0] (sapefResidual gradF ξ C α ηLoc η T w₀ r k)) ∧
    (∀ k : Fin K, MemLp (sapefResidual gradF ξ C α ηLoc η T w₀ r k) 2 μ) := by
  induction r with
  | zero =>
    refine ⟨?_, ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [show sapefModel gradF ξ C α ηLoc η T w₀ 0 = fun _ ↦ w₀ from
        funext fun ω ↦ sapefModel_zero gradF ξ C α ηLoc η T w₀ ω]
      exact stronglyMeasurable_const
    · rw [show sapefModel gradF ξ C α ηLoc η T w₀ 0 = fun _ ↦ w₀ from
        funext fun ω ↦ sapefModel_zero gradF ξ C α ηLoc η T w₀ ω]
      exact memLp_const w₀
    · rw [show sapefResidual gradF ξ C α ηLoc η T w₀ 0 k = fun _ ↦ (0 : E) from
        funext fun ω ↦ sapefResidual_zero gradF ξ C α ηLoc η T w₀ k ω]
      exact stronglyMeasurable_const
    · rw [show sapefResidual gradF ξ C α ηLoc η T w₀ 0 k = fun _ ↦ (0 : E) from
        funext fun ω ↦ sapefResidual_zero gradF ξ C α ηLoc η T w₀ k ω]
      exact memLp_const (0 : E)
  | succ r ih =>
    rcases ih with ⟨hw_meas, hw_L2, he_meas, he_L2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sapefModel_succ]
      exact stronglyMeasurable_nextGlobalModel (hℱ r) hf (hξ r) (hC r)
        hw_meas hw_L2 he_meas he_L2 (α r) (ηLoc r) η
    · rw [sapefModel_succ]
      exact memLp_nextGlobalModel hf (hξ r) (hC r)
        hw_meas hw_L2 he_meas he_L2 (α r) (ηLoc r) η
    · intro k; rw [sapefResidual_succ]
      exact stronglyMeasurable_nextResidual (hℱ r) hf (hξ r) (hC r)
        hw_meas hw_L2 he_meas he_L2 (α r) (ηLoc r) k
    · intro k; rw [sapefResidual_succ]
      exact memLp_nextResidual hf (hξ r) (hC r)
        hw_meas hw_L2 he_meas he_L2 (α r) (ηLoc r) k

/-- Across the multi-round SA-PEF rollout, the global model $w_r$ at the start of round $r$ is
strongly measurable with respect to $(\mathcal{F}_r)_0$. -/
theorem stronglyMeasurable_sapefModel [mΩ : MeasurableSpace Ω] {ℱ : ℕ → Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ δ : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E}
    {ξ : ℕ → Fin K → ℕ → Ω → E} {C : ℕ → Fin K → Ω → E → E}
    {α ηLoc : ℕ → ℝ} {η : ℝ} {T : ℕ} {w₀ : E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hℱ : ∀ r : ℕ, (ℱ r) T ≤ (ℱ (r + 1)) 0)
    (hξ : ∀ r : ℕ, IsLocalStochasticNoise (ℱ r) μ σ (ξ r))
    (hC : ∀ r : ℕ, ∀ k : Fin K,
      IsRandomContractiveCompressor δ ((ℱ r) T) ((ℱ (r + 1)) 0) μ (C r k)) (r : ℕ) :
    StronglyMeasurable[(ℱ r) 0] (sapefModel gradF ξ C α ηLoc η T w₀ r) :=
  (sapefState_measurable_and_memLp hf hℱ hξ hC r).1

/-- Across the multi-round SA-PEF rollout, the global model $w_r$ belongs to $L^2(\mu; E)$ at
every round $r$. -/
theorem memLp_sapefModel [mΩ : MeasurableSpace Ω] {ℱ : ℕ → Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ δ : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E}
    {ξ : ℕ → Fin K → ℕ → Ω → E} {C : ℕ → Fin K → Ω → E → E}
    {α ηLoc : ℕ → ℝ} {η : ℝ} {T : ℕ} {w₀ : E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hℱ : ∀ r : ℕ, (ℱ r) T ≤ (ℱ (r + 1)) 0)
    (hξ : ∀ r : ℕ, IsLocalStochasticNoise (ℱ r) μ σ (ξ r))
    (hC : ∀ r : ℕ, ∀ k : Fin K,
      IsRandomContractiveCompressor δ ((ℱ r) T) ((ℱ (r + 1)) 0) μ (C r k)) (r : ℕ) :
    MemLp (sapefModel gradF ξ C α ηLoc η T w₀ r) 2 μ :=
  (sapefState_measurable_and_memLp hf hℱ hξ hC r).2.1

/-- Across the multi-round SA-PEF rollout, every client residual $e_r^{(k)}$ is strongly
measurable with respect to $(\mathcal{F}_r)_0$. -/
theorem stronglyMeasurable_sapefResidual [mΩ : MeasurableSpace Ω] {ℱ : ℕ → Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ δ : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E}
    {ξ : ℕ → Fin K → ℕ → Ω → E} {C : ℕ → Fin K → Ω → E → E}
    {α ηLoc : ℕ → ℝ} {η : ℝ} {T : ℕ} {w₀ : E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hℱ : ∀ r : ℕ, (ℱ r) T ≤ (ℱ (r + 1)) 0)
    (hξ : ∀ r : ℕ, IsLocalStochasticNoise (ℱ r) μ σ (ξ r))
    (hC : ∀ r : ℕ, ∀ k : Fin K,
      IsRandomContractiveCompressor δ ((ℱ r) T) ((ℱ (r + 1)) 0) μ (C r k))
    (r : ℕ) (k : Fin K) :
    StronglyMeasurable[(ℱ r) 0] (sapefResidual gradF ξ C α ηLoc η T w₀ r k) :=
  (sapefState_measurable_and_memLp hf hℱ hξ hC r).2.2.1 k

/-- Across the multi-round SA-PEF rollout, every client residual $e_r^{(k)}$ belongs to
$L^2(\mu; E)$ at every round $r$. -/
theorem memLp_sapefResidual [mΩ : MeasurableSpace Ω] {ℱ : ℕ → Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ δ : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E}
    {ξ : ℕ → Fin K → ℕ → Ω → E} {C : ℕ → Fin K → Ω → E → E}
    {α ηLoc : ℕ → ℝ} {η : ℝ} {T : ℕ} {w₀ : E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hℱ : ∀ r : ℕ, (ℱ r) T ≤ (ℱ (r + 1)) 0)
    (hξ : ∀ r : ℕ, IsLocalStochasticNoise (ℱ r) μ σ (ξ r))
    (hC : ∀ r : ℕ, ∀ k : Fin K,
      IsRandomContractiveCompressor δ ((ℱ r) T) ((ℱ (r + 1)) 0) μ (C r k))
    (r : ℕ) (k : Fin K) :
    MemLp (sapefResidual gradF ξ C α ηLoc η T w₀ r k) 2 μ :=
  (sapefState_measurable_and_memLp hf hℱ hξ hC r).2.2.2 k

/-- Across the multi-round SA-PEF rollout, the virtual iterate $x_r = w_r - \eta \bar{e}_r$ is
strongly measurable with respect to $(\mathcal{F}_r)_0$. -/
theorem stronglyMeasurable_sapefVirtualIterate [mΩ : MeasurableSpace Ω] {ℱ : ℕ → Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ δ : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E}
    {ξ : ℕ → Fin K → ℕ → Ω → E} {C : ℕ → Fin K → Ω → E → E}
    {α ηLoc : ℕ → ℝ} {η : ℝ} {T : ℕ} {w₀ : E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hℱ : ∀ r : ℕ, (ℱ r) T ≤ (ℱ (r + 1)) 0)
    (hξ : ∀ r : ℕ, IsLocalStochasticNoise (ℱ r) μ σ (ξ r))
    (hC : ∀ r : ℕ, ∀ k : Fin K,
      IsRandomContractiveCompressor δ ((ℱ r) T) ((ℱ (r + 1)) 0) μ (C r k)) (r : ℕ) :
    StronglyMeasurable[(ℱ r) 0] (sapefVirtualIterate gradF ξ C α ηLoc η T w₀ r) := by
  rw [sapefVirtualIterate_def]
  exact stronglyMeasurable_virtualIterate
    (stronglyMeasurable_sapefModel hf hℱ hξ hC r)
    (stronglyMeasurable_sapefResidual hf hℱ hξ hC r) η

/-- Across the multi-round SA-PEF rollout, the virtual iterate $x_r = w_r - \eta \bar{e}_r$ belongs
to $L^2(\mu; E)$ at every round $r$. -/
theorem memLp_sapefVirtualIterate [mΩ : MeasurableSpace Ω] {ℱ : ℕ → Filtration ℕ mΩ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ δ : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E}
    {ξ : ℕ → Fin K → ℕ → Ω → E} {C : ℕ → Fin K → Ω → E → E}
    {α ηLoc : ℕ → ℝ} {η : ℝ} {T : ℕ} {w₀ : E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hℱ : ∀ r : ℕ, (ℱ r) T ≤ (ℱ (r + 1)) 0)
    (hξ : ∀ r : ℕ, IsLocalStochasticNoise (ℱ r) μ σ (ξ r))
    (hC : ∀ r : ℕ, ∀ k : Fin K,
      IsRandomContractiveCompressor δ ((ℱ r) T) ((ℱ (r + 1)) 0) μ (C r k)) (r : ℕ) :
    MemLp (sapefVirtualIterate gradF ξ C α ηLoc η T w₀ r) 2 μ := by
  rw [sapefVirtualIterate_def]
  exact memLp_virtualIterate
    (memLp_sapefModel hf hℱ hξ hC r)
    (memLp_sapefResidual hf hℱ hξ hC r) η

/-- If $f : E \to \mathbb{R}$ is $L$-smooth with gradient `gradF` and $x \in L^2(\mu; E)$ on a
probability space, then $\omega \mapsto f(x(\omega))$ is $\mu$-integrable by quadratic growth. -/
theorem integrable_hasLipschitzGrad_comp [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L : ℝ} {f : E → ℝ} {gradF : E → E}
    (hf : TauCeti.HasLipschitzGrad L f gradF) {x : Ω → E} (hx : MemLp x 2 μ) :
    Integrable (fun ω ↦ f (x ω)) μ := by
  have haesm : AEStronglyMeasurable (fun ω ↦ f (x ω)) μ :=
    hf.continuous.comp_aestronglyMeasurable hx.aestronglyMeasurable
  have hint1 : Integrable (fun _ : Ω ↦ |f 0|) μ := integrable_const |f 0|
  have hint2 : Integrable (fun ω ↦ ‖gradF 0‖ * ‖x ω‖) μ :=
    (hx.integrable one_le_two).norm.const_mul ‖gradF 0‖
  have hint3 : Integrable (fun ω ↦ (L / 2) * ‖x ω‖ ^ 2) μ :=
    (hx.integrable_norm_pow (by norm_num)).const_mul (L / 2)
  refine Integrable.mono' ((hint1.add hint2).add hint3) haesm
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hsand := hf.abs_sub_sub_inner_le 0 (x ω)
  rw [sub_zero] at hsand
  have habs : |f (x ω)| - |f 0| - |⟪gradF 0, x ω⟫| ≤
      |f (x ω) - f 0 - ⟪gradF 0, x ω⟫| := by
    have h1 := abs_sub_abs_le_abs_sub (f (x ω) - f 0) ⟪gradF 0, x ω⟫
    have h2 := abs_sub_abs_le_abs_sub (f (x ω)) (f 0)
    linarith
  have hcs : |⟪gradF 0, x ω⟫| ≤ ‖gradF 0‖ * ‖x ω‖ := abs_real_inner_le_norm (gradF 0) (x ω)
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  linarith

/-- If $K > 0$, each $f_k$ is $L$-smooth with gradient `gradF k`, and $x \in L^2(\mu; E)$ on a
probability space, then $\omega \mapsto f(x(\omega))$ is $\mu$-integrable for `globalObj f`. -/
theorem integrable_globalObj_comp [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : ℕ} {L : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E}
    (hK : 0 < K) (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    {x : Ω → E} (hx : MemLp x 2 μ) :
    Integrable (fun ω ↦ globalObj f (x ω)) μ :=
  integrable_hasLipschitzGrad_comp (hasLipschitzGrad_globalObj hK hf) hx

end MeasurabilityAndL2

end Papers.arxiv_2601_20738
end
