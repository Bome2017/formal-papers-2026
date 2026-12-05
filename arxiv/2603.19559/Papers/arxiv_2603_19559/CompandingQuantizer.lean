module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calvin Ang, Sungyoon Kim, Mert Pilanci,
   "Optimal Scalar Quantization for Matrix Multiplication: Closed-Form Density and Phase
   Transition", arXiv:2603.19559 (v1), https://arxiv.org/abs/2603.19559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Companding Quantizer Cell Identities and Weighted Scalar High-Rate Theorem
This module formalizes the companding scalar quantizer model, elementary cell identities, and the
weighted scalar high-rate quantization theorem (both achievability via companding quantizers and
the general `K`-level converse) from `arXiv:2603.19559v1` under standard Lean axioms.
## Main declarations
- `Papers.«arxiv-2603.19559».IsPointDensity`: continuously differentiable, strictly positive
  point density on `ℝ` integrating to `1`.
- `Papers.«arxiv-2603.19559».compressorCDF`, `Papers.«arxiv-2603.19559».compressorInv`: compressor
  cumulative distribution function $G(x) = \int_{-\infty}^x \lambda(t)\,\mathrm{d}t$ and expander
  inverse $G^{-1}$.
- `Papers.«arxiv-2603.19559».cellBoundary`, `Papers.«arxiv-2603.19559».reproPoint`,
  `Papers.«arxiv-2603.19559».quantCell`, `Papers.«arxiv-2603.19559».cellWidth`,
  `Papers.«arxiv-2603.19559».cellMidpoint`, `Papers.«arxiv-2603.19559».compandingQuantizer`:
  companding quantizer cells, reproduction points, and $K$-level companding quantizer
  $Q_{K,\lambda}$.
- `Papers.«arxiv-2603.19559».exists_cellWidth_eq`: cell width mean-value formula
  $\Delta_i = 1 / (K \lambda(\xi_i))$.
- `Papers.«arxiv-2603.19559».exists_reproPoint_sub_cellMidpoint_bound`: uniform second-order
  proximity $|r_i - m_i| \le C_M \Delta_i^2$ and first/second cell moment asymptotic bounds.
- `Papers.«arxiv-2603.19559».nearestNeighborQuantizer`: nearest-neighbor quantizer for a finite
  codebook and Voronoi interval boundary characterization.
- `Papers.«arxiv-2603.19559».tendsto_truncatedDistortion_compandingQuantizer`,
  `Papers.«arxiv-2603.19559».tendsto_weightedDistortion_compandingQuantizer`: Bennett high-rate
  integral limit $\lim_{K\to\infty} K^2 D(Q_{K,\lambda}) = \frac{1}{12} \int h / \lambda^2$.
- `Papers.«arxiv-2603.19559».scalarIntegralConst_cubed_le_bennettFunctional`,
  `Papers.«arxiv-2603.19559».bennettFunctional_optimalScalarDensity`: Hölder lower bound on the
  Bennett functional and optimality of $\lambda^\star(x) = h(x)^{1/3} / \int h^{1/3}$.
- `Papers.«arxiv-2603.19559».tendsto_optimalWeightedDistortion`: weighted scalar high-rate
  quantization theorem $\lim_{K\to\infty} K^2 D_K^\star = I^3 / 12$.
## Source correspondence
- Appendix A.2 (`\label{app:cell_identities}`, lines 704–785): Lemma 1 (`\label{lem:cellwidth}`)
  and Lemma 2 (`\label{lem:r_midpoint}`).
- Appendix B (`\label{app:proof_scalar_theorem}`, lines 1070–1310): Lemma 5 (`\label{lem:nn_app}`),
  Lemma 6 (`\label{lem:bennett_limit}`), Section B.4 (`\label{eq:lambda_star_scalar}`),
  Lemma 7 (`\label{lem:compact_lower_bound}`), Lemma 8 (`\label{lem:min_integral_approx}`),
  Lemma 9 (`\label{lem:compact_converse_constant}`), and Theorem 3 (`\label{thm:scalar_highrate}`).
-/
@[expose] public section
namespace Papers.arxiv_2603_19559
open MeasureTheory Filter Topology Set

/-! ### Companding Quantizer Model and Compressor/Expander Properties -/
/-- A continuously differentiable, strictly positive point density $\lambda : \mathbb{R} \to
\mathbb{R}$ integrating to $1$. -/
def IsPointDensity (lam : ℝ → ℝ) : Prop := ContDiff ℝ 1 lam ∧ (∀ x, 0 < lam x) ∧ Integrable lam ∧ (∫
    x : ℝ, lam x = 1)
theorem isPointDensity_iff {lam : ℝ → ℝ} : IsPointDensity lam ↔ ContDiff ℝ 1 lam ∧ (∀ x, 0 < lam x)
    ∧ Integrable lam ∧ (∫ x : ℝ, lam x = 1) := Iff.rfl
theorem IsPointDensity.contDiff {lam : ℝ → ℝ} (h : IsPointDensity lam) : ContDiff ℝ 1 lam := h.1
theorem IsPointDensity.continuous {lam : ℝ → ℝ} (h : IsPointDensity lam) : Continuous lam :=
    h.1.continuous
theorem IsPointDensity.differentiable {lam : ℝ → ℝ} (h : IsPointDensity lam) : Differentiable ℝ lam
    := h.1.differentiable one_ne_zero
theorem IsPointDensity.continuous_deriv {lam : ℝ → ℝ} (h : IsPointDensity lam) : Continuous (deriv
    lam) := h.1.continuous_deriv le_rfl
theorem IsPointDensity.pos {lam : ℝ → ℝ} (h : IsPointDensity lam) (x : ℝ) : 0 < lam x := h.2.1 x
theorem IsPointDensity.nonneg {lam : ℝ → ℝ} (h : IsPointDensity lam) (x : ℝ) : 0 ≤ lam x := (h.pos
    x).le
theorem IsPointDensity.ne_zero {lam : ℝ → ℝ} (h : IsPointDensity lam) (x : ℝ) : lam x ≠ 0 := (h.pos
    x).ne'
theorem IsPointDensity.integrable {lam : ℝ → ℝ} (h : IsPointDensity lam) : Integrable lam := h.2.2.1
theorem IsPointDensity.integral_eq_one {lam : ℝ → ℝ} (h : IsPointDensity lam) : (∫ x : ℝ, lam x) = 1
    := h.2.2.2
/-- Compressor cumulative distribution function
$G(x) = \int_{-\infty}^x \lambda(t)\,\mathrm{d}t$. -/
noncomputable def compressorCDF (lam : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Set.Iic x, lam t
@[simp] theorem compressorCDF_def (lam : ℝ → ℝ) (x : ℝ) : compressorCDF lam x = ∫ t in Set.Iic x,
    lam t := rfl
/-- For a point density $\lambda$, the difference $G(b) - G(a)$ equals the interval integral
$\int_a^b \lambda(t)\,\mathrm{d}t$. -/
theorem compressorCDF_sub_compressorCDF {lam : ℝ → ℝ} (hlam : IsPointDensity lam) (a b : ℝ) :
    compressorCDF lam b - compressorCDF lam a = ∫ t in a..b, lam t := by
  rcases le_total a b with hab | hba
  · have h_union : Set.Iic a ∪ Set.Ioc a b = Set.Iic b := Set.Iic_union_Ioc_eq_Iic hab; have h_disj
      : Disjoint (Set.Iic a) (Set.Ioc a b) := Set.disjoint_iff.2 fun x ⟨h1, h2⟩ ↦ h2.1.not_ge h1;
      have hint : (∫ t in Set.Iic b, lam t) = (∫ t in Set.Iic a, lam t) + ∫ t in Set.Ioc a b, lam t
      := (by
        rw [← h_union, setIntegral_union h_disj measurableSet_Ioc hlam.integrable.integrableOn
          hlam.integrable.integrableOn]);
      rw [compressorCDF, compressorCDF, hint, add_sub_cancel_left,
      intervalIntegral.integral_of_le hab]
  · have h_union : Set.Iic b ∪ Set.Ioc b a = Set.Iic a := Set.Iic_union_Ioc_eq_Iic hba; have h_disj
      : Disjoint (Set.Iic b) (Set.Ioc b a) := Set.disjoint_iff.2 fun x ⟨h1, h2⟩ ↦ h2.1.not_ge h1;
      have hint : (∫ t in Set.Iic a, lam t) = (∫ t in Set.Iic b, lam t) + ∫ t in Set.Ioc b a, lam t
      := (by
        rw [← h_union, setIntegral_union h_disj measurableSet_Ioc hlam.integrable.integrableOn
          hlam.integrable.integrableOn]);
      rw [compressorCDF, compressorCDF, hint,
      intervalIntegral.integral_of_ge hba]; ring
/-- The compressor CDF $G$ has derivative $G'(x) = \lambda(x)$ at every $x \in \mathbb{R}$. -/
theorem hasDerivAt_compressorCDF {lam : ℝ → ℝ} (hlam : IsPointDensity lam) (x : ℝ) : HasDerivAt
    (compressorCDF lam) (lam x) x := by
  have heq : compressorCDF lam = fun y ↦ compressorCDF lam 0 + ∫ t in (0 : ℝ)..y, lam t := (by
    ext y
    linarith [compressorCDF_sub_compressorCDF hlam 0 y]);
  rw [heq]; have hftc : HasDerivAt (fun y
    ↦ ∫ t in (0 : ℝ)..y, lam t) (lam x) x := intervalIntegral.integral_hasDerivAt_right
    (hlam.continuous.intervalIntegrable 0 x) (hlam.continuous.stronglyMeasurableAtFilter volume (𝓝
    x)) hlam.continuous.continuousAt; simpa using hftc.const_add (compressorCDF lam 0)
theorem differentiable_compressorCDF {lam : ℝ → ℝ} (hlam : IsPointDensity lam) : Differentiable ℝ
    (compressorCDF lam) := fun x ↦ (hasDerivAt_compressorCDF hlam x).differentiableAt
theorem continuous_compressorCDF {lam : ℝ → ℝ} (hlam : IsPointDensity lam) : Continuous
    (compressorCDF lam) := (differentiable_compressorCDF hlam).continuous
@[simp] theorem deriv_compressorCDF {lam : ℝ → ℝ} (hlam : IsPointDensity lam) (x : ℝ) : deriv
    (compressorCDF lam) x = lam x := (hasDerivAt_compressorCDF hlam x).deriv
/-- The compressor CDF $G$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_compressorCDF {lam : ℝ → ℝ} (hlam : IsPointDensity lam) : StrictMono
    (compressorCDF lam) := by
  refine strictMono_of_deriv_pos fun x ↦ ?_; rw [deriv_compressorCDF hlam x]; exact hlam.pos x
/-- The compressor CDF $G(x)$ tends to $0$ as $x \to -\infty$. -/
theorem tendsto_compressorCDF_atBot {lam : ℝ → ℝ} (hlam : IsPointDensity lam) : Tendsto
    (compressorCDF lam) atBot (𝓝 0) := by
  have h_eq : compressorCDF lam = fun x ↦ ∫ t, (Set.Iic x).indicator lam t := (by
    ext x
    exact (integral_indicator measurableSet_Iic).symm);
  rw [h_eq, show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by
    simp]; refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖lam t‖)
    (Eventually.of_forall fun _ ↦ hlam.integrable.aestronglyMeasurable.indicator measurableSet_Iic)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun t ↦ norm_indicator_le_norm_self lam t)
    hlam.integrable.norm (Eventually.of_forall fun t ↦ ?_); refine Tendsto.congr' ?_
    tendsto_const_nhds; filter_upwards [eventually_lt_atBot t] with x hx; exact
    (Set.indicator_of_notMem (not_le.2 hx) lam).symm
/-- The compressor CDF $G(x)$ tends to $1$ as $x \to +\infty$. -/
theorem tendsto_compressorCDF_atTop {lam : ℝ → ℝ} (hlam : IsPointDensity lam) : Tendsto
    (compressorCDF lam) atTop (𝓝 1) := by
  have h_eq : compressorCDF lam = fun x ↦ ∫ t, (Set.Iic x).indicator lam t := (by
    ext x
    exact (integral_indicator measurableSet_Iic).symm);
  rw [h_eq, ← hlam.integral_eq_one]; refine
    tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖lam t‖) (Eventually.of_forall fun _ ↦
    hlam.integrable.aestronglyMeasurable.indicator measurableSet_Iic) (Eventually.of_forall fun _ ↦
    Eventually.of_forall fun t ↦ norm_indicator_le_norm_self lam t) hlam.integrable.norm
    (Eventually.of_forall fun t ↦ ?_); refine Tendsto.congr' ?_ tendsto_const_nhds; filter_upwards
    [eventually_ge_atTop t] with x hx; exact (Set.indicator_of_mem hx lam).symm
/-- For every $x \in \mathbb{R}$, $0 < G(x) < 1$. -/
theorem compressorCDF_mem_Ioo {lam : ℝ → ℝ} (hlam : IsPointDensity lam) (x : ℝ) : 0 < compressorCDF
    lam x ∧ compressorCDF lam x < 1 := by
  constructor
  · have h_nonneg : 0 ≤ compressorCDF lam (x - 1) := setIntegral_nonneg measurableSet_Iic fun t _ ↦
      hlam.nonneg t; linarith [strictMono_compressorCDF hlam (by linarith : x - 1 < x)]
  · have h_le : compressorCDF lam (x + 1) ≤ 1 := (by
      rw [← hlam.integral_eq_one, compressorCDF]
      exact setIntegral_le_integral hlam.integrable (Eventually.of_forall hlam.nonneg));
    linarith
      [strictMono_compressorCDF hlam (by linarith : x < x + 1)]
theorem compressorCDF_pos {lam : ℝ → ℝ} (hlam : IsPointDensity lam) (x : ℝ) : 0 < compressorCDF lam
    x := (compressorCDF_mem_Ioo hlam x).1
theorem compressorCDF_lt_one {lam : ℝ → ℝ} (hlam : IsPointDensity lam) (x : ℝ) : compressorCDF lam x
    < 1 := (compressorCDF_mem_Ioo hlam x).2
/-- The range of the compressor CDF $G$ is the open unit interval $(0, 1)$. -/
theorem range_compressorCDF {lam : ℝ → ℝ} (hlam : IsPointDensity lam) : Set.range (compressorCDF
    lam) = Set.Ioo 0 1 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩; exact compressorCDF_mem_Ioo hlam x
  · rintro u ⟨hu0, hu1⟩; obtain ⟨a, ha⟩ := ((tendsto_order.1 (tendsto_compressorCDF_atBot hlam)).2 u
      hu0).exists; obtain ⟨b, hb⟩ := ((tendsto_order.1 (tendsto_compressorCDF_atTop hlam)).1 u
      hu1).exists; have hab : a ≤ b := (by
        by_contra! hba
        linarith [strictMono_compressorCDF hlam hba]);
      rcases intermediate_value_Icc hab (continuous_compressorCDF hlam).continuousOn ⟨ha.le,
      hb.le⟩ with ⟨x, _, hxu⟩; exact ⟨x, hxu⟩
/-- Expander inverse $G^{-1} : \mathbb{R} \to \mathbb{R}$ defined as the inverse function of
`compressorCDF lam`. -/
noncomputable def compressorInv (lam : ℝ → ℝ) (u : ℝ) : ℝ := Function.invFun (compressorCDF lam) u
@[simp] theorem compressorInv_def (lam : ℝ → ℝ) (u : ℝ) : compressorInv lam u = Function.invFun
    (compressorCDF lam) u := rfl
/-- Right-inverse identity $G(G^{-1}(u)) = u$ for all $u \in (0, 1)$. -/
theorem compressorCDF_compressorInv {lam : ℝ → ℝ} (hlam : IsPointDensity lam) {u : ℝ} (hu : u ∈
    Set.Ioo (0 : ℝ) 1) : compressorCDF lam (compressorInv lam u) = u := by
  have hmem : u ∈ Set.range (compressorCDF lam) := (by rw [range_compressorCDF hlam]; exact hu);
    rcases hmem with ⟨x, rfl⟩; exact Function.invFun_eq ⟨x, rfl⟩
/-- Left-inverse identity $G^{-1}(G(x)) = x$ for all $x \in \mathbb{R}$. -/
theorem compressorInv_compressorCDF {lam : ℝ → ℝ} (hlam : IsPointDensity lam) (x : ℝ) :
    compressorInv lam (compressorCDF lam x) = x := Function.leftInverse_invFun
    (strictMono_compressorCDF hlam).injective x
/-- The expander inverse $G^{-1}$ is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_compressorInv {lam : ℝ → ℝ} (hlam : IsPointDensity lam) : StrictMonoOn
    (compressorInv lam) (Set.Ioo 0 1) := by
  intro u hu v hv huv; by_contra! hle; have hcdf := (strictMono_compressorCDF hlam).monotone hle; rw
    [compressorCDF_compressorInv hlam hu, compressorCDF_compressorInv hlam hv] at hcdf; exact
    huv.not_ge hcdf
theorem continuousAt_compressorInv {lam : ℝ → ℝ} (hlam : IsPointDensity lam) {u : ℝ} (hu : u ∈
    Set.Ioo (0 : ℝ) 1) : ContinuousAt (compressorInv lam) u := by
  refine (strictMonoOn_compressorInv hlam).continuousAt_of_image_mem_nhds (isOpen_Ioo.mem_nhds hu)
    ?_
  have himg : compressorInv lam '' Set.Ioo 0 1 = Set.univ := (by
    ext x
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    exact ⟨compressorCDF lam x, compressorCDF_mem_Ioo hlam x, compressorInv_compressorCDF hlam x⟩);
  rw [himg]; exact univ_mem
/-- The expander inverse $G^{-1}$ is continuous on $(0, 1)$. -/
theorem continuousOn_compressorInv {lam : ℝ → ℝ} (hlam : IsPointDensity lam) : ContinuousOn
    (compressorInv lam) (Set.Ioo 0 1) := fun _ hu ↦ (continuousAt_compressorInv hlam
    hu).continuousWithinAt
/-- By the inverse function theorem, $(G^{-1})'(u) = 1 / \lambda(G^{-1}(u))$ for $u \in (0, 1)$. -/
theorem hasDerivAt_compressorInv {lam : ℝ → ℝ} (hlam : IsPointDensity lam) {u : ℝ} (hu : u ∈ Set.Ioo
    (0 : ℝ) 1) : HasDerivAt (compressorInv lam) (1 / lam (compressorInv lam u)) u := by
  rw [one_div]; refine HasDerivAt.of_local_left_inverse (continuousAt_compressorInv hlam hu)
    (hasDerivAt_compressorCDF hlam (compressorInv lam u)) (hlam.ne_zero (compressorInv lam u)) ?_
  filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv; exact compressorCDF_compressorInv hlam hv
/-- The $i$-th cell boundary $x_i = G^{-1}(i / K)$ of a $K$-level companding quantizer. -/
noncomputable def cellBoundary (lam : ℝ → ℝ) (K i : ℕ) : ℝ := compressorInv lam ((i : ℝ) / (K : ℝ))
@[simp] theorem cellBoundary_def (lam : ℝ → ℝ) (K i : ℕ) : cellBoundary lam K i = compressorInv lam
    ((i : ℝ) / (K : ℝ)) := rfl
/-- The $i$-th reproduction point $r_i = G^{-1}((i - 1/2) / K)$ of a $K$-level companding
quantizer. -/
noncomputable def reproPoint (lam : ℝ → ℝ) (K i : ℕ) : ℝ := compressorInv lam (((i : ℝ) - 1 / 2) /
    (K : ℝ))
@[simp] theorem reproPoint_def (lam : ℝ → ℝ) (K i : ℕ) : reproPoint lam K i = compressorInv lam (((i
    : ℝ) - 1 / 2) / (K : ℝ)) := rfl
/-- The $i$-th quantization cell $I_i = [x_{i-1}, x_i)$. -/
noncomputable def quantCell (lam : ℝ → ℝ) (K i : ℕ) : Set ℝ := Set.Ico (cellBoundary lam K (i - 1))
    (cellBoundary lam K i)
@[simp] theorem quantCell_def (lam : ℝ → ℝ) (K i : ℕ) : quantCell lam K i = Set.Ico (cellBoundary
    lam K (i - 1)) (cellBoundary lam K i) := rfl
/-- The $i$-th cell width $\Delta_i = x_i - x_{i-1}$. -/
noncomputable def cellWidth (lam : ℝ → ℝ) (K i : ℕ) : ℝ := cellBoundary lam K i - cellBoundary lam K
    (i - 1)
@[simp] theorem cellWidth_def (lam : ℝ → ℝ) (K i : ℕ) : cellWidth lam K i = cellBoundary lam K i -
    cellBoundary lam K (i - 1) := rfl
/-- The $i$-th cell midpoint $m_i = (x_{i-1} + x_i) / 2$. -/
noncomputable def cellMidpoint (lam : ℝ → ℝ) (K i : ℕ) : ℝ := (cellBoundary lam K (i - 1) +
    cellBoundary lam K i) / 2
@[simp] theorem cellMidpoint_def (lam : ℝ → ℝ) (K i : ℕ) : cellMidpoint lam K i = (cellBoundary lam
    K (i - 1) + cellBoundary lam K i) / 2 := rfl
/-- The $K$-level companding quantizer
$Q_{K,\lambda}(x) = G^{-1}((\lfloor K G(x) \rfloor + 1/2) / K)$. -/
noncomputable def compandingQuantizer (lam : ℝ → ℝ) (K : ℕ) (x : ℝ) : ℝ := compressorInv lam
    (((Int.floor ((K : ℝ) * compressorCDF lam x) : ℝ) + 1 / 2) / (K : ℝ))
@[simp] theorem compandingQuantizer_def (lam : ℝ → ℝ) (K : ℕ) (x : ℝ) : compandingQuantizer lam K x
    = compressorInv lam (((Int.floor ((K : ℝ) * compressorCDF lam x) : ℝ) + 1 / 2) / (K : ℝ)) := rfl
private theorem div_mem_Ioo_of_lt {K i : ℕ} (hi0 : 0 < i) (hiK : i < K) : ((i : ℝ) / (K : ℝ)) ∈
    Set.Ioo (0 : ℝ) 1 := by
  have hK : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (lt_trans hi0 hiK); exact ⟨div_pos (Nat.cast_pos.2
    hi0) hK, (div_lt_one hK).2 (Nat.cast_lt.2 hiK)⟩
private theorem repro_arg_mem_Ioo {K i : ℕ} (hi1 : 1 ≤ i) (hiK : i ≤ K) : (((i : ℝ) - 1 / 2) / (K :
    ℝ)) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hK : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one (le_trans hi1 hiK));
    have hi : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.2 hi1; have hik : (i : ℝ) ≤ (K : ℝ) :=
    Nat.cast_le.2 hiK; exact ⟨div_pos (by linarith) hK, (div_lt_one hK).2 (by linarith)⟩
theorem compressorCDF_cellBoundary {lam : ℝ → ℝ} (hlam : IsPointDensity lam) {K i : ℕ} (hi0 : 0 < i)
    (hiK : i < K) : compressorCDF lam (cellBoundary lam K i) = (i : ℝ) / (K : ℝ) :=
    compressorCDF_compressorInv hlam (div_mem_Ioo_of_lt hi0 hiK)
theorem compressorCDF_reproPoint {lam : ℝ → ℝ} (hlam : IsPointDensity lam) {K i : ℕ} (hi1 : 1 ≤ i)
    (hiK : i ≤ K) : compressorCDF lam (reproPoint lam K i) = ((i : ℝ) - 1 / 2) / (K : ℝ) :=
    compressorCDF_compressorInv hlam (repro_arg_mem_Ioo hi1 hiK)
theorem cellBoundary_lt_reproPoint {lam : ℝ → ℝ} (hlam : IsPointDensity lam) {K i : ℕ} (hi1 : 1 < i)
    (hiK : i ≤ K) : cellBoundary lam K (i - 1) < reproPoint lam K i := by
  have hi_sub_pos : 0 < i - 1 := Nat.sub_pos_of_lt hi1; have hi_sub_lt : i - 1 < K := lt_of_lt_of_le
    (Nat.sub_lt (zero_lt_one.trans hi1) zero_lt_one) hiK; have hK : (0 : ℝ) < (K : ℝ) :=
    Nat.cast_pos.2 (lt_trans hi_sub_pos hi_sub_lt); apply strictMonoOn_compressorInv hlam
    (div_mem_Ioo_of_lt hi_sub_pos hi_sub_lt) (repro_arg_mem_Ioo (le_of_lt hi1) hiK); rw
    [div_lt_div_iff_of_pos_right hK, Nat.cast_sub (le_of_lt hi1), Nat.cast_one]; linarith
theorem reproPoint_lt_cellBoundary {lam : ℝ → ℝ} (hlam : IsPointDensity lam) {K i : ℕ} (hi1 : 1 ≤ i)
    (hiK : i < K) : reproPoint lam K i < cellBoundary lam K i := by
  have hi_pos : 0 < i := lt_of_lt_of_le Nat.zero_lt_one hi1; have hK : (0 : ℝ) < (K : ℝ) :=
    Nat.cast_pos.2 (lt_trans hi_pos hiK); apply strictMonoOn_compressorInv hlam (repro_arg_mem_Ioo
    hi1 (le_of_lt hiK)) (div_mem_Ioo_of_lt hi_pos hiK); rw [div_lt_div_iff_of_pos_right hK];
    linarith
theorem cellBoundary_lt_cellBoundary {lam : ℝ → ℝ} (hlam : IsPointDensity lam) {K i : ℕ} (hi1 : 1 <
    i) (hiK : i < K) : cellBoundary lam K (i - 1) < cellBoundary lam K i := lt_trans
    (cellBoundary_lt_reproPoint hlam hi1 (le_of_lt hiK)) (reproPoint_lt_cellBoundary hlam (le_of_lt
    hi1) hiK)
theorem cellWidth_pos {lam : ℝ → ℝ} (hlam : IsPointDensity lam) {K i : ℕ} (hi1 : 1 < i) (hiK : i <
    K) : 0 < cellWidth lam K i := sub_pos.2 (cellBoundary_lt_cellBoundary hlam hi1 hiK)
theorem reproPoint_mem_quantCell {lam : ℝ → ℝ} (hlam : IsPointDensity lam) {K i : ℕ} (hi1 : 1 < i)
    (hiK : i < K) : reproPoint lam K i ∈ quantCell lam K i := ⟨(cellBoundary_lt_reproPoint hlam hi1
    (le_of_lt hiK)).le, reproPoint_lt_cellBoundary hlam (le_of_lt hi1) hiK⟩
/-- On each interior cell $I_i = [x_{i-1}, x_i)$ ($1 < i < K$), the companding quantizer takes
the constant value $r_i$. -/
theorem compandingQuantizer_eq_reproPoint {lam : ℝ → ℝ} (hlam : IsPointDensity lam) {K i : ℕ} (hi1 :
    1 < i) (hiK : i < K) {x : ℝ} (hx : x ∈ quantCell lam K i) : compandingQuantizer lam K x =
    reproPoint lam K i := by
  rcases hx with ⟨hx1, hx2⟩; have hi_sub_pos : 0 < i - 1 := Nat.sub_pos_of_lt hi1; have hi_sub_lt :
    i - 1 < K := lt_trans (Nat.sub_lt (zero_lt_one.trans hi1) zero_lt_one) hiK; have hK : (0 : ℝ) <
    (K : ℝ) := Nat.cast_pos.2 (lt_trans (zero_lt_one.trans hi1) hiK); have hcdf1 : ((i - 1 : ℕ) : ℝ)
    / (K : ℝ) ≤ compressorCDF lam x := (by
      rw [← compressorCDF_cellBoundary hlam hi_sub_pos hi_sub_lt]
      exact (strictMono_compressorCDF hlam).monotone hx1);
    have hcdf2 : compressorCDF lam
    x < (i : ℝ) / (K : ℝ) := (by
      rw [← compressorCDF_cellBoundary hlam (zero_lt_one.trans hi1) hiK]
      exact strictMono_compressorCDF hlam hx2);
    have hmul1 : ((i - 1 : ℕ) : ℝ) ≤ (K : ℝ) *
    compressorCDF lam x := (by linarith [(div_le_iff₀ hK).1 hcdf1]); have hmul2 : (K : ℝ) *
    compressorCDF lam x < (i : ℝ) := (by linarith [(lt_div_iff₀ hK).1 hcdf2]); have hfloor :
    Int.floor ((K : ℝ) * compressorCDF lam x) = (i : ℤ) - 1 := (by
      rw [Int.floor_eq_iff]
      push_cast
      rw [Nat.cast_sub (le_of_lt hi1), Nat.cast_one] at hmul1
      exact ⟨hmul1, by linarith⟩);
    simp only
    [compandingQuantizer, reproPoint, hfloor]; congr 1; push_cast; ring
/-- The companding quantizer $Q_{K,\lambda}$ is monotone on $\mathbb{R}$. -/
theorem monotone_compandingQuantizer {lam : ℝ → ℝ} (hlam : IsPointDensity lam) (K : ℕ) : Monotone
    (compandingQuantizer lam K) := by
  rcases Nat.eq_zero_or_pos K with rfl | hKpos_nat
  · intro x y _; simp [compandingQuantizer]
  · intro x y hxy; have hK : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hKpos_nat; have h_in_Ioo : ∀ z : ℝ,
      (((Int.floor ((K : ℝ) * compressorCDF lam z) : ℝ) + 1 / 2) / (K : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 :=
      by
      intro z; have hcdf := compressorCDF_mem_Ioo hlam z; have h0 : (0 : ℝ) ≤ (Int.floor ((K : ℝ) *
        compressorCDF lam z) : ℝ) := by
        exact_mod_cast Int.floor_nonneg.2 (mul_pos hK hcdf.1).le
      have hlt : Int.floor ((K : ℝ) * compressorCDF lam z) ≤ (K : ℤ) - 1 := (by
        have : Int.floor ((K : ℝ) * compressorCDF lam z) < (K : ℤ) := (by
          rw [Int.floor_lt, Int.cast_natCast]
          nlinarith [hcdf.2])
        omega);
      have h1 : (Int.floor ((K : ℝ) * compressorCDF lam z) : ℝ) ≤ (K : ℝ) - 1
        := by
        exact_mod_cast hlt
      exact ⟨div_pos (by linarith) hK, (div_lt_one hK).2 (by linarith)⟩
    apply (strictMonoOn_compressorInv hlam).monotoneOn (h_in_Ioo x) (h_in_Ioo y); have hcdf_le :=
      (strictMono_compressorCDF hlam).monotone hxy; have hfl_le : (Int.floor ((K : ℝ) *
      compressorCDF lam x) : ℝ) ≤ (Int.floor ((K : ℝ) * compressorCDF lam y) : ℝ) := by
      exact_mod_cast Int.floor_mono (mul_le_mul_of_nonneg_left hcdf_le hK.le)
    exact div_le_div_of_nonneg_right (by linarith) hK.le
/-- The companding quantizer $Q_{K,\lambda}$ is measurable. -/
theorem measurable_compandingQuantizer {lam : ℝ → ℝ} (hlam : IsPointDensity lam) (K : ℕ) :
    Measurable (compandingQuantizer lam K) := (monotone_compandingQuantizer hlam K).measurable
/-- The range of $Q_{K,\lambda}$ is contained in a finite codebook of cardinality at most $K$. -/
theorem exists_finset_range_compandingQuantizer_subset {lam : ℝ → ℝ} (hlam : IsPointDensity lam) {K
    : ℕ} (hK : 1 ≤ K) : ∃ S : Finset ℝ, S.card ≤ K ∧ Set.range (compandingQuantizer lam K) ⊆ ↑S :=
    by
  refine ⟨(Finset.Icc 1 K).image (reproPoint lam K), le_trans Finset.card_image_le (by simp), ?_⟩
  rintro _ ⟨x, rfl⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hK); have hcdf :=
    compressorCDF_mem_Ioo hlam x; have h0 : 0 ≤ Int.floor ((K : ℝ) * compressorCDF lam x) :=
    Int.floor_nonneg.2 (mul_pos hKpos hcdf.1).le; have hlt : Int.floor ((K : ℝ) * compressorCDF lam
    x) < (K : ℤ) := (by rw [Int.floor_lt, Int.cast_natCast]; nlinarith [hcdf.2]); set m : ℕ :=
    Int.toNat (Int.floor ((K : ℝ) * compressorCDF lam x)); have hm_eq : (m : ℤ) = Int.floor ((K : ℝ)
    * compressorCDF lam x) := Int.toNat_of_nonneg h0; have hm_lt : m < K := Int.ofNat_lt.1 (hm_eq ▸
    hlt); simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Icc]; refine ⟨m +
    1, ⟨Nat.le_add_left 1 m, hm_lt⟩, ?_⟩; simp only [compandingQuantizer, reproPoint, ← hm_eq];
    congr 1; push_cast; ring
theorem finite_range_compandingQuantizer {lam : ℝ → ℝ} (hlam : IsPointDensity lam) {K : ℕ} (hK : 1 ≤
    K) : (Set.range (compandingQuantizer lam K)).Finite := by
  rcases exists_finset_range_compandingQuantizer_subset hlam hK with ⟨S, _, hS⟩; exact
    S.finite_toSet.subset hS

/-! ### Elementary Cell Width and Moment Identities -/
/-- For each interior cell $I_i = [x_{i-1}, x_i)$ ($1 < i < K$), there exists $\xi \in I_i$ such
that $\Delta_i = 1 / (K \lambda(\xi))$. -/
theorem exists_cellWidth_eq {lam : ℝ → ℝ} (hlam : IsPointDensity lam) {K i : ℕ} (hi1 : 1 < i) (hiK :
    i < K) : ∃ ξ ∈ quantCell lam K i, cellWidth lam K i = 1 / ((K : ℝ) * lam ξ) := by
  have hlt := cellBoundary_lt_cellBoundary hlam hi1 hiK; have hi_sub_pos : 0 < i - 1 :=
    Nat.sub_pos_of_lt hi1; have hi_sub_lt : i - 1 < K := lt_trans (Nat.sub_lt (zero_lt_one.trans
    hi1) zero_lt_one) hiK; obtain ⟨ξ, hξ, hderiv⟩ := exists_hasDerivAt_eq_slope (compressorCDF lam)
    lam hlt (continuous_compressorCDF hlam).continuousOn (fun x _ ↦ hasDerivAt_compressorCDF hlam
    x); refine ⟨ξ, ⟨hξ.1.le, hξ.2⟩, ?_⟩; rw [compressorCDF_cellBoundary hlam (zero_lt_one.trans hi1)
    hiK, compressorCDF_cellBoundary hlam hi_sub_pos hi_sub_lt] at hderiv; have hsub : (i : ℝ) / (K :
    ℝ) - ((i - 1 : ℕ) : ℝ) / (K : ℝ) = 1 / (K : ℝ) := (by
      rw [Nat.cast_sub (le_of_lt hi1), Nat.cast_one]
      ring);
    rw [hsub] at hderiv; have hcw : cellWidth lam K i ≠ 0 := (sub_pos.2
    hlt).ne'; have hlam_ne : lam ξ ≠ 0 := hlam.ne_zero ξ; change lam ξ = (1 / (K : ℝ)) / cellWidth
    lam K i at hderiv; have h1 : lam ξ * cellWidth lam K i = 1 / (K : ℝ) := (by
      rw [hderiv, div_mul_cancel₀ _ hcw])
  calc
    cellWidth lam K i = (lam ξ * cellWidth lam K i) / lam ξ := by
      rw [mul_div_cancel_left₀ _ hlam_ne]
    _ = 1 / ((K : ℝ) * lam ξ) := by rw [h1, div_div]
/-- Exact first-moment identity $\int_a^b (x - r)\,\mathrm{d}x = (b - a)((a + b)/2 - r)$. -/
theorem integral_sub_repro (a b r : ℝ) : (∫ x in a..b, (x - r)) = (b - a) * ((a + b) / 2 - r) := by
  have hcomp := intervalIntegral.integral_comp_sub_right (a := a) (b := b) (fun x : ℝ ↦ x) r; change
    (∫ x in a..b, (x - r)) = ∫ x in a - r..b - r, x at hcomp; rw [hcomp, integral_id]; ring
/-- Exact second-moment identity
$\int_a^b (x - r)^2\,\mathrm{d}x = \frac{(b - a)^3}{12} + (b - a)((a + b)/2 - r)^2$. -/
theorem integral_sub_repro_sq (a b r : ℝ) : (∫ x in a..b, (x - r) ^ 2) = (b - a) ^ 3 / 12 + (b - a)
    * ((a + b) / 2 - r) ^ 2 := by
  have hcomp := intervalIntegral.integral_comp_sub_right (a := a) (b := b) (fun x : ℝ ↦ x ^ 2) r;
    change (∫ x in a..b, (x - r) ^ 2) = ∫ x in a - r..b - r, x ^ 2 at hcomp; rw [hcomp,
    integral_pow]; ring
/-- Specialized first-moment identity on a companding cell:
$\int_{x_{i-1}}^{x_i} (x - r_i)\,\mathrm{d}x = \Delta_i (m_i - r_i)$. -/
theorem integral_cell_sub_reproPoint (lam : ℝ → ℝ) (K i : ℕ) : (∫ x in cellBoundary lam K (i -
    1)..cellBoundary lam K i, (x - reproPoint lam K i)) = cellWidth lam K i * (cellMidpoint lam K i
    - reproPoint lam K i) := integral_sub_repro (cellBoundary lam K (i - 1)) (cellBoundary lam K i)
    (reproPoint lam K i)
/-- Specialized second-moment identity on a companding cell:
$\int_{x_{i-1}}^{x_i} (x - r_i)^2\,\mathrm{d}x = \frac{\Delta_i^3}{12} + \Delta_i (m_i - r_i)^2$. -/
theorem integral_cell_sub_reproPoint_sq (lam : ℝ → ℝ) (K i : ℕ) : (∫ x in cellBoundary lam K (i -
    1)..cellBoundary lam K i, (x - reproPoint lam K i) ^ 2) = cellWidth lam K i ^ 3 / 12 + cellWidth
    lam K i * (cellMidpoint lam K i - reproPoint lam K i) ^ 2 := integral_sub_repro_sq (cellBoundary
    lam K (i - 1)) (cellBoundary lam K i) (reproPoint lam K i)
/-- For any compact interval $[-M, M]$ ($M > 0$) and point density $\lambda$, there exist
$C_M > 0$ and $K_M \ge 2$ such that for all $K \ge K_M$:
1. every $x \in [-M, M]$ belongs to an interior cell $I_i$ with $1 < i < K$, and
2. for every interior cell $I_i$ ($1 < i < K$) intersecting $[-M, M]$, the closed cell
   $[x_{i-1}, x_i]$ lies in $[-M - 1, M + 1]$,
   $|r_i - m_i| \le C_M \Delta_i^2$,
   $|\int_{x_{i-1}}^{x_i} (x - r_i)\,\mathrm{d}x| \le C_M \Delta_i^3$, and
   $|\int_{x_{i-1}}^{x_i} (x - r_i)^2\,\mathrm{d}x - \Delta_i^3 / 12| \le C_M^2 \Delta_i^5$. -/
theorem exists_reproPoint_sub_cellMidpoint_bound {lam : ℝ → ℝ} (hlam : IsPointDensity lam) {M : ℝ}
    (hM : 0 < M) : ∃ (C_M : ℝ) (K_M : ℕ), 0 < C_M ∧ 2 ≤ K_M ∧ ∀ K ≥ K_M, (∀ x ∈ Set.Icc (-M) M, ∃ i,
    (1 < i ∧ i < K) ∧ x ∈ quantCell lam K i) ∧ (∀ i, 1 < i → i < K → (quantCell lam K i ∩ Set.Icc
    (-M) M).Nonempty → Set.Icc (cellBoundary lam K (i - 1)) (cellBoundary lam K i) ⊆ Set.Icc (-M -
    1) (M + 1) ∧
          |reproPoint lam K i - cellMidpoint lam K i| ≤ C_M * cellWidth lam K i ^ 2 ∧
          |∫ x in cellBoundary lam K (i - 1)..cellBoundary lam K i,
            (x - reproPoint lam K i)| ≤ C_M * cellWidth lam K i ^ 3 ∧
          |(∫ x in cellBoundary lam K (i - 1)..cellBoundary lam K i,
            (x - reproPoint lam K i) ^ 2) - cellWidth lam K i ^ 3 / 12| ≤
            C_M ^ 2 * cellWidth lam K i ^ 5) := by
  have hI_nonempty : (Set.Icc (-M - 1) (M + 1)).Nonempty := ⟨0, by linarith, by linarith⟩; have
    h_ex_min : ∃ lam_min > 0, ∀ x ∈ Set.Icc (-M - 1) (M + 1), lam_min ≤ lam x := (by
      obtain ⟨x_min, _, hx_min⟩ := isCompact_Icc.exists_isMinOn hI_nonempty
        hlam.continuous.continuousOn
      exact ⟨lam x_min, hlam.pos x_min, fun x hx ↦ hx_min hx⟩);
    have h_ex_max : ∃ lam_max > 0, ∀ x ∈ Set.Icc (-M
    - 1) (M + 1), lam x ≤ lam_max := (by
      obtain ⟨x_max, _, hx_max⟩ := isCompact_Icc.exists_isMaxOn hI_nonempty
        hlam.continuous.continuousOn
      exact ⟨lam x_max, hlam.pos x_max, fun x hx ↦ hx_max hx⟩);
    have h_ex_L : ∃ L > 0, ∀ x ∈ Set.Icc (-M - 1) (M + 1), ‖deriv lam x‖ ≤ L := (by
      obtain ⟨x_d, _, hx_d⟩ := isCompact_Icc.exists_isMaxOn hI_nonempty
        hlam.continuous_deriv.norm.continuousOn
      exact ⟨‖deriv lam x_d‖ + 1, by positivity, fun x hx ↦ (hx_d hx).trans (le_add_of_nonneg_right
        zero_le_one)⟩);
    rcases h_ex_min with ⟨lam_min,
    hlam_min_pos, hx_min⟩; rcases h_ex_max with ⟨lam_max, hlam_max_pos, hx_max⟩; rcases h_ex_L with
    ⟨L, hL_pos, hx_d⟩; have h_ex_CM : ∃ C_M > 0, L * lam_max / (4 * lam_min ^ 2) ≤ C_M := ⟨L *
    lam_max / (4 * lam_min ^ 2) + 1, by positivity, le_add_of_nonneg_right zero_le_one⟩; rcases
    h_ex_CM with ⟨C_M, hCM_pos, hCM_ge⟩; let δ1 : ℝ := compressorCDF lam (-M) - compressorCDF lam
    (-M - 1); let δ2 : ℝ := compressorCDF lam (M + 1) - compressorCDF lam M; let δ3 : ℝ :=
    compressorCDF lam (-M - 1); let δ4 : ℝ := 1 - compressorCDF lam (M + 1); have hδ1 : 0 < δ1 :=
    sub_pos.2 (strictMono_compressorCDF hlam (by linarith)); have hδ2 : 0 < δ2 := sub_pos.2
    (strictMono_compressorCDF hlam (by
      linarith)); have hδ3 : 0 < δ3 := compressorCDF_pos hlam (-M - 1); have hδ4 : 0 < δ4 :=
        sub_pos.2 (compressorCDF_lt_one hlam (M + 1)); have h_ex_δ0 : ∃ δ0 > 0,
    δ0 ≤ δ1 ∧ δ0 ≤ δ2 ∧ δ0 ≤ δ3 ∧ δ0 ≤ δ4 := ⟨min (min δ1 δ2) (min δ3 δ4), lt_min (lt_min hδ1 hδ2)
    (lt_min hδ3 hδ4), le_trans (min_le_left _ _) (min_le_left _ _), le_trans (min_le_left _ _)
    (min_le_right _ _), le_trans (min_le_right _ _) (min_le_left _ _), le_trans (min_le_right _ _)
    (min_le_right _ _)⟩; rcases h_ex_δ0 with ⟨δ0, hδ0, hδ01, hδ02, hδ03, hδ04⟩; let K_M : ℕ :=
    Nat.ceil (1 / δ0) + 2; have hKM_ge : 2 ≤ K_M := Nat.le_add_left 2 _; refine ⟨C_M, K_M, hCM_pos,
    hKM_ge, fun K hK ↦ ?_⟩; have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (by
      decide : 0 < 2) (le_trans hKM_ge hK)); have hK_inv : 1 / (K : ℝ) < δ0 := (by
        have hgt : 1 / δ0 < (K : ℝ) := (Nat.le_ceil (1 / δ0)).trans_lt (lt_of_lt_of_le (by
          dsimp [K_M]
          push_cast
          linarith) (Nat.cast_le.2 hK))
        rw [div_lt_iff₀ hK_pos, mul_comm]
        exact (div_lt_iff₀ hδ0).1 hgt);
      have
    hK_δ1 : 1 / (K : ℝ) < δ1 := lt_of_lt_of_le hK_inv hδ01; have hK_δ2 : 1 / (K : ℝ) < δ2 :=
    lt_of_lt_of_le hK_inv hδ02; have hK_δ3 : 1 / (K : ℝ) < δ3 := lt_of_lt_of_le hK_inv hδ03; have
    hK_δ4 : 1 / (K : ℝ) < δ4 := lt_of_lt_of_le hK_inv hδ04; constructor
  · intro x hx; have hcdf_low : 1 / (K : ℝ) < compressorCDF lam x := (by
      linarith [strictMono_compressorCDF hlam (by linarith [hx.1] : -M - 1 < x)]);
    have hcdf_high :
      compressorCDF lam x < 1 - 1 / (K : ℝ) := (by
        linarith [strictMono_compressorCDF hlam (by linarith [hx.2] : x < M + 1)]);
      have h1_lt : 1 < (K : ℝ) * compressorCDF lam x := (by
        linarith [(div_lt_iff₀ hK_pos).1 hcdf_low]);
      have hlt_K1 : (K : ℝ) * compressorCDF lam x < (K : ℝ) - 1
      := (by
        have hdiv : compressorCDF lam x < ((K : ℝ) - 1) / (K : ℝ) := (by
          rw [sub_div, div_self hK_pos.ne']
          exact hcdf_high)
        linarith [(lt_div_iff₀ hK_pos).1 hdiv]);
      have hfl_ge1 : (1 : ℤ)
      ≤ Int.floor ((K : ℝ) * compressorCDF lam x) := Int.le_floor.2 (by push_cast; linarith); have
      hfl_lt : Int.floor ((K : ℝ) * compressorCDF lam x) < (K : ℤ) - 1 := (by
        rw [Int.floor_lt]
        push_cast
        linarith);
      set m : ℕ := Int.toNat (Int.floor ((K : ℝ) * compressorCDF lam x)); have
      hm_eq : (m : ℤ) = Int.floor ((K : ℝ) * compressorCDF lam x) := Int.toNat_of_nonneg (by
        linarith);
      have hm_ge1 : 1 ≤ m := Int.ofNat_le.1 (hm_eq ▸ hfl_ge1); have hm_lt : m + 1 < K :=
      Int.ofNat_lt.1 (by push_cast; linarith); refine ⟨m + 1, ⟨by omega, hm_lt⟩, ?_⟩; simp only
      [quantCell, Nat.add_sub_cancel, Set.mem_Ico]; have hm_ltK : m < K := lt_trans
      (Nat.lt_succ_self m) hm_lt; constructor
    · rw [← (strictMono_compressorCDF hlam).le_iff_le, compressorCDF_cellBoundary hlam hm_ge1
        hm_ltK, div_le_iff₀ hK_pos, mul_comm]; have := Int.floor_le ((K : ℝ) * compressorCDF lam x);
        rw [← hm_eq] at this; exact_mod_cast this
    · rw [← (strictMono_compressorCDF hlam).lt_iff_lt, compressorCDF_cellBoundary hlam (Nat.succ_pos
        m) hm_lt, lt_div_iff₀ hK_pos, mul_comm]; have := Int.lt_floor_add_one ((K : ℝ) *
        compressorCDF lam x); rw [← hm_eq] at this; exact_mod_cast this
  · intro i hi1 hiK ⟨z, ⟨hz1, hz2⟩, ⟨hzM1, hzM2⟩⟩; have hi_sub_pos : 0 < i - 1 := Nat.sub_pos_of_lt
      hi1; have hi_sub_lt : i - 1 < K := lt_trans (Nat.sub_lt (zero_lt_one.trans hi1) zero_lt_one)
      hiK; have hi_pos : 0 < i := zero_lt_one.trans hi1; set a := cellBoundary lam K (i - 1); set b
        := cellBoundary lam K i; set r := reproPoint lam K i; set m := cellMidpoint lam K i; set Δ
        := cellWidth lam K i; have ha_ge : -M - 1 ≤ a := (by
        rw [← (strictMono_compressorCDF hlam).le_iff_le, compressorCDF_cellBoundary hlam hi_sub_pos
          hi_sub_lt, Nat.cast_sub (le_of_lt hi1), Nat.cast_one, sub_div]
        have hbi : compressorCDF lam (-M) ≤ (i : ℝ) / (K : ℝ) := (by
          rw [← compressorCDF_cellBoundary hlam hi_pos hiK]
          exact (strictMono_compressorCDF hlam).monotone (hzM1.trans hz2.le))
        linarith);
      have
      hb_le : b ≤ M + 1 := (by
        rw [← (strictMono_compressorCDF hlam).le_iff_le, compressorCDF_cellBoundary hlam hi_pos hiK]
        have hbi : ((i - 1 : ℕ) : ℝ) / (K : ℝ) ≤ compressorCDF lam M := (by
          rw [← compressorCDF_cellBoundary hlam hi_sub_pos hi_sub_lt]
          exact (strictMono_compressorCDF hlam).monotone (hz1.trans hzM2))
        rw [Nat.cast_sub (le_of_lt hi1), Nat.cast_one, sub_div] at hbi
        linarith);
      have hsub_I : Set.Icc a
      b ⊆ Set.Icc (-M - 1) (M + 1) := fun y hy ↦ ⟨ha_ge.trans hy.1, hy.2.trans hb_le⟩; have har :=
      cellBoundary_lt_reproPoint hlam hi1 (le_of_lt hiK); have hrb := reproPoint_lt_cellBoundary
      hlam (le_of_lt hi1) hiK; obtain ⟨α, hα, hα_eq⟩ := exists_hasDerivAt_eq_slope (compressorCDF
      lam) lam har (continuous_compressorCDF hlam).continuousOn (fun x _ ↦ hasDerivAt_compressorCDF
      hlam x); obtain ⟨β, hβ, hβ_eq⟩ := exists_hasDerivAt_eq_slope (compressorCDF lam) lam hrb
      (continuous_compressorCDF hlam).continuousOn (fun x _ ↦ hasDerivAt_compressorCDF hlam x);
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_cellWidth_eq hlam hi1 hiK; have hα_mem : α ∈ Set.Icc (-M - 1)
      (M + 1) := hsub_I ⟨hα.1.le, (hα.2.trans hrb).le⟩; have hβ_mem : β ∈ Set.Icc (-M - 1) (M + 1)
      := hsub_I ⟨(har.trans hβ.1).le, hβ.2.le⟩; have hξ_mem : ξ ∈ Set.Icc (-M - 1) (M + 1) := hsub_I
      ⟨hξ.1, hξ.2.le⟩; rw [compressorCDF_reproPoint hlam (le_of_lt hi1) (le_of_lt hiK),
      compressorCDF_cellBoundary hlam hi_sub_pos hi_sub_lt] at hα_eq; rw [compressorCDF_cellBoundary
      hlam hi_pos hiK, compressorCDF_reproPoint hlam (le_of_lt hi1) (le_of_lt hiK)] at hβ_eq; have
      hcdf_ar : ((i : ℝ) - 1 / 2) / (K : ℝ) - ((i - 1 : ℕ) : ℝ) / (K : ℝ) = 1 / (2 * (K : ℝ)) := (by
        rw [Nat.cast_sub (le_of_lt hi1), Nat.cast_one]
        ring);
      have hcdf_rb : (i : ℝ) / (K : ℝ) - ((i
      : ℝ) - 1 / 2) / (K : ℝ) = 1 / (2 * (K : ℝ)) := (by ring); rw [hcdf_ar] at hα_eq; rw [hcdf_rb]
      at hβ_eq; have hα_mul : lam α * (r - a) = 1 / (2 * (K : ℝ)) := (by
        change lam α * (reproPoint lam K i - cellBoundary lam K (i - 1)) = _
        rw [hα_eq, div_mul_cancel₀ _ (sub_pos.2 har).ne']);
      have hβ_mul : lam β * (b - r) = 1 / (2 * (K : ℝ)) := (by
        change lam β * (cellBoundary lam K i - reproPoint lam K i) = _
        rw [hβ_eq, div_mul_cancel₀ _ (sub_pos.2 hrb).ne']);
      have hα_pos : 0 < lam α := hlam.pos α;
      have hβ_pos : 0 < lam β := hlam.pos β;
      have hξ_pos : 0 < lam ξ := hlam.pos ξ;
      have hrm_id : (r - m) * (4 * lam α * lam β) = (1 / (K : ℝ)) * (lam β - lam α) := (by
        have hm_def : m = (a + b) / 2 := rfl
        rw [hm_def]
        linear_combination 2 * lam β * hα_mul - 2 * lam α * hβ_mul);
      have hK_inv_eq : 1 / (K : ℝ) = lam ξ * Δ := (by
        have h1 : (K : ℝ) * lam ξ ≠ 0 := mul_ne_zero hK_pos.ne' hξ_pos.ne'
        change 1 / (K : ℝ) = lam ξ * cellWidth lam K i
        rw [hξ_eq]
        field_simp);
      have h_lip : ‖lam β -
      lam α‖ ≤ L * ‖β - α‖ := Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦
      hlam.differentiable x) (fun x hx ↦ hx_d x hx) (convex_Icc (-M - 1) (M + 1)) hα_mem hβ_mem;
      have hcw_pos : 0 < Δ := cellWidth_pos hlam hi1 hiK; have hβα_le : |β - α| ≤ Δ := (by
        rw [abs_le]
        change -(b - a) ≤ β - α ∧ β - α ≤ b - a
        constructor <;> linarith [hα.1, hα.2, hβ.1, hβ.2]);
      have hlam_diff_le : |lam β - lam α| ≤ L * Δ := (by
        simpa only [Real.norm_eq_abs] using h_lip.trans (mul_le_mul_of_nonneg_left hβα_le
          hL_pos.le));
      have hK_inv_le : |1 / (K : ℝ)| ≤
      lam_max * Δ := (by
        rw [abs_of_pos (div_pos one_pos hK_pos), hK_inv_eq]
        exact mul_le_mul_of_nonneg_right (hx_max ξ hξ_mem) hcw_pos.le);
      have h_denom_le : 4 * lam_min ^ 2 ≤
      4 * lam α * lam β := (by nlinarith [hx_min α hα_mem, hx_min β hβ_mem]); have hrm_bound : |r -
      m| ≤ C_M * Δ ^ 2 := (by
        have hprod_abs : |r - m| * (4 * lam α * lam β) = |1 / (K : ℝ)| * |lam β - lam α| := (by
          rw [← abs_of_pos (by positivity : 0 < 4 * lam α * lam β), ← abs_mul, hrm_id, abs_mul])
        have hmul_le : |r - m| * (4 * lam_min ^ 2) ≤ (L * lam_max) * Δ ^ 2 :=
          ((mul_le_mul_of_nonneg_left h_denom_le (abs_nonneg _)).trans_eq hprod_abs).trans
          ((mul_le_mul hK_inv_le hlam_diff_le (abs_nonneg _) (by
          positivity)).trans_eq (by ring))
        have hdiv_le : |r - m| ≤ (L * lam_max / (4 * lam_min ^ 2)) * Δ ^ 2 := (by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          exact hmul_le)
        exact hdiv_le.trans (mul_le_mul_of_nonneg_right hCM_ge (sq_nonneg _)));
      refine ⟨hsub_I, hrm_bound, ?_, ?_⟩
    · rw [integral_cell_sub_reproPoint, abs_mul, abs_of_pos hcw_pos, abs_sub_comm]; exact
        (mul_le_mul_of_nonneg_left hrm_bound hcw_pos.le).trans_eq (by ring)
    · rw [integral_cell_sub_reproPoint_sq, add_sub_cancel_left, abs_mul, abs_of_pos hcw_pos, abs_sq,
        sub_sq_comm]; have hsq : (r - m) ^ 2 ≤ (C_M * Δ ^ 2) ^ 2 := (by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hrm_bound 2);
        exact (mul_le_mul_of_nonneg_left hsq
        hcw_pos.le).trans_eq (by ring)

/-! ### Weighted Scalar Quantization Definitions -/
/-- Weighted scalar mean-squared distortion
$D(Q) = \int_{\mathbb{R}} h(x) (x - Q(x))^2\,\mathrm{d}x$. -/
noncomputable def weightedDistortion (h Q : ℝ → ℝ) : ℝ := ∫ x : ℝ, h x * (x - Q x) ^ 2
@[simp] theorem weightedDistortion_def (h Q : ℝ → ℝ) : weightedDistortion h Q = ∫ x : ℝ, h x * (x -
    Q x) ^ 2 := rfl
/-- Truncated weighted scalar distortion on $[-M, M]$:
$D_M(Q) = \int_{-M}^M h(x) (x - Q(x))^2\,\mathrm{d}x$. -/
noncomputable def truncatedDistortion (h : ℝ → ℝ) (M : ℝ) (Q : ℝ → ℝ) : ℝ := ∫ x in Set.Icc (-M) M,
    h x * (x - Q x) ^ 2
@[simp] theorem truncatedDistortion_def (h : ℝ → ℝ) (M : ℝ) (Q : ℝ → ℝ) : truncatedDistortion h M Q
    = ∫ x in Set.Icc (-M) M, h x * (x - Q x) ^ 2 := rfl
/-- A scalar quantizer $Q : \mathbb{R} \to \mathbb{R}$ is a $K$-level quantizer if it is
measurable and its range is contained in a finite codebook of cardinality at most $K$. -/
def IsKLevelQuantizer (K : ℕ) (Q : ℝ → ℝ) : Prop := Measurable Q ∧ ∃ S : Finset ℝ, S.card ≤ K ∧
    Set.range Q ⊆ ↑S
theorem isKLevelQuantizer_iff {K : ℕ} {Q : ℝ → ℝ} : IsKLevelQuantizer K Q ↔ Measurable Q ∧ ∃ S :
    Finset ℝ, S.card ≤ K ∧ Set.range Q ⊆ ↑S := Iff.rfl
theorem isKLevelQuantizer_compandingQuantizer {lam : ℝ → ℝ} (hlam : IsPointDensity lam) {K : ℕ} (hK
    : 1 ≤ K) : IsKLevelQuantizer K (compandingQuantizer lam K) := ⟨measurable_compandingQuantizer
    hlam K, exists_finset_range_compandingQuantizer_subset hlam hK⟩
/-- Optimal $K$-level weighted scalar distortion
$D_K^\star = \inf_{|\mathrm{range}(Q)| \le K} D(Q)$. -/
noncomputable def optimalWeightedDistortion (h : ℝ → ℝ) (K : ℕ) : ℝ := sInf {d : ℝ | ∃ Q : ℝ → ℝ,
    IsKLevelQuantizer K Q ∧ d = weightedDistortion h Q}
@[simp] theorem optimalWeightedDistortion_def (h : ℝ → ℝ) (K : ℕ) : optimalWeightedDistortion h K =
    sInf {d : ℝ | ∃ Q : ℝ → ℝ, IsKLevelQuantizer K Q ∧ d = weightedDistortion h Q} := rfl
/-- Scalar high-rate integral constant $I = \int_{\mathbb{R}} h(x)^{1/3}\,\mathrm{d}x$. -/
noncomputable def scalarIntegralConst (h : ℝ → ℝ) : ℝ := ∫ x : ℝ, (h x) ^ ((1 : ℝ) / 3)
@[simp] theorem scalarIntegralConst_def (h : ℝ → ℝ) : scalarIntegralConst h = ∫ x : ℝ, (h x) ^ ((1 :
    ℝ) / 3) := rfl
/-- Truncated scalar high-rate integral constant on $[-M, M]$:
$I_M = \int_{-M}^M h(x)^{1/3}\,\mathrm{d}x$. -/
noncomputable def truncatedIntegralConst (h : ℝ → ℝ) (M : ℝ) : ℝ := ∫ x in Set.Icc (-M) M, (h x) ^
    ((1 : ℝ) / 3)
@[simp] theorem truncatedIntegralConst_def (h : ℝ → ℝ) (M : ℝ) : truncatedIntegralConst h M = ∫ x in
    Set.Icc (-M) M, (h x) ^ ((1 : ℝ) / 3) := rfl
/-- The Bennett high-rate integral functional
$J(\lambda) = \int_{\mathbb{R}} \frac{h(x)}{\lambda(x)^2}\,\mathrm{d}x$. -/
noncomputable def bennettFunctional (h lam : ℝ → ℝ) : ℝ := ∫ x : ℝ, h x / (lam x) ^ 2
@[simp] theorem bennettFunctional_def (h lam : ℝ → ℝ) : bennettFunctional h lam = ∫ x : ℝ, h x /
    (lam x) ^ 2 := rfl
/-- The optimal scalar companding point density
$\lambda^\star(x) = \frac{h(x)^{1/3}}{\int_{\mathbb{R}} h(t)^{1/3}\,\mathrm{d}t}$. -/
noncomputable def optimalScalarDensity (h : ℝ → ℝ) (x : ℝ) : ℝ := (h x) ^ ((1 : ℝ) / 3) /
    scalarIntegralConst h
@[simp] theorem optimalScalarDensity_def (h : ℝ → ℝ) (x : ℝ) : optimalScalarDensity h x = (h x) ^
    ((1 : ℝ) / 3) / scalarIntegralConst h := rfl

/-! ### Nearest-Neighbor Regions -/
/-- Subset of reproduction points in a finite codebook $S \subset \mathbb{R}$ minimizing the
squared distance $(x - r)^2$ to $x$. -/
noncomputable def nearestCodebookSubset (S : Finset ℝ) (x : ℝ) : Finset ℝ := by
  classical exact S.filter fun r ↦ ∀ s ∈ S, (x - r) ^ 2 ≤ (x - s) ^ 2
theorem nearestCodebookSubset_nonempty (S : Finset ℝ) (hS : S.Nonempty) (x : ℝ) :
    (nearestCodebookSubset S x).Nonempty := by
  classical
  obtain ⟨r, hrS, hr_min⟩ := S.exists_min_image (fun r ↦ (x - r) ^ 2) hS; exact ⟨r,
    Finset.mem_filter.2 ⟨hrS, hr_min⟩⟩
/-- Nearest-neighbor quantizer associated to a nonempty finite codebook $S \subset \mathbb{R}$,
breaking ties in favor of the smallest minimizing reproduction point. -/
noncomputable def nearestNeighborQuantizer (S : Finset ℝ) (hS : S.Nonempty) (x : ℝ) : ℝ :=
    (nearestCodebookSubset S x).min' (nearestCodebookSubset_nonempty S hS x)
theorem nearestNeighborQuantizer_mem (S : Finset ℝ) (hS : S.Nonempty) (x : ℝ) :
    nearestNeighborQuantizer S hS x ∈ S := by
  classical
  exact (Finset.mem_filter.1 (Finset.min'_mem (nearestCodebookSubset S x)
    (nearestCodebookSubset_nonempty S hS x))).1
theorem sq_sub_nearestNeighborQuantizer_le (S : Finset ℝ) (hS : S.Nonempty) (x : ℝ) {r : ℝ} (hr : r
    ∈ S) : (x - nearestNeighborQuantizer S hS x) ^ 2 ≤ (x - r) ^ 2 := by
  classical
  exact (Finset.mem_filter.1 (Finset.min'_mem (nearestCodebookSubset S x)
    (nearestCodebookSubset_nonempty S hS x))).2 r hr
theorem monotone_nearestNeighborQuantizer (S : Finset ℝ) (hS : S.Nonempty) : Monotone
    (nearestNeighborQuantizer S hS) := by
  classical
  intro x₁ x₂ hx; rcases eq_or_lt_of_le hx with rfl | hlt
  · exact le_rfl
  · by_contra! hgt; have h1 := sq_sub_nearestNeighborQuantizer_le S hS x₁
      (nearestNeighborQuantizer_mem S hS x₂); have h2 := sq_sub_nearestNeighborQuantizer_le S hS x₂
      (nearestNeighborQuantizer_mem S hS x₁); nlinarith
theorem measurable_nearestNeighborQuantizer (S : Finset ℝ) (hS : S.Nonempty) : Measurable
    (nearestNeighborQuantizer S hS) := (monotone_nearestNeighborQuantizer S hS).measurable
/-- Pointwise optimality of the nearest-neighbor quantizer among all quantizers with range in
$S$. -/
theorem mul_sq_sub_nearestNeighborQuantizer_le {w Q : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty) (hw :
    ∀ x, 0 ≤ w x) (hQ : Set.range Q ⊆ ↑S) (x : ℝ) : w x * (x - nearestNeighborQuantizer S hS x) ^ 2
    ≤ w x * (x - Q x) ^ 2 := mul_le_mul_of_nonneg_left (sq_sub_nearestNeighborQuantizer_le S hS x
    (hQ ⟨x, rfl⟩)) (hw x)
/-- In one dimension, for strictly increasing reproduction points $r_0 < r_1 < \dots < r_K$,
$(x - r_i)^2 \le (x - r_{i+1})^2$ holds if and only if $x \le (r_i + r_{i+1}) / 2$. -/
theorem sq_sub_le_sq_sub_iff_le_midpoint {K : ℕ} {r : Fin (K + 1) → ℝ} (hr : StrictMono r) (i : Fin
    K) (x : ℝ) : (x - r i.castSucc) ^ 2 ≤ (x - r i.succ) ^ 2 ↔ x ≤ (r i.castSucc + r i.succ) / 2 :=
    by
  have hlt : r i.castSucc < r i.succ := hr Fin.castSucc_lt_succ; constructor <;> intro h <;>
    nlinarith
theorem integrableOn_weighted_sq_of_range_subset {h Q : ℝ → ℝ} (hh : Continuous h) (hQ_meas
    : Measurable Q) {S : Finset ℝ} (hS_sub : Set.range Q ⊆ ↑S) (a b : ℝ) : IntegrableOn (fun x ↦ h x
    * (x - Q x) ^ 2) (Set.Icc a b) := by
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · exfalso; have : Q a ∈ (∅ : Finset ℝ) := hS_sub ⟨a, rfl⟩; simp at this
  · let C_S : ℝ := S.sup' hS_ne fun s ↦ |s|; have hQ_bound : ∀ x, |Q x| ≤ C_S := fun x ↦
      Finset.le_sup' (fun s ↦ |s|) (hS_sub ⟨x, rfl⟩); have h_cont : Continuous (fun x : ℝ ↦ ‖h x‖ *
      (|x| + C_S) ^ 2) := (by fun_prop); refine (h_cont.integrableOn_Icc).mono'
      (hh.aestronglyMeasurable.mul ((measurable_id.sub hQ_meas).pow_const 2).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_); rw [Real.norm_eq_abs, abs_mul, abs_sq, ← sq_abs (x - Q x)];
      have h_abs : |x - Q x| ≤ |x| + C_S := (by linarith [abs_sub x (Q x), hQ_bound x]); exact
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h_abs 2) (abs_nonneg _)
/-- On any compact interval $[-M, M]$, the nearest-neighbor quantizer for $S$ has truncated
weighted distortion no larger than any measurable quantizer with range in $S$. -/
theorem truncatedDistortion_nearestNeighborQuantizer_le {h Q : ℝ → ℝ} {S : Finset ℝ} (hS :
    S.Nonempty) (hh_cont : Continuous h) (hh_nonneg : ∀ x, 0 ≤ h x) (hQ_meas : Measurable Q)
    (hQ_range : Set.range Q ⊆ ↑S) (M : ℝ) : truncatedDistortion h M (nearestNeighborQuantizer S hS)
    ≤ truncatedDistortion h M Q := by
  have hnn_range : Set.range (nearestNeighborQuantizer S hS) ⊆ ↑S := by
    rintro _ ⟨x, rfl⟩; exact nearestNeighborQuantizer_mem S hS x
  exact setIntegral_mono (integrableOn_weighted_sq_of_range_subset hh_cont
    (measurable_nearestNeighborQuantizer S hS) hnn_range (-M) M)
    (integrableOn_weighted_sq_of_range_subset hh_cont hQ_meas hQ_range (-M) M) (fun x ↦
    mul_sq_sub_nearestNeighborQuantizer_le hS hh_nonneg hQ_range x)

/-! ### Hölder Optimization of the Bennett Functional -/
theorem young_cube_div_sq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) : 3 * u ≤ u ^ 3 / v ^ 2 + 2 *
    v := by
  have h_nonneg : 0 ≤ (u - v) ^ 2 * (u + 2 * v) / v ^ 2 := (by positivity); have h_id : u ^ 3 / v ^
    2 + 2 * v - 3 * u = (u - v) ^ 2 * (u + 2 * v) / v ^ 2 := (by
      have hv_ne : v ≠ 0 := hv.ne'
      field_simp
      ring);
    linarith
/-- By Hölder's inequality with exponents $3$ and $3/2$, for any strictly positive integrable
density $\lambda$ with $\int_{\mathbb{R}} \lambda = 1$,
$(\int_{\mathbb{R}} h(x)^{1/3}\,\mathrm{d}x)^3 \le
\int_{\mathbb{R}} h(x)/\lambda(x)^2\,\mathrm{d}x$. -/
theorem scalarIntegralConst_cubed_le_bennettFunctional {h lam : ℝ → ℝ} (hh_pos : ∀ x, 0 < h x)
    (hlam_pos : ∀ x, 0 < lam x) (hh_int : Integrable (fun x ↦ (h x) ^ ((1 : ℝ) / 3))) (hlam_int :
    Integrable lam) (hlam_one : (∫ x : ℝ, lam x) = 1) (hben_int : Integrable (fun x ↦ h x / (lam x)
    ^ 2)) : (scalarIntegralConst h) ^ 3 ≤ bennettFunctional h lam := by
  set I : ℝ := scalarIntegralConst h; have hI_nonneg : 0 ≤ I := integral_nonneg fun x ↦
    Real.rpow_nonneg (hh_pos x).le _; rcases eq_or_lt_of_le hI_nonneg with hI_zero | hI_pos
  · rw [← hI_zero]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; exact
      integral_nonneg fun x ↦ div_nonneg (hh_pos x).le (sq_nonneg _)
  · have h_pt : ∀ x : ℝ, 3 * (h x) ^ ((1 : ℝ) / 3) ≤ (1 / I ^ 2) * (h x / (lam x) ^ 2) + (2 * I) *
      lam x := (by
        intro x
        have hy := young_cube_div_sq (Real.rpow_nonneg (hh_pos x).le ((1 : ℝ) / 3)) (mul_pos hI_pos
          (hlam_pos x))
        have h_cube : ((h x) ^ ((1 : ℝ) / 3)) ^ 3 = h x := (by
          rw [← Real.rpow_natCast ((h x) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul (hh_pos x).le]
          norm_num)
        rw [h_cube] at hy
        have h_rhs : h x / (I * lam x) ^ 2 + 2 * (I * lam x) = (1 / I ^ 2) * (h x / (lam x) ^ 2) +
          (2 * I) * lam x := (by
          ring)
        linarith);
      have hint_lhs : Integrable (fun x ↦ 3
      * (h x) ^ ((1 : ℝ) / 3)) := hh_int.const_mul 3; have hint_rhs : Integrable (fun x ↦ (1 / I ^
      2) * (h x / (lam x) ^ 2) + (2 * I) * lam x) := (hben_int.const_mul (1 / I ^ 2)).add
      (hlam_int.const_mul (2 * I)); have h_int_le := integral_mono hint_lhs hint_rhs h_pt; rw
      [integral_const_mul, integral_add (hben_int.const_mul _) (hlam_int.const_mul _),
      integral_const_mul, integral_const_mul, hlam_one, mul_one] at h_int_le; change 3 * I ≤ (1 / I
      ^ 2) * bennettFunctional h lam + 2 * I at h_int_le; have h_sub : I ≤ (1 / I ^ 2) *
      bennettFunctional h lam := (by linarith); have hI_ne : I ≠ 0 := hI_pos.ne'; exact (( by ring :
      I ^ 3 = I ^ 2 * I).trans_le (mul_le_mul_of_nonneg_left h_sub (sq_pos_of_pos
      hI_pos).le)).trans_eq (by field_simp)
/-- The optimal point density $\lambda^\star(x) = h(x)^{1/3} / I$ achieves equality in the
Bennett functional lower bound: $J(\lambda^\star) = I^3$. -/
theorem bennettFunctional_optimalScalarDensity {h : ℝ → ℝ} (hh_pos : ∀ x, 0 < h x) :
    bennettFunctional h (optimalScalarDensity h) = (scalarIntegralConst h) ^ 3 := by
  set I : ℝ := scalarIntegralConst h
  have h_eq : (fun x : ℝ ↦ h x / (optimalScalarDensity h x) ^ 2) =
      fun x : ℝ ↦ I ^ 2 * (h x) ^ ((1 : ℝ) / 3) := by
    ext x
    rw [optimalScalarDensity_def, div_pow, ← show I = scalarIntegralConst h from rfl]
    have hx_pos : 0 < h x := hh_pos x
    have h_ne : (h x) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
    have h_cube : ((h x) ^ ((1 : ℝ) / 3)) ^ 3 = h x := by
      rw [← Real.rpow_natCast ((h x) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hx_pos.le]
      norm_num
    nth_rw 1 [← h_cube]
    field_simp
  simp only [bennettFunctional, h_eq, integral_const_mul]
  change I ^ 2 * I = I ^ 3
  ring


end Papers.arxiv_2603_19559
