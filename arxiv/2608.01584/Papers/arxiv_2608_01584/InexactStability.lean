module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Boris S. Mordukhovich, Michel
   A. Thera, "Convergence and Stability Analysis of a Generalized Proximal Point Algorithm and
   Its Inexact Version", arXiv:2608.01584, https://arxiv.org/abs/2608.01584v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01584.AdaptiveMonotonicity

/-!
# Stability and Convergence Analysis of the Inexact Generalized Proximal Point Algorithm

This module formalizes Section 4 and the Inexact Generalized Proximal Point
Algorithm iteration from `arXiv:2608.01584` (*Convergence and Stability Analysis
of a Generalized Proximal Point Algorithm and Its Inexact Version* by Ba Khiet Le, Boris S.
Mordukhovich, and Michel A. Théra) on canonical `Mathlib` and `PaperLib` carriers under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_01584.regularizedOp`,
  `Papers.arxiv_2608_01584.isAdaptivelyStronglyMonotoneWith_regularizedOp`,
  `Papers.arxiv_2608_01584.isAdaptivelyStronglyMonotone_regularizedOp`:
  kernel regularization $\widetilde{F} = F + \varepsilon v$ of $0 \in F(x)$ and its
  $\varepsilon$-adaptive strong monotonicity with respect to $v$.
- `Papers.arxiv_2608_01584.norm_v_le_of_mem_zeroSet_regularizedOp`,
  `Papers.arxiv_2608_01584.minZeroNorm`,
  `Papers.arxiv_2608_01584.norm_v_le_minZeroNorm_of_mem_zeroSet_regularizedOp`:
  warped-norm domination $\|v(x_2)\| \le \|v(x_1)\|$ for $x_1 \in \mathrm{zer}(F)$ and
  $x_2 \in \mathrm{zer}(F + \varepsilon v)$, and minimal warped norm
  $a = \inf_{\tilde{x} \in \mathrm{zer}(F)} \|v(\tilde{x})\|$.
- `Papers.arxiv_2608_01584.IsIGPPASeq`,
  `Papers.arxiv_2608_01584.isIGPPASeq_iff_mem_add_singleton`,
  `Papers.arxiv_2608_01584.exists_isIGPPASeq_of_range_subset`:
  the Inexact Generalized Proximal Point Algorithm $x_{k+1} \in J_{\gamma F}^v(x_k) + y_{k+1}$
  and existence of iterates when $\mathrm{ran}(v) \subseteq \mathrm{ran}(\gamma F + v)$.
- `Papers.arxiv_2608_01584.igppaStep`, `Papers.arxiv_2608_01584.igppaContractionRate`,
  `Papers.arxiv_2608_01584.igppaAsymptoticRadius`,
  `Papers.arxiv_2608_01584.norm_v_igppaStep_succ_sub_le`,
  `Papers.arxiv_2608_01584.norm_v_igppaStep_succ_sub_le_sum`,
  `Papers.arxiv_2608_01584.norm_v_igppaStep_succ_sub_le_div`,
  `Papers.arxiv_2608_01584.igppaContractionRate_div_one_sub_le`,
  `Papers.arxiv_2608_01584.igppaContractionRate_div_one_sub_lt`:
  one-step, finite-sum, and geometric contraction bounds with sharp rate estimates.
- `Papers.arxiv_2608_01584.limsup_infDist_zeroSet_le_of_isIGPPASeq`,
  `Papers.arxiv_2608_01584.limsup_infDist_zeroSet_le_of_isIGPPASeq_of_globallyRContinuousAt`,
  `Papers.arxiv_2608_01584.eventually_nhdsGT_limsup_infDist_zeroSet_le_of_isIGPPASeq`,
  `Papers.arxiv_2608_01584.tendsto_limsup_infDist_zeroSet_of_igppa`:
  asymptotic stability bound on $\limsup_{k \to \infty} d(x_k, \mathrm{zer}(F))$ under bounded
  nondiminishing errors $\|y_{k+1}\| \le \varepsilon^2$ and convergence to $0$ as
  $\varepsilon \to 0^+$.
- `Papers.arxiv_2608_01584.lipschitzWith_one_and_isSetPairMonotone_inv_smul`:
  rescaling reduction $\widetilde{v} = L^{-1} v$ to a nonexpansive pair-monotone kernel.
- `Papers.arxiv_2608_01584.exists_nonmonotone_nonsummable_igppa_witness`:
  joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with a non-monotone operator and
  constant nonsummable errors.

## Source correspondence

Anchored to `Inexact_GPPA.tex` (`arXiv:2608.01584`):
- Equations `\label{igg}` and `\label{error}` (`L296–306, 836–847`): `IsIGPPASeq`,
  `isIGPPASeq_iff_mem_add_singleton`, `exists_isIGPPASeq_of_range_subset`.
- Equation `\label{remain}` (`L751–754, 841–842, 871–889`): `regularizedOp`,
  `isAdaptivelyStronglyMonotoneWith_regularizedOp`, `isAdaptivelyStronglyMonotone_regularizedOp`.
- Lemma 3 (`\label{esti}`, `L756–780, 954–960`): `norm_v_le_of_mem_zeroSet_regularizedOp`,
  `minZeroNorm`, `norm_v_le_minZeroNorm_of_mem_zeroSet_regularizedOp`.
- Theorem 4 (`\label{sIGPPA}`, `L827–1002`): `igppaAsymptoticRadius`,
  `norm_v_igppaStep_succ_sub_le`, `norm_v_igppaStep_succ_sub_le_sum`,
  `norm_v_igppaStep_succ_sub_le_div`, `igppaContractionRate_div_one_sub_le`,
  `igppaContractionRate_div_one_sub_lt`, `eventually_infDist_zeroSet_le_of_isIGPPASeq`,
  `limsup_infDist_zeroSet_le_of_isIGPPASeq`,
  `eventually_nhdsGT_limsup_infDist_zeroSet_le_of_isIGPPASeq`,
  `tendsto_limsup_infDist_zeroSet_of_igppa`.
- Remark 4 (`L1017–1023`): `lipschitzWith_one_and_isSetPairMonotone_inv_smul`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_01584

open Filter Metric MonotoneOperator Set Topology
open PaperLib.MonotoneOperator hiding mem_setWarpedResolvent_iff_sub
  isSeqWeakToStrongClosed_of_isMaximalMonotone
  injective_of_isSetPairStronglyMonotone
open scoped InnerProductSpace NNReal Pointwise

/-! ### Tikhonov-Regularized Operator and Adaptive Strong Monotonicity -/

section RegularizedOp

/-- Kernel-regularized set-valued operator $\widetilde{F}(x) = F(x) + \varepsilon v(x)$ for an
inclusion $0 \in F(x)$ with associated warping map $v : H \to H$ and parameter $\varepsilon$. -/
def regularizedOp {H : Type*} [Add H] [SMul ℝ H] (F : H → Set H) (v : H → H) (ε : ℝ) :
    H → Set H :=
  opAdd F (ofFun fun x ↦ ε • v x)

/-- Definitional unfolding of `regularizedOp`. -/
theorem regularizedOp_def {H : Type*} [Add H] [SMul ℝ H] (F : H → Set H) (v : H → H) (ε : ℝ) :
    regularizedOp F v ε = opAdd F (ofFun fun x ↦ ε • v x) := by
  rfl

/-- Pointwise evaluation of `regularizedOp`. -/
theorem regularizedOp_apply {H : Type*} [Add H] [SMul ℝ H] (F : H → Set H) (v : H → H) (ε : ℝ)
    (x : H) : regularizedOp F v ε x = opAdd F (ofFun fun z ↦ ε • v z) x := by
  rfl

/-- Membership characterization $u \in (F + \varepsilon v)(x) \iff \exists w \in F(x),\,
w + \varepsilon v(x) = u$. -/
@[simp, grind =]
theorem mem_regularizedOp_iff {H : Type*} [Add H] [SMul ℝ H] {F : H → Set H} {v : H → H}
    {ε : ℝ} {x u : H} :
    u ∈ regularizedOp F v ε x ↔ ∃ w ∈ F x, w + ε • v x = u := by
  simp [regularizedOp_def]

/-- Subtraction characterization $u \in (F + \varepsilon v)(x) \iff u - \varepsilon v(x) \in
F(x)$ in an additive group. -/
theorem mem_regularizedOp_iff_sub {H : Type*} [AddCommGroup H] [SMul ℝ H] {F : H → Set H}
    {v : H → H} {ε : ℝ} {x u : H} :
    u ∈ regularizedOp F v ε x ↔ u - ε • v x ∈ F x :=
  ⟨fun h ↦ by obtain ⟨w, hw, rfl⟩ := mem_regularizedOp_iff.mp h; simpa using hw,
    fun h ↦ mem_regularizedOp_iff.mpr ⟨u - ε • v x, h, sub_add_cancel u (ε • v x)⟩⟩

/-- Zero-set characterization $x \in \mathrm{zer}(F + \varepsilon v) \iff -\varepsilon v(x) \in
F(x)$. -/
theorem mem_zeroSet_regularizedOp_iff {H : Type*} [AddCommGroup H] [SMul ℝ H] {F : H → Set H}
    {v : H → H} {ε : ℝ} {x : H} :
    x ∈ zeroSet (regularizedOp F v ε) ↔ -(ε • v x) ∈ F x := by
  rw [mem_zeroSet_iff, mem_regularizedOp_iff_sub, zero_sub]

/-- If $(F, v)$ is pair monotone, then $(F + \varepsilon v, v)$ is $\varepsilon$-adaptively
strongly monotone for every $\varepsilon \in \mathbb{R}$. -/
theorem isAdaptivelyStronglyMonotoneWith_regularizedOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {F : H → Set H} {v : H → H} (hF : IsSetPairMonotone F (ofFun v))
    (ε : ℝ) : IsAdaptivelyStronglyMonotoneWith ε (regularizedOp F v ε) v := by
  rw [isAdaptivelyStronglyMonotoneWith_iff]
  rintro x y _ _ ha hb
  obtain ⟨a₀, ha₀, rfl⟩ := mem_regularizedOp_iff.mp ha
  obtain ⟨b₀, hb₀, rfl⟩ := mem_regularizedOp_iff.mp hb
  have hsub : a₀ + ε • v x - (b₀ + ε • v y) = (a₀ - b₀) + ε • (v x - v y) := by
    rw [smul_sub]; abel
  rw [hsub, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith [isSetPairMonotone_ofFun_right_iff.mp hF ha₀ hb₀]

/-- If $(F, v)$ is pair monotone and $\varepsilon > 0$, then $(F + \varepsilon v, v)$ is
adaptively strongly monotone. -/
theorem isAdaptivelyStronglyMonotone_regularizedOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {F : H → Set H} {v : H → H} (hF : IsSetPairMonotone F (ofFun v))
    {ε : ℝ} (hε : 0 < ε) : IsAdaptivelyStronglyMonotone (regularizedOp F v ε) v :=
  isAdaptivelyStronglyMonotone_iff.mpr
    ⟨ε, hε, isAdaptivelyStronglyMonotoneWith_regularizedOp hF ε⟩

end RegularizedOp

/-! ### Warped-Norm Estimate on Regularized Zeros and Minimum-Norm Quantity -/

section MinZeroNorm

/-- If $(F, v)$ is pair monotone, $x_1 \in \mathrm{zer}(F)$, $x_2 \in \mathrm{zer}(F +
\varepsilon v)$, and $\varepsilon > 0$, then $\|v(x_2)\|^2 \le \langle v(x_1), v(x_2) \rangle \le
\|v(x_1)\| \|v(x_2)\|$. -/
theorem norm_v_sq_le_inner_of_mem_zeroSet_regularizedOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {F : H → Set H} {v : H → H} (hF : IsSetPairMonotone F (ofFun v))
    {x₁ x₂ : H} {ε : ℝ} (hx₁ : x₁ ∈ zeroSet F) (hx₂ : x₂ ∈ zeroSet (regularizedOp F v ε))
    (hε : 0 < ε) : ‖v x₂‖ ^ 2 ≤ ⟪v x₁, v x₂⟫_ℝ ∧ ⟪v x₁, v x₂⟫_ℝ ≤ ‖v x₁‖ * ‖v x₂‖ := by
  have hmono := isSetPairMonotone_ofFun_right_iff.mp hF (mem_zeroSet_iff.mp hx₁)
    (mem_zeroSet_regularizedOp_iff.mp hx₂)
  rw [zero_sub, neg_neg, real_inner_smul_left] at hmono
  have hinner_nonneg : 0 ≤ ⟪v x₂, v x₁ - v x₂⟫_ℝ := nonneg_of_mul_nonneg_right hmono hε
  rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm] at hinner_nonneg
  exact ⟨by linarith, real_inner_le_norm (v x₁) (v x₂)⟩

/-- If $(F, v)$ is pair monotone, $x_1 \in \mathrm{zer}(F)$, and $x_2 \in \mathrm{zer}(F +
\varepsilon v)$ for some $\varepsilon > 0$, then $\|v(x_2)\| \le \|v(x_1)\|$. -/
theorem norm_v_le_of_mem_zeroSet_regularizedOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {F : H → Set H} {v : H → H} (hF : IsSetPairMonotone F (ofFun v))
    {x₁ x₂ : H} {ε : ℝ} (hx₁ : x₁ ∈ zeroSet F) (hx₂ : x₂ ∈ zeroSet (regularizedOp F v ε))
    (hε : 0 < ε) : ‖v x₂‖ ≤ ‖v x₁‖ := by
  obtain ⟨hsq, hcs⟩ := norm_v_sq_le_inner_of_mem_zeroSet_regularizedOp hF hx₁ hx₂ hε
  have hprod : ‖v x₂‖ * ‖v x₂‖ ≤ ‖v x₂‖ * ‖v x₁‖ := by linarith [sq (‖v x₂‖)]
  rcases eq_or_lt_of_le (norm_nonneg (v x₂)) with hzero | hpos
  · rw [← hzero]; exact norm_nonneg (v x₁)
  · exact le_of_mul_le_mul_left hprod hpos

/-- Minimal warped norm $a = \inf_{\tilde{x} \in \mathrm{zer}(F)} \|v(\tilde{x})\|$ over
$\mathrm{zer}(F)$, defined via `sInf` on the image set. -/
noncomputable def minZeroNorm {H : Type*} [NormedAddCommGroup H] (F : H → Set H) (v : H → H) :
    ℝ :=
  sInf ((fun z ↦ ‖v z‖) '' zeroSet F)

/-- Definitional unfolding of `minZeroNorm`. -/
theorem minZeroNorm_def {H : Type*} [NormedAddCommGroup H] (F : H → Set H) (v : H → H) :
    minZeroNorm F v = sInf ((fun z ↦ ‖v z‖) '' zeroSet F) := by
  rfl

/-- When $\mathrm{zer}(F)$ is nonempty, `minZeroNorm F v` is nonnegative. -/
theorem minZeroNorm_nonneg {H : Type*} [NormedAddCommGroup H] {F : H → Set H} {v : H → H}
    (hS : (zeroSet F).Nonempty) : 0 ≤ minZeroNorm F v := by
  rw [minZeroNorm_def]
  exact le_csInf (hS.image _) (by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg (v z))

/-- For every $z \in \mathrm{zer}(F)$, `minZeroNorm F v ≤ ‖v z‖`. -/
theorem minZeroNorm_le_of_mem {H : Type*} [NormedAddCommGroup H] {F : H → Set H} {v : H → H}
    {z : H} (hz : z ∈ zeroSet F) : minZeroNorm F v ≤ ‖v z‖ := by
  rw [minZeroNorm_def]
  exact csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact norm_nonneg (v w)⟩ ⟨z, hz, rfl⟩

/-- Greatest-lower-bound characterization of `minZeroNorm F v` when $\mathrm{zer}(F)$ is
nonempty. -/
theorem le_minZeroNorm_iff {H : Type*} [NormedAddCommGroup H] {F : H → Set H} {v : H → H}
    (hS : (zeroSet F).Nonempty) {b : ℝ} :
    b ≤ minZeroNorm F v ↔ ∀ z ∈ zeroSet F, b ≤ ‖v z‖ := by
  rw [minZeroNorm_def, le_csInf_iff ⟨0, by rintro _ ⟨w, _, rfl⟩; exact norm_nonneg (v w)⟩
    (hS.image _)]
  simp

/-- If $(F, v)$ is pair monotone, $\mathrm{zer}(F) \neq \varnothing$, and $x^* \in
\mathrm{zer}(F + \varepsilon v)$ with $\varepsilon > 0$, then $\|v(x^*)\| \le
\mathrm{minZeroNorm}(F, v)$. -/
theorem norm_v_le_minZeroNorm_of_mem_zeroSet_regularizedOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {F : H → Set H} {v : H → H} (hF : IsSetPairMonotone F (ofFun v))
    (hS : (zeroSet F).Nonempty) {xStar : H} {ε : ℝ}
    (hxStar : xStar ∈ zeroSet (regularizedOp F v ε)) (hε : 0 < ε) :
    ‖v xStar‖ ≤ minZeroNorm F v :=
  (le_minZeroNorm_iff hS).mpr fun _ hz ↦
    norm_v_le_of_mem_zeroSet_regularizedOp hF hz hxStar hε

end MinZeroNorm

/-! ### Inexact Generalized Proximal Point Algorithm (IGPPA) -/

section IGPPADef

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- A sequence $x : \mathbb{N} \to H$ with computational error sequence $y : \mathbb{N} \to H$ is
generated by the *Inexact Generalized Proximal Point Algorithm* **(IGPPA)** for operator $F$,
kernel $v$, and stepsize $\gamma$ if $x_{k+1} - y_{k+1} \in J_{\gamma F}^v(x_k)$ for all $k$. -/
def IsIGPPASeq (F : H → Set H) (v : H → H) (γ : ℝ) (x y : ℕ → H) : Prop :=
  ∀ k : ℕ, x (k + 1) - y (k + 1) ∈ setWarpedResolvent (opSmul γ F) v (x k)

/-- Definitional unfolding of `IsIGPPASeq`. -/
theorem isIGPPASeq_def (F : H → Set H) (v : H → H) (γ : ℝ) (x y : ℕ → H) :
    IsIGPPASeq F v γ x y =
      ∀ k : ℕ, x (k + 1) - y (k + 1) ∈ setWarpedResolvent (opSmul γ F) v (x k) := by
  rfl

@[simp, grind =]
theorem isIGPPASeq_iff {F : H → Set H} {v : H → H} {γ : ℝ} {x y : ℕ → H} :
    IsIGPPASeq F v γ x y ↔
      ∀ k : ℕ, x (k + 1) - y (k + 1) ∈ setWarpedResolvent (opSmul γ F) v (x k) :=
  Iff.rfl

/-- Pointwise Minkowski-sum characterization $x_{k+1} \in J_{\gamma F}^v(x_k) + \{y_{k+1}\}$ of
`IsIGPPASeq`. -/
theorem isIGPPASeq_iff_mem_add_singleton {F : H → Set H} {v : H → H} {γ : ℝ} {x y : ℕ → H} :
    IsIGPPASeq F v γ x y ↔
      ∀ k : ℕ, x (k + 1) ∈ setWarpedResolvent (opSmul γ F) v (x k) + ({y (k + 1)} : Set H) := by
  rw [isIGPPASeq_iff]
  refine forall_congr' fun k ↦ ?_
  rw [Set.mem_add]
  exact ⟨fun h ↦ ⟨x (k + 1) - y (k + 1), h, y (k + 1), rfl, sub_add_cancel _ _⟩,
    fun ⟨u, hu, _, rfl, heq⟩ ↦ by rwa [(eq_sub_of_add_eq heq).symm]⟩

/-- With zero error sequence $y = 0$, `IsIGPPASeq F v γ x 0` coincides with exact
`IsGPPASeq F v γ x`. -/
theorem isIGPPASeq_zero_iff {F : H → Set H} {v : H → H} {γ : ℝ} {x : ℕ → H} :
    IsIGPPASeq F v γ x 0 ↔ IsGPPASeq F v γ x := by
  simp [isIGPPASeq_iff, isGPPASeq_iff]

/-- Resolvent-inclusion form $v(x_{k+1} - y_{k+1}) - v(x_k) \in (-\gamma F)(x_{k+1} - y_{k+1})$
along an **(IGPPA)** sequence. -/
theorem IsIGPPASeq.sub_mem_neg_smul {F : H → Set H} {v : H → H} {γ : ℝ} {x y : ℕ → H}
    (hx : IsIGPPASeq F v γ x y) (k : ℕ) :
    v (x (k + 1) - y (k + 1)) - v (x k) ∈ opSmul (-γ) F (x (k + 1) - y (k + 1)) :=
  mem_setWarpedResolvent_opSmul_iff_neg.mp (isIGPPASeq_iff.mp hx k)

/-- Whenever $\mathrm{ran}(v) \subseteq \mathrm{ran}(\gamma F + v)$, for every initial point
$x_0 \in H$ and every error sequence $y : \mathbb{N} \to H$ there exists an **(IGPPA)** sequence
starting at $x_0$. -/
theorem exists_isIGPPASeq_of_range_subset {F : H → Set H} {v : H → H} {γ : ℝ}
    (hran : Set.range v ⊆ operatorRange (opAdd (opSmul γ F) (ofFun v)))
    (x₀ : H) (y : ℕ → H) :
    ∃ x : ℕ → H, x 0 = x₀ ∧ IsIGPPASeq F v γ x y := by
  classical
  have hne : ∀ z : H, (setWarpedResolvent (opSmul γ F) v z).Nonempty :=
    (nonempty_setWarpedResolvent_iff_range_subset (opSmul γ F) v).mpr hran
  let x : ℕ → H := fun k ↦ Nat.rec x₀ (fun j xj ↦ (hne xj).some + y (j + 1)) k
  refine ⟨x, rfl, isIGPPASeq_iff.mpr fun k ↦ ?_⟩
  change (hne (x k)).some + y (k + 1) - y (k + 1) ∈ setWarpedResolvent (opSmul γ F) v (x k)
  rw [add_sub_cancel_right]
  exact (hne (x k)).some_mem

end IGPPADef

/-! ### Stability and Convergence Analysis of (IGPPA) -/

section StabilityAnalysis

/-- Unperturbed resolvent step sequence $u_0 = x_0$ and $u_{k+1} = x_{k+1} - y_{k+1}$ associated
to an **(IGPPA)** trajectory $(x_k)$ with errors $(y_k)$. -/
def igppaStep {H : Type*} [Sub H] (x y : ℕ → H) : ℕ → H
  | 0 => x 0
  | k + 1 => x (k + 1) - y (k + 1)

/-- Definitional unfolding of `igppaStep`. -/
theorem igppaStep_def {H : Type*} [Sub H] (x y : ℕ → H) (k : ℕ) :
    igppaStep x y k = match k with | 0 => x 0 | j + 1 => x (j + 1) - y (j + 1) := by
  cases k <;> rfl

@[simp]
theorem igppaStep_zero {H : Type*} [Sub H] (x y : ℕ → H) : igppaStep x y 0 = x 0 := by
  rfl

@[simp]
theorem igppaStep_succ {H : Type*} [Sub H] (x y : ℕ → H) (k : ℕ) :
    igppaStep x y (k + 1) = x (k + 1) - y (k + 1) := by
  rfl

/-- Contraction factor $\kappa(\gamma, \varepsilon) = \frac{1}{\sqrt{1 + 2\gamma\varepsilon}}$
for $\varepsilon$-adaptively strongly monotone warped-resolvent steps. -/
noncomputable def igppaContractionRate (γ ε : ℝ) : ℝ :=
  1 / Real.sqrt (1 + 2 * γ * ε)

/-- Definitional unfolding of `igppaContractionRate`. -/
theorem igppaContractionRate_def (γ ε : ℝ) :
    igppaContractionRate γ ε = 1 / Real.sqrt (1 + 2 * γ * ε) := by
  rfl

/-- For $\gamma \ge 0$ and $\varepsilon \ge 0$, `igppaContractionRate γ ε` is positive. -/
theorem igppaContractionRate_pos {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 ≤ ε) :
    0 < igppaContractionRate γ ε := by
  rw [igppaContractionRate_def, one_div_pos]
  exact Real.sqrt_pos.mpr (by nlinarith)

/-- For $\gamma > 0$ and $\varepsilon > 0$, `igppaContractionRate γ ε < 1`. -/
theorem igppaContractionRate_lt_one {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    igppaContractionRate γ ε < 1 := by
  rw [igppaContractionRate_def, div_lt_one (Real.sqrt_pos.mpr (by nlinarith))]
  exact Real.lt_sqrt_of_sq_lt (by nlinarith)

private theorem igppaContractionRate_div_one_sub_eq {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    igppaContractionRate γ ε / (1 - igppaContractionRate γ ε) =
      (Real.sqrt (1 + 2 * γ * ε) + 1) / (2 * γ * ε) := by
  set s := Real.sqrt (1 + 2 * γ * ε)
  have hs_sq : s ^ 2 = 1 + 2 * γ * ε := Real.sq_sqrt (by nlinarith)
  have hs_gt : 1 < s := Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hs_pos : 0 < s := by linarith
  have hs_sub : s - 1 ≠ 0 := by linarith
  rw [igppaContractionRate_def]
  change (1 / s) / (1 - 1 / s) = (s + 1) / (2 * γ * ε)
  have h1 : (1 / s) / (1 - 1 / s) = 1 / (s - 1) := by field_simp [hs_pos.ne', hs_sub]
  rw [h1, div_eq_div_iff hs_sub (by positivity)]
  nlinarith

/-- Sharp ratio estimate $\frac{\kappa}{1 - \kappa} \le \frac{2}{\gamma\varepsilon}$ whenever
$\gamma > 0$, $\varepsilon > 0$, and $\gamma\varepsilon \le 4$. -/
theorem igppaContractionRate_div_one_sub_le {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (hγε : γ * ε ≤ 4) :
    igppaContractionRate γ ε / (1 - igppaContractionRate γ ε) ≤ 2 / (γ * ε) := by
  rw [igppaContractionRate_div_one_sub_eq hγ hε]
  have hs_le : Real.sqrt (1 + 2 * γ * ε) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  calc (Real.sqrt (1 + 2 * γ * ε) + 1) / (2 * γ * ε)
      ≤ 4 / (2 * γ * ε) := by gcongr; linarith
    _ = 2 / (γ * ε) := by field_simp [(mul_pos hγ hε).ne']; ring

/-- Strict ratio estimate $\frac{\kappa}{1 - \kappa} < \frac{2}{\gamma\varepsilon}$ whenever
$\gamma > 0$, $\varepsilon > 0$, and $\gamma\varepsilon < 4$. -/
theorem igppaContractionRate_div_one_sub_lt {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (hγε : γ * ε < 4) :
    igppaContractionRate γ ε / (1 - igppaContractionRate γ ε) < 2 / (γ * ε) := by
  rw [igppaContractionRate_div_one_sub_eq hγ hε]
  have hs_lt : Real.sqrt (1 + 2 * γ * ε) < 3 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  calc (Real.sqrt (1 + 2 * γ * ε) + 1) / (2 * γ * ε)
      < 4 / (2 * γ * ε) := by gcongr; linarith
    _ = 2 / (γ * ε) := by field_simp [(mul_pos hγ hε).ne']; ring

/-- Asymptotic residual radius $R(L, \gamma, a, \varepsilon) =
\frac{L\varepsilon^2 + 4L\varepsilon/\gamma}{\gamma} + \varepsilon\bigl(\frac{2L\varepsilon}
{\gamma} + a\bigr)$ appearing in the stability bound of **(IGPPA)**. -/
noncomputable def igppaAsymptoticRadius (L γ a ε : ℝ) : ℝ :=
  (L * ε ^ 2 + 4 * L * ε / γ) / γ + ε * (2 * L * ε / γ + a)

/-- Definitional unfolding of `igppaAsymptoticRadius`. -/
theorem igppaAsymptoticRadius_def (L γ a ε : ℝ) :
    igppaAsymptoticRadius L γ a ε =
      (L * ε ^ 2 + 4 * L * ε / γ) / γ + ε * (2 * L * ε / γ + a) := by
  rfl

/-- For $L \ge 0$, $\gamma > 0$, and $a \ge 0$, `igppaAsymptoticRadius L γ a` is a continuity
modulus on $[0, \infty)$. -/
theorem isContinuityModulus_igppaAsymptoticRadius {L γ a : ℝ} (hL : 0 ≤ L) (hγ : 0 < γ)
    (ha : 0 ≤ a) : IsContinuityModulus (igppaAsymptoticRadius L γ a) := by
  rw [isContinuityModulus_iff]
  refine ⟨fun ε₁ hε₁ ε₂ hε₂ hle ↦ ?_, by simp [igppaAsymptoticRadius_def], ?_⟩
  · rw [mem_Ici] at hε₁ hε₂
    rw [igppaAsymptoticRadius_def, igppaAsymptoticRadius_def]
    have hsq : ε₁ ^ 2 ≤ ε₂ ^ 2 := sq_le_sq' (by linarith) hle
    exact add_le_add (by gcongr) (mul_le_mul hle (by gcongr) (by positivity) hε₂)
  · have hcont : Continuous (igppaAsymptoticRadius L γ a) := by
      rw [funext (igppaAsymptoticRadius_def L γ a)]; fun_prop
    have ht := (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [igppaAsymptoticRadius_def] using ht

/-- Nonnegativity of `igppaAsymptoticRadius L γ a ε` for $L \ge 0$, $\gamma > 0$, $a \ge 0$,
and $\varepsilon \ge 0$. -/
theorem igppaAsymptoticRadius_nonneg {L γ a ε : ℝ} (hL : 0 ≤ L) (hγ : 0 < γ) (ha : 0 ≤ a)
    (hε : 0 ≤ ε) : 0 ≤ igppaAsymptoticRadius L γ a ε :=
  (isContinuityModulus_igppaAsymptoticRadius hL hγ ha).nonneg hε

/-- As $\varepsilon \to 0^+$, `igppaAsymptoticRadius L γ a ε` converges to $0$ when
$\gamma > 0$. -/
theorem tendsto_igppaAsymptoticRadius_zero {L γ a : ℝ} (hγ : 0 < γ) :
    Tendsto (igppaAsymptoticRadius L γ a) (𝓝[>] 0) (𝓝 0) := by
  have heq : igppaAsymptoticRadius L γ a =
      fun ε ↦ (L / γ + 2 * L / γ) * ε ^ 2 + (4 * L / γ ^ 2 + a) * ε := by
    funext ε; rw [igppaAsymptoticRadius_def]; field_simp [hγ.ne']; ring
  rw [heq]
  have hcont : Continuous (fun ε : ℝ ↦ (L / γ + 2 * L / γ) * ε ^ 2 + (4 * L / γ ^ 2 + a) * ε) :=
    by fun_prop
  simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem norm_v_sub_le_of_mem_setWarpedResolvent {G : H → Set H} {v : H → H} {γ ε : ℝ}
    (hG : IsAdaptivelyStronglyMonotoneWith ε G v) (hγ : 0 < γ) (hε : 0 ≤ ε)
    {z u xStar : H} (hu : u ∈ setWarpedResolvent (opSmul γ G) v z)
    (hxStar : xStar ∈ zeroSet G) :
    ‖v u - v xStar‖ ≤ igppaContractionRate γ ε * ‖v z - v xStar‖ := by
  have hadapt := isAdaptivelyStronglyMonotoneWith_iff.mp hG
    ((mem_setWarpedResolvent_opSmul_iff hγ.ne').mp hu) (mem_zeroSet_iff.mp hxStar)
  rw [sub_zero, real_inner_smul_left] at hadapt
  have hmul := mul_le_mul_of_nonneg_left hadapt hγ.le
  rw [← mul_assoc γ γ⁻¹, mul_inv_cancel₀ hγ.ne', one_mul] at hmul
  set a := v z - v xStar
  set b := v u - v xStar
  have hab : v z - v u = a - b := by simp [a, b]
  rw [hab, inner_sub_left, real_inner_self_eq_norm_sq] at hmul
  have hsq : (1 + 2 * γ * ε) * ‖b‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    nlinarith [norm_sub_sq_real a b, sq_nonneg ‖a - b‖]
  have hdenom : 0 < 1 + 2 * γ * ε := by nlinarith
  have hdiv : ‖b‖ ^ 2 ≤ (igppaContractionRate γ ε * ‖a‖) ^ 2 := by
    rw [igppaContractionRate_def, mul_pow, div_pow, one_pow, Real.sq_sqrt hdenom.le,
      one_div_mul_eq_div, le_div_iff₀ hdenom, mul_comm]
    exact hsq
  have hsqrt := Real.sqrt_le_sqrt hdiv
  rwa [Real.sqrt_sq (norm_nonneg b), Real.sqrt_sq
    (mul_nonneg (igppaContractionRate_pos hγ.le hε).le (norm_nonneg a))] at hsqrt

omit [InnerProductSpace ℝ H] in
private theorem norm_sub_igppaStep_le {x y : ℕ → H} {δ : ℝ} (hδ : 0 ≤ δ)
    (hy : ∀ k : ℕ, ‖y (k + 1)‖ ≤ δ) (k : ℕ) : ‖x k - igppaStep x y k‖ ≤ δ := by
  cases k with
  | zero => simp [hδ]
  | succ j => simpa [igppaStep_succ] using hy j

/-- One-step inexact contraction $\|v(u_{k+1}) - v(x^*)\| \le \kappa (L\delta + \|v(u_k) -
v(x^*)\|)$ along **(IGPPA)** applied to $F + \varepsilon v$. -/
theorem norm_v_igppaStep_succ_sub_le {F : H → Set H} {v : H → H} {L : ℝ≥0} {γ ε δ : ℝ}
    {x y : ℕ → H} {xStar : H} (hF : IsSetPairMonotone F (ofFun v)) (hv : LipschitzWith L v)
    (hγ : 0 < γ) (hε : 0 ≤ ε) (hx : IsIGPPASeq (regularizedOp F v ε) v γ x y) (hδ : 0 ≤ δ)
    (hy : ∀ k : ℕ, ‖y (k + 1)‖ ≤ δ) (hxStar : xStar ∈ zeroSet (regularizedOp F v ε))
    (k : ℕ) :
    ‖v (igppaStep x y (k + 1)) - v xStar‖ ≤
      igppaContractionRate γ ε * ((L : ℝ) * δ + ‖v (igppaStep x y k) - v xStar‖) := by
  have hstep := norm_v_sub_le_of_mem_setWarpedResolvent
    (isAdaptivelyStronglyMonotoneWith_regularizedOp hF ε) hγ hε (isIGPPASeq_iff.mp hx k) hxStar
  have hlip : ‖v (x k) - v (igppaStep x y k)‖ ≤ (L : ℝ) * δ := by
    have hd : ‖v (x k) - v (igppaStep x y k)‖ ≤ (L : ℝ) * ‖x k - igppaStep x y k‖ := by
      simpa only [dist_eq_norm] using hv.dist_le_mul (x k) (igppaStep x y k)
    exact hd.trans (mul_le_mul_of_nonneg_left (norm_sub_igppaStep_le hδ hy k) L.coe_nonneg)
  have htri : ‖v (x k) - v xStar‖ ≤ (L : ℝ) * δ + ‖v (igppaStep x y k) - v xStar‖ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (v (igppaStep x y k)) _).trans (by linarith)
  exact hstep.trans (mul_le_mul_of_nonneg_left htri (igppaContractionRate_pos hγ.le hε).le)

/-- Finite geometric-sum bound $\|v(u_{k+1}) - v(x^*)\| \le L\delta \sum_{i=0}^k \kappa^{i+1}
+ \kappa^{k+1} \|v(x_0) - v(x^*)\|$ along **(IGPPA)** applied to $F + \varepsilon v$. -/
theorem norm_v_igppaStep_succ_sub_le_sum {F : H → Set H} {v : H → H} {L : ℝ≥0} {γ ε δ : ℝ}
    {x y : ℕ → H} {xStar : H} (hF : IsSetPairMonotone F (ofFun v)) (hv : LipschitzWith L v)
    (hγ : 0 < γ) (hε : 0 ≤ ε) (hx : IsIGPPASeq (regularizedOp F v ε) v γ x y) (hδ : 0 ≤ δ)
    (hy : ∀ k : ℕ, ‖y (k + 1)‖ ≤ δ) (hxStar : xStar ∈ zeroSet (regularizedOp F v ε))
    (k : ℕ) :
    ‖v (igppaStep x y (k + 1)) - v xStar‖ ≤
      (L : ℝ) * δ * (∑ i ∈ Finset.range (k + 1), igppaContractionRate γ ε ^ (i + 1)) +
        igppaContractionRate γ ε ^ (k + 1) * ‖v (x 0) - v xStar‖ := by
  set κ := igppaContractionRate γ ε
  have hκ : 0 ≤ κ := (igppaContractionRate_pos hγ.le hε).le
  have hall : ∀ n : ℕ, ‖v (igppaStep x y n) - v xStar‖ ≤
      (L : ℝ) * δ * (∑ i ∈ Finset.range n, κ ^ (i + 1)) + κ ^ n * ‖v (x 0) - v xStar‖ := by
    intro n
    induction n with
    | zero => simp
    | succ m ihm =>
      have h1 := norm_v_igppaStep_succ_sub_le hF hv hγ hε hx hδ hy hxStar m
      have hsum : ∑ i ∈ Finset.range (m + 1), κ ^ (i + 1) =
          κ * (∑ i ∈ Finset.range m, κ ^ (i + 1)) + κ := by
        rw [Finset.sum_range_succ']
        have hmul : ∑ i ∈ Finset.range m, κ ^ (i + 1 + 1) =
            κ * ∑ i ∈ Finset.range m, κ ^ (i + 1) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ pow_succ' _ _
        rw [hmul, pow_one]
      calc ‖v (igppaStep x y (m + 1)) - v xStar‖
          ≤ κ * ((L : ℝ) * δ + ((L : ℝ) * δ * (∑ i ∈ Finset.range m, κ ^ (i + 1)) +
              κ ^ m * ‖v (x 0) - v xStar‖)) :=
            h1.trans (mul_le_mul_of_nonneg_left (by linarith) hκ)
        _ = (L : ℝ) * δ * (∑ i ∈ Finset.range (m + 1), κ ^ (i + 1)) +
              κ ^ (m + 1) * ‖v (x 0) - v xStar‖ := by rw [hsum, pow_succ']; ring
  exact hall (k + 1)

/-- Iterated geometric contraction $\|v(u_{k+1}) - v(x^*)\| \le \frac{L\delta\kappa}{1 - \kappa}
+ \kappa^{k+1} \|v(x_0) - v(x^*)\|$ along **(IGPPA)** applied to $F + \varepsilon v$. -/
theorem norm_v_igppaStep_succ_sub_le_div {F : H → Set H} {v : H → H} {L : ℝ≥0} {γ ε δ : ℝ}
    {x y : ℕ → H} {xStar : H} (hF : IsSetPairMonotone F (ofFun v)) (hv : LipschitzWith L v)
    (hγ : 0 < γ) (hε : 0 < ε) (hx : IsIGPPASeq (regularizedOp F v ε) v γ x y) (hδ : 0 ≤ δ)
    (hy : ∀ k : ℕ, ‖y (k + 1)‖ ≤ δ) (hxStar : xStar ∈ zeroSet (regularizedOp F v ε))
    (k : ℕ) :
    ‖v (igppaStep x y (k + 1)) - v xStar‖ ≤
      (L : ℝ) * δ * igppaContractionRate γ ε / (1 - igppaContractionRate γ ε) +
        igppaContractionRate γ ε ^ (k + 1) * ‖v (x 0) - v xStar‖ := by
  set κ := igppaContractionRate γ ε
  have hκ : 0 ≤ κ := (igppaContractionRate_pos hγ.le hε.le).le
  have hsub : 0 < 1 - κ := sub_pos.mpr (igppaContractionRate_lt_one hγ hε)
  have hgeom : ∀ n : ℕ, ∑ i ∈ Finset.range n, κ ^ (i + 1) ≤ κ / (1 - κ) := by
    intro n
    induction n with
    | zero => simp [div_nonneg hκ hsub.le]
    | succ m ihm =>
      rw [Finset.sum_range_succ']
      have hmul : ∑ i ∈ Finset.range m, κ ^ (i + 1 + 1) =
          κ * ∑ i ∈ Finset.range m, κ ^ (i + 1) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ pow_succ' _ _
      rw [hmul, pow_one]
      calc κ * (∑ i ∈ Finset.range m, κ ^ (i + 1)) + κ
          ≤ κ * (κ / (1 - κ)) + κ := by gcongr
        _ = κ / (1 - κ) := by field_simp [hsub.ne']; ring
  have h1 := norm_v_igppaStep_succ_sub_le_sum hF hv hγ hε.le hx hδ hy hxStar k
  have h2 := mul_le_mul_of_nonneg_left (hgeom (k + 1)) (mul_nonneg L.coe_nonneg hδ)
  linarith [show (L : ℝ) * δ * (κ / (1 - κ)) = (L : ℝ) * δ * κ / (1 - κ) by ring]

/-- Simplified bound $\|v(u_{k+1}) - v(x^*)\| \le \frac{2L\delta}{\gamma\varepsilon} +
\kappa^{k+1} \|v(x_0) - v(x^*)\|$ when $\gamma\varepsilon \le 4$. -/
theorem norm_v_igppaStep_succ_sub_le_two_mul {F : H → Set H} {v : H → H} {L : ℝ≥0}
    {γ ε δ : ℝ} {x y : ℕ → H} {xStar : H} (hF : IsSetPairMonotone F (ofFun v))
    (hv : LipschitzWith L v) (hγ : 0 < γ) (hε : 0 < ε) (hγε : γ * ε ≤ 4)
    (hx : IsIGPPASeq (regularizedOp F v ε) v γ x y) (hδ : 0 ≤ δ)
    (hy : ∀ k : ℕ, ‖y (k + 1)‖ ≤ δ) (hxStar : xStar ∈ zeroSet (regularizedOp F v ε))
    (k : ℕ) :
    ‖v (igppaStep x y (k + 1)) - v xStar‖ ≤
      2 * (L : ℝ) * δ / (γ * ε) +
        igppaContractionRate γ ε ^ (k + 1) * ‖v (x 0) - v xStar‖ := by
  have h1 := norm_v_igppaStep_succ_sub_le_div hF hv hγ hε hx hδ hy hxStar k
  have hmul := mul_le_mul_of_nonneg_left (igppaContractionRate_div_one_sub_le hγ hε hγε)
    (mul_nonneg L.coe_nonneg hδ)
  linarith [show (L : ℝ) * δ * igppaContractionRate γ ε / (1 - igppaContractionRate γ ε) =
      (L : ℝ) * δ * (igppaContractionRate γ ε / (1 - igppaContractionRate γ ε)) by ring,
    show (L : ℝ) * δ * (2 / (γ * ε)) = 2 * (L : ℝ) * δ / (γ * ε) by ring]

private theorem eventually_norm_v_igppaStep_succ_sub_le {F : H → Set H} {v : H → H} {L : ℝ≥0}
    {γ ε : ℝ} {x y : ℕ → H} {xStar : H} (hF : IsSetPairMonotone F (ofFun v))
    (hv : LipschitzWith L v) (hγ : 0 < γ) (hε : 0 < ε) (hγε : γ * ε < 4)
    (hx : IsIGPPASeq (regularizedOp F v ε) v γ x y) (hy : ∀ k : ℕ, ‖y (k + 1)‖ ≤ ε ^ 2)
    (hxStar : xStar ∈ zeroSet (regularizedOp F v ε)) :
    ∀ᶠ k in atTop, ‖v (igppaStep x y (k + 1)) - v xStar‖ ≤ 2 * (L : ℝ) * ε / γ := by
  rcases eq_or_lt_of_le L.coe_nonneg with hL0 | hL_pos
  · refine Filter.Eventually.of_forall fun k ↦ ?_
    have hv_zero : ‖v (igppaStep x y (k + 1)) - v xStar‖ ≤ 0 := by
      have hd := hv.dist_le_mul (igppaStep x y (k + 1)) xStar
      rw [dist_eq_norm, ← hL0, zero_mul] at hd; exact hd
    exact hv_zero.trans (by simp [← hL0])
  · set κ := igppaContractionRate γ ε
    have hκ_nonneg : 0 ≤ κ := (igppaContractionRate_pos hγ.le hε.le).le
    have hκ_lt : κ < 1 := igppaContractionRate_lt_one hγ hε
    have hstrict : (L : ℝ) * ε ^ 2 * κ / (1 - κ) < 2 * (L : ℝ) * ε / γ := by
      have hmul := mul_lt_mul_of_pos_left (igppaContractionRate_div_one_sub_lt hγ hε hγε)
        (by positivity : 0 < (L : ℝ) * ε ^ 2)
      have hrhs : (L : ℝ) * ε ^ 2 * (2 / (γ * ε)) = 2 * (L : ℝ) * ε / γ := by
        field_simp [hγ.ne', hε.ne']
      linarith [show (L : ℝ) * ε ^ 2 * κ / (1 - κ) = (L : ℝ) * ε ^ 2 * (κ / (1 - κ)) by ring]
    have htend : Tendsto (fun k : ℕ ↦
        (L : ℝ) * ε ^ 2 * κ / (1 - κ) + κ ^ (k + 1) * ‖v (x 0) - v xStar‖)
        atTop (𝓝 ((L : ℝ) * ε ^ 2 * κ / (1 - κ))) := by
      have hpow : Tendsto (fun k : ℕ ↦ κ ^ (k + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hκ_nonneg hκ_lt).comp (tendsto_add_atTop_nat 1)
      simpa using tendsto_const_nhds.add (hpow.mul_const ‖v (x 0) - v xStar‖)
    filter_upwards [(tendsto_order.mp htend).2 _ hstrict] with k hk
    exact (norm_v_igppaStep_succ_sub_le_div hF hv hγ hε hx (sq_nonneg ε) hy hxStar k).trans hk.le

/-- Eventual distance estimate $d(x_k, \mathrm{zer}(F)) \le \varepsilon^2 +
\rho(R(L, \gamma, a, \varepsilon))$ for **(IGPPA)** applied to $F + \varepsilon v$ when
$\varepsilon > 0$, $\gamma\varepsilon < 4$, and $R(L, \gamma, a, \varepsilon) \le \sigma$. -/
theorem eventually_infDist_zeroSet_le_of_isIGPPASeq {F : H → Set H} {v : H → H} {L : ℝ≥0}
    {γ ε σ : ℝ} {ρ : ℝ → ℝ} {x y : ℕ → H} (hF : IsSetPairMonotone F (ofFun v))
    (hv : LipschitzWith L v) (hS : (zeroSet F).Nonempty)
    (hReg : (zeroSet (regularizedOp F v ε)).Nonempty) (hγ : 0 < γ) (hε : 0 < ε)
    (hγε : γ * ε < 4) (hR : IsRContinuousAtWith (opInv F) 0 σ ρ)
    (hσ : igppaAsymptoticRadius (L : ℝ) γ (minZeroNorm F v) ε ≤ σ)
    (hx : IsIGPPASeq (regularizedOp F v ε) v γ x y) (hy : ∀ k : ℕ, ‖y (k + 1)‖ ≤ ε ^ 2) :
    ∀ᶠ k in atTop,
      Metric.infDist (x k) (zeroSet F) ≤
        ε ^ 2 + ρ (igppaAsymptoticRadius (L : ℝ) γ (minZeroNorm F v) ε) := by
  obtain ⟨xStar, hxStar⟩ := hReg
  have ha_bound := norm_v_le_minZeroNorm_of_mem_zeroSet_regularizedOp hF hS hxStar hε
  have hev_succ := eventually_norm_v_igppaStep_succ_sub_le hF hv hγ hε hγε hx hy hxStar
  have hev_curr : ∀ᶠ k in atTop, ‖v (igppaStep x y k) - v xStar‖ ≤ 2 * (L : ℝ) * ε / γ := by
    rw [eventually_atTop] at hev_succ ⊢
    obtain ⟨N, hN⟩ := hev_succ
    refine ⟨N + 1, fun k hk ↦ ?_⟩
    have hm := hN (k - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at hm
  have hev_step : ∀ᶠ k in atTop,
      Metric.infDist (x (k + 1)) (zeroSet F) ≤
        ε ^ 2 + ρ (igppaAsymptoticRadius (L : ℝ) γ (minZeroNorm F v) ε) := by
    filter_upwards [hev_succ, hev_curr] with k hk_succ hk_curr
    have hxk_sub : ‖v (x k) - v xStar‖ ≤ (L : ℝ) * ε ^ 2 + 2 * (L : ℝ) * ε / γ := by
      have hlip : ‖v (x k) - v (igppaStep x y k)‖ ≤ (L : ℝ) * ε ^ 2 := by
        have hd := hv.dist_le_mul (x k) (igppaStep x y k)
        rw [dist_eq_norm, dist_eq_norm] at hd
        exact hd.trans (mul_le_mul_of_nonneg_left (norm_sub_igppaStep_le (sq_nonneg ε) hy k)
          L.coe_nonneg)
      exact (norm_sub_le_norm_sub_add_norm_sub _ (v (igppaStep x y k)) _).trans (by linarith)
    set u₁ := igppaStep x y (k + 1)
    have hk_u₁ : ‖v u₁ - v xStar‖ ≤ 2 * (L : ℝ) * ε / γ := hk_succ
    have hdiff : ‖v u₁ - v (x k)‖ ≤ (L : ℝ) * ε ^ 2 + 4 * (L : ℝ) * ε / γ := by
      have htri := norm_sub_le_norm_sub_add_norm_sub (v u₁) (v xStar) (v (x k))
      rw [norm_sub_rev (v xStar)] at htri
      linarith [show 2 * (L : ℝ) * ε / γ + 2 * (L : ℝ) * ε / γ = 4 * (L : ℝ) * ε / γ by ring]
    have hvu₁ : ‖v u₁‖ ≤ 2 * (L : ℝ) * ε / γ + minZeroNorm F v := by
      calc ‖v u₁‖ = ‖(v u₁ - v xStar) + v xStar‖ := by rw [sub_add_cancel]
        _ ≤ ‖v u₁ - v xStar‖ + ‖v xStar‖ := norm_add_le _ _
        _ ≤ 2 * (L : ℝ) * ε / γ + minZeroNorm F v := add_le_add hk_u₁ ha_bound
    set w := -(γ⁻¹ • (v u₁ - v (x k))) - ε • v u₁
    have hw_mem : u₁ ∈ opInv F w := by
      rw [mem_opInv_iff]
      have hres : γ⁻¹ • (v (x k) - v u₁) ∈ regularizedOp F v ε u₁ :=
        (mem_setWarpedResolvent_opSmul_iff hγ.ne').mp (isIGPPASeq_iff.mp hx k)
      have hneg : -(γ⁻¹ • (v u₁ - v (x k))) = γ⁻¹ • (v (x k) - v u₁) := by
        rw [← smul_neg, neg_sub]
      rw [← hneg] at hres
      exact mem_regularizedOp_iff_sub.mp hres
    have hw_norm : ‖w‖ ≤ igppaAsymptoticRadius (L : ℝ) γ (minZeroNorm F v) ε := by
      calc ‖w‖ ≤ ‖-(γ⁻¹ • (v u₁ - v (x k)))‖ + ‖ε • v u₁‖ := norm_sub_le _ _
        _ = ‖v u₁ - v (x k)‖ / γ + ε * ‖v u₁‖ := by
          rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ.le),
            Real.norm_of_nonneg hε.le, inv_mul_eq_div]
        _ ≤ igppaAsymptoticRadius (L : ℝ) γ (minZeroNorm F v) ε := by
          rw [igppaAsymptoticRadius_def]
          exact add_le_add (by gcongr) (mul_le_mul_of_nonneg_left hvu₁ hε.le)
    have hd1 := hR.infDist_le (by simpa using hw_norm.trans hσ) hw_mem
    change Metric.infDist u₁ (zeroSet F) ≤ ρ ‖w - 0‖ at hd1
    rw [sub_zero] at hd1
    have hinf_u₁ := hd1.trans ((isContinuityModulus_of_isRContinuousAtWith hR).monotoneOn
      (norm_nonneg w) ((norm_nonneg w).trans hw_norm) hw_norm)
    have hdist_xu : dist (x (k + 1)) u₁ ≤ ε ^ 2 := by
      simpa [u₁, igppaStep_succ, dist_eq_norm] using hy k
    exact Metric.infDist_le_infDist_add_dist.trans (by linarith)
  rw [eventually_atTop] at hev_step ⊢
  obtain ⟨N, hN⟩ := hev_step
  refine ⟨N + 1, fun k hk ↦ ?_⟩
  have hm := hN (k - 1) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at hm

/-- Asymptotic stability estimate for **(IGPPA)** applied to $\widetilde{F} = F + \varepsilon v$
with nondiminishing error bound $\|y_{k+1}\| \le \varepsilon^2$: the distance sequence
$d(x_k, \mathrm{zer}(F))$ is cobounded and bounded along `atTop`, has nonnegative `limsup`, and
satisfies $\limsup_{k \to \infty} d(x_k, \mathrm{zer}(F)) \le \varepsilon^2 +
\rho\bigl(\frac{L\varepsilon^2 + 4L\varepsilon/\gamma}{\gamma} +
\varepsilon(\frac{2L\varepsilon}{\gamma} + a)\bigr)$. -/
theorem limsup_infDist_zeroSet_le_of_isIGPPASeq {F : H → Set H} {v : H → H} {L : ℝ≥0}
    {γ ε σ : ℝ} {ρ : ℝ → ℝ} {x y : ℕ → H} (hF : IsSetPairMonotone F (ofFun v))
    (hv : LipschitzWith L v) (hS : (zeroSet F).Nonempty)
    (hReg : (zeroSet (regularizedOp F v ε)).Nonempty) (hγ : 0 < γ) (hε : 0 < ε)
    (hγε : γ * ε < 4) (hR : IsRContinuousAtWith (opInv F) 0 σ ρ)
    (hσ : igppaAsymptoticRadius (L : ℝ) γ (minZeroNorm F v) ε ≤ σ)
    (hx : IsIGPPASeq (regularizedOp F v ε) v γ x y) (hy : ∀ k : ℕ, ‖y (k + 1)‖ ≤ ε ^ 2) :
    IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ Metric.infDist (x k) (zeroSet F)) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦ Metric.infDist (x k) (zeroSet F)) ∧
      0 ≤ Filter.limsup (fun k ↦ Metric.infDist (x k) (zeroSet F)) atTop ∧
      Filter.limsup (fun k ↦ Metric.infDist (x k) (zeroSet F)) atTop ≤
        ε ^ 2 + ρ (((L : ℝ) * ε ^ 2 + 4 * (L : ℝ) * ε / γ) / γ +
          ε * (2 * (L : ℝ) * ε / γ + minZeroNorm F v)) := by
  set B := ε ^ 2 + ρ (((L : ℝ) * ε ^ 2 + 4 * (L : ℝ) * ε / γ) / γ +
    ε * (2 * (L : ℝ) * ε / γ + minZeroNorm F v))
  have hev : ∀ᶠ k in atTop, Metric.infDist (x k) (zeroSet F) ≤ B := by
    simpa only [igppaAsymptoticRadius_def] using
      eventually_infDist_zeroSet_le_of_isIGPPASeq hF hv hS hReg hγ hε hγε hR hσ hx hy
  have hnonneg : ∀ k : ℕ, 0 ≤ Metric.infDist (x k) (zeroSet F) := fun _ ↦ Metric.infDist_nonneg
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ Metric.infDist (x k) (zeroSet F)) :=
    isCoboundedUnder_le_of_le atTop hnonneg
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ Metric.infDist (x k) (zeroSet F)) :=
    ⟨B, eventually_map.mpr hev⟩
  exact ⟨hcobdd, hbdd,
    le_limsup_of_frequently_le (Filter.Eventually.of_forall hnonneg).frequently hbdd,
    limsup_le_of_le hcobdd hev⟩

/-- Global $R$-continuity specialization of `limsup_infDist_zeroSet_le_of_isIGPPASeq`. -/
theorem limsup_infDist_zeroSet_le_of_isIGPPASeq_of_globallyRContinuousAt {F : H → Set H}
    {v : H → H} {L : ℝ≥0} {γ ε : ℝ} {x y : ℕ → H} (hF : IsSetPairMonotone F (ofFun v))
    (hv : LipschitzWith L v) (hS : (zeroSet F).Nonempty)
    (hReg : (zeroSet (regularizedOp F v ε)).Nonempty) (hγ : 0 < γ) (hε : 0 < ε)
    (hγε : γ * ε < 4) (hR : IsGloballyRContinuousAt (opInv F) 0)
    (hx : IsIGPPASeq (regularizedOp F v ε) v γ x y) (hy : ∀ k : ℕ, ‖y (k + 1)‖ ≤ ε ^ 2) :
    ∃ ρ : ℝ → ℝ, IsContinuityModulus ρ ∧
      IsGloballyRContinuousAtWith (opInv F) 0 ρ ∧
      Filter.limsup (fun k ↦ Metric.infDist (x k) (zeroSet F)) atTop ≤
        ε ^ 2 + ρ (((L : ℝ) * ε ^ 2 + 4 * (L : ℝ) * ε / γ) / γ +
          ε * (2 * (L : ℝ) * ε / γ + minZeroNorm F v)) := by
  obtain ⟨hdom, ρ, hmono, h0, hlim, hbound⟩ := isGloballyRContinuousAt_iff.mp hR
  have hRglob : IsGloballyRContinuousAtWith (opInv F) 0 ρ := ⟨hdom, hmono, h0, hlim, hbound⟩
  have hrad_nonneg : 0 ≤ igppaAsymptoticRadius (L : ℝ) γ (minZeroNorm F v) ε :=
    igppaAsymptoticRadius_nonneg L.coe_nonneg hγ (minZeroNorm_nonneg (v := v) hS) hε.le
  have hRloc := hRglob.isRContinuousAtWith
    (σ := igppaAsymptoticRadius (L : ℝ) γ (minZeroNorm F v) ε + 1) (by linarith)
  exact ⟨ρ, isContinuityModulus_of_isGloballyRContinuousAtWith hRglob, hRglob,
    (limsup_infDist_zeroSet_le_of_isIGPPASeq hF hv hS hReg hγ hε hγε hRloc
      (le_add_of_nonneg_right zero_le_one) hx hy).2.2.2⟩

/-- Filter-eventual form of `limsup_infDist_zeroSet_le_of_isIGPPASeq` for $\varepsilon > 0$
sufficiently small (`∀ᶠ ε in 𝓝[>] 0`), requiring no manual smallness bounds on $\varepsilon$. -/
theorem eventually_nhdsGT_limsup_infDist_zeroSet_le_of_isIGPPASeq {F : H → Set H} {v : H → H}
    {L : ℝ≥0} {γ σ : ℝ} {ρ : ℝ → ℝ} (hF : IsSetPairMonotone F (ofFun v))
    (hv : LipschitzWith L v) (hS : (zeroSet F).Nonempty) (hγ : 0 < γ)
    (hR : IsRContinuousAtWith (opInv F) 0 σ ρ) {x y : ℝ → ℕ → H}
    (hruns : ∀ᶠ ε in 𝓝[>] 0, (zeroSet (regularizedOp F v ε)).Nonempty ∧
      IsIGPPASeq (regularizedOp F v ε) v γ (x ε) (y ε) ∧ ∀ k : ℕ, ‖y ε (k + 1)‖ ≤ ε ^ 2) :
    ∀ᶠ ε in 𝓝[>] 0,
      0 ≤ Filter.limsup (fun k ↦ Metric.infDist (x ε k) (zeroSet F)) atTop ∧
      Filter.limsup (fun k ↦ Metric.infDist (x ε k) (zeroSet F)) atTop ≤
        ε ^ 2 + ρ (((L : ℝ) * ε ^ 2 + 4 * (L : ℝ) * ε / γ) / γ +
          ε * (2 * (L : ℝ) * ε / γ + minZeroNorm F v)) := by
  have hmod_rad : IsContinuityModulus (igppaAsymptoticRadius (L : ℝ) γ (minZeroNorm F v)) :=
    isContinuityModulus_igppaAsymptoticRadius L.coe_nonneg hγ (minZeroNorm_nonneg hS)
  have hγε_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), γ * ε < 4 := by
    have hcont : Continuous (fun ε : ℝ ↦ γ * ε) := by fun_prop
    have ht : Tendsto (fun ε : ℝ ↦ γ * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    exact (tendsto_order.mp ht).2 4 (by norm_num)
  have hσ_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      igppaAsymptoticRadius (L : ℝ) γ (minZeroNorm F v) ε ≤ σ :=
    ((tendsto_order.mp hmod_rad.tendsto_nhdsGT).2 σ hR.2.1).mono fun _ h ↦ h.le
  filter_upwards [self_mem_nhdsWithin, hγε_ev, hσ_ev, hruns] with ε hε hγε hσ ⟨hReg, hx, hy⟩
  have hmain := limsup_infDist_zeroSet_le_of_isIGPPASeq hF hv hS hReg hγ hε hγε hR hσ hx hy
  exact ⟨hmain.2.2.1, hmain.2.2.2⟩

/-- As $\varepsilon \to 0^+$ with nondiminishing error tolerance $\|y_\varepsilon(k+1)\| \le
\varepsilon^2$, the asymptotic distance $\limsup_{k \to \infty} d(x_\varepsilon(k),
\mathrm{zer}(F))$ converges to $0$. -/
theorem tendsto_limsup_infDist_zeroSet_of_igppa {F : H → Set H} {v : H → H} {L : ℝ≥0} {γ : ℝ}
    (hF : IsSetPairMonotone F (ofFun v)) (hv : LipschitzWith L v) (hS : (zeroSet F).Nonempty)
    (hγ : 0 < γ) (hR : IsRContinuousAt (opInv F) 0) {x y : ℝ → ℕ → H}
    (hruns : ∀ᶠ ε in 𝓝[>] 0, (zeroSet (regularizedOp F v ε)).Nonempty ∧
      IsIGPPASeq (regularizedOp F v ε) v γ (x ε) (y ε) ∧ ∀ k : ℕ, ‖y ε (k + 1)‖ ≤ ε ^ 2) :
    Tendsto (fun ε ↦ Filter.limsup (fun k ↦ Metric.infDist (x ε k) (zeroSet F)) atTop)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨σ, ρ, hRwith⟩ := isRContinuousAt_iff_exists_with.mp hR
  have hcomp_mod : IsContinuityModulus
      (fun ε ↦ ρ (igppaAsymptoticRadius (L : ℝ) γ (minZeroNorm F v) ε)) :=
    isContinuityModulus_comp (isContinuityModulus_of_isRContinuousAtWith hRwith)
      (isContinuityModulus_igppaAsymptoticRadius L.coe_nonneg hγ (minZeroNorm_nonneg hS))
  have hbounds :=
    eventually_nhdsGT_limsup_infDist_zeroSet_le_of_isIGPPASeq hF hv hS hγ hRwith hruns
  have hsq_tend : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hupper_tend : Tendsto
      (fun ε : ℝ ↦ ε ^ 2 + ρ (igppaAsymptoticRadius (L : ℝ) γ (minZeroNorm F v) ε))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using hsq_tend.add hcomp_mod.tendsto_nhdsGT
  rw [Metric.tendsto_nhds]
  intro r hr
  filter_upwards [hbounds, (tendsto_order.mp hupper_tend).2 r hr] with ε ⟨h0, hle⟩ hlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  rw [← igppaAsymptoticRadius_def] at hle
  exact hle.trans_lt hlt

end StabilityAnalysis

/-! ### Nonexpansive Kernel Rescaling Reduction -/

section KernelRescaling

/-- Rescaling an $L$-Lipschitz kernel $v$ with $L > 0$ to $\widetilde{v} = L^{-1} v$ yields a
nonexpansive ($1$-Lipschitz) map while preserving pair monotonicity of $(F, \widetilde{v})$. -/
theorem lipschitzWith_one_and_isSetPairMonotone_inv_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {F : H → Set H} {v : H → H} {L : ℝ≥0}
    (hF : IsSetPairMonotone F (ofFun v)) (hv : LipschitzWith L v) (hL : 0 < L) :
    LipschitzWith 1 (fun x ↦ (L : ℝ)⁻¹ • v x) ∧
      IsSetPairMonotone F (ofFun fun x ↦ (L : ℝ)⁻¹ • v x) := by
  have hL_real : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
  refine ⟨LipschitzWith.of_dist_le_mul fun x y ↦ ?_, ?_⟩
  · simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hL_real.le)]
    have hdist : ‖v x - v y‖ ≤ (L : ℝ) * ‖x - y‖ := by
      simpa only [dist_eq_norm] using hv.dist_le_mul x y
    calc (L : ℝ)⁻¹ * ‖v x - v y‖ ≤ (L : ℝ)⁻¹ * ((L : ℝ) * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hL_real.le)
      _ = ‖x - y‖ := inv_mul_cancel_left₀ hL_real.ne' _
  · rw [← opSmul_ofFun]
    exact hF.opSmul_right (inv_nonneg.mpr hL_real.le)

end KernelRescaling

/-! ### Joint Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityWitness

private noncomputable def witnessOp :
    EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
  ofFun fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 3 * x 0 else -x 1)

private noncomputable def witnessKernel (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 0 else -(3 * x 1))

private noncomputable def witnessError (ε : ℝ) (_ : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then ε ^ 2 else 0)

private noncomputable def witnessSeq (ε : ℝ) : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 (fun _ ↦ 1)
  | k + 1 =>
    WithLp.toLp 2 (fun i : Fin 2 ↦
      if i = 0 then witnessSeq ε k 0 / (4 + ε)
      else 3 * witnessSeq ε k 1 / (4 + 3 * ε)) + witnessError ε (k + 1)

/-- Joint non-vacuity of the **(IGPPA)** stability and convergence theorems on
`EuclideanSpace ℝ (Fin 2)`: there exist a genuinely non-monotone operator $F$, a $3$-Lipschitz
kernel $v$ making $(F, v)$ pair monotone with $F^{-1}$ globally $R$-continuous at $0$, and a
family of **(IGPPA)** trajectories with nonzero constant nonsummable errors
$\|y_\varepsilon(k+1)\| = \varepsilon^2$ satisfying all hypotheses and conclusions of both
stability theorems simultaneously. -/
theorem exists_nonmonotone_nonsummable_igppa_witness :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x y : ℝ → ℕ → EuclideanSpace ℝ (Fin 2)),
      ¬ IsSetMonotone F ∧
      IsSetPairMonotone F (ofFun v) ∧
      LipschitzWith 3 v ∧
      (zeroSet F).Nonempty ∧
      IsGloballyRContinuousAt (opInv F) 0 ∧
      IsRContinuousAt (opInv F) 0 ∧
      (∀ ε : ℝ, 0 < ε →
        (zeroSet (regularizedOp F v ε)).Nonempty ∧
        IsIGPPASeq (regularizedOp F v ε) v 1 (x ε) (y ε) ∧
        (∀ k : ℕ, ‖y ε (k + 1)‖ = ε ^ 2) ∧
        ¬ Summable (fun k : ℕ ↦ ‖y ε (k + 1)‖)) ∧
      Filter.limsup (fun k ↦ Metric.infDist (x (1 / 2) k) (zeroSet F)) atTop ≤
        (1 / 2 : ℝ) ^ 2 +
          ((3 * (1 / 2 : ℝ) ^ 2 + 4 * 3 * (1 / 2 : ℝ) / 1) / 1 +
            (1 / 2 : ℝ) * (2 * 3 * (1 / 2 : ℝ) / 1 + minZeroNorm F v)) ∧
      Tendsto (fun ε ↦ Filter.limsup (fun k ↦ Metric.infDist (x ε k) (zeroSet F)) atTop)
        (𝓝[>] 0) (𝓝 0) := by
  have hpair : IsSetPairMonotone witnessOp (ofFun witnessKernel) :=
    isSetPairMonotone_planarReflect_witness
  have hnot_mono : ¬ IsSetMonotone witnessOp := not_isSetMonotone_planarReflect_witness
  have hlip : LipschitzWith 3 witnessKernel := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
    have hsq : ‖witnessKernel p - witnessKernel q‖ ^ 2 ≤ (3 * ‖p - q‖) ^ 2 := by
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, witnessKernel]
      norm_num; nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg (by norm_num) (norm_nonneg _))] at hs
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ zeroSet witnessOp := by
    rw [mem_zeroSet_iff, witnessOp, mem_ofFun_iff]; ext i; fin_cases i <;> simp
  have hS : (zeroSet witnessOp).Nonempty := ⟨0, h0_mem⟩
  have hmod1 : IsContinuityModulus (fun r ↦ 1 * r) := isContinuityModulus_linear zero_le_one
  have hRglobWith : IsGloballyRContinuousAtWith (opInv witnessOp) 0 (fun r ↦ 1 * r) := by
    rw [isGloballyRContinuousAtWith_iff]
    refine ⟨⟨0, mem_opInv_iff.mpr h0_mem⟩, hmod1.monotoneOn, hmod1.map_zero,
      hmod1.tendsto_nhdsGT, fun w z hz ↦ ?_⟩
    rw [mem_opInv_iff, witnessOp, mem_ofFun_iff] at hz
    have hz0 : z 0 = w 0 / 3 := by
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hz; simp at h0; linarith
    have hz1 : z 1 = -w 1 := by
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hz; simp at h1; linarith
    refine ⟨0, mem_opInv_iff.mpr h0_mem, ?_⟩
    rw [sub_zero, sub_zero, one_mul]
    have hsq : ‖z‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hz0, hz1]
      nlinarith [sq_nonneg (w 0)]
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg z), Real.sqrt_sq (norm_nonneg w)] at hs
  have hRglob : IsGloballyRContinuousAt (opInv witnessOp) 0 :=
    hRglobWith.isGloballyRContinuousAt
  have hR : IsRContinuousAt (opInv witnessOp) 0 := hRglob.isRContinuousAt
  have hfam : ∀ ε : ℝ, 0 < ε →
      (zeroSet (regularizedOp witnessOp witnessKernel ε)).Nonempty ∧
      IsIGPPASeq (regularizedOp witnessOp witnessKernel ε) witnessKernel 1
        (witnessSeq ε) (witnessError ε) ∧
      (∀ k : ℕ, ‖witnessError ε (k + 1)‖ = ε ^ 2) ∧
      ¬ Summable (fun k : ℕ ↦ ‖witnessError ε (k + 1)‖) := by
    intro ε hε
    have hreg0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
        zeroSet (regularizedOp witnessOp witnessKernel ε) := by
      rw [mem_zeroSet_regularizedOp_iff, witnessOp, mem_ofFun_iff]
      ext i; fin_cases i <;> simp [witnessKernel]
    have hseq : IsIGPPASeq (regularizedOp witnessOp witnessKernel ε) witnessKernel 1
        (witnessSeq ε) (witnessError ε) := by
      rw [isIGPPASeq_iff]; intro k
      rw [mem_setWarpedResolvent_opSmul_iff one_ne_zero, inv_one, one_smul,
        mem_regularizedOp_iff_sub, witnessOp, mem_ofFun_iff]
      set u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then witnessSeq ε k 0 / (4 + ε) else 3 * witnessSeq ε k 1 / (4 + 3 * ε)
      have hstep : witnessSeq ε (k + 1) - witnessError ε (k + 1) = u :=
        add_sub_cancel_right _ _
      rw [hstep]
      ext i; fin_cases i
      · change witnessKernel (witnessSeq ε k) 0 - witnessKernel u 0 - ε * witnessKernel u 0 =
            3 * u 0
        simp only [u, witnessKernel, WithLp.ofLp_toLp, ↓reduceIte]
        have hd : (4 + ε : ℝ) ≠ 0 := by linarith
        field_simp [hd]; ring
      · change witnessKernel (witnessSeq ε k) 1 - witnessKernel u 1 - ε * witnessKernel u 1 =
            -u 1
        simp only [u, witnessKernel, WithLp.ofLp_toLp, Fin.isValue, one_ne_zero, ↓reduceIte]
        have hd : (4 + 3 * ε : ℝ) ≠ 0 := by linarith
        field_simp [hd]; ring
    have hnorm : ∀ k : ℕ, ‖witnessError ε (k + 1)‖ = ε ^ 2 := by
      intro k
      have hsq : ‖witnessError ε (k + 1)‖ ^ 2 = (ε ^ 2) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [witnessError]
      have hs := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (sq_nonneg ε)] at hs
    have hnot_sum : ¬ Summable (fun k : ℕ ↦ ‖witnessError ε (k + 1)‖) := by
      intro hsum
      have ht0 := hsum.tendsto_atTop_zero
      rw [funext hnorm] at ht0
      linarith [tendsto_nhds_unique ht0 tendsto_const_nhds, sq_pos_of_pos hε]
    exact ⟨⟨0, hreg0⟩, hseq, hnorm, hnot_sum⟩
  obtain ⟨hRegHalf, hseqHalf, hnormHalf, _⟩ := hfam (1 / 2) (by norm_num)
  set rHalf := igppaAsymptoticRadius ((3 : ℝ≥0) : ℝ) 1
    (minZeroNorm witnessOp witnessKernel) (1 / 2)
  have hrHalf_pos : 0 < rHalf + 1 := by
    linarith [igppaAsymptoticRadius_nonneg (3 : ℝ≥0).coe_nonneg zero_lt_one
      (minZeroNorm_nonneg (v := witnessKernel) hS) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hlimHalf := (limsup_infDist_zeroSet_le_of_isIGPPASeq hpair hlip hS hRegHalf zero_lt_one
    (by norm_num) (by norm_num) (hRglobWith.isRContinuousAtWith hrHalf_pos)
    (le_add_of_nonneg_right zero_le_one) hseqHalf (fun k ↦ (hnormHalf k).le)).2.2.2
  simp only [NNReal.coe_ofNat, one_mul] at hlimHalf
  have htend := tendsto_limsup_infDist_zeroSet_of_igppa hpair hlip hS zero_lt_one hR
    (by filter_upwards [self_mem_nhdsWithin] with ε hε
        obtain ⟨h1, h2, h3, _⟩ := hfam ε hε
        exact ⟨h1, h2, fun k ↦ (h3 k).le⟩)
  exact ⟨witnessOp, witnessKernel, witnessSeq, witnessError, hnot_mono, hpair, hlip, hS,
    hRglob, hR, hfam, hlimHalf, htend⟩

end NonVacuityWitness

end Papers.arxiv_2608_01584

end
