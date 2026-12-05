module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ceren Özden, Arran Fernandez,
   "Unique axiomatisation of fractional integral operators on the real line",
   arXiv:2608.00021 (v1), https://arxiv.org/abs/2608.00021. Original paper copyright (c) 2026
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Analysis.Distribution.CausalConvolution.Topology
public import Papers.arxiv_2608_00021.Preliminaries

import PaperLib.Analysis.Distribution.CausalConvolution.StepDensity
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Unique Axiomatisation of Fractional Integral Operators in $\mathcal{D}'_+(\mathbb{R})$

This module formalizes Section 6 of *Unique axiomatisation of fractional integral operators on
the real line* by Ceren Özden and Arran Fernandez (`arXiv:2608.00021v1`), proving existence and
uniqueness of the Riemann–Liouville fractional integral family $\{I^\alpha_{-\infty}\}_{\alpha > 0}$
on Schwartz's convolution algebra $\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$ of left-supported
distributions (`Distribution.LeftSupported`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.00021».rlDistKernel`, `Papers.«arxiv-2608.00021».rlDistOp`: the distributional
  Riemann–Liouville kernel $h_\alpha \in \mathcal{D}'_+(\mathbb{R}, \mathbb{C})$ and continuous
  convolution operator $I^\alpha_{-\infty} f = f * h_\alpha$.
- `Papers.«arxiv-2608.00021».rlDistOp_comp`, `Papers.«arxiv-2608.00021».rlDistOp_shift_comm`,
  `Papers.«arxiv-2608.00021».continuousOn_rlDistOp`: semigroup, translation-commutation, and
  operator-topology continuity properties of `rlDistOp`.
- `Papers.«arxiv-2608.00021».ofLocallyIntegrable_indicator_Ioo_mul`: convolution identity with an
  interval indicator $\mathbf{1}_{(\alpha, b)}$ as a difference of shifted primitives.
- `Papers.«arxiv-2608.00021».commute_mul_of_commute_shift_of_commute_rlDistKernel_one`:
  distributional commutativity with all convolution operators $R_g$ from commutation with shifts
  and $I^1_{-\infty}$.
- `Papers.«arxiv-2608.00021».exists_root_of_pow_eq_rlDistKernel`,
  `Papers.«arxiv-2608.00021».exists_root_of_pow_eq_rlDistOp_one`: characterization of $m$-th roots
  of $h_\alpha$ and $I^1_{-\infty}$ up to complex $m$-th roots of unity.
- `Papers.«arxiv-2608.00021».rlDistOp_weak_positivity`,
  `Papers.«arxiv-2608.00021».unique_fractional_integral_leftSupported`,
  `Papers.«arxiv-2608.00021».rlDistOp_satisfies_distrib_axioms`: existence and uniqueness
  characterization of $\{I^\alpha_{-\infty}\}_{\alpha > 0}$ on $\mathcal{D}'_+(\mathbb{R})$.

## Source correspondence

- `arXiv:2608.00021v1`, Section 6 (`\label{Sec:distrib}`, `\label{Thm:D'}`): `rlDistKernel`,
  `rlDistOp`, `commute_mul_of_commute_shift_of_commute_rlDistKernel_one`,
  `exists_root_of_pow_eq_rlDistKernel`, `exists_root_of_pow_eq_rlDistOp_one`,
  `unique_fractional_integral_leftSupported`, `rlDistOp_satisfies_distrib_axioms`.

## Formalization notes

- See `README.md#formalization-notes` (Erratum 3 on Section 6 and `\label{Thm:D'}`:
  $L^1_{\mathrm{loc}}(\mathbb{R}) \not\subseteq \mathcal{D}'_+(\mathbb{R})$, strict positivity
  a.e. fails for left-supported $f$, and axiom `(iii)` requires nonnegative test functions
  $\varphi \ge 0$; explicit counterexamples are in `ErrataCounterexamples.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00021

open Distribution Filter Function MeasureTheory Set TopologicalSpace
open scoped ComplexOrder ContDiff Convolution Distributions ENNReal NNReal Pointwise Topology

/-! ### Riemann–Liouville Distributional Kernel and Operator -/

/-- Almost-everywhere vanishing of `rlKernel α` on $(-\infty, 0)$. -/
theorem rlKernel_ae_eq_zero_Iio (α : ℝ) :
    rlKernel α =ᵐ[volume.restrict (Iio (0 : ℝ))] 0 := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Iio]
  exact Eventually.of_forall fun _ hx ↦ rlKernel_of_nonpos (mem_Iio.mp hx).le

/-- The Riemann–Liouville fractional integral kernel
$h_\alpha(x) = x_+^{\alpha - 1} / \Gamma(\alpha)$ ($\alpha > 0$) viewed as a regular
left-supported distribution in $\mathcal{D}'_+(\mathbb{R})$. -/
@[expose] def rlDistKernel (α : ℝ) (hα : 0 < α) : LeftSupported :=
  LeftSupported.ofLocallyIntegrable (rlKernel α) (locallyIntegrable_rlKernel hα)
    ⟨0, rlKernel_ae_eq_zero_Iio α⟩

/-- Definitional unfolding of `rlDistKernel`. -/
theorem rlDistKernel_def (α : ℝ) (hα : 0 < α) :
    rlDistKernel α hα =
      LeftSupported.ofLocallyIntegrable (rlKernel α) (locallyIntegrable_rlKernel hα)
        ⟨0, rlKernel_ae_eq_zero_Iio α⟩ :=
  rfl

@[simp, grind =]
theorem rlDistKernel_apply (α : ℝ) (hα : 0 < α) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    rlDistKernel α hα φ = ∫ x, (φ x : ℂ) * rlKernel α x :=
  LeftSupported.ofLocallyIntegrable_apply _ _ _ φ

/-- The Riemann–Liouville fractional integral operator $I^\alpha_{-\infty} f = f * h_\alpha$ on
$\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$ for $\alpha > 0$. -/
@[expose] def rlDistOp (α : ℝ) (hα : 0 < α) : LeftSupported →L[ℂ] LeftSupported :=
  LeftSupported.convRightCLM (rlDistKernel α hα)

/-- Definitional unfolding of `rlDistOp`. -/
theorem rlDistOp_def (α : ℝ) (hα : 0 < α) :
    rlDistOp α hα = LeftSupported.convRightCLM (rlDistKernel α hα) :=
  rfl

@[simp, grind =]
theorem rlDistOp_apply (α : ℝ) (hα : 0 < α) (f : LeftSupported) :
    rlDistOp α hα f = f * rlDistKernel α hα :=
  LeftSupported.convRightCLM_apply (rlDistKernel α hα) f

/-- Convolution semigroup law $h_\alpha * h_\beta = h_{\alpha + \beta}$ in
$\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$ for $\alpha, \beta > 0$. -/
theorem rlDistKernel_mul_rlDistKernel {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    rlDistKernel α hα * rlDistKernel β hβ = rlDistKernel (α + β) (add_pos hα hβ) := by
  have hconv := LeftSupported.ofLocallyIntegrable_convolution
    (locallyIntegrable_rlKernel hα) (locallyIntegrable_rlKernel hβ)
    (rlKernel_ae_eq_zero_Iio α) (rlKernel_ae_eq_zero_Iio β)
  rw [rlDistKernel_def α hα, rlDistKernel_def β hβ, ← hconv]
  exact LeftSupported.ofLocallyIntegrable_congr_ae
    (EventuallyEq.of_eq (rlKernel_fourierConv hα hβ))

/-- Positive integer powers of `rlDistKernel`: $h_\beta^{k + 1} = h_{(k + 1)\beta}$. -/
theorem rlDistKernel_pow_succ (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    (rlDistKernel β hβ) ^ (k + 1) =
      rlDistKernel (((k + 1 : ℕ) : ℝ) * β) (by positivity) := by
  induction k with
  | zero => simp only [zero_add, Nat.cast_one, one_mul, pow_one]
  | succ k ih =>
    rw [pow_succ, ih, rlDistKernel_mul_rlDistKernel]
    congr 1; push_cast; ring

/-- The Heaviside kernel $h_1$ is nonzero in $\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$. -/
theorem rlDistKernel_one_ne_zero : rlDistKernel 1 zero_lt_one ≠ 0 := by
  intro h0
  rw [rlDistKernel_def, LeftSupported.ofLocallyIntegrable_eq_zero_iff] at h0
  have h1 : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), (1 : ℂ) = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae h0] with x hx hx0
    rw [rlKernel_one, indicator_of_mem (mem_Ioi.mpr hx.1)] at hx0
    simp at hx0
  have hmeas : volume (Ioo (0 : ℝ) 1) ≠ 0 := by rw [Real.volume_Ioo]; norm_num
  have hex := ae_iff.mp h1
  rw [show {x : ℝ | ¬((1 : ℂ) = 0)} = univ from by ext; simp, Measure.restrict_apply_univ] at hex
  exact hmeas hex

/-- Operator semigroup law
$I^\alpha_{-\infty} \circ I^\beta_{-\infty} = I^{\alpha + \beta}_{-\infty}$ on
$\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$ for $\alpha, \beta > 0$. -/
theorem rlDistOp_comp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    rlDistOp α hα ∘L rlDistOp β hβ = rlDistOp (α + β) (add_pos hα hβ) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, rlDistOp_apply]
  rw [mul_assoc, mul_comm (rlDistKernel β hβ) (rlDistKernel α hα), rlDistKernel_mul_rlDistKernel]

/-- Positive integer powers of `rlDistOp`:
$(I^\beta_{-\infty})^{k + 1} = I^{(k + 1)\beta}_{-\infty}$. -/
theorem rlDistOp_pow_succ (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    (rlDistOp β hβ) ^ (k + 1) =
      rlDistOp (((k + 1 : ℕ) : ℝ) * β) (by positivity) := by
  induction k with
  | zero => simp only [zero_add, Nat.cast_one, one_mul, pow_one]
  | succ k ih =>
    rw [pow_succ', ih]
    change rlDistOp β hβ ∘L rlDistOp (((k + 1 : ℕ) : ℝ) * β) _ = _
    rw [rlDistOp_comp]
    congr 1; push_cast; ring

/-- Shift commutation $I^\alpha_{-\infty} \circ S_\tau = S_\tau \circ I^\alpha_{-\infty}$ on
$\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$ for all $\alpha > 0$ and $\tau \in \mathbb{R}$. -/
theorem rlDistOp_shift_comm {α : ℝ} (hα : 0 < α) (τ : ℝ) :
    rlDistOp α hα ∘L LeftSupported.shiftCLM τ = LeftSupported.shiftCLM τ ∘L rlDistOp α hα := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, rlDistOp_apply, LeftSupported.shiftCLM_apply]
  exact (LeftSupported.shift_mul τ f (rlDistKernel α hα)).symm

/-- Continuity of $\alpha \mapsto I^\alpha_{-\infty}$ on $(0, \infty)$ into the bounded-convergence
operator topology of $\mathcal{L}(\mathcal{D}'_+(\mathbb{R}, \mathbb{C}))$. -/
theorem continuousOn_rlDistOp :
    ContinuousOn (fun α : ℝ ↦ if hα : 0 < α then rlDistOp α hα else 0) (Ioi 0) := by
  intro α₀ hα₀
  have hα₀_pos : 0 < α₀ := mem_Ioi.mp hα₀
  let g : ℝ → ℝ → ℂ := fun α ↦ if hα : 0 < α then rlKernel α else 0
  have hg_loc : ∀ α : ℝ, LocallyIntegrable (g α) volume := fun α ↦ by
    dsimp [g]
    split_ifs with hα <;> [exact locallyIntegrable_rlKernel hα; exact locallyIntegrable_zero]
  have hg_ae : ∀ α : ℝ, g α =ᵐ[volume.restrict (Iio (0 : ℝ))] 0 := fun α ↦ by
    dsimp [g]
    split_ifs with hα <;> [exact rlKernel_ae_eq_zero_Iio α; exact EventuallyEq.rfl]
  have hlim : Tendsto
      (fun α ↦ LeftSupported.convRightCLM
        (LeftSupported.ofLocallyIntegrable (g α) (hg_loc α) ⟨0, hg_ae α⟩))
      (𝓝 α₀)
      (𝓝 (LeftSupported.convRightCLM
        (LeftSupported.ofLocallyIntegrable (g α₀) (hg_loc α₀) ⟨0, hg_ae α₀⟩))) := by
    refine LeftSupported.tendsto_convRightCLM_ofLocallyIntegrable_of_tendsto_l1
      hg_loc (hg_loc α₀) hg_ae (hg_ae α₀) fun R hR ↦ ?_
    have hev : (fun α : ℝ ↦ ∫ x in Icc 0 R, ‖g α x - g α₀ x‖) =ᶠ[𝓝 α₀]
        fun α : ℝ ↦ ∫ x in Icc 0 R, ‖rlKernel α x - rlKernel α₀ x‖ := by
      filter_upwards [Ioi_mem_nhds hα₀_pos] with α hα
      have hα' : 0 < α := mem_Ioi.mp hα
      dsimp [g]; split_ifs; rfl
    exact (tendsto_integral_norm_rlKernel_sub hR hα₀_pos).congr' hev.symm
  have hev_op : (fun α : ℝ ↦ LeftSupported.convRightCLM
      (LeftSupported.ofLocallyIntegrable (g α) (hg_loc α) ⟨0, hg_ae α⟩)) =ᶠ[𝓝 α₀]
      fun α : ℝ ↦ if hα : 0 < α then rlDistOp α hα else 0 := by
    filter_upwards [Ioi_mem_nhds hα₀_pos] with α hα
    have hpos : 0 < α := mem_Ioi.mp hα
    dsimp [g]; split_ifs; rfl
  rw [show LeftSupported.convRightCLM
      (LeftSupported.ofLocallyIntegrable (g α₀) (hg_loc α₀) ⟨0, hg_ae α₀⟩) =
      if hα : 0 < α₀ then rlDistOp α₀ hα else 0 by dsimp [g]; split_ifs; rfl] at hlim
  have hcontAt : ContinuousAt (fun α : ℝ ↦ if hα : 0 < α then rlDistOp α hα else 0) α₀ :=
    hlim.congr' hev_op
  exact hcontAt.continuousWithinAt

/-! ### Step-Function Convolution Identity and Distributional Commutativity -/

private theorem indicator_Ioo_ae_eq_rlKernel_sub {α b : ℝ} (hab : α < b) :
    (Ioo α b).indicator (1 : ℝ → ℂ) =ᵐ[volume]
      (fun x ↦ rlKernel 1 (x - α)) - (fun x ↦ rlKernel 1 (x - b)) := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with x hxb_ne
  simp only [Pi.sub_apply, rlKernel_one]
  by_cases hαx : α < x
  · by_cases hxb : x < b
    · rw [indicator_of_mem (mem_Ioo.mpr ⟨hαx, hxb⟩), indicator_of_mem (sub_pos.mpr hαx),
        indicator_of_notMem (not_lt.mpr (sub_nonpos.mpr hxb.le))]
      simp
    · rw [indicator_of_notMem fun h ↦ hxb (mem_Ioo.mp h).2, indicator_of_mem (sub_pos.mpr hαx),
        indicator_of_mem (sub_pos.mpr (lt_of_le_of_ne (not_lt.mp hxb) (Ne.symm hxb_ne)))]
      simp
  · rw [indicator_of_notMem fun h ↦ hαx (mem_Ioo.mp h).1,
      indicator_of_notMem (not_lt.mpr (sub_nonpos.mpr (not_lt.mp hαx))),
      indicator_of_notMem (not_lt.mpr (sub_nonpos.mpr ((not_lt.mp hαx).trans hab.le)))]
    simp

/-- An open-interval indicator distribution $\mathbf{1}_{(\alpha, b)}$ ($\alpha < b$) equals the
difference of shifted Heaviside kernels $S_\alpha h_1 - S_b h_1$. -/
theorem ofLocallyIntegrable_indicator_Ioo_eq_shift_sub {α b : ℝ} (hab : α < b)
    (hf : LocallyIntegrable ((Ioo α b).indicator (1 : ℝ → ℂ)) volume)
    (ha : ∃ a : ℝ, ((Ioo α b).indicator (1 : ℝ → ℂ)) =ᵐ[volume.restrict (Iio a)] 0) :
    LeftSupported.ofLocallyIntegrable ((Ioo α b).indicator 1) hf ha =
      LeftSupported.shift α (rlDistKernel 1 zero_lt_one) -
        LeftSupported.shift b (rlDistKernel 1 zero_lt_one) := by
  have hsub_ae : ∃ a : ℝ,
      ((fun x ↦ rlKernel 1 (x - α)) - (fun x ↦ rlKernel 1 (x - b))) =ᵐ[volume.restrict (Iio a)]
        0 := by
    refine ⟨min α b, ae_restrict_of_forall_mem measurableSet_Iio fun x hx ↦ ?_⟩
    simp [rlKernel_of_nonpos (by linarith [min_le_left α b, mem_Iio.mp hx] : x - α ≤ 0),
      rlKernel_of_nonpos (by linarith [min_le_right α b, mem_Iio.mp hx] : x - b ≤ 0)]
  rw [rlDistKernel_def, LeftSupported.shift_ofLocallyIntegrable,
    LeftSupported.shift_ofLocallyIntegrable,
    ← LeftSupported.ofLocallyIntegrable_sub _ _ _ _ hsub_ae]
  exact LeftSupported.ofLocallyIntegrable_congr_ae (indicator_Ioo_ae_eq_rlKernel_sub hab)

/-- Step-function convolution identity in $\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$: for
$\alpha < b$, $\mathbf{1}_{(\alpha, b)} * f = S_\alpha(h_1 * f) - S_b(h_1 * f)$. -/
theorem ofLocallyIntegrable_indicator_Ioo_mul {α b : ℝ} (hab : α < b)
    (hf : LocallyIntegrable ((Ioo α b).indicator (1 : ℝ → ℂ)) volume)
    (ha : ∃ a : ℝ, ((Ioo α b).indicator (1 : ℝ → ℂ)) =ᵐ[volume.restrict (Iio a)] 0)
    (f : LeftSupported) :
    LeftSupported.ofLocallyIntegrable ((Ioo α b).indicator 1) hf ha * f =
      LeftSupported.shift α (rlDistKernel 1 zero_lt_one * f) -
        LeftSupported.shift b (rlDistKernel 1 zero_lt_one * f) := by
  rw [ofLocallyIntegrable_indicator_Ioo_eq_shift_sub hab hf ha, sub_mul,
    LeftSupported.shift_mul, LeftSupported.shift_mul]

private theorem commute_ofLocallyIntegrable_step_mul
    {T : LeftSupported →L[ℂ] LeftSupported}
    (hshift : ∀ τ : ℝ, T ∘L LeftSupported.shiftCLM τ = LeftSupported.shiftCLM τ ∘L T)
    (hI1 : ∀ f : LeftSupported,
      T (f * rlDistKernel 1 zero_lt_one) = T f * rlDistKernel 1 zero_lt_one)
    {s : ℝ → ℂ} (hs : IsFiniteStepFunction s)
    (ha : ∃ a : ℝ, s =ᵐ[volume.restrict (Iio a)] 0) (f : LeftSupported) :
    T (LeftSupported.ofLocallyIntegrable s hs.locallyIntegrable ha * f) =
      LeftSupported.ofLocallyIntegrable s hs.locallyIntegrable ha * T f := by
  have hshift_apply : ∀ (τ : ℝ) (u : LeftSupported),
      T (LeftSupported.shift τ u) = LeftSupported.shift τ (T u) := fun τ u ↦ by
    simpa only [ContinuousLinearMap.comp_apply, LeftSupported.shiftCLM_apply] using
      DFunLike.congr_fun (hshift τ) u
  have hmain : ∀ (u : ℝ → ℂ) (hu : u ∈ Submodule.span ℂ
      {v : ℝ → ℂ | ∃ α β : ℝ, α < β ∧ v = (Ioo α β).indicator 1})
      (hau : ∃ a : ℝ, u =ᵐ[volume.restrict (Iio a)] 0),
      T (LeftSupported.ofLocallyIntegrable u
          ((isFiniteStepFunction_iff u).mpr hu).locallyIntegrable hau * f) =
        LeftSupported.ofLocallyIntegrable u
          ((isFiniteStepFunction_iff u).mpr hu).locallyIntegrable hau * T f := by
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro v ⟨α, β, hαβ, rfl⟩ hav
      rw [ofLocallyIntegrable_indicator_Ioo_mul hαβ _ hav f,
        ofLocallyIntegrable_indicator_Ioo_mul hαβ _ hav (T f),
        map_sub, hshift_apply, hshift_apply,
        mul_comm (rlDistKernel 1 zero_lt_one) f, hI1 f,
        mul_comm (T f) (rlDistKernel 1 zero_lt_one)]
    · intro ha0
      have h0 : LeftSupported.ofLocallyIntegrable (0 : ℝ → ℂ)
          ((isFiniteStepFunction_iff 0).mpr (Submodule.zero_mem _)).locallyIntegrable ha0 = 0 :=
        (LeftSupported.ofLocallyIntegrable_eq_zero_iff _ _ _).mpr EventuallyEq.rfl
      simp [h0]
    · rintro u v hu hv ihu ihv hauv
      have hus := (isFiniteStepFunction_iff u).mpr hu
      have hvs := (isFiniteStepFunction_iff v).mpr hv
      obtain ⟨au, hau⟩ := hus.exists_eq_zero_of_lt
      obtain ⟨av, hav⟩ := hvs.exists_eq_zero_of_lt
      have hau' : ∃ a : ℝ, u =ᵐ[volume.restrict (Iio a)] 0 :=
        ⟨au, ae_restrict_of_forall_mem measurableSet_Iio hau⟩
      have hav' : ∃ a : ℝ, v =ᵐ[volume.restrict (Iio a)] 0 :=
        ⟨av, ae_restrict_of_forall_mem measurableSet_Iio hav⟩
      rw [LeftSupported.ofLocallyIntegrable_add
        hus.locallyIntegrable hvs.locallyIntegrable hau' hav' hauv,
        add_mul, map_add, ihu hau', ihv hav', add_mul]
    · rintro c u hu ihu hacu
      have hus := (isFiniteStepFunction_iff u).mpr hu
      obtain ⟨au, hau⟩ := hus.exists_eq_zero_of_lt
      have hau' : ∃ a : ℝ, u =ᵐ[volume.restrict (Iio a)] 0 :=
        ⟨au, ae_restrict_of_forall_mem measurableSet_Iio hau⟩
      rw [LeftSupported.ofLocallyIntegrable_smul c hus.locallyIntegrable hau' hacu,
        smul_mul_assoc, map_smul, ihu hau', smul_mul_assoc]
  exact hmain s ((isFiniteStepFunction_iff s).mp hs) ha

/-- Distributional commutativity lemma (analogue of `Thm:commutingRg` in Section 6): if a
continuous linear operator $T : \mathcal{D}'_+(\mathbb{R}) \to \mathcal{D}'_+(\mathbb{R})$
commutes with every shift $S_\tau$ and with $I^1_{-\infty} f = f * h_1$, then $T(g * f) = g * Tf$
for all $g, f \in \mathcal{D}'_+(\mathbb{R})$. -/
theorem commute_mul_of_commute_shift_of_commute_rlDistKernel_one
    {T : LeftSupported →L[ℂ] LeftSupported}
    (hshift : ∀ τ : ℝ, T ∘L LeftSupported.shiftCLM τ = LeftSupported.shiftCLM τ ∘L T)
    (hI1 : ∀ f : LeftSupported,
      T (f * rlDistKernel 1 zero_lt_one) = T f * rlDistKernel 1 zero_lt_one)
    (g f : LeftSupported) : T (g * f) = g * T f := by
  obtain ⟨a, s, hs, hsupp, htend⟩ := LeftSupported.exists_seq_isFiniteStepFunction_tendsto g
  let gSeq : ℕ → LeftSupported := fun n ↦
    LeftSupported.ofLocallyIntegrable (s n) (hs n).locallyIntegrable
      ⟨a, ae_restrict_of_forall_mem measurableSet_Iio fun x hx ↦ hsupp n x hx⟩
  have hlim_lhs : Tendsto (fun n ↦ T (gSeq n * f)) atTop (𝓝 (T (g * f))) := by
    have h0 := ((LeftSupported.convRightCLM f).continuous.tendsto g).comp htend
    have h1 : Tendsto (fun n ↦ gSeq n * f) atTop (𝓝 (g * f)) := by
      simpa only [gSeq, Function.comp_def, LeftSupported.convRightCLM_apply] using h0
    exact (T.continuous.tendsto (g * f)).comp h1
  have hlim_rhs : Tendsto (fun n ↦ gSeq n * T f) atTop (𝓝 (g * T f)) := by
    have h0 := ((LeftSupported.convRightCLM (T f)).continuous.tendsto g).comp htend
    simpa only [gSeq, Function.comp_def, LeftSupported.convRightCLM_apply] using h0
  have heq : (fun n ↦ T (gSeq n * f)) = fun n ↦ gSeq n * T f :=
    funext fun n ↦ commute_ofLocallyIntegrable_step_mul hshift hI1 (hs n) _ f
  rw [heq] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-! ### Distributional $m$-th Root Lemmas -/

private theorem exists_root_of_pow_eq_pow_isDomain {R : Type*} [CommRing R] [IsDomain R]
    [Algebra ℂ R] {m : ℕ} (hm : 1 ≤ m) {g h : R} (hpow : g ^ m = h ^ m) :
    ∃ η : ℂ, η ^ m = 1 ∧ g = η • h := by
  have hm0 : m ≠ 0 := by omega
  by_cases hh : h = 0
  · subst hh
    exact ⟨1, one_pow m, by simp [eq_zero_of_pow_eq_zero (hpow.trans (zero_pow hm0))]⟩
  · let K := FractionRing R
    let x : K := algebraMap R K g / algebraMap R K h
    have hhK : algebraMap R K h ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors (algebraMap R K) (IsFractionRing.injective R K)
        (mem_nonZeroDivisors_iff_ne_zero.mpr hh)
    have hmap_pow : ∀ u : R, algebraMap R K (u ^ m) = (algebraMap R K u) ^ m :=
      fun u ↦ map_pow (algebraMap R K) u m
    have hxm : x ^ m = 1 := by
      dsimp [x]
      rw [div_pow, ← hmap_pow g, ← hmap_pow h, hpow,
        div_self (by rw [hmap_pow h]; exact pow_ne_zero m hhK)]
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
    have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm0
    have hroot : ∀ k ∈ Finset.range m,
        (Polynomial.X ^ m - 1 : Polynomial ℂ).IsRoot (ζ ^ k) := fun k _ ↦ by
      rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, ← pow_mul, mul_comm k m, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
    have hdvd : (∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C (ζ ^ k))) ∣
        (Polynomial.X ^ m - 1 : Polynomial ℂ) := by
      have hinj : Set.InjOn (fun k : ℕ ↦ ζ ^ k) (Finset.range m) := fun i hi j hj hij ↦
        hζ.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
      have hprod_eq := Finset.prod_image (f := fun z : ℂ ↦ Polynomial.X - Polynomial.C z) hinj
      obtain ⟨S, hS_eq⟩ : ∃ S : Finset ℂ, (Finset.range m).image (fun k : ℕ ↦ ζ ^ k) = S := ⟨_, rfl⟩
      rw [hS_eq] at hprod_eq; rw [← hprod_eq]
      have hS : ∀ z ∈ S, (Polynomial.X ^ m - 1 : Polynomial ℂ).IsRoot z := by
        rintro z hz; rw [← hS_eq] at hz
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz; exact hroot k hk
      clear hprod_eq hinj hroot hS_eq
      generalize (Polynomial.X ^ m - 1 : Polynomial ℂ) = P0 at hS ⊢
      induction S using Finset.induction_on generalizing P0 with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha]
        obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr (hS a (Finset.mem_insert_self a S))
        rw [hQ]
        refine mul_dvd_mul_left _ (ih (P0 := Q) fun z hz ↦ ?_)
        have hza : P0.IsRoot z := hS z (Finset.mem_insert_of_mem hz)
        rw [Polynomial.IsRoot, hQ, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C] at hza
        exact (mul_eq_zero.mp hza).resolve_left (sub_ne_zero.mpr fun hza_eq ↦ ha (hza_eq ▸ hz))
    obtain ⟨Q, hQ⟩ := hdvd
    have hP_monic : (∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C (ζ ^ k))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hQ_monic : Q.Monic := Polynomial.Monic.of_mul_monic_left hP_monic
      (hQ ▸ Polynomial.monic_X_pow_sub_C 1 hm0)
    have hP_deg : (∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C (ζ ^ k))).natDegree = m := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one]
    have hXm_deg : (Polynomial.X ^ m - 1 : Polynomial ℂ).natDegree = m :=
      Polynomial.natDegree_X_pow_sub_C (R := ℂ) (n := m) (1 : ℂ)
    have hQ_deg : Q.natDegree = 0 := by
      have hdeg := congrArg Polynomial.natDegree hQ
      rw [hXm_deg, Polynomial.natDegree_mul hP_monic.ne_zero hQ_monic.ne_zero, hP_deg] at hdeg
      omega
    rw [Polynomial.eq_one_of_monic_natDegree_zero hQ_monic hQ_deg, mul_one] at hQ
    have haeval : Polynomial.aeval x (Polynomial.X ^ m - 1 : Polynomial ℂ) = 0 := by simp [hxm]
    rw [hQ, map_prod] at haeval
    obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp haeval
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hk
    have halg : algebraMap R K g = algebraMap R K ((ζ ^ k) • h) := by
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply ℂ R K, ← hk]
      dsimp [x]; exact (div_mul_cancel₀ _ hhK).symm
    refine ⟨ζ ^ k, ?_, IsFractionRing.injective R K halg⟩
    rw [← pow_mul, mul_comm k m, pow_mul, hζ.pow_eq_one, one_pow]

/-- Distributional $m$-th root characterization inside $\{h_\alpha\}$ (analogue of
`lem:root_inside_Rg` in Section 6): if $g \in \mathcal{D}'_+(\mathbb{R})$ satisfies
$g^m = h_\alpha$ with $m \ge 1$ and $\alpha > 0$, then $g = \eta h_{\alpha/m}$ for some
complex $m$-th root of unity $\eta$. -/
theorem exists_root_of_pow_eq_rlDistKernel {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : 0 < α)
    {g : LeftSupported} (hpow : g ^ m = rlDistKernel α hα) :
    ∃ η : ℂ, η ^ m = 1 ∧
      g = η • rlDistKernel (α / (m : ℝ)) (div_pos hα (Nat.cast_pos.mpr (by omega))) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : 0 < α / (m : ℝ) := div_pos hα hmR
  have hker_pow : (rlDistKernel (α / (m : ℝ)) hdiv) ^ m = rlDistKernel α hα := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [rlDistKernel_pow_succ]; congr 1; exact mul_div_cancel₀ α hmR.ne'
  exact exists_root_of_pow_eq_pow_isDomain hm (hpow.trans hker_pow.symm)

/-- Distributional $m$-th root characterization without assuming membership in $\{I^\alpha\}$
(analogue of `lem:root_without_assuming_Rg` in Section 6): if
$T : \mathcal{D}'_+(\mathbb{R}) \to \mathcal{D}'_+(\mathbb{R})$ commutes with all shifts and
satisfies $T^m = I^1_{-\infty}$ with $m \ge 1$, then $T = \eta I^{1/m}_{-\infty}$ for some
complex $m$-th root of unity $\eta$. -/
theorem exists_root_of_pow_eq_rlDistOp_one {m : ℕ} (hm : 1 ≤ m)
    {T : LeftSupported →L[ℂ] LeftSupported}
    (hshift : ∀ τ : ℝ, T ∘L LeftSupported.shiftCLM τ = LeftSupported.shiftCLM τ ∘L T)
    (hpow : T ^ m = rlDistOp 1 zero_lt_one) :
    ∃ η : ℂ, η ^ m = 1 ∧
      T = η • rlDistOp (1 / (m : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr (by omega))) := by
  let I1 := rlDistOp 1 zero_lt_one
  let h1 := rlDistKernel 1 zero_lt_one
  have hcomm_TI1 : Commute T I1 := by
    dsimp [Commute, SemiconjBy, I1]; rw [← hpow, ← pow_succ, ← pow_succ']
  have hI1_comm : ∀ f : LeftSupported, T (f * h1) = T f * h1 := fun f ↦ by
    simpa [I1, h1] using DFunLike.congr_fun hcomm_TI1.eq f
  have hcomm_mul : ∀ g f : LeftSupported, T (g * f) = g * T f :=
    commute_mul_of_commute_shift_of_commute_rlDistKernel_one hshift hI1_comm
  let S : LeftSupported →L[ℂ] LeftSupported := I1 ∘L T
  let u : LeftSupported := T h1
  have hS_apply : ∀ f : LeftSupported, S f = f * u := fun f ↦ by
    change I1 (T f) = f * T h1
    rw [rlDistOp_apply, mul_comm (T f) h1, ← hcomm_mul h1 f, mul_comm h1 f, hcomm_mul f h1]
  have hS_pow : ∀ (k : ℕ) (f : LeftSupported), (S ^ k) f = f * u ^ k := by
    intro k; induction k with
    | zero => intro f; simp
    | succ k ih =>
      intro f; rw [pow_succ']
      change S ((S ^ k) f) = f * u ^ (k + 1)
      rw [hS_apply, ih, mul_assoc, ← pow_succ]
  have hI1_pow : ∀ (k : ℕ) (f : LeftSupported), (I1 ^ k) f = f * h1 ^ k := by
    intro k; induction k with
    | zero => intro f; simp
    | succ k ih =>
      intro f; rw [pow_succ']
      change I1 ((I1 ^ k) f) = f * h1 ^ (k + 1)
      rw [rlDistOp_apply, ih, mul_assoc, ← pow_succ]
  have hSm_eq : S ^ m = I1 ^ (m + 1) := by
    rw [show S = I1 * T from rfl, hcomm_TI1.symm.mul_pow]; dsimp [I1]; rw [hpow, ← pow_succ]
  have hum : u ^ m = rlDistKernel ((m : ℝ) + 1) (by positivity) := by
    have h1_eval := DFunLike.congr_fun hSm_eq (1 : LeftSupported)
    rw [hS_pow m 1, one_mul, hI1_pow (m + 1) 1, one_mul, rlDistKernel_pow_succ m zero_lt_one]
      at h1_eval
    convert h1_eval using 2; push_cast; ring
  obtain ⟨η, hηm, hu⟩ := exists_root_of_pow_eq_rlDistKernel hm (by positivity) hum
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1m : 0 < 1 / (m : ℝ) := one_div_pos.mpr hmR
  have hu_factor : u = h1 * (η • rlDistKernel (1 / (m : ℝ)) h1m) := by
    have hsplit : ((m : ℝ) + 1) / (m : ℝ) = 1 + 1 / (m : ℝ) := by rw [add_div, div_self hmR.ne']
    rw [hu, show rlDistKernel (((m : ℝ) + 1) / (m : ℝ)) (by positivity) =
        rlDistKernel (1 + 1 / (m : ℝ)) (by positivity) by congr 1,
      ← rlDistKernel_mul_rlDistKernel zero_lt_one h1m, mul_smul_comm]
  refine ⟨η, hηm, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hcancel : (T f - (η • rlDistOp (1 / (m : ℝ)) h1m) f) * h1 = 0 := by
    rw [sub_mul, ← hI1_comm f, hcomm_mul f h1]
    change f * u - (η • rlDistOp (1 / (m : ℝ)) h1m f) * h1 = 0
    rw [rlDistOp_apply, hu_factor, mul_smul_comm η h1, mul_smul_comm η f, smul_mul_assoc,
      mul_assoc, mul_comm (rlDistKernel (1 / (m : ℝ)) h1m) h1, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_right rlDistKernel_one_ne_zero)

/-! ### Existence and Uniqueness in $\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$ (`\label{Thm:D'}`) -/

private theorem complex_integral_nonneg_of_ae {g : ℝ → ℂ} (hg : ∀ᵐ x ∂volume, (0 : ℂ) ≤ g x) :
    (0 : ℂ) ≤ ∫ x, g x := by
  by_cases hint : Integrable g volume
  · rw [Complex.le_def, Complex.zero_re, Complex.zero_im]
    refine ⟨?_, ?_⟩
    · rw [← Complex.reCLM_apply, (Complex.reCLM.integral_comp_comm hint).symm]
      exact integral_nonneg_of_ae (hg.mono fun _ hx ↦ (Complex.le_def.mp hx).1)
    · rw [← Complex.imCLM_apply, (Complex.imCLM.integral_comp_comm hint).symm]
      exact (integral_eq_zero_of_ae (hg.mono fun _ hx ↦ (Complex.le_def.mp hx).2.symm)).symm
  · rw [integral_undef hint]

/-- Order-positivity of `rlDistOp`: if $f \in L^1_{\mathrm{loc}}(\mathbb{R})$ is left-supported with
$f \ge 0$ a.e. and $\varphi \in \mathcal{D}(\mathbb{R})$ satisfies $\varphi \ge 0$, then
$\langle I^\alpha_{-\infty} f, \varphi \rangle \ge 0$ in $\mathbb{C}$. -/
theorem rlDistOp_ofLocallyIntegrable_nonneg {α : ℝ} (hα : 0 < α)
    {f : ℝ → ℂ} (hf_loc : LocallyIntegrable f volume)
    (ha : ∃ a : ℝ, f =ᵐ[volume.restrict (Iio a)] 0)
    (hf_nonneg : ∀ᵐ x ∂volume, (0 : ℂ) ≤ f x)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (hφ_nonneg : ∀ x : ℝ, 0 ≤ (φ : ℝ → ℝ) x) :
    (0 : ℂ) ≤ rlDistOp α hα (LeftSupported.ofLocallyIntegrable f hf_loc ha) φ := by
  obtain ⟨a, ha₀⟩ := ha
  rw [rlDistOp_apply, mul_comm, rlDistKernel_def,
    ← LeftSupported.ofLocallyIntegrable_convolution
      (locallyIntegrable_rlKernel hα) hf_loc (rlKernel_ae_eq_zero_Iio α) ha₀,
    LeftSupported.ofLocallyIntegrable_apply]
  refine complex_integral_nonneg_of_ae (Eventually.of_forall fun x ↦ ?_)
  have hφc : (0 : ℂ) ≤ (φ x : ℂ) := Complex.le_def.mpr ⟨by simpa using hφ_nonneg x, by simp⟩
  have hconv_nonneg : (0 : ℂ) ≤ (rlKernel α ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) x := by
    rw [← fourierConv_def, fourierConv_apply]
    refine complex_integral_nonneg_of_ae ?_
    filter_upwards [hf_nonneg] with y hy
    exact mul_nonneg (rlKernel_nonneg hα (x - y)) hy
  exact mul_nonneg hφc hconv_nonneg

/-- Weak positivity of `rlDistOp` (`\label{Thm:D'}`, axiom `(iii)`): for every $\alpha > 0$,
there exist a non-negative left-supported $f \in L^1_{\mathrm{loc}}(\mathbb{R})$ and a non-negative
test function $\varphi \in \mathcal{D}(\mathbb{R})$ with
$\langle I^\alpha_{-\infty} f, \varphi \rangle > 0$. -/
theorem rlDistOp_weak_positivity {α : ℝ} (hα : 0 < α) :
    ∃ (f : ℝ → ℂ) (hf_loc : LocallyIntegrable f volume)
      (ha : ∃ a : ℝ, f =ᵐ[volume.restrict (Iio a)] 0) (φ : 𝓓((⊤ : Opens ℝ), ℝ)),
      (∀ᵐ x ∂volume, (0 : ℂ) ≤ f x) ∧ (∀ x : ℝ, 0 ≤ (φ : ℝ → ℝ) x) ∧
      (0 : ℂ) < rlDistOp α hα (LeftSupported.ofLocallyIntegrable f hf_loc ha) φ := by
  let φ := LeftSupported.causalMollifier 0
  refine ⟨rlKernel 1, locallyIntegrable_rlKernel zero_lt_one, ⟨0, rlKernel_ae_eq_zero_Iio 1⟩, φ,
    Eventually.of_forall (rlKernel_nonneg zero_lt_one), LeftSupported.causalMollifier_nonneg 0, ?_⟩
  have hnonneg : (0 : ℂ) ≤ rlDistOp α hα (rlDistKernel 1 zero_lt_one) φ :=
    rlDistOp_ofLocallyIntegrable_nonneg hα (locallyIntegrable_rlKernel zero_lt_one)
      ⟨0, rlKernel_ae_eq_zero_Iio 1⟩ (Eventually.of_forall (rlKernel_nonneg zero_lt_one)) φ
      (LeftSupported.causalMollifier_nonneg 0)
  refine lt_of_le_of_ne hnonneg fun heq ↦ ?_
  have hmul : rlDistOp α hα (rlDistKernel 1 zero_lt_one) = rlDistKernel (1 + α) (by linarith) :=
    (rlDistOp_apply α hα _).trans (rlDistKernel_mul_rlDistKernel zero_lt_one hα)
  change 0 = rlDistOp α hα (rlDistKernel 1 zero_lt_one) φ at heq
  rw [hmul, rlDistKernel_apply] at heq
  have hint : Integrable (fun x : ℝ ↦ (φ x : ℂ) * rlKernel (1 + α) x) volume := by
    have hloc1 : LocallyIntegrableOn (rlKernel (1 + α)) ((⊤ : Opens ℝ) : Set ℝ) volume :=
      (locallyIntegrable_rlKernel (by linarith : 0 < 1 + α)).locallyIntegrableOn univ
    simpa [Complex.real_smul] using φ.integrable_smul hloc1
  have hre_int : ∫ x : ℝ, φ x * (rlKernel (1 + α) x).re = 0 := by
    have hre := congrArg Complex.re heq.symm
    rw [Complex.zero_re, ← Complex.reCLM_apply,
      (Complex.reCLM.integral_comp_comm hint).symm] at hre
    simpa using hre
  have hcont_re : Continuous fun x : ℝ ↦ φ x * (rlKernel (1 + α) x).re := by
    refine φ.contDiff.continuous.mul ?_
    have heq_re : (fun x : ℝ ↦ (rlKernel (1 + α) x).re) =
        fun x : ℝ ↦ (max x 0) ^ α / Real.Gamma (1 + α) := by
      ext x; by_cases hx : 0 < x
      · rw [rlKernel_of_pos hx, max_eq_left hx.le, Complex.ofReal_re]; ring_nf
      · rw [rlKernel_of_nonpos (not_lt.mp hx), max_eq_right (not_lt.mp hx),
          Real.zero_rpow hα.ne', zero_div, Complex.zero_re]
    rw [heq_re]
    exact ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hα.le).div_const _
  have hnonneg_re : ∀ x : ℝ, 0 ≤ φ x * (rlKernel (1 + α) x).re := fun x ↦
    mul_nonneg (LeftSupported.causalMollifier_nonneg 0 x)
      (Complex.le_def.mp (rlKernel_nonneg (by linarith : 0 < 1 + α) x)).1
  have hprod_ae := (integral_eq_zero_iff_of_nonneg hnonneg_re
    (by simpa [Complex.reCLM_apply] using Complex.reCLM.integrable_comp hint)).mp hre_int
  have hprod0 : ∀ x : ℝ, φ x * (rlKernel (1 + α) x).re = 0 := fun x ↦ by
    by_contra hne
    exact (isOpen_ne_fun hcont_re continuous_const).measure_ne_zero volume ⟨x, hne⟩
      (ae_iff.mp hprod_ae)
  have hφ_zero : ∀ x : ℝ, φ x = 0 := fun x ↦ by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact image_eq_zero_of_notMem_tsupport fun hm ↦
        not_le_of_gt hx ((LeftSupported.tsupport_causalMollifier_subset 0 hm).1)
    · have hlim : Tendsto (fun t : ℝ ↦ φ t) (𝓝[>] 0) (𝓝 (φ 0)) :=
        φ.contDiff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hpos_zero : ∀ t ∈ Ioi (0 : ℝ), 0 = φ t := fun t ht ↦ by
        have hker_pos : 0 < (rlKernel (1 + α) t).re :=
          (Complex.lt_def.mp (rlKernel_pos (by linarith : 0 < 1 + α) ht)).1
        exact ((mul_eq_zero.mp (hprod0 t)).resolve_right hker_pos.ne').symm
      exact tendsto_nhds_unique hlim
        (tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin hpos_zero))
    · have hker_pos : 0 < (rlKernel (1 + α) x).re :=
        (Complex.lt_def.mp (rlKernel_pos (by linarith : 0 < 1 + α) hx)).1
      exact (mul_eq_zero.mp (hprod0 x)).resolve_right hker_pos.ne'
  have hint1 := LeftSupported.causalMollifier_integral 0
  simp [φ, hφ_zero] at hint1

private theorem eq_of_continuousOn_Ioi_of_eq_rat {L : Type*} [t₀ : TopologicalSpace L]
    (τ : TopologicalSpace L) (hT2 : @T2Space L τ) (hle : t₀ ≤ τ) {F G : ℝ → L}
    (hF : @ContinuousOn ℝ L _ τ F (Ioi 0)) (hG : @ContinuousOn ℝ L _ t₀ G (Ioi 0))
    (hrat : ∀ q : ℚ, 0 < q → F (q : ℝ) = G (q : ℝ)) {α : ℝ} (hα : 0 < α) :
    F α = G α := by
  have hGτ : @ContinuousOn ℝ L _ τ G (Ioi 0) :=
    @Continuous.comp_continuousOn ℝ L L _ t₀ τ id G (Ioi 0) (@continuous_id_of_le L t₀ τ hle) hG
  let _ : TopologicalSpace L := τ
  have _ : T2Space L := hT2
  let F' : Ioi (0 : ℝ) → L := fun x ↦ F x.1
  let G' : Ioi (0 : ℝ) → L := fun x ↦ G x.1
  have hclosed : IsClosed {x : Ioi (0 : ℝ) | F' x = G' x} :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hF)
      (continuousOn_iff_continuous_domRestrict.mp hGτ)
  have hdense : Dense {x : Ioi (0 : ℝ) | ∃ q : ℚ, 0 < q ∧ x.1 = (q : ℝ)} := by
    rw [dense_iff_inter_open]
    rintro U ⟨V, hV, rfl⟩ ⟨⟨x₀, hx₀⟩, hx₀V⟩
    obtain ⟨q, hqV, hqpos⟩ :=
      Rat.denseRange_cast.exists_mem_open (hV.inter isOpen_Ioi) ⟨x₀, hx₀V, hx₀⟩
    exact ⟨⟨(q : ℝ), hqpos⟩, hqV, ⟨q, Rat.cast_pos.mp hqpos, rfl⟩⟩
  have hsub : {x : Ioi (0 : ℝ) | ∃ q : ℚ, 0 < q ∧ x.1 = (q : ℝ)} ⊆
      {x : Ioi (0 : ℝ) | F' x = G' x} := by rintro ⟨x, _⟩ ⟨q, hq, rfl⟩; exact hrat q hq
  have huniv : {x : Ioi (0 : ℝ) | F' x = G' x} = univ :=
    eq_univ_of_forall fun x ↦ hclosed.closure_subset_iff.mpr hsub (hdense x)
  exact eq_univ_iff_forall.mp huniv ⟨α, hα⟩

/-- **Uniqueness in $\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$** (`\label{Thm:D'}` in
`arXiv:2608.00021v1`): any family $\{J_\alpha\}_{\alpha > 0}$ of continuous linear operators on
$\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$ satisfying the identity at $\alpha = 1$, the semigroup
law, weak positivity, continuity on $(0, \infty)$ into some Hausdorff topology weaker than the
operator topology, and shift commutation coincides with the Riemann–Liouville fractional integral
family $I^\alpha_{-\infty}$ for all $\alpha > 0$. -/
theorem unique_fractional_integral_leftSupported
    (J : ℝ → LeftSupported →L[ℂ] LeftSupported)
    (h1 : J 1 = rlDistOp 1 zero_lt_one)
    (hsemi : ∀ {α β : ℝ}, 0 < α → 0 < β → J α ∘L J β = J (α + β))
    (hpos : ∀ {α : ℝ}, 0 < α →
      ∃ (f : ℝ → ℂ) (hf_loc : LocallyIntegrable f volume)
        (ha : ∃ a : ℝ, f =ᵐ[volume.restrict (Iio a)] 0) (φ : 𝓓((⊤ : Opens ℝ), ℝ)),
        (∀ᵐ x ∂volume, (0 : ℂ) ≤ f x) ∧ (∀ x : ℝ, 0 ≤ (φ : ℝ → ℝ) x) ∧
        (0 : ℂ) < J α (LeftSupported.ofLocallyIntegrable f hf_loc ha) φ)
    (hcont : ∃ (τ : TopologicalSpace (LeftSupported →L[ℂ] LeftSupported)),
      @T2Space (LeftSupported →L[ℂ] LeftSupported) τ ∧
        ContinuousLinearMap.topologicalSpace ≤ τ ∧
        @ContinuousOn ℝ (LeftSupported →L[ℂ] LeftSupported) _ τ J (Ioi 0))
    (hshift : ∀ {α τ : ℝ}, 0 < α →
      J α ∘L LeftSupported.shiftCLM τ = LeftSupported.shiftCLM τ ∘L J α) :
    ∀ {α : ℝ} (hα : 0 < α), J α = rlDistOp α hα := by
  have hpow : ∀ (k : ℕ) {β : ℝ} (hβ : 0 < β), (J β) ^ (k + 1) = J (((k + 1 : ℕ) : ℝ) * β) := by
    intro k; induction k with
    | zero => intro β _; simp
    | succ k ih =>
      intro β hβ
      have hkβ : 0 < ((k + 1 : ℕ) : ℝ) * β :=
        mul_pos (by exact_mod_cast Nat.cast_add_one_pos k) hβ
      rw [pow_succ', ih hβ]; change J β ∘L J (((k + 1 : ℕ) : ℝ) * β) = _
      rw [hsemi hβ hkβ]; congr 1; push_cast; ring
  have hunit_frac : ∀ (m : ℕ) (hm : 1 ≤ m),
      J (1 / (m : ℝ)) = rlDistOp (1 / (m : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr (by omega))) := by
    intro m hm
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1m : 0 < 1 / (m : ℝ) := one_div_pos.mpr hmR
    have hJm : (J (1 / (m : ℝ))) ^ m = rlDistOp 1 zero_lt_one := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [hpow k h1m, mul_one_div_cancel hmR.ne', h1]
    obtain ⟨η, hηm, hJ_eq⟩ := exists_root_of_pow_eq_rlDistOp_one hm (fun τ ↦ hshift h1m) hJm
    obtain ⟨f, hf_loc, ha, φ, hf_nonneg, hφ_nonneg, hlt⟩ := hpos h1m
    let F := LeftSupported.ofLocallyIntegrable f hf_loc ha
    let w : ℂ := rlDistOp (1 / (m : ℝ)) h1m F φ
    have hw_nonneg : (0 : ℂ) ≤ w :=
      rlDistOp_ofLocallyIntegrable_nonneg h1m hf_loc ha hf_nonneg φ hφ_nonneg
    have hηw_pos : (0 : ℂ) < η * w := by
      have hphi : J (1 / (m : ℝ)) F φ = η * w := by
        simpa [F, w] using congrArg (fun u : LeftSupported ↦ u φ) (DFunLike.congr_fun hJ_eq F)
      rwa [hphi] at hlt
    have hw_ne : w ≠ 0 := fun hw0 ↦ by rw [hw0, mul_zero] at hηw_pos; exact lt_irrefl _ hηw_pos
    have hw_pos : (0 : ℂ) < w := lt_of_le_of_ne hw_nonneg hw_ne.symm
    have hw_re_pos : 0 < w.re := (Complex.lt_def.mp hw_pos).1
    have hw_im_zero : w.im = 0 := (Complex.lt_def.mp hw_pos).2.symm
    have hη_im : η.im = 0 := by
      have h0 := (Complex.lt_def.mp hηw_pos).2.symm
      rw [Complex.mul_im, hw_im_zero, mul_zero, zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_right hw_re_pos.ne'
    have hη_re_pos : 0 < η.re := by
      have h0 := (Complex.lt_def.mp hηw_pos).1
      rw [Complex.mul_re, hw_im_zero, mul_zero, sub_zero] at h0
      exact pos_of_mul_pos_left h0 hw_re_pos.le
    have hη_real : η = (η.re : ℂ) := Complex.ext rfl hη_im
    have hη_re_one : η.re = 1 := by
      have h1_re := congrArg Complex.re hηm
      rw [hη_real, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at h1_re
      exact (pow_eq_one_iff_of_nonneg hη_re_pos.le (by omega : m ≠ 0)).mp h1_re
    rw [hJ_eq, hη_real, hη_re_one, Complex.ofReal_one, one_smul]
  have hrat : ∀ (q : ℚ) (hq : 0 < q), J (q : ℝ) = rlDistOp (q : ℝ) (Rat.cast_pos.mpr hq) := by
    intro q hq
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
    let n : ℕ := q.num.natAbs; let m : ℕ := q.den
    have hn_pos : 0 < n := Int.natAbs_pos.mpr hnum_pos.ne'
    have hn_cast : (n : ℝ) = (q.num : ℝ) := by
      dsimp [n]; rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
    have hm_pos : 0 < m := q.den_pos
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have h1m : 0 < 1 / (m : ℝ) := one_div_pos.mpr hmR
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    have hstep : J (((k + 1 : ℕ) : ℝ) * (1 / (m : ℝ))) =
        rlDistOp (((k + 1 : ℕ) : ℝ) * (1 / (m : ℝ))) (by positivity) := by
      rw [← hpow k h1m, hunit_frac m (by omega), rlDistOp_pow_succ k h1m]
    have hk_eq : (q : ℝ) = ((k + 1 : ℕ) : ℝ) * (1 / (m : ℝ)) := by
      rw [Rat.cast_def, ← hn_cast, div_eq_mul_one_div, hk]
    simp only [hk_eq] at hstep ⊢; exact hstep
  obtain ⟨τ, hT2, hle, hcontJ⟩ := hcont
  intro α hα
  have heq := eq_of_continuousOn_Ioi_of_eq_rat
    (t₀ := ContinuousLinearMap.topologicalSpace) τ hT2 hle hcontJ continuousOn_rlDistOp
    (fun q hq ↦ by have hq' : 0 < (q : ℝ) := Rat.cast_pos.mpr hq; split_ifs; exact hrat q hq) hα
  split_ifs at heq; exact heq

/-- Existence half of uniqueness in $\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$ (`\label{Thm:D'}` in
`arXiv:2608.00021v1`): the Riemann–Liouville family $J_\alpha = I^\alpha_{-\infty}$ ($\alpha > 0$)
on $\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$ satisfies all five characterization axioms. -/
theorem rlDistOp_satisfies_distrib_axioms :
    let J : ℝ → LeftSupported →L[ℂ] LeftSupported :=
      fun α ↦ if hα : 0 < α then rlDistOp α hα else 0
    J 1 = rlDistOp 1 zero_lt_one ∧
    (∀ {α β : ℝ}, 0 < α → 0 < β → J α ∘L J β = J (α + β)) ∧
    (∀ {α : ℝ}, 0 < α →
      ∃ (f : ℝ → ℂ) (hf_loc : LocallyIntegrable f volume)
        (ha : ∃ a : ℝ, f =ᵐ[volume.restrict (Iio a)] 0) (φ : 𝓓((⊤ : Opens ℝ), ℝ)),
        (∀ᵐ x ∂volume, (0 : ℂ) ≤ f x) ∧ (∀ x : ℝ, 0 ≤ (φ : ℝ → ℝ) x) ∧
        (0 : ℂ) < J α (LeftSupported.ofLocallyIntegrable f hf_loc ha) φ) ∧
    (∃ (τ : TopologicalSpace (LeftSupported →L[ℂ] LeftSupported)),
      @T2Space (LeftSupported →L[ℂ] LeftSupported) τ ∧
        ContinuousLinearMap.topologicalSpace ≤ τ ∧
        @ContinuousOn ℝ (LeftSupported →L[ℂ] LeftSupported) _ τ J (Ioi 0)) ∧
    (∀ {α τ : ℝ}, 0 < α →
      J α ∘L LeftSupported.shiftCLM τ = LeftSupported.shiftCLM τ ∘L J α) := by
  dsimp only
  refine ⟨by have h01 : (0 : ℝ) < 1 := zero_lt_one; split_ifs; rfl,
    fun {α β} hα hβ ↦ by
      have hαβ : 0 < α + β := add_pos hα hβ; split_ifs; exact rlDistOp_comp hα hβ,
    fun hα ↦ ?_, ⟨inferInstance, inferInstance, le_rfl, continuousOn_rlDistOp⟩,
    fun hα ↦ by split_ifs; exact rlDistOp_shift_comm hα _⟩
  obtain ⟨f, hf_loc, ha, φ, hf_nonneg, hφ_nonneg, hpos⟩ := rlDistOp_weak_positivity hα
  exact ⟨f, hf_loc, ha, φ, hf_nonneg, hφ_nonneg, by split_ifs; exact hpos⟩

end Papers.arxiv_2608_00021
