module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwang Hak Kim, Mamadou Diagne, Miroslav
   Krstic, "Inverse Optimal Feedback Stabilization of 3D Nonholonomic Vehicles in Spherical
   Coordinates", arXiv:2609.36212, https://arxiv.org/abs/2609.36212. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Class $\mathcal{K}_\infty[0, w)$ Penalties, Legendre–Fenchel Transform, and $\mathcal{KL}$ Bounds

Analytical foundations under standard Lean axioms for inverse optimal feedback stabilization of
three-dimensional nonholonomic vehicles on finite or infinite actuator-penalty intervals:

1. **Class $\mathcal{K}_\infty[0, w)$ comparison functions (`w : EReal`, `0 < w`)**:
   the half-open domain `penaltyDom w = [0, w)`, upper-boundary filter `penaltyUpperFilter w`,
   predicate `IsClassKInfOn w f`, equivalence with `ODE.IsClassKInf` at `w = ⊤` and left-limit
   divergence at finite `w = (w₀ : ℝ)`, intermediate-value surjectivity onto `[0, ∞)`, and the
   canonical inverse `invClassKInfOn w f` strictly respecting `(invClassKInfOn w f y : EReal) < w`.
2. **Admissible inverse-optimal penalties and the Legendre–Fenchel transform**:
   `derivPenalty`, `IsIOCPenalty`, `IsAdmissiblePenalty`, `invDerivPenalty`, `legendreFenchel`,
   `dampingGain`, and `optimalGain`, together with global continuous differentiability of
   `legendreFenchel`, L'Hôpital/slope limit `ℓμ(s) / s → 0`, membership of `legendreFenchel w μ` in
   `ODE.IsClassKInf` even for finite `w`, the Legendre–Fenchel conjugate identity
   `s * (μ')⁻¹(s) = ℓμ(s) + μ((μ')⁻¹(s))`, and both the nonnegative and signed generalized Young
   inequalities with strict equality characterizations.
3. **Relaxed-to-strict class-$\mathcal{KL}$ smoothing and compact-sublevel Lyapunov comparison**:
   `exists_isClassKL_ge_of_isRelaxedClassKL` upgrading any `Dynamics.IsRelaxedClassKL` bound to a
   Hahn–Khalil `ODE.IsClassKL` bound via integral averaging, and
   `exists_isClassKL_of_compact_sublevel_lyapunov` producing a uniform `ODE.IsClassKL` trajectory
   gauge bound from compact Lyapunov sublevels on an ambient domain `dom`.

## Main declarations

- `Papers.arxiv_2609_36212.penaltyDom`, `Papers.arxiv_2609_36212.penaltyUpperFilter`,
  `Papers.arxiv_2609_36212.IsClassKInfOn`, `Papers.arxiv_2609_36212.isClassKInfOn_top_iff`,
  `Papers.arxiv_2609_36212.invClassKInfOn`,
  `Papers.arxiv_2609_36212.invClassKInfOn_mem_penaltyDom`,
  `Papers.arxiv_2609_36212.continuous_invClassKInfOn`,
  `Papers.arxiv_2609_36212.isClassK_invClassKInfOn`.
- `Papers.arxiv_2609_36212.derivPenalty`, `Papers.arxiv_2609_36212.IsIOCPenalty`,
  `Papers.arxiv_2609_36212.IsAdmissiblePenalty`, `Papers.arxiv_2609_36212.invDerivPenalty`,
  `Papers.arxiv_2609_36212.legendreFenchel`, `Papers.arxiv_2609_36212.dampingGain`,
  `Papers.arxiv_2609_36212.optimalGain`.
- `Papers.arxiv_2609_36212.hasDerivAt_legendreFenchel`,
  `Papers.arxiv_2609_36212.isClassKInf_legendreFenchel`,
  `Papers.arxiv_2609_36212.tendsto_legendreFenchel_div_nhdsGT_zero`,
  `Papers.arxiv_2609_36212.continuous_dampingGain`,
  `Papers.arxiv_2609_36212.continuous_optimalGain`,
  `Papers.arxiv_2609_36212.mul_invDerivPenalty_eq_legendreFenchel_add`,
  `Papers.arxiv_2609_36212.legendreFenchel_young_nonneg`,
  `Papers.arxiv_2609_36212.legendreFenchel_young_eq_iff_nonneg`,
  `Papers.arxiv_2609_36212.legendreFenchel_young_neg`,
  `Papers.arxiv_2609_36212.legendreFenchel_young_eq_iff_neg`.
- `Papers.arxiv_2609_36212.exists_isClassKL_ge_of_isRelaxedClassKL`,
  `Papers.arxiv_2609_36212.exists_isClassKL_of_compact_sublevel_lyapunov`.

## Source correspondence

- `3D_IOC_ACC_V2.tex`:
  - Definition 3 (`\label{def:legendre_Fenchel_3d}`, lines 260–265): `penaltyDom`, `IsClassKInfOn`,
    `invClassKInfOn`, `IsIOCPenalty`, `IsAdmissiblePenalty`, `invDerivPenalty`, `legendreFenchel`.
  - Theorem 1 proof, Step 1 (`\label{eq:lhopital_3d}`, lines 335–353):
    `hasDerivAt_legendreFenchel`, `hasDerivWithinAt_legendreFenchel_Ici`,
    `tendsto_legendreFenchel_div_nhdsGT_zero`, `dampingGain`, `continuous_dampingGain`,
    `mul_dampingGain`, `isClassKInf_legendreFenchel`.
  - Theorem 1 proof, Step 2 (`\label{eq:Vdot_ctrl_opt_3d}`, lines 355–369):
    `optimalGain`, `continuous_optimalGain`, `mul_optimalGain`,
    `mul_invDerivPenalty_eq_legendreFenchel_add`, `legendreFenchel_le_mul_invDerivPenalty`.
  - Theorem 1 proof, Step 3 (`\label{eq:ioc_young_3d}`, lines 392–431):
    `legendreFenchel_young_nonneg`, `legendreFenchel_young_eq_iff_nonneg`,
    `legendreFenchel_young_neg`, `legendreFenchel_young_eq_iff_neg`.
  - Definition 1 (`\label{def-our-GAS}`, lines 209–216) and global asymptotic stability deduction
    (lines 353, 369): `exists_isClassKL_ge_of_isRelaxedClassKL`,
    `exists_isClassKL_of_compact_sublevel_lyapunov`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace Dynamics

def IsRelaxedClassKL (β : ℝ → ℝ → ℝ) : Prop :=
  (∀ s, 0 ≤ s → (∀ r, 0 ≤ r → 0 ≤ β r s) ∧ MonotoneOn (fun r ↦ β r s) (Set.Ici 0) ∧
    Filter.Tendsto (fun r ↦ β r s) (𝓝[>] 0) (𝓝 0)) ∧
  (∀ r, 0 ≤ r → AntitoneOn (fun s ↦ β r s) (Set.Ici 0) ∧
    Filter.Tendsto (fun s ↦ β r s) Filter.atTop (𝓝 0))

namespace IsRelaxedClassKL

private lemma nonneg {β : ℝ → ℝ → ℝ} (h : IsRelaxedClassKL β) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) : 0 ≤ β r s :=
  (h.1 s hs).1 r hr

private lemma monotoneOn_left {β : ℝ → ℝ → ℝ} (h : IsRelaxedClassKL β) {s : ℝ} (hs : 0 ≤ s) :
    MonotoneOn (fun r ↦ β r s) (Set.Ici 0) :=
  (h.1 s hs).2.1

private lemma tendsto_zero_left {β : ℝ → ℝ → ℝ} (h : IsRelaxedClassKL β) {s : ℝ} (hs : 0 ≤ s) :
    Filter.Tendsto (fun r ↦ β r s) (𝓝[>] 0) (𝓝 0) :=
  (h.1 s hs).2.2

private lemma antitoneOn_right {β : ℝ → ℝ → ℝ} (h : IsRelaxedClassKL β) {r : ℝ} (hr : 0 ≤ r) :
    AntitoneOn (fun s ↦ β r s) (Set.Ici 0) :=
  (h.2 r hr).1

private lemma tendsto_atTop_right {β : ℝ → ℝ → ℝ} (h : IsRelaxedClassKL β) {r : ℝ} (hr : 0 ≤ r) :
    Filter.Tendsto (fun s ↦ β r s) Filter.atTop (𝓝 0) :=
  (h.2 r hr).2

private lemma map_zero_left {β : ℝ → ℝ → ℝ} (h : IsRelaxedClassKL β) {s : ℝ} (hs : 0 ≤ s) :
    β 0 s = 0 := by
  have hnonneg : 0 ≤ β 0 s := h.nonneg le_rfl hs
  have hle : ∀ r > (0 : ℝ), β 0 s ≤ β r s := fun r hr ↦
    h.monotoneOn_left hs le_rfl hr.le hr.le
  have hlim : Filter.Tendsto (fun r ↦ β r s) (𝓝[>] 0) (𝓝 0) := h.tendsto_zero_left hs
  have hle0 : β 0 s ≤ 0 :=
    ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun r hr ↦ hle r hr)
  exact le_antisymm hle0 hnonneg

private lemma anti_right {β : ℝ → ℝ → ℝ} (h : IsRelaxedClassKL β) {r s₁ s₂ : ℝ}
    (hr : 0 ≤ r) (hs₁ : 0 ≤ s₁) (hss : s₁ ≤ s₂) : β r s₂ ≤ β r s₁ :=
  h.antitoneOn_right hr hs₁ (hs₁.trans hss) hss

end IsRelaxedClassKL

end Dynamics

namespace Papers.arxiv_2609_36212

/-! ## 1. Class $\mathcal{K}_\infty[0, w)$ on Finite or Infinite Intervals -/

/-- Half-open penalty domain `[0, w)` on `ℝ` parameterized by an extended-real upper bound
`w : EReal`: `[0, ∞)` when `w = ⊤`, `[0, w₀)` when `w = (w₀ : ℝ)`, and `∅` when `w ≤ 0`. -/
def penaltyDom (w : EReal) : Set ℝ := {s : ℝ | 0 ≤ s ∧ (s : EReal) < w}
theorem penaltyDom_def (w : EReal) : penaltyDom w = {s : ℝ | 0 ≤ s ∧ (s : EReal) < w} := rfl
@[simp, grind =] theorem mem_penaltyDom_iff {w : EReal} {s : ℝ} :
    s ∈ penaltyDom w ↔ 0 ≤ s ∧ (s : EReal) < w := Iff.rfl
@[simp, grind =] theorem penaltyDom_top : penaltyDom ⊤ = Set.Ici 0 := by
  ext s; simp [EReal.coe_lt_top]
@[simp, grind =] theorem penaltyDom_coe (w₀ : ℝ) : penaltyDom (w₀ : EReal) = Set.Ico 0 w₀ := by
  ext s; simp [EReal.coe_lt_coe_iff]
@[simp, grind =] theorem penaltyDom_bot : penaltyDom ⊥ = ∅ := by ext s; simp

theorem zero_mem_penaltyDom {w : EReal} (hw : 0 < w) : (0 : ℝ) ∈ penaltyDom w :=
  ⟨le_rfl, by simpa using hw⟩
theorem penaltyDom_nonempty {w : EReal} (hw : 0 < w) : (penaltyDom w).Nonempty :=
  ⟨0, zero_mem_penaltyDom hw⟩

theorem convex_penaltyDom (w : EReal) : Convex ℝ (penaltyDom w) := by
  induction w using EReal.rec with
  | bot => simpa using convex_empty
  | coe w₀ => simpa using convex_Ico 0 w₀
  | top => simpa using convex_Ici 0

theorem uniqueDiffOn_penaltyDom (w : EReal) : UniqueDiffOn ℝ (penaltyDom w) := by
  induction w using EReal.rec with
  | bot => simpa using uniqueDiffOn_empty
  | coe w₀ => simpa using uniqueDiffOn_Ico 0 w₀
  | top => simpa using uniqueDiffOn_Ici 0

theorem penaltyDom_mem_nhds {w : EReal} {s : ℝ} (hs0 : 0 < s) (hsw : (s : EReal) < w) :
    penaltyDom w ∈ 𝓝 s := by
  induction w using EReal.rec with
  | bot => exact absurd hsw (not_lt.mpr bot_le)
  | coe w₀ => rw [penaltyDom_coe]; exact Ico_mem_nhds hs0 (EReal.coe_lt_coe_iff.mp hsw)
  | top => rw [penaltyDom_top]; exact Ici_mem_nhds hs0

/-- Upper-boundary filter associated with `penaltyDom w`: `Filter.atTop` at `w = ⊤`, `𝓝[<] w₀` at
finite `w = (w₀ : ℝ)`, and `⊥` at `w = ⊥`. -/
noncomputable def penaltyUpperFilter (w : EReal) : Filter ℝ :=
  EReal.rec ⊥ (fun w₀ : ℝ ↦ 𝓝[<] w₀) Filter.atTop w
theorem penaltyUpperFilter_def (w : EReal) :
    penaltyUpperFilter w = EReal.rec ⊥ (fun w₀ : ℝ ↦ 𝓝[<] w₀) Filter.atTop w := rfl
@[simp, grind =] theorem penaltyUpperFilter_top : penaltyUpperFilter ⊤ = Filter.atTop := rfl
@[simp, grind =] theorem penaltyUpperFilter_coe (w₀ : ℝ) :
    penaltyUpperFilter (w₀ : EReal) = 𝓝[<] w₀ := rfl
@[simp, grind =] theorem penaltyUpperFilter_bot : penaltyUpperFilter ⊥ = ⊥ := rfl

/-- At `w = ⊤`, radial unboundedness on `penaltyDom ⊤` is equivalent to `Tendsto f atTop atTop`. -/
theorem forall_exists_penaltyDom_ge_top_iff {f : ℝ → ℝ} :
    (∀ M : ℝ, ∃ s ∈ penaltyDom ⊤, ∀ τ ∈ penaltyDom ⊤, s ≤ τ → M ≤ f τ) ↔
      Tendsto f atTop atTop := by
  rw [penaltyDom_top, Filter.tendsto_atTop_atTop]
  refine ⟨fun h M ↦ ?_, fun h M ↦ ?_⟩
  · obtain ⟨s, hs0, hs⟩ := h M; exact ⟨s, fun τ hτ ↦ hs τ (hs0.trans hτ) hτ⟩
  · obtain ⟨R, hR⟩ := h M
    exact ⟨max R 0, le_max_right R 0, fun τ _ hτ ↦ hR τ ((le_max_left R 0).trans hτ)⟩

/-- At finite `w = (w₀ : ℝ)` with `0 < w₀`, upper-boundary unboundedness on `penaltyDom w` is
equivalent to `Tendsto f (𝓝[<] w₀) atTop`. -/
theorem forall_exists_penaltyDom_ge_coe_iff {w₀ : ℝ} (hw₀ : 0 < w₀) {f : ℝ → ℝ} :
    (∀ M : ℝ, ∃ s ∈ penaltyDom (w₀ : EReal), ∀ τ ∈ penaltyDom (w₀ : EReal), s ≤ τ → M ≤ f τ) ↔
      Tendsto f (𝓝[<] w₀) atTop := by
  rw [penaltyDom_coe, Filter.tendsto_atTop]
  refine ⟨fun h M ↦ ?_, fun h M ↦ ?_⟩
  · obtain ⟨s, hs, hM⟩ := h M
    filter_upwards [Ioo_mem_nhdsLT hs.2] with τ hτ
    exact hM τ ⟨hs.1.trans hτ.1.le, hτ.2⟩ hτ.1.le
  · obtain ⟨a, haw₀, ha⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (h M)
    let s : ℝ := (max a 0 + w₀) / 2
    have hmax_lt : max a 0 < w₀ := max_lt haw₀ hw₀
    have hs_mem : s ∈ Set.Ico 0 w₀ := ⟨by dsimp [s]; positivity, by dsimp [s]; linarith⟩
    have ha_lt_s : a < s := by have := le_max_left a 0; dsimp [s]; linarith
    exact ⟨s, hs_mem, fun τ hτ hle ↦ ha ⟨ha_lt_s.trans_le hle, hτ.2⟩⟩

/-- Uniform equivalence between boundary unboundedness on `penaltyDom w` and divergence along
`penaltyUpperFilter w` for every `0 < w`. -/
theorem forall_exists_penaltyDom_ge_iff_tendsto {w : EReal} (hw : 0 < w) {f : ℝ → ℝ} :
    (∀ M : ℝ, ∃ s ∈ penaltyDom w, ∀ τ ∈ penaltyDom w, s ≤ τ → M ≤ f τ) ↔
      Tendsto f (penaltyUpperFilter w) atTop := by
  induction w using EReal.rec with
  | bot => exact absurd hw (not_lt.mpr bot_le)
  | coe w₀ => exact forall_exists_penaltyDom_ge_coe_iff (by simpa using hw)
  | top => simpa using forall_exists_penaltyDom_ge_top_iff

/-- Class $\mathcal{K}_\infty[0, w)$ function on `penaltyDom w`: `0 < w`, continuous on `[0, w)`,
vanishing at `0`, strictly increasing on `[0, w)`, and diverging to `+∞` toward `w`. -/
def IsClassKInfOn (w : EReal) (f : ℝ → ℝ) : Prop :=
  0 < w ∧ ContinuousOn f (penaltyDom w) ∧ f 0 = 0 ∧ StrictMonoOn f (penaltyDom w) ∧
    ∀ M : ℝ, ∃ s ∈ penaltyDom w, ∀ τ ∈ penaltyDom w, s ≤ τ → M ≤ f τ
theorem isClassKInfOn_def (w : EReal) (f : ℝ → ℝ) :
    IsClassKInfOn w f = (0 < w ∧ ContinuousOn f (penaltyDom w) ∧ f 0 = 0 ∧
      StrictMonoOn f (penaltyDom w) ∧
      ∀ M : ℝ, ∃ s ∈ penaltyDom w, ∀ τ ∈ penaltyDom w, s ≤ τ → M ≤ f τ) := rfl
@[simp, grind =] theorem isClassKInfOn_iff {w : EReal} {f : ℝ → ℝ} :
    IsClassKInfOn w f ↔ 0 < w ∧ ContinuousOn f (penaltyDom w) ∧ f 0 = 0 ∧
      StrictMonoOn f (penaltyDom w) ∧
      ∀ M : ℝ, ∃ s ∈ penaltyDom w, ∀ τ ∈ penaltyDom w, s ≤ τ → M ≤ f τ := Iff.rfl

/-- At `w = ⊤`, `IsClassKInfOn ⊤ f` coincides with `ODE.IsClassKInf f`. -/
theorem isClassKInfOn_top_iff {f : ℝ → ℝ} : IsClassKInfOn ⊤ f ↔ ODE.IsClassKInf f := by
  rw [isClassKInfOn_iff, ODE.isClassKInf_iff, forall_exists_penaltyDom_ge_top_iff, penaltyDom_top]
  simp [EReal.zero_lt_top, and_assoc]

/-- At finite `w = (w₀ : ℝ)`, `IsClassKInfOn (w₀ : EReal) f` is characterized on `[0, w₀)` with
left-limit divergence `Tendsto f (𝓝[<] w₀) atTop`. -/
theorem isClassKInfOn_coe_iff {w₀ : ℝ} {f : ℝ → ℝ} :
    IsClassKInfOn (w₀ : EReal) f ↔
      0 < w₀ ∧ ContinuousOn f (Set.Ico 0 w₀) ∧ f 0 = 0 ∧ StrictMonoOn f (Set.Ico 0 w₀) ∧
        Tendsto f (𝓝[<] w₀) atTop := by
  by_cases hw₀ : 0 < w₀
  · have hw : (0 : EReal) < (w₀ : EReal) := by simpa using hw₀
    rw [isClassKInfOn_iff, forall_exists_penaltyDom_ge_coe_iff hw₀, penaltyDom_coe]
    simp [hw, hw₀]
  · have hw : ¬ ((0 : EReal) < (w₀ : EReal)) := by simpa using hw₀
    simp [isClassKInfOn_iff, hw, hw₀]

namespace IsClassKInfOn

variable {w : EReal} {f f₁ f₂ : ℝ → ℝ}

theorem pos_bound (hf : IsClassKInfOn w f) : 0 < w := hf.1
theorem continuousOn (hf : IsClassKInfOn w f) : ContinuousOn f (penaltyDom w) := hf.2.1
theorem map_zero (hf : IsClassKInfOn w f) : f 0 = 0 := hf.2.2.1
theorem strictMonoOn (hf : IsClassKInfOn w f) : StrictMonoOn f (penaltyDom w) := hf.2.2.2.1
theorem monotoneOn (hf : IsClassKInfOn w f) : MonotoneOn f (penaltyDom w) :=
  hf.strictMonoOn.monotoneOn

theorem unbounded (hf : IsClassKInfOn w f) (M : ℝ) :
    ∃ s ∈ penaltyDom w, ∀ τ ∈ penaltyDom w, s ≤ τ → M ≤ f τ := hf.2.2.2.2 M

theorem tendsto_upper (hf : IsClassKInfOn w f) : Tendsto f (penaltyUpperFilter w) atTop :=
  (forall_exists_penaltyDom_ge_iff_tendsto hf.pos_bound).mp hf.2.2.2.2

theorem congr (hf : IsClassKInfOn w f₁) (heq : Set.EqOn f₁ f₂ (penaltyDom w)) :
    IsClassKInfOn w f₂ := by
  refine ⟨hf.pos_bound, hf.continuousOn.congr heq.symm, ?_, ?_, fun M ↦ ?_⟩
  · rw [← heq (zero_mem_penaltyDom hf.pos_bound), hf.map_zero]
  · intro a ha b hb hab
    rw [← heq ha, ← heq hb]
    exact hf.strictMonoOn ha hb hab
  · obtain ⟨s, hs, hM⟩ := hf.unbounded M
    exact ⟨s, hs, fun τ hτ hle ↦ heq hτ ▸ hM τ hτ hle⟩

theorem nonneg (hf : IsClassKInfOn w f) {s : ℝ} (hs : s ∈ penaltyDom w) : 0 ≤ f s :=
  hf.map_zero ▸ hf.monotoneOn (zero_mem_penaltyDom hf.pos_bound) hs hs.1

theorem pos (hf : IsClassKInfOn w f) {s : ℝ} (hs0 : 0 < s) (hsw : (s : EReal) < w) : 0 < f s :=
  hf.map_zero ▸ hf.strictMonoOn (zero_mem_penaltyDom hf.pos_bound) ⟨hs0.le, hsw⟩ hs0

theorem eq_zero_iff (hf : IsClassKInfOn w f) {s : ℝ} (hs : s ∈ penaltyDom w) :
    f s = 0 ↔ s = 0 :=
  ⟨fun h ↦ hf.strictMonoOn.injOn hs (zero_mem_penaltyDom hf.pos_bound) (h.trans hf.map_zero.symm),
    fun h ↦ h ▸ hf.map_zero⟩

/-- Every class $\mathcal{K}_\infty[0, w)$ function maps `penaltyDom w` bijectively onto
`[0, ∞)`. -/
theorem existsUnique_of_nonneg (hf : IsClassKInfOn w f) {y : ℝ} (hy : 0 ≤ y) :
    ∃! x : ℝ, x ∈ penaltyDom w ∧ f x = y := by
  obtain ⟨b, hb_mem, hb_ge⟩ := hf.unbounded y
  have hIcc_sub : Set.Icc 0 b ⊆ penaltyDom w :=
    (convex_penaltyDom w).ordConnected.out (zero_mem_penaltyDom hf.pos_bound) hb_mem
  have hy_mem : y ∈ Set.Icc (f 0) (f b) := ⟨by rwa [hf.map_zero], hb_ge b hb_mem le_rfl⟩
  obtain ⟨x, hx_Icc, hfx⟩ :=
    intermediate_value_Icc hb_mem.1 (hf.continuousOn.mono hIcc_sub) hy_mem
  refine ⟨x, ⟨hIcc_sub hx_Icc, hfx⟩, fun z ⟨hz_mem, hfz⟩ ↦ ?_⟩
  exact hf.strictMonoOn.injOn hz_mem (hIcc_sub hx_Icc) (hfz.trans hfx.symm)

theorem exists_of_nonneg (hf : IsClassKInfOn w f) {y : ℝ} (hy : 0 ≤ y) :
    ∃ x ∈ penaltyDom w, f x = y := by
  obtain ⟨x, ⟨hx, hfx⟩, _⟩ := hf.existsUnique_of_nonneg hy
  exact ⟨x, hx, hfx⟩

end IsClassKInfOn

/-- Canonical inverse of a class $\mathcal{K}_\infty[0, w)$ function on `[0, ∞)`, extended by `0`
on `(-∞, 0)`. -/
noncomputable def invClassKInfOn (w : EReal) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  if 0 ≤ y then Function.invFunOn f (penaltyDom w) y else 0

theorem invClassKInfOn_def (w : EReal) (f : ℝ → ℝ) (y : ℝ) :
    invClassKInfOn w f y = if 0 ≤ y then Function.invFunOn f (penaltyDom w) y else 0 := rfl

theorem invClassKInfOn_of_neg (w : EReal) (f : ℝ → ℝ) {y : ℝ} (hy : y < 0) :
    invClassKInfOn w f y = 0 := by simp [invClassKInfOn, not_le.mpr hy]

theorem invClassKInfOn_mem_penaltyDom {w : EReal} {f : ℝ → ℝ} (hf : IsClassKInfOn w f) {y : ℝ}
    (hy : 0 ≤ y) : invClassKInfOn w f y ∈ penaltyDom w := by
  simp only [invClassKInfOn, hy, ↓reduceIte]; exact Function.invFunOn_mem (hf.exists_of_nonneg hy)

theorem apply_invClassKInfOn {w : EReal} {f : ℝ → ℝ} (hf : IsClassKInfOn w f) {y : ℝ}
    (hy : 0 ≤ y) : f (invClassKInfOn w f y) = y := by
  simp only [invClassKInfOn, hy, ↓reduceIte]; exact Function.invFunOn_eq (hf.exists_of_nonneg hy)

theorem invClassKInfOn_apply {w : EReal} {f : ℝ → ℝ} (hf : IsClassKInfOn w f) {x : ℝ}
    (hx : x ∈ penaltyDom w) : invClassKInfOn w f (f x) = x := by
  have hy : 0 ≤ f x := hf.nonneg hx
  exact hf.strictMonoOn.injOn (invClassKInfOn_mem_penaltyDom hf hy) hx (apply_invClassKInfOn hf hy)

theorem invClassKInfOn_zero {w : EReal} {f : ℝ → ℝ} (hf : IsClassKInfOn w f) :
    invClassKInfOn w f 0 = 0 := by
  simpa [hf.map_zero] using invClassKInfOn_apply hf (zero_mem_penaltyDom hf.pos_bound)

theorem invClassKInfOn_of_nonpos {w : EReal} {f : ℝ → ℝ} (hf : IsClassKInfOn w f) {y : ℝ}
    (hy : y ≤ 0) : invClassKInfOn w f y = 0 := by
  rcases eq_or_lt_of_le hy with rfl | hlt
  · exact invClassKInfOn_zero hf
  · exact invClassKInfOn_of_neg w f hlt

theorem invClassKInfOn_nonneg {w : EReal} {f : ℝ → ℝ} (hf : IsClassKInfOn w f) (y : ℝ) :
    0 ≤ invClassKInfOn w f y := by
  by_cases hy : 0 ≤ y
  · exact (invClassKInfOn_mem_penaltyDom hf hy).1
  · simp [invClassKInfOn_of_neg w f (not_le.mp hy)]

theorem invClassKInfOn_coe_lt {w : EReal} {f : ℝ → ℝ} (hf : IsClassKInfOn w f) (y : ℝ) :
    (invClassKInfOn w f y : EReal) < w := by
  by_cases hy : 0 ≤ y
  · exact (invClassKInfOn_mem_penaltyDom hf hy).2
  · simpa [invClassKInfOn_of_neg w f (not_le.mp hy)] using hf.pos_bound

theorem invClassKInfOn_mem_penaltyDom_all {w : EReal} {f : ℝ → ℝ} (hf : IsClassKInfOn w f)
    (y : ℝ) : invClassKInfOn w f y ∈ penaltyDom w :=
  ⟨invClassKInfOn_nonneg hf y, invClassKInfOn_coe_lt hf y⟩

theorem invClassKInfOn_eq_iff {w : EReal} {f : ℝ → ℝ} (hf : IsClassKInfOn w f) {x y : ℝ}
    (hx : x ∈ penaltyDom w) (hy : 0 ≤ y) : invClassKInfOn w f y = x ↔ f x = y :=
  ⟨fun h ↦ h ▸ apply_invClassKInfOn hf hy, fun h ↦ h ▸ invClassKInfOn_apply hf hx⟩

theorem invClassKInfOn_congr {w : EReal} {f₁ f₂ : ℝ → ℝ} (hf₁ : IsClassKInfOn w f₁)
    (heq : Set.EqOn f₁ f₂ (penaltyDom w)) : invClassKInfOn w f₁ = invClassKInfOn w f₂ := by
  have hf₂ : IsClassKInfOn w f₂ := hf₁.congr heq
  ext y
  by_cases hy : 0 ≤ y
  · refine (invClassKInfOn_eq_iff hf₁ (invClassKInfOn_mem_penaltyDom hf₂ hy) hy).mpr ?_
    rw [heq (invClassKInfOn_mem_penaltyDom hf₂ hy)]; exact apply_invClassKInfOn hf₂ hy
  · rw [invClassKInfOn_of_neg w f₁ (not_le.mp hy), invClassKInfOn_of_neg w f₂ (not_le.mp hy)]

theorem strictMonoOn_invClassKInfOn {w : EReal} {f : ℝ → ℝ} (hf : IsClassKInfOn w f) :
    StrictMonoOn (invClassKInfOn w f) (Set.Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hnot
  have hmono := hf.monotoneOn (invClassKInfOn_mem_penaltyDom hf hy₂)
    (invClassKInfOn_mem_penaltyDom hf hy₁) (not_lt.mp hnot)
  rw [apply_invClassKInfOn hf hy₂, apply_invClassKInfOn hf hy₁] at hmono; linarith

theorem invClassKInfOn_pos {w : EReal} {f : ℝ → ℝ} (hf : IsClassKInfOn w f) {y : ℝ} (hy : 0 < y) :
    0 < invClassKInfOn w f y := by
  simpa [invClassKInfOn_zero hf] using strictMonoOn_invClassKInfOn hf le_rfl hy.le hy

theorem monotone_invClassKInfOn {w : EReal} {f : ℝ → ℝ} (hf : IsClassKInfOn w f) :
    Monotone (invClassKInfOn w f) := fun y₁ y₂ hle ↦ by
  by_cases hy₁ : 0 ≤ y₁
  · exact (strictMonoOn_invClassKInfOn hf).monotoneOn hy₁ (hy₁.trans hle) hle
  · rw [invClassKInfOn_of_neg w f (not_le.mp hy₁)]; exact invClassKInfOn_nonneg hf y₂

private lemma exists_gt_in_penaltyDom {w : EReal} {x : ℝ} (hx : x ∈ penaltyDom w) {ε : ℝ}
    (hε : 0 < ε) : ∃ b ∈ penaltyDom w, x < b ∧ b < x + ε := by
  induction w using EReal.rec with
  | bot => exact absurd hx.2 (not_lt.mpr bot_le)
  | coe w₀ =>
    have hxw₀ : x < w₀ := EReal.coe_lt_coe_iff.mp hx.2
    let b : ℝ := min ((x + w₀) / 2) (x + ε / 2)
    have hxb : x < b := lt_min (by linarith) (by linarith)
    have hbw₀ : b < w₀ := (min_le_left _ _).trans_lt (by linarith)
    exact ⟨b, ⟨hx.1.trans hxb.le, EReal.coe_lt_coe_iff.mpr hbw₀⟩, hxb,
      (min_le_right _ _).trans_lt (by linarith)⟩
  | top =>
    let b : ℝ := x + ε / 2
    exact ⟨b, ⟨by dsimp [b]; linarith [hx.1], EReal.coe_lt_top b⟩,
      by dsimp [b]; linarith, by dsimp [b]; linarith⟩

theorem continuousOn_invClassKInfOn {w : EReal} {f : ℝ → ℝ} (hf : IsClassKInfOn w f) :
    ContinuousOn (invClassKInfOn w f) (Set.Ici 0) := by
  intro y₀ hy₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let x₀ : ℝ := invClassKInfOn w f y₀
  have hx₀ : x₀ ∈ penaltyDom w := invClassKInfOn_mem_penaltyDom hf hy₀
  have hx₀_app : f x₀ = y₀ := apply_invClassKInfOn hf hy₀
  rcases eq_or_lt_of_le hy₀ with rfl | hy₀_pos
  · obtain ⟨b, hb_mem, hb_pos, hb_lt⟩ :=
      exists_gt_in_penaltyDom (zero_mem_penaltyDom hf.pos_bound) hε
    rw [zero_add] at hb_lt
    refine ⟨f b, hf.pos hb_pos hb_mem.2, fun y hy hdist ↦ ?_⟩
    have hy_lt : y < f b := by
      have h1 : |y - 0| < f b := by simpa [Real.dist_eq] using hdist
      rwa [sub_zero, abs_of_nonneg hy] at h1
    have hlt := strictMonoOn_invClassKInfOn hf hy (hf.nonneg hb_mem) hy_lt
    rw [invClassKInfOn_apply hf hb_mem] at hlt
    rw [Real.dist_eq, invClassKInfOn_zero hf, sub_zero, abs_of_nonneg (invClassKInfOn_nonneg hf y)]
    exact hlt.trans hb_lt
  · have hx₀_pos : 0 < x₀ := invClassKInfOn_pos hf hy₀_pos
    let a : ℝ := max 0 (x₀ - ε / 2)
    have ha_lt_x₀ : a < x₀ := max_lt hx₀_pos (by linarith)
    have ha_mem : a ∈ penaltyDom w :=
      ⟨le_max_left _ _, (EReal.coe_lt_coe_iff.mpr ha_lt_x₀).trans hx₀.2⟩
    obtain ⟨b, hb_mem, hxb, hb_hi⟩ := exists_gt_in_penaltyDom hx₀ hε
    have hfa : f a < y₀ := hx₀_app ▸ hf.strictMonoOn ha_mem hx₀ ha_lt_x₀
    have hfb : y₀ < f b := hx₀_app ▸ hf.strictMonoOn hx₀ hb_mem hxb
    refine ⟨min (y₀ - f a) (f b - y₀), lt_min (sub_pos.mpr hfa) (sub_pos.mpr hfb),
      fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist
    have hy_lo : f a < y := by linarith [min_le_left (y₀ - f a) (f b - y₀)]
    have hy_hi : y < f b := by linarith [min_le_right (y₀ - f a) (f b - y₀)]
    have hlt_lo : a < invClassKInfOn w f y := by
      simpa [invClassKInfOn_apply hf ha_mem] using
        strictMonoOn_invClassKInfOn hf (hf.nonneg ha_mem) hy hy_lo
    have hlt_hi : invClassKInfOn w f y < b := by
      simpa [invClassKInfOn_apply hf hb_mem] using
        strictMonoOn_invClassKInfOn hf hy (hf.nonneg hb_mem) hy_hi
    have ha_ge : x₀ - ε / 2 ≤ a := le_max_right _ _
    rw [Real.dist_eq, abs_lt]
    change -ε < invClassKInfOn w f y - x₀ ∧ invClassKInfOn w f y - x₀ < ε
    exact ⟨by linarith, by linarith⟩

theorem continuous_invClassKInfOn {w : EReal} {f : ℝ → ℝ} (hf : IsClassKInfOn w f) :
    Continuous (invClassKInfOn w f) := by
  have hIic : ContinuousOn (invClassKInfOn w f) (Set.Iic 0) :=
    continuousOn_const.congr fun y hy ↦ invClassKInfOn_of_nonpos hf hy
  have hunion : ContinuousOn (invClassKInfOn w f) (Set.Iic 0 ∪ Set.Ici 0) :=
    hIic.union_of_isClosed (continuousOn_invClassKInfOn hf) isClosed_Iic isClosed_Ici
  rwa [Set.Iic_union_Ici, continuousOn_univ] at hunion

theorem isClassK_invClassKInfOn {w : EReal} {f : ℝ → ℝ} (hf : IsClassKInfOn w f) :
    ODE.IsClassK (invClassKInfOn w f) :=
  ⟨continuousOn_invClassKInfOn hf, invClassKInfOn_zero hf, strictMonoOn_invClassKInfOn hf⟩

theorem isClassKInf_invClassKInfOn_top {f : ℝ → ℝ} (hf : IsClassKInfOn ⊤ f) :
    ODE.IsClassKInf (invClassKInfOn ⊤ f) := by
  refine ⟨isClassK_invClassKInfOn hf, Filter.tendsto_atTop_atTop.mpr fun M ↦ ?_⟩
  let N : ℝ := max M 0
  have hN_mem : N ∈ penaltyDom ⊤ := by simp [N]
  refine ⟨f N, fun y hy ↦ ?_⟩
  have hmono := monotone_invClassKInfOn hf hy
  rw [invClassKInfOn_apply hf hN_mem] at hmono
  exact (le_max_left M 0).trans hmono

/-! ## 2. Admissible Inverse-Optimal Penalties and the Legendre–Fenchel Transform -/

/-- Derivative of a penalty function `μ` within `penaltyDom w`. -/
noncomputable def derivPenalty (w : EReal) (μ : ℝ → ℝ) : ℝ → ℝ := derivWithin μ (penaltyDom w)
theorem derivPenalty_def (w : EReal) (μ : ℝ → ℝ) :
    derivPenalty w μ = derivWithin μ (penaltyDom w) := rfl
theorem derivPenalty_apply (w : EReal) (μ : ℝ → ℝ) (s : ℝ) :
    derivPenalty w μ s = derivWithin μ (penaltyDom w) s := rfl

/-- Explicit derivative witness `μ'` for an inverse-optimal penalty `μ` of class
$\mathcal{K}_\infty[0, w)$. -/
def IsIOCPenalty (w : EReal) (μ μ' : ℝ → ℝ) : Prop :=
  IsClassKInfOn w μ ∧ IsClassKInfOn w μ' ∧
    ∀ s ∈ penaltyDom w, HasDerivWithinAt μ (μ' s) (penaltyDom w) s
theorem isIOCPenalty_def (w : EReal) (μ μ' : ℝ → ℝ) :
    IsIOCPenalty w μ μ' = (IsClassKInfOn w μ ∧ IsClassKInfOn w μ' ∧
      ∀ s ∈ penaltyDom w, HasDerivWithinAt μ (μ' s) (penaltyDom w) s) := rfl
@[simp, grind =] theorem isIOCPenalty_iff {w : EReal} {μ μ' : ℝ → ℝ} :
    IsIOCPenalty w μ μ' ↔ IsClassKInfOn w μ ∧ IsClassKInfOn w μ' ∧
      ∀ s ∈ penaltyDom w, HasDerivWithinAt μ (μ' s) (penaltyDom w) s := Iff.rfl

/-- Admissible inverse-optimal penalty `μ` on `[0, w)`: both `μ` and its within-domain derivative
`derivWithin μ (penaltyDom w)` belong to class $\mathcal{K}_\infty[0, w)$, and `μ` has within-domain
derivative `derivWithin μ (penaltyDom w) s` at every `s ∈ penaltyDom w`. -/
def IsAdmissiblePenalty (w : EReal) (μ : ℝ → ℝ) : Prop :=
  IsIOCPenalty w μ (derivWithin μ (penaltyDom w))
theorem isAdmissiblePenalty_def (w : EReal) (μ : ℝ → ℝ) :
    IsAdmissiblePenalty w μ = IsIOCPenalty w μ (derivWithin μ (penaltyDom w)) := rfl
@[simp, grind =] theorem isAdmissiblePenalty_iff {w : EReal} {μ : ℝ → ℝ} :
    IsAdmissiblePenalty w μ ↔ IsClassKInfOn w μ ∧ IsClassKInfOn w (derivWithin μ (penaltyDom w)) ∧
      ∀ s ∈ penaltyDom w,
        HasDerivWithinAt μ (derivWithin μ (penaltyDom w) s) (penaltyDom w) s := Iff.rfl

/-- Canonical inverse `(μ')⁻¹` of the penalty derivative `derivWithin μ (penaltyDom w)`. -/
noncomputable def invDerivPenalty (w : EReal) (μ : ℝ → ℝ) : ℝ → ℝ :=
  invClassKInfOn w (derivWithin μ (penaltyDom w))
theorem invDerivPenalty_def (w : EReal) (μ : ℝ → ℝ) :
    invDerivPenalty w μ = invClassKInfOn w (derivWithin μ (penaltyDom w)) := rfl
theorem invDerivPenalty_apply (w : EReal) (μ : ℝ → ℝ) (s : ℝ) :
    invDerivPenalty w μ s = invClassKInfOn w (derivWithin μ (penaltyDom w)) s := rfl

/-- Legendre–Fenchel transform `ℓμ(s) = ∫₀ˢ (μ')⁻¹(τ) dτ` of an inverse-optimal penalty `μ`. -/
noncomputable def legendreFenchel (w : EReal) (μ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..s, invDerivPenalty w μ τ
theorem legendreFenchel_def (w : EReal) (μ : ℝ → ℝ) (s : ℝ) :
    legendreFenchel w μ s = ∫ τ in (0 : ℝ)..s, invDerivPenalty w μ τ := rfl
@[simp] theorem legendreFenchel_zero (w : EReal) (μ : ℝ → ℝ) : legendreFenchel w μ 0 = 0 :=
  intervalIntegral.integral_same

theorem IsIOCPenalty.derivWithin_eq {w : EReal} {μ μ' : ℝ → ℝ} (h : IsIOCPenalty w μ μ') {s : ℝ}
    (hs : s ∈ penaltyDom w) : derivWithin μ (penaltyDom w) s = μ' s :=
  (h.2.2 s hs).derivWithin (uniqueDiffOn_penaltyDom w s hs)
theorem IsIOCPenalty.eqOn_derivWithin {w : EReal} {μ μ' : ℝ → ℝ} (h : IsIOCPenalty w μ μ') :
    Set.EqOn μ' (derivWithin μ (penaltyDom w)) (penaltyDom w) :=
  fun _ hs ↦ (h.derivWithin_eq hs).symm
theorem IsIOCPenalty.isAdmissiblePenalty {w : EReal} {μ μ' : ℝ → ℝ} (h : IsIOCPenalty w μ μ') :
    IsAdmissiblePenalty w μ :=
  ⟨h.1, h.2.1.congr h.eqOn_derivWithin, fun s hs ↦ h.derivWithin_eq hs ▸ h.2.2 s hs⟩
theorem IsIOCPenalty.invDerivPenalty_eq {w : EReal} {μ μ' : ℝ → ℝ} (h : IsIOCPenalty w μ μ') :
    invDerivPenalty w μ = invClassKInfOn w μ' :=
  (invClassKInfOn_congr h.2.1 h.eqOn_derivWithin).symm
theorem IsAdmissiblePenalty.of_hasDerivWithinAt {w : EReal} {μ μ' : ℝ → ℝ}
    (hμ : IsClassKInfOn w μ) (hμ' : IsClassKInfOn w μ')
    (hd : ∀ s ∈ penaltyDom w, HasDerivWithinAt μ (μ' s) (penaltyDom w) s) :
    IsAdmissiblePenalty w μ := IsIOCPenalty.isAdmissiblePenalty ⟨hμ, hμ', hd⟩
theorem IsAdmissiblePenalty.of_hasDerivAt {w : EReal} {μ μ' : ℝ → ℝ}
    (hμ : IsClassKInfOn w μ) (hμ' : IsClassKInfOn w μ')
    (hd : ∀ s ∈ penaltyDom w, HasDerivAt μ (μ' s) s) :
    IsAdmissiblePenalty w μ :=
  IsAdmissiblePenalty.of_hasDerivWithinAt hμ hμ' fun s hs ↦ (hd s hs).hasDerivWithinAt

namespace IsAdmissiblePenalty

variable {w : EReal} {μ : ℝ → ℝ}

theorem isClassKInfOn (hμ : IsAdmissiblePenalty w μ) : IsClassKInfOn w μ := hμ.1
theorem isClassKInfOn_derivWithin (hμ : IsAdmissiblePenalty w μ) :
    IsClassKInfOn w (derivWithin μ (penaltyDom w)) := hμ.2.1
theorem hasDerivWithinAt (hμ : IsAdmissiblePenalty w μ) {s : ℝ} (hs : s ∈ penaltyDom w) :
    HasDerivWithinAt μ (derivWithin μ (penaltyDom w) s) (penaltyDom w) s := hμ.2.2 s hs
theorem hasDerivAt_of_pos (hμ : IsAdmissiblePenalty w μ) {s : ℝ} (hs0 : 0 < s)
    (hsw : (s : EReal) < w) : HasDerivAt μ (derivWithin μ (penaltyDom w) s) s :=
  (hμ.hasDerivWithinAt ⟨hs0.le, hsw⟩).hasDerivAt (penaltyDom_mem_nhds hs0 hsw)
theorem continuous_invDerivPenalty (hμ : IsAdmissiblePenalty w μ) :
    Continuous (invDerivPenalty w μ) := continuous_invClassKInfOn hμ.isClassKInfOn_derivWithin
theorem isClassK_invDerivPenalty (hμ : IsAdmissiblePenalty w μ) :
    ODE.IsClassK (invDerivPenalty w μ) := isClassK_invClassKInfOn hμ.isClassKInfOn_derivWithin
theorem invDerivPenalty_zero (hμ : IsAdmissiblePenalty w μ) : invDerivPenalty w μ 0 = 0 :=
  invClassKInfOn_zero hμ.isClassKInfOn_derivWithin
theorem invDerivPenalty_of_nonpos (hμ : IsAdmissiblePenalty w μ) {s : ℝ} (hs : s ≤ 0) :
    invDerivPenalty w μ s = 0 := invClassKInfOn_of_nonpos hμ.isClassKInfOn_derivWithin hs
theorem invDerivPenalty_nonneg (hμ : IsAdmissiblePenalty w μ) (s : ℝ) :
    0 ≤ invDerivPenalty w μ s := invClassKInfOn_nonneg hμ.isClassKInfOn_derivWithin s
theorem invDerivPenalty_pos (hμ : IsAdmissiblePenalty w μ) {s : ℝ} (hs : 0 < s) :
    0 < invDerivPenalty w μ s := invClassKInfOn_pos hμ.isClassKInfOn_derivWithin hs
theorem invDerivPenalty_mem_penaltyDom (hμ : IsAdmissiblePenalty w μ) (s : ℝ) :
    invDerivPenalty w μ s ∈ penaltyDom w :=
  invClassKInfOn_mem_penaltyDom_all hμ.isClassKInfOn_derivWithin s
theorem invDerivPenalty_coe_lt (hμ : IsAdmissiblePenalty w μ) (s : ℝ) :
    (invDerivPenalty w μ s : EReal) < w := invClassKInfOn_coe_lt hμ.isClassKInfOn_derivWithin s
theorem derivWithin_invDerivPenalty (hμ : IsAdmissiblePenalty w μ) {s : ℝ} (hs : 0 ≤ s) :
    derivWithin μ (penaltyDom w) (invDerivPenalty w μ s) = s :=
  apply_invClassKInfOn hμ.isClassKInfOn_derivWithin hs
theorem invDerivPenalty_derivWithin (hμ : IsAdmissiblePenalty w μ) {a : ℝ} (ha : a ∈ penaltyDom w) :
    invDerivPenalty w μ (derivWithin μ (penaltyDom w) a) = a :=
  invClassKInfOn_apply hμ.isClassKInfOn_derivWithin ha

end IsAdmissiblePenalty

/-- Fundamental Theorem of Calculus for `legendreFenchel`: at every `s : ℝ`, `legendreFenchel w μ`
has derivative `invDerivPenalty w μ s`. -/
theorem hasDerivAt_legendreFenchel {w : EReal} {μ : ℝ → ℝ} (hμ : IsAdmissiblePenalty w μ)
    (s : ℝ) : HasDerivAt (legendreFenchel w μ) (invDerivPenalty w μ s) s :=
  intervalIntegral.integral_hasDerivAt_right
    (hμ.continuous_invDerivPenalty.intervalIntegrable 0 s)
    (hμ.continuous_invDerivPenalty.stronglyMeasurableAtFilter _ _)
    hμ.continuous_invDerivPenalty.continuousAt

theorem hasDerivAt_legendreFenchel_zero {w : EReal} {μ : ℝ → ℝ} (hμ : IsAdmissiblePenalty w μ) :
    HasDerivAt (legendreFenchel w μ) 0 0 := by
  simpa [hμ.invDerivPenalty_zero] using hasDerivAt_legendreFenchel hμ 0

theorem hasDerivWithinAt_legendreFenchel_Ici {w : EReal} {μ : ℝ → ℝ}
    (hμ : IsAdmissiblePenalty w μ) (s : ℝ) :
    HasDerivWithinAt (legendreFenchel w μ) (invDerivPenalty w μ s) (Set.Ici 0) s :=
  (hasDerivAt_legendreFenchel hμ s).hasDerivWithinAt

theorem continuous_legendreFenchel {w : EReal} {μ : ℝ → ℝ} (hμ : IsAdmissiblePenalty w μ) :
    Continuous (legendreFenchel w μ) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_legendreFenchel hμ s).continuousAt

theorem legendreFenchel_of_nonpos {w : EReal} {μ : ℝ → ℝ} (hμ : IsAdmissiblePenalty w μ) {s : ℝ}
    (hs : s ≤ 0) : legendreFenchel w μ s = 0 := by
  rw [legendreFenchel_def]
  have hzero : ∫ τ in (0 : ℝ)..s, invDerivPenalty w μ τ = ∫ _ in (0 : ℝ)..s, (0 : ℝ) :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [Set.uIcc_of_ge hs] at hτ
      exact hμ.invDerivPenalty_of_nonpos hτ.2
  rw [hzero, intervalIntegral.integral_zero]

/-- For every admissible penalty `μ` of class $\mathcal{K}_\infty[0, w)` (including finite `w`),
its Legendre–Fenchel transform `legendreFenchel w μ` belongs to `ODE.IsClassKInf` on `[0, ∞)`. -/
theorem isClassKInf_legendreFenchel {w : EReal} {μ : ℝ → ℝ} (hμ : IsAdmissiblePenalty w μ) :
    ODE.IsClassKInf (legendreFenchel w μ) := by
  have hstrict : StrictMonoOn (legendreFenchel w μ) (Set.Ici 0) := by
    intro s₁ hs₁ s₂ _ hlt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (legendreFenchel w μ)
      (invDerivPenalty w μ) hlt (continuous_legendreFenchel hμ).continuousOn
      fun x _ ↦ hasDerivAt_legendreFenchel hμ x
    have hc_pos : 0 < invDerivPenalty w μ c := hμ.invDerivPenalty_pos (hs₁.trans_lt hc.1)
    have hsub : 0 < s₂ - s₁ := sub_pos.mpr hlt
    rw [eq_div_iff hsub.ne'] at hslope
    linarith [mul_pos hc_pos hsub]
  refine ⟨⟨(continuous_legendreFenchel hμ).continuousOn, legendreFenchel_zero w μ, hstrict⟩,
    Filter.tendsto_atTop_atTop.mpr fun M ↦ ?_⟩
  have hg1 : 0 < invDerivPenalty w μ 1 := hμ.invDerivPenalty_pos zero_lt_one
  let S : ℝ := 1 + max M 0 / invDerivPenalty w μ 1 + 1
  refine ⟨S, fun s hs ↦ ?_⟩
  have h1s : 1 < s := by
    have hdiv : 0 ≤ max M 0 / invDerivPenalty w μ 1 := div_nonneg (le_max_right M 0) hg1.le
    dsimp [S] at hs; linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (legendreFenchel w μ)
    (invDerivPenalty w μ) h1s (continuous_legendreFenchel hμ).continuousOn
    fun x _ ↦ hasDerivAt_legendreFenchel hμ x
  have hsub : 0 < s - 1 := sub_pos.mpr h1s
  rw [eq_div_iff hsub.ne'] at hslope
  have hge_c : invDerivPenalty w μ 1 ≤ invDerivPenalty w μ c :=
    monotone_invClassKInfOn hμ.isClassKInfOn_derivWithin hc.1.le
  have hℓ1 : 0 ≤ legendreFenchel w μ 1 := by
    simpa [legendreFenchel_zero w μ] using
      hstrict.monotoneOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0) zero_le_one zero_le_one
  have hprod : max M 0 ≤ invDerivPenalty w μ 1 * (s - 1) := by
    have hs' : max M 0 / invDerivPenalty w μ 1 ≤ s - 1 := by dsimp [S] at hs; linarith
    calc
      max M 0 = invDerivPenalty w μ 1 * (max M 0 / invDerivPenalty w μ 1) :=
        (mul_div_cancel₀ _ hg1.ne').symm
      _ ≤ invDerivPenalty w μ 1 * (s - 1) := mul_le_mul_of_nonneg_left hs' hg1.le
  have hprod' : invDerivPenalty w μ 1 * (s - 1) ≤ invDerivPenalty w μ c * (s - 1) :=
    mul_le_mul_of_nonneg_right hge_c hsub.le
  linarith [le_max_left M 0]

theorem legendreFenchel_nonneg {w : EReal} {μ : ℝ → ℝ} (hμ : IsAdmissiblePenalty w μ) {s : ℝ}
    (hs : 0 ≤ s) : 0 ≤ legendreFenchel w μ s :=
  (isClassKInf_legendreFenchel hμ).isClassK.nonneg hs

theorem legendreFenchel_pos {w : EReal} {μ : ℝ → ℝ} (hμ : IsAdmissiblePenalty w μ) {s : ℝ}
    (hs : 0 < s) : 0 < legendreFenchel w μ s :=
  (isClassKInf_legendreFenchel hμ).isClassK.pos hs

/-- L'Hôpital / zero-derivative slope limit: `legendreFenchel w μ s / s → 0` as `s → 0⁺`. -/
theorem tendsto_legendreFenchel_div_nhdsGT_zero {w : EReal} {μ : ℝ → ℝ}
    (hμ : IsAdmissiblePenalty w μ) :
    Tendsto (fun s ↦ legendreFenchel w μ s / s) (𝓝[>] 0) (𝓝 0) := by
  have hd := (hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_legendreFenchel_zero hμ)).mono_left
    (nhdsWithin_mono (0 : ℝ) fun s (hs : s ∈ Set.Ioi 0) ↦ ne_of_gt hs)
  simpa [legendreFenchel_zero, div_eq_inv_mul] using hd

/-- Scalar damping quotient `(ℓμ(|τ|) / |τ|) * sign(τ)` extended continuously by `0` at `τ = 0`. -/
noncomputable def dampingGain (w : EReal) (μ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  if τ = 0 then 0 else (legendreFenchel w μ |τ| / |τ|) * Real.sign τ

theorem dampingGain_def (w : EReal) (μ : ℝ → ℝ) (τ : ℝ) :
    dampingGain w μ τ = if τ = 0 then 0 else (legendreFenchel w μ |τ| / |τ|) * Real.sign τ := rfl

@[simp]
theorem dampingGain_zero (w : EReal) (μ : ℝ → ℝ) : dampingGain w μ 0 = 0 := by simp [dampingGain]

theorem dampingGain_eq_div_mul_sign (w : EReal) (μ : ℝ → ℝ) (τ : ℝ) :
    dampingGain w μ τ = (legendreFenchel w μ |τ| / |τ|) * Real.sign τ := by
  by_cases hτ : τ = 0 <;> simp [dampingGain, hτ]

theorem dampingGain_eq_div (w : EReal) (μ : ℝ → ℝ) (τ : ℝ) :
    dampingGain w μ τ = legendreFenchel w μ |τ| / τ := by
  rcases lt_trichotomy τ 0 with hlt | rfl | hgt
  · rw [dampingGain_eq_div_mul_sign, abs_of_neg hlt, Real.sign_of_neg hlt]; ring
  · simp [dampingGain_zero]
  · rw [dampingGain_eq_div_mul_sign, abs_of_pos hgt, Real.sign_of_pos hgt, mul_one]

theorem mul_dampingGain (w : EReal) (μ : ℝ → ℝ) (τ : ℝ) :
    τ * dampingGain w μ τ = legendreFenchel w μ |τ| := by
  by_cases hτ : τ = 0
  · subst hτ; simp
  · rw [dampingGain_eq_div, mul_div_cancel₀ _ hτ]

theorem abs_dampingGain_le_invDerivPenalty {w : EReal} {μ : ℝ → ℝ} (hμ : IsAdmissiblePenalty w μ)
    (τ : ℝ) : |dampingGain w μ τ| ≤ invDerivPenalty w μ |τ| := by
  by_cases hτ : τ = 0
  · subst hτ; simp [hμ.invDerivPenalty_zero]
  · have hpos : 0 < |τ| := abs_pos.mpr hτ
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (legendreFenchel w μ)
      (invDerivPenalty w μ) hpos (continuous_legendreFenchel hμ).continuousOn
      fun x _ ↦ hasDerivAt_legendreFenchel hμ x
    rw [legendreFenchel_zero, sub_zero, sub_zero] at hslope
    have hnonneg : 0 ≤ legendreFenchel w μ |τ| := legendreFenchel_nonneg hμ hpos.le
    rw [dampingGain_eq_div, abs_div, abs_of_nonneg hnonneg, ← hslope]
    exact monotone_invClassKInfOn hμ.isClassKInfOn_derivWithin hc.2.le

/-- Global continuity of `dampingGain w μ` on `ℝ`. -/
theorem continuous_dampingGain {w : EReal} {μ : ℝ → ℝ} (hμ : IsAdmissiblePenalty w μ) :
    Continuous (dampingGain w μ) := by
  refine continuous_iff_continuousAt.mpr fun τ₀ ↦ ?_
  by_cases hτ₀ : τ₀ = 0
  · subst hτ₀
    rw [ContinuousAt, dampingGain_zero]
    have hupper : Tendsto (fun τ : ℝ ↦ invDerivPenalty w μ |τ|) (𝓝 0) (𝓝 0) := by
      simpa [Function.comp_def, hμ.invDerivPenalty_zero] using
        (hμ.continuous_invDerivPenalty.comp continuous_abs).tendsto 0
    exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun τ ↦ norm_nonneg _)
        (fun τ ↦ by simpa using abs_dampingGain_le_invDerivPenalty hμ τ) hupper
  · have heq : dampingGain w μ = fun τ ↦ legendreFenchel w μ |τ| / τ :=
      funext (dampingGain_eq_div w μ)
    rw [heq]
    exact ((continuous_legendreFenchel hμ).comp continuous_abs).continuousAt.div
      continuousAt_id hτ₀

/-- Scalar inverse-optimal gain `(μ')⁻¹(|τ|) * sign(τ)`. -/
noncomputable def optimalGain (w : EReal) (μ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  invDerivPenalty w μ |τ| * Real.sign τ

theorem optimalGain_def (w : EReal) (μ : ℝ → ℝ) (τ : ℝ) :
    optimalGain w μ τ = invDerivPenalty w μ |τ| * Real.sign τ := rfl

@[simp, grind =]
theorem optimalGain_apply (w : EReal) (μ : ℝ → ℝ) (τ : ℝ) :
    optimalGain w μ τ = invDerivPenalty w μ |τ| * Real.sign τ := rfl

theorem optimalGain_zero (w : EReal) (μ : ℝ → ℝ) : optimalGain w μ 0 = 0 := by simp [optimalGain]

private lemma mul_sign_eq_abs (τ : ℝ) : τ * Real.sign τ = |τ| := by
  rcases lt_trichotomy τ 0 with hlt | rfl | hgt
  · simp [Real.sign_of_neg hlt, abs_of_neg hlt]
  · simp
  · simp [Real.sign_of_pos hgt, abs_of_pos hgt]

theorem mul_optimalGain (w : EReal) (μ : ℝ → ℝ) (τ : ℝ) :
    τ * optimalGain w μ τ = |τ| * invDerivPenalty w μ |τ| := by
  calc
    τ * (invDerivPenalty w μ |τ| * Real.sign τ) = (τ * Real.sign τ) * invDerivPenalty w μ |τ| := by
      ring
    _ = |τ| * invDerivPenalty w μ |τ| := by rw [mul_sign_eq_abs]

theorem abs_optimalGain {w : EReal} {μ : ℝ → ℝ} (hμ : IsAdmissiblePenalty w μ) (τ : ℝ) :
    |optimalGain w μ τ| = invDerivPenalty w μ |τ| := by
  rcases lt_trichotomy τ 0 with hlt | rfl | hgt
  · rw [optimalGain_def, Real.sign_of_neg hlt, mul_neg_one, abs_neg,
      abs_of_nonneg (hμ.invDerivPenalty_nonneg _)]
  · simp [hμ.invDerivPenalty_zero]
  · rw [optimalGain_def, Real.sign_of_pos hgt, mul_one,
      abs_of_nonneg (hμ.invDerivPenalty_nonneg _)]

theorem abs_optimalGain_mem_penaltyDom {w : EReal} {μ : ℝ → ℝ} (hμ : IsAdmissiblePenalty w μ)
    (τ : ℝ) : |optimalGain w μ τ| ∈ penaltyDom w := by
  rw [abs_optimalGain hμ]
  exact hμ.invDerivPenalty_mem_penaltyDom |τ|

theorem abs_optimalGain_coe_lt {w : EReal} {μ : ℝ → ℝ} (hμ : IsAdmissiblePenalty w μ) (τ : ℝ) :
    ((|optimalGain w μ τ| : ℝ) : EReal) < w :=
  (abs_optimalGain_mem_penaltyDom hμ τ).2

theorem optimalGain_coe_lt {w : EReal} {μ : ℝ → ℝ} (hμ : IsAdmissiblePenalty w μ) (τ : ℝ) :
    (optimalGain w μ τ : EReal) < w :=
  (EReal.coe_le_coe_iff.mpr (le_abs_self _)).trans_lt (abs_optimalGain_coe_lt hμ τ)

/-- Global continuity of `optimalGain w μ` on `ℝ`. -/
theorem continuous_optimalGain {w : EReal} {μ : ℝ → ℝ} (hμ : IsAdmissiblePenalty w μ) :
    Continuous (optimalGain w μ) := by
  refine continuous_iff_continuousAt.mpr fun τ₀ ↦ ?_
  rcases lt_trichotomy τ₀ 0 with hlt | rfl | hgt
  · have hev : optimalGain w μ =ᶠ[𝓝 τ₀] fun τ ↦ -invDerivPenalty w μ |τ| := by
      filter_upwards [Iio_mem_nhds hlt] with τ hτ
      simp [optimalGain, Real.sign_of_neg hτ]
    exact ((hμ.continuous_invDerivPenalty.comp continuous_abs).neg.continuousAt).congr hev.symm
  · rw [ContinuousAt, optimalGain_zero]
    have hupper : Tendsto (fun τ : ℝ ↦ invDerivPenalty w μ |τ|) (𝓝 0) (𝓝 0) := by
      simpa [Function.comp_def, hμ.invDerivPenalty_zero] using
        (hμ.continuous_invDerivPenalty.comp continuous_abs).tendsto 0
    exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun τ ↦ norm_nonneg _)
        (fun τ ↦ by simpa [Real.norm_eq_abs] using (abs_optimalGain hμ τ).le) hupper
  · have hev : optimalGain w μ =ᶠ[𝓝 τ₀] fun τ ↦ invDerivPenalty w μ |τ| := by
      filter_upwards [Ioi_mem_nhds hgt] with τ hτ
      simp [optimalGain, Real.sign_of_pos hτ]
    exact ((hμ.continuous_invDerivPenalty.comp continuous_abs).continuousAt).congr hev.symm

/-- Legendre–Fenchel conjugate identity on `penaltyDom w`:
`a * μ'(a) = μ(a) + ℓμ(μ'(a))` for all `a ∈ penaltyDom w` (with zero second-derivative assumptions
on `μ`). -/
theorem mul_derivWithin_eq_add_legendreFenchel {w : EReal} {μ : ℝ → ℝ}
    (hμ : IsAdmissiblePenalty w μ) {a : ℝ} (ha : a ∈ penaltyDom w) :
    a * derivWithin μ (penaltyDom w) a =
      μ a + legendreFenchel w μ (derivWithin μ (penaltyDom w) a) := by
  let f : ℝ → ℝ := derivWithin μ (penaltyDom w)
  let g : ℝ → ℝ := invDerivPenalty w μ
  let D : ℝ → ℝ := fun x ↦ μ x + legendreFenchel w μ (f x) - x * f x
  have hD0 : D 0 = 0 := by
    simp [D, f, hμ.isClassKInfOn.map_zero, hμ.isClassKInfOn_derivWithin.map_zero]
  have hD_lip_le : ∀ {x₁ x₂ : ℝ}, x₁ ∈ penaltyDom w → x₂ ∈ penaltyDom w → x₁ ≤ x₂ →
      |D x₂ - D x₁| ≤ (x₂ - x₁) * (f x₂ - f x₁) := by
    intro x₁ x₂ hx₁ hx₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · have hIcc : Set.Icc x₁ x₂ ⊆ penaltyDom w :=
        (convex_penaltyDom w).ordConnected.out hx₁ hx₂
      obtain ⟨c, hc, hμ_slope⟩ := exists_hasDerivAt_eq_slope μ f hlt
        (hμ.isClassKInfOn.continuousOn.mono hIcc) fun z hz ↦
          hμ.hasDerivAt_of_pos (hx₁.1.trans_lt hz.1)
            ((EReal.coe_lt_coe_iff.mpr hz.2).trans hx₂.2)
      have hsub : 0 < x₂ - x₁ := sub_pos.mpr hlt
      rw [eq_div_iff hsub.ne'] at hμ_slope
      have hc_mem : c ∈ penaltyDom w := hIcc ⟨hc.1.le, hc.2.le⟩
      have hfc_lo : f x₁ ≤ f c := hμ.isClassKInfOn_derivWithin.monotoneOn hx₁ hc_mem hc.1.le
      have hfc_hi : f c ≤ f x₂ := hμ.isClassKInfOn_derivWithin.monotoneOn hc_mem hx₂ hc.2.le
      have hμ_lo : f x₁ * (x₂ - x₁) ≤ μ x₂ - μ x₁ :=
        hμ_slope ▸ mul_le_mul_of_nonneg_right hfc_lo hsub.le
      have hμ_hi : μ x₂ - μ x₁ ≤ f x₂ * (x₂ - x₁) :=
        hμ_slope ▸ mul_le_mul_of_nonneg_right hfc_hi hsub.le
      have hflt : f x₁ < f x₂ := hμ.isClassKInfOn_derivWithin.strictMonoOn hx₁ hx₂ hlt
      obtain ⟨η, hη, hℓ_slope⟩ := exists_hasDerivAt_eq_slope (legendreFenchel w μ) g hflt
        (continuous_legendreFenchel hμ).continuousOn
        fun y _ ↦ hasDerivAt_legendreFenchel hμ y
      have hfsub : 0 < f x₂ - f x₁ := sub_pos.mpr hflt
      rw [eq_div_iff hfsub.ne'] at hℓ_slope
      have hgη_lo : x₁ ≤ g η := by
        simpa [g, f, ← invDerivPenalty_def, hμ.invDerivPenalty_derivWithin hx₁] using
          monotone_invClassKInfOn hμ.isClassKInfOn_derivWithin hη.1.le
      have hgη_hi : g η ≤ x₂ := by
        simpa [g, f, ← invDerivPenalty_def, hμ.invDerivPenalty_derivWithin hx₂] using
          monotone_invClassKInfOn hμ.isClassKInfOn_derivWithin hη.2.le
      have hℓ_lo : x₁ * (f x₂ - f x₁) ≤ legendreFenchel w μ (f x₂) - legendreFenchel w μ (f x₁) :=
        hℓ_slope ▸ mul_le_mul_of_nonneg_right hgη_lo hfsub.le
      have hℓ_hi : legendreFenchel w μ (f x₂) - legendreFenchel w μ (f x₁) ≤ x₂ * (f x₂ - f x₁) :=
        hℓ_slope ▸ mul_le_mul_of_nonneg_right hgη_hi hfsub.le
      rw [abs_le]
      dsimp only [D]
      constructor <;> nlinarith
  have hD_bound : ∀ {x₁ x₂ : ℝ}, x₁ ∈ penaltyDom w → x₂ ∈ penaltyDom w →
      |D x₂ - D x₁| ≤ |x₂ - x₁| * |f x₂ - f x₁| := by
    intro x₁ x₂ hx₁ hx₂
    rcases le_total x₁ x₂ with hle | hle
    · have hf_le : f x₁ ≤ f x₂ := hμ.isClassKInfOn_derivWithin.monotoneOn hx₁ hx₂ hle
      rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hf_le)]
      exact hD_lip_le hx₁ hx₂ hle
    · have hf_le : f x₂ ≤ f x₁ := hμ.isClassKInfOn_derivWithin.monotoneOn hx₂ hx₁ hle
      rw [abs_sub_comm (D x₂) (D x₁), abs_sub_comm x₂ x₁, abs_sub_comm (f x₂) (f x₁),
        abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hf_le)]
      exact hD_lip_le hx₂ hx₁ hle
  have hD_deriv : ∀ x ∈ penaltyDom w, HasDerivWithinAt D 0 (penaltyDom w) x := by
    intro x hx
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hf_cont : Tendsto (fun z ↦ |f z - f x|) (𝓝[penaltyDom w \ {x}] x) (𝓝 0) := by
      have hc : ContinuousWithinAt f (penaltyDom w \ {x}) x :=
        (hμ.isClassKInfOn_derivWithin.continuousOn x hx).mono sdiff_subset
      simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hc
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hf_cont
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzx : z - x ≠ 0 := sub_ne_zero.mpr hz.2
    rw [Real.norm_eq_abs, slope_def_field, abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hzx)).mpr (by simpa [mul_comm] using hD_bound hx hz.1)
  have hD_cont_dom : ContinuousOn D (penaltyDom w) :=
    fun x hx ↦ (hD_deriv x hx).continuousWithinAt
  have hDa : D a = 0 := by
    rcases eq_or_lt_of_le ha.1 with rfl | ha_pos
    · exact hD0
    · have hIcc : Set.Icc 0 a ⊆ penaltyDom w :=
        (convex_penaltyDom w).ordConnected.out (zero_mem_penaltyDom hμ.isClassKInfOn.pos_bound) ha
      obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope D (fun _ ↦ (0 : ℝ)) ha_pos
        (hD_cont_dom.mono hIcc) fun z hz ↦
          (hD_deriv z (hIcc ⟨hz.1.le, hz.2.le⟩)).hasDerivAt
            (penaltyDom_mem_nhds hz.1 ((EReal.coe_lt_coe_iff.mpr hz.2).trans ha.2))
      rw [hD0, sub_zero, sub_zero, eq_div_iff ha_pos.ne'] at hslope
      linarith
  dsimp only [D, f] at hDa
  linarith

/-- Legendre–Fenchel conjugate identity for `s ≥ 0`:
`s * (μ')⁻¹(s) = ℓμ(s) + μ((μ')⁻¹(s))`. -/
theorem mul_invDerivPenalty_eq_legendreFenchel_add {w : EReal} {μ : ℝ → ℝ}
    (hμ : IsAdmissiblePenalty w μ) {s : ℝ} (hs : 0 ≤ s) :
    s * invDerivPenalty w μ s = legendreFenchel w μ s + μ (invDerivPenalty w μ s) := by
  have hid := mul_derivWithin_eq_add_legendreFenchel hμ (hμ.invDerivPenalty_mem_penaltyDom s)
  rw [hμ.derivWithin_invDerivPenalty hs] at hid
  linarith

theorem legendreFenchel_le_mul_invDerivPenalty {w : EReal} {μ : ℝ → ℝ}
    (hμ : IsAdmissiblePenalty w μ) {s : ℝ} (hs : 0 ≤ s) :
    legendreFenchel w μ s ≤ s * invDerivPenalty w μ s := by
  rw [mul_invDerivPenalty_eq_legendreFenchel_add hμ hs]
  linarith [hμ.isClassKInfOn.nonneg (hμ.invDerivPenalty_mem_penaltyDom s)]

private lemma legendreFenchel_young_pos_of_ne {w : EReal} {μ : ℝ → ℝ}
    (hμ : IsAdmissiblePenalty w μ) {a b : ℝ} (ha : a ∈ penaltyDom w) (hb : 0 ≤ b)
    (hne : a ≠ invDerivPenalty w μ b) :
    a * b < μ a + legendreFenchel w μ b := by
  let f : ℝ → ℝ := derivWithin μ (penaltyDom w)
  let aStar : ℝ := invDerivPenalty w μ b
  have haStar : aStar ∈ penaltyDom w := hμ.invDerivPenalty_mem_penaltyDom b
  have hfaStar : f aStar = b := hμ.derivWithin_invDerivPenalty hb
  have hid := mul_invDerivPenalty_eq_legendreFenchel_add hμ hb
  change b * aStar = legendreFenchel w μ b + μ aStar at hid
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hIcc : Set.Icc a aStar ⊆ penaltyDom w :=
      (convex_penaltyDom w).ordConnected.out ha haStar
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope μ f hlt
      (hμ.isClassKInfOn.continuousOn.mono hIcc) fun z hz ↦
        hμ.hasDerivAt_of_pos (ha.1.trans_lt hz.1)
          ((EReal.coe_lt_coe_iff.mpr hz.2).trans haStar.2)
    have hsub : 0 < aStar - a := sub_pos.mpr hlt
    rw [eq_div_iff hsub.ne'] at hslope
    have hfc_lt : f c < b :=
      hfaStar ▸ hμ.isClassKInfOn_derivWithin.strictMonoOn (hIcc ⟨hc.1.le, hc.2.le⟩) haStar hc.2
    have hmul_lt : f c * (aStar - a) < b * (aStar - a) := mul_lt_mul_of_pos_right hfc_lt hsub
    nlinarith
  · have hIcc : Set.Icc aStar a ⊆ penaltyDom w :=
      (convex_penaltyDom w).ordConnected.out haStar ha
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope μ f hgt
      (hμ.isClassKInfOn.continuousOn.mono hIcc) fun z hz ↦
        hμ.hasDerivAt_of_pos (haStar.1.trans_lt hz.1)
          ((EReal.coe_lt_coe_iff.mpr hz.2).trans ha.2)
    have hsub : 0 < a - aStar := sub_pos.mpr hgt
    rw [eq_div_iff hsub.ne'] at hslope
    have hfc_gt : b < f c :=
      hfaStar ▸ hμ.isClassKInfOn_derivWithin.strictMonoOn haStar (hIcc ⟨hc.1.le, hc.2.le⟩) hc.1
    have hmul_gt : b * (a - aStar) < f c * (a - aStar) := mul_lt_mul_of_pos_right hfc_gt hsub
    nlinarith

/-- Nonnegative generalized Young inequality: `a * b ≤ μ a + ℓμ(b)` for all `a ∈ penaltyDom w` and
`0 ≤ b`. -/
theorem legendreFenchel_young_nonneg {w : EReal} {μ : ℝ → ℝ} (hμ : IsAdmissiblePenalty w μ)
    {a b : ℝ} (ha : a ∈ penaltyDom w) (hb : 0 ≤ b) :
    a * b ≤ μ a + legendreFenchel w μ b := by
  by_cases h : a = invDerivPenalty w μ b
  · subst h
    linarith [mul_invDerivPenalty_eq_legendreFenchel_add hμ hb]
  · exact (legendreFenchel_young_pos_of_ne hμ ha hb h).le

/-- Strict equality characterization in the nonnegative generalized Young inequality:
for `a ∈ penaltyDom w` and `0 ≤ b`, `a * b = μ a + ℓμ(b)` holds if and only if
`a = invDerivPenalty w μ b`. -/
theorem legendreFenchel_young_eq_iff_nonneg {w : EReal} {μ : ℝ → ℝ}
    (hμ : IsAdmissiblePenalty w μ) {a b : ℝ} (ha : a ∈ penaltyDom w) (hb : 0 ≤ b) :
    a * b = μ a + legendreFenchel w μ b ↔ a = invDerivPenalty w μ b := by
  refine ⟨fun heq ↦ by_contra fun hne ↦ (legendreFenchel_young_pos_of_ne hμ ha hb hne).ne heq, ?_⟩
  rintro rfl
  linarith [mul_invDerivPenalty_eq_legendreFenchel_add hμ hb]

/-- Signed generalized Young inequality (`-(a * b) ≤ μ |a| + ℓμ(|b|)`) for all `a b : ℝ` with
`((|a| : ℝ) : EReal) < w`. -/
theorem legendreFenchel_young_neg {w : EReal} {μ : ℝ → ℝ} (hμ : IsAdmissiblePenalty w μ)
    {a b : ℝ} (ha : ((|a| : ℝ) : EReal) < w) :
    -(a * b) ≤ μ |a| + legendreFenchel w μ |b| := by
  have hab : -(a * b) ≤ |a| * |b| := by rw [← abs_mul]; exact neg_le_abs (a * b)
  exact hab.trans (legendreFenchel_young_nonneg hμ ⟨abs_nonneg a, ha⟩ (abs_nonneg b))

/-- Lower-bound inverse-optimal form `-μ |a| - ℓμ(|b|) ≤ a * b` for all `a b : ℝ` with
`((|a| : ℝ) : EReal) < w`. -/
theorem neg_penalty_sub_legendreFenchel_le_mul {w : EReal} {μ : ℝ → ℝ}
    (hμ : IsAdmissiblePenalty w μ) {a b : ℝ} (ha : ((|a| : ℝ) : EReal) < w) :
    -μ |a| - legendreFenchel w μ |b| ≤ a * b := by
  linarith [legendreFenchel_young_neg hμ (b := b) ha]

/-- Nonnegativity of the inverse-optimal completion-of-squares residual
`ℓμ(|b|) + μ |a| + a * b` for all `a b : ℝ` with `((|a| : ℝ) : EReal) < w`. -/
theorem legendreFenchel_add_penalty_add_mul_nonneg {w : EReal} {μ : ℝ → ℝ}
    (hμ : IsAdmissiblePenalty w μ) {a b : ℝ} (ha : ((|a| : ℝ) : EReal) < w) :
    0 ≤ legendreFenchel w μ |b| + μ |a| + a * b := by
  linarith [legendreFenchel_young_neg hμ (b := b) ha]

/-- Strict equality characterization in the signed generalized Young inequality: for all `a b : ℝ`
with `((|a| : ℝ) : EReal) < w`, `a * b = -μ |a| - ℓμ(|b|)` holds if and only if
`a = -invDerivPenalty w μ |b| * Real.sign b` (i.e., `a = -optimalGain w μ b`). -/
theorem legendreFenchel_young_eq_iff_neg {w : EReal} {μ : ℝ → ℝ}
    (hμ : IsAdmissiblePenalty w μ) {a b : ℝ} (ha : ((|a| : ℝ) : EReal) < w) :
    a * b = -μ |a| - legendreFenchel w μ |b| ↔
      a = -invDerivPenalty w μ |b| * Real.sign b := by
  have ha_mem : |a| ∈ penaltyDom w := ⟨abs_nonneg a, ha⟩
  constructor
  · intro heq
    have h1 : -(a * b) ≤ |a| * |b| := by rw [← abs_mul]; exact neg_le_abs (a * b)
    have h2 : |a| * |b| ≤ μ |a| + legendreFenchel w μ |b| :=
      legendreFenchel_young_nonneg hμ ha_mem (abs_nonneg b)
    have habs_eq : |a| * |b| = μ |a| + legendreFenchel w μ |b| := by linarith
    have hsign_eq : -(a * b) = |a| * |b| := by linarith
    have ha_abs : |a| = invDerivPenalty w μ |b| :=
      (legendreFenchel_young_eq_iff_nonneg hμ ha_mem (abs_nonneg b)).mp habs_eq
    rcases lt_trichotomy b 0 with hlt | rfl | hgt
    · rw [abs_of_neg hlt] at hsign_eq
      have ha_eq : a = |a| := by nlinarith
      rw [Real.sign_of_neg hlt]; linarith
    · rw [abs_zero, hμ.invDerivPenalty_zero, abs_eq_zero] at ha_abs
      simp [ha_abs]
    · rw [abs_of_pos hgt] at hsign_eq
      have ha_eq : a = -|a| := by nlinarith
      rw [Real.sign_of_pos hgt]; linarith
  · rintro rfl
    have hneg_eq : |-invDerivPenalty w μ |b| * Real.sign b| = invDerivPenalty w μ |b| := by
      have hopt : -invDerivPenalty w μ |b| * Real.sign b = -optimalGain w μ b := by
        simp [optimalGain]
      rw [hopt, abs_neg, abs_optimalGain hμ]
    have hprod :
        (-invDerivPenalty w μ |b| * Real.sign b) * b = -(|b| * invDerivPenalty w μ |b|) := by
      calc
        (-invDerivPenalty w μ |b| * Real.sign b) * b =
            -(invDerivPenalty w μ |b| * (b * Real.sign b)) := by ring
        _ = -(|b| * invDerivPenalty w μ |b|) := by rw [mul_sign_eq_abs, mul_comm]
    rw [hneg_eq, hprod, mul_invDerivPenalty_eq_legendreFenchel_add hμ (abs_nonneg b)]
    ring

theorem legendreFenchel_add_penalty_add_mul_eq_zero_iff {w : EReal} {μ : ℝ → ℝ}
    (hμ : IsAdmissiblePenalty w μ) {a b : ℝ} (ha : ((|a| : ℝ) : EReal) < w) :
    legendreFenchel w μ |b| + μ |a| + a * b = 0 ↔ a = -optimalGain w μ b := by
  have hiff := legendreFenchel_young_eq_iff_neg hμ (b := b) ha
  refine ⟨fun h0 ↦ ?_, fun ha_eq ↦ ?_⟩
  · simpa [optimalGain] using hiff.mp (by linarith)
  · have ha_eq' : a = -invDerivPenalty w μ |b| * Real.sign b := by simpa [optimalGain] using ha_eq
    linarith [hiff.mpr ha_eq']

/-! ## 3. Relaxed-to-Strict Class-$\mathcal{KL}$ Upgrade and Compact-Sublevel Lyapunov Theorem -/

/-- Integral-averaging upgrade from a relaxed Goebel–Sanfelice–Teel `Dynamics.IsRelaxedClassKL`
bound `β₀` to a Hahn–Khalil `ODE.IsClassKL` bound `β` dominating `β₀` on `[0, ∞) × [0, ∞)`. -/
theorem exists_isClassKL_ge_of_isRelaxedClassKL {β₀ : ℝ → ℝ → ℝ}
    (hβ₀ : Dynamics.IsRelaxedClassKL β₀) :
    ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧ ∀ r ≥ 0, ∀ s ≥ 0, β₀ r s ≤ β r s := by
  let F : ℝ → ℝ → ℝ := fun x s ↦ ∫ u in (0 : ℝ)..x, β₀ u s
  let β : ℝ → ℝ → ℝ := fun r s ↦
    if r ≤ 0 then 0 else (F (2 * r) s - F r s) / r + r * Real.exp (-s)
  have hβ0 : ∀ s : ℝ, β 0 s = 0 := fun s ↦ by simp [β]
  have hβ_pos : ∀ {r : ℝ} (s : ℝ), 0 < r →
      β r s = (F (2 * r) s - F r s) / r + r * Real.exp (-s) :=
    fun s hr ↦ by simp [β, not_le.mpr hr]
  have hint : ∀ {s : ℝ} (a b : ℝ), 0 ≤ s → 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun u ↦ β₀ u s) MeasureTheory.volume a b :=
    fun a b hs ha hab ↦ ((hβ₀.monotoneOn_left hs).mono fun _ hu ↦
      ha.trans (Set.uIcc_of_le hab ▸ hu).1).intervalIntegrable
  have hF_sub : ∀ {r s : ℝ}, 0 ≤ s → 0 < r →
      F (2 * r) s - F r s = ∫ u in r..(2 * r), β₀ u s := fun {r _} hs hr ↦
    sub_eq_iff_eq_add'.mpr ((intervalIntegral.integral_add_adjacent_intervals
      (hint 0 r hs le_rfl hr.le) (hint r (2 * r) hs hr.le (by linarith))).symm)
  have h_avg : ∀ {r s : ℝ}, 0 ≤ s → 0 < r →
      (F (2 * r) s - F r s) / r = ∫ τ in (0 : ℝ)..1, β₀ ((1 + τ) * r) s := fun {r s} hs hr ↦ by
    rw [hF_sub hs hr, div_eq_inv_mul]
    have hcomp := intervalIntegral.integral_comp_mul_right (fun u ↦ β₀ u s) hr.ne'
      (a := (1 : ℝ)) (b := 2)
    have hadd := intervalIntegral.integral_comp_add_left
      (fun x ↦ β₀ (x * r) s) (1 : ℝ) (a := 0) (b := 1)
    simp only [one_mul, smul_eq_mul, add_zero] at hcomp hadd
    norm_num at hadd; rw [← hcomp, ← hadd]
  have h_bounds : ∀ {r s : ℝ}, 0 ≤ s → 0 < r →
      β₀ r s ≤ (F (2 * r) s - F r s) / r ∧ (F (2 * r) s - F r s) / r ≤ β₀ (2 * r) s :=
    fun {r s} hs hr ↦ by
      rw [hF_sub hs hr, le_div_iff₀ hr, div_le_iff₀ hr]
      have hi := hint r (2 * r) hs hr.le (by linarith)
      refine ⟨?_, ?_⟩
      · calc
          β₀ r s * r = ∫ _ in r..(2 * r), β₀ r s := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          _ ≤ ∫ u in r..(2 * r), β₀ u s :=
            intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hi
              fun _ hu ↦ hβ₀.monotoneOn_left hs hr.le (hr.le.trans hu.1) hu.1
      · calc
          ∫ u in r..(2 * r), β₀ u s ≤ ∫ _ in r..(2 * r), β₀ (2 * r) s :=
            intervalIntegral.integral_mono_on (by linarith) hi intervalIntegrable_const
              fun _ hu ↦ hβ₀.monotoneOn_left hs (hr.le.trans hu.1)
                (by change 0 ≤ 2 * r; linarith) hu.2
          _ = β₀ (2 * r) s * r := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hmono_param : ∀ {r s : ℝ}, 0 ≤ r → 0 ≤ s →
      MonotoneOn (fun τ ↦ β₀ ((1 + τ) * r) s) (Set.uIcc 0 1) :=
    fun {r s} hr hs a ha b hb hab ↦ by
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ha hb
      exact hβ₀.monotoneOn_left hs (by change 0 ≤ _; nlinarith [ha.1])
        (by change 0 ≤ _; nlinarith [hb.1]) (by nlinarith)
  refine ⟨β, ⟨fun s hs ↦ ?_, fun r hr ↦ ?_⟩, fun r hr s hs ↦ ?_⟩
  · have hF_cont : ContinuousOn (fun x ↦ F x s) (Set.Ici 0) := fun x₀ hx₀ ↦ by
      have h0x : (0 : ℝ) ≤ x₀ + 1 := by change 0 ≤ x₀ at hx₀; linarith
      have hint_uIcc : MeasureTheory.IntegrableOn (fun u ↦ β₀ u s)
          (Set.uIcc 0 (x₀ + 1)) MeasureTheory.volume :=
        ((hβ₀.monotoneOn_left hs).mono fun _ hu ↦
          le_rfl.trans (Set.uIcc_of_le h0x ▸ hu).1).integrableOn_isCompact isCompact_uIcc
      have hcont : ContinuousOn (fun x ↦ F x s) (Set.Icc 0 (x₀ + 1)) := by
        simpa [Set.uIcc_of_le h0x] using intervalIntegral.continuousOn_primitive_interval hint_uIcc
      have hmem : Set.Icc 0 (x₀ + 1) ∈ 𝓝[Set.Ici 0] x₀ :=
        mem_nhdsWithin.mpr ⟨Set.Iio (x₀ + 1), isOpen_Iio, by change x₀ < x₀ + 1; linarith,
          fun _ hy ↦ ⟨hy.2, (Set.mem_Iio.mp hy.1).le⟩⟩
      exact (hcont x₀ ⟨hx₀, by linarith⟩).mono_of_mem_nhdsWithin hmem
    have hstrict : StrictMonoOn (fun r ↦ β r s) (Set.Ici 0) := fun r₁ hr₁ r₂ _ hlt ↦ by
      dsimp only
      have hexp : 0 < Real.exp (-s) := Real.exp_pos (-s)
      rcases eq_or_lt_of_le hr₁ with rfl | hr₁_pos
      · have h0le := (hβ₀.nonneg hlt.le hs).trans (h_bounds hs hlt).1
        rw [hβ0 s, hβ_pos s hlt]; nlinarith [mul_pos hlt hexp]
      · have hr₂_pos : 0 < r₂ := hr₁_pos.trans hlt
        rw [hβ_pos s hr₁_pos, hβ_pos s hr₂_pos, h_avg hs hr₁_pos, h_avg hs hr₂_pos]
        have hle_int := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
          (hmono_param hr₁_pos.le hs).intervalIntegrable
          (hmono_param hr₂_pos.le hs).intervalIntegrable
          fun _ hτ ↦ hβ₀.monotoneOn_left hs (by change 0 ≤ _; nlinarith [hτ.1])
            (by change 0 ≤ _; nlinarith [hτ.1]) (by nlinarith [hτ.1])
        linarith [mul_lt_mul_of_pos_right hlt hexp]
    have hcont : ContinuousOn (fun r ↦ β r s) (Set.Ici 0) := fun r₀ hr₀ ↦ by
      rcases eq_or_lt_of_le hr₀ with rfl | hr₀_pos
      · rw [ContinuousWithinAt, hβ0 s]
        have h20 : Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] 0) (𝓝 0) := by
          simpa using ((continuous_const_mul (2 : ℝ)).tendsto (0 : ℝ)).mono_left
            (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
        have h2 : Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] 0) (𝓝[>] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h20
            (eventually_nhdsWithin_of_forall fun _ hr ↦ by
              change 0 < 2 * _; linarith [Set.mem_Ioi.mp hr])
        have hf2 : Tendsto (fun r ↦ β₀ (2 * r) s + r * Real.exp (-s)) (𝓝[>] 0) (𝓝 0) := by
          have hlin : Tendsto (fun r : ℝ ↦ r * Real.exp (-s)) (𝓝[>] 0) (𝓝 0) := by
            simpa using
              (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul_const
                (Real.exp (-s))
          simpa using ((hβ₀.tendsto_zero_left hs).comp h2).add hlin
        have hlim_pos : Tendsto (fun r ↦ β r s) (𝓝[>] 0) (𝓝 0) := squeeze_zero'
          (eventually_nhdsWithin_of_forall fun r hr ↦ by
            have hr0 : 0 < r := Set.mem_Ioi.mp hr
            rw [hβ_pos s hr0]
            linarith [(hβ₀.nonneg hr0.le hs).trans (h_bounds hs hr0).1,
              mul_nonneg hr0.le (Real.exp_pos (-s)).le])
          (eventually_nhdsWithin_of_forall fun r hr ↦ by
            have hr0 : 0 < r := Set.mem_Ioi.mp hr
            rw [hβ_pos s hr0]; linarith [(h_bounds hs hr0).2]) hf2
        rw [Metric.tendsto_nhdsWithin_nhds] at hlim_pos ⊢
        intro ε hε
        obtain ⟨δ, hδ, hball⟩ := hlim_pos ε hε
        refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
        rcases eq_or_lt_of_le hr with rfl | hr_pos
        · simpa [hβ0 s] using hε
        · exact hball hr_pos hdist
      · have hnbhd : Set.Ioi 0 ∈ 𝓝[Set.Ici 0] r₀ :=
          nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hr₀_pos)
        have hF2 : ContinuousWithinAt (fun r ↦ F (2 * r) s) (Set.Ioi 0) r₀ :=
          (hF_cont (2 * r₀) (by change 0 ≤ 2 * r₀; linarith)).comp
            (continuous_const_mul 2).continuousWithinAt
            fun _ hx ↦ by change 0 ≤ 2 * _; linarith [Set.mem_Ioi.mp hx]
        have hcont_pos : ContinuousWithinAt
            (fun r ↦ (F (2 * r) s - F r s) / r + r * Real.exp (-s)) (Set.Ioi 0) r₀ :=
          ((hF2.sub ((hF_cont r₀ hr₀).mono Set.Ioi_subset_Ici_self)).div
            continuousWithinAt_id hr₀_pos.ne').add
            (continuousWithinAt_id.mul continuousWithinAt_const)
        exact (hcont_pos.congr_of_eventuallyEq
          (eventually_nhdsWithin_of_forall fun _ hr ↦ hβ_pos s hr)
          (hβ_pos s hr₀_pos)).mono_of_mem_nhdsWithin hnbhd
    exact ⟨hcont, hβ0 s, hstrict⟩
  · rcases eq_or_lt_of_le hr with rfl | hr_pos
    · simp only [hβ0]; exact ⟨fun _ _ _ _ _ ↦ le_rfl, tendsto_const_nhds⟩
    · refine ⟨fun s₁ hs₁ s₂ hs₂ hle ↦ ?_, ?_⟩
      · dsimp only
        rw [hβ_pos s₁ hr_pos, hβ_pos s₂ hr_pos, h_avg hs₁ hr_pos, h_avg hs₂ hr_pos]
        have hle_int := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
          (hmono_param hr_pos.le hs₂).intervalIntegrable
          (hmono_param hr_pos.le hs₁).intervalIntegrable
          fun _ hτ ↦ hβ₀.anti_right (by nlinarith [hτ.1]) hs₁ hle
        linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hle)) hr_pos.le]
      · have hexp_lim : Tendsto (fun s : ℝ ↦ r * Real.exp (-s)) atTop (𝓝 0) := by
          simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul r
        have hup : Tendsto (fun s : ℝ ↦ β₀ (2 * r) s + r * Real.exp (-s)) atTop (𝓝 0) := by
          simpa using (hβ₀.tendsto_atTop_right (by linarith : 0 ≤ 2 * r)).add hexp_lim
        refine squeeze_zero' ?_ ?_ hup
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
          rw [hβ_pos s hr_pos]
          linarith [(hβ₀.nonneg hr_pos.le hs).trans (h_bounds hs hr_pos).1,
            mul_nonneg hr_pos.le (Real.exp_pos (-s)).le]
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
          rw [hβ_pos s hr_pos]; linarith [(h_bounds hs hr_pos).2]
  · rcases eq_or_lt_of_le hr with rfl | hr_pos
    · rw [hβ₀.map_zero_left hs, hβ0 s]
    · rw [hβ_pos s hr_pos]
      linarith [(h_bounds hs hr_pos).1, mul_nonneg hr_pos.le (Real.exp_pos (-s)).le]

private lemma lowerRightDini_le_of_hasDerivWithinAt_Ici {f : ℝ → ℝ} {d t c : ℝ}
    (hd : HasDerivWithinAt f d (Set.Ici t) t) (hle : d ≤ c) :
    Real.lowerRightDini f t ≤ (c : EReal) := by
  rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp (hd.mono Set.Ioi_subset_Ici_self)).2]
  exact EReal.coe_le_coe_iff.mpr hle

/-- **Compact-sublevel Lyapunov-to-`ODE.IsClassKL` comparison theorem**: if `V : X → ℝ` is
continuous on `dom`, sandwiched by `ODE.IsClassKInf` functions `α₁ (g x) ≤ V x ≤ α₂ (g x)` for a
nonnegative gauge `g : X → ℝ`, has compact sublevels `{x ∈ dom | V x ≤ c}` (`c ≥ 0`), and decays
along trajectories at a continuous nonnegative rate `W : X → ℝ` satisfying `0 < W x` whenever
`g x ≠ 0`, then there exists a single `β : ℝ → ℝ → ℝ` with `ODE.IsClassKL β` bounding
`g (x t) ≤ β (g (x t₀)) (t - t₀)` for all `t ≥ t₀` along every admissible curve in `dom`. -/
theorem exists_isClassKL_of_compact_sublevel_lyapunov {X : Type*} [TopologicalSpace X]
    {dom : Set X} {g V W : X → ℝ} {α₁ α₂ : ℝ → ℝ}
    (hα₁ : ODE.IsClassKInf α₁) (hα₂ : ODE.IsClassKInf α₂)
    (hg_nonneg : ∀ x ∈ dom, 0 ≤ g x)
    (hV_cont : ContinuousOn V dom)
    (hV_bounds : ∀ x ∈ dom, α₁ (g x) ≤ V x ∧ V x ≤ α₂ (g x))
    (hV_comp : ∀ c ≥ 0, IsCompact {x ∈ dom | V x ≤ c})
    (hW_cont : ContinuousOn W dom)
    (hW_nonneg : ∀ x ∈ dom, 0 ≤ W x)
    (hW_pos : ∀ x ∈ dom, g x ≠ 0 → 0 < W x) :
    ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
      ∀ (t₀ : ℝ) (x : ℝ → X),
        (∀ t ≥ t₀, x t ∈ dom) →
        ContinuousOn (V ∘ x) (Set.Ici t₀) →
        (∀ t ≥ t₀, ∃ d : ℝ, HasDerivWithinAt (V ∘ x) d (Set.Ici t) t ∧ d ≤ -W (x t)) →
        ∀ t ≥ t₀, g (x t) ≤ β (g (x t₀)) (t - t₀) := by
  classical
  have hα₁' : IsClassKInfOn ⊤ α₁ := isClassKInfOn_top_iff.mpr hα₁
  let α : ℝ → ℝ := fun r ↦ invClassKInfOn ⊤ α₁ (α₂ r)
  have hα : ODE.IsClassKInf α := (isClassKInf_invClassKInfOn_top hα₁').comp hα₂
  let Admissible : ℝ → (ℝ → X) → Prop := fun t₀ x ↦
    (∀ t ≥ t₀, x t ∈ dom) ∧ ContinuousOn (V ∘ x) (Set.Ici t₀) ∧
      ∀ t ≥ t₀, ∃ d : ℝ, HasDerivWithinAt (V ∘ x) d (Set.Ici t) t ∧ d ≤ -W (x t)
  have hV_anti : ∀ {t₀ : ℝ} {x : ℝ → X}, Admissible t₀ x → AntitoneOn (V ∘ x) (Set.Ici t₀) :=
    fun {t₀ x} hx ↦
      Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Ici t₀) hx.2.1
        countable_empty fun t ht ↦ by
          obtain ⟨d, hd, hdle⟩ := hx.2.2 t ht.1
          exact lowerRightDini_le_of_hasDerivWithinAt_Ici hd
            (hdle.trans (neg_nonpos.mpr (hW_nonneg (x t) (hx.1 t ht.1))))
  have hg_stab : ∀ {t₀ : ℝ} {x : ℝ → X}, Admissible t₀ x →
      ∀ t ≥ t₀, g (x t) ≤ α (g (x t₀)) := by
    intro t₀ x hx t ht
    have hle : α₁ (g (x t)) ≤ α₂ (g (x t₀)) :=
      (hV_bounds (x t) (hx.1 t ht)).1.trans
        ((hV_anti hx le_rfl ht ht).trans (hV_bounds (x t₀) (hx.1 t₀ le_rfl)).2)
    have hgt : 0 ≤ g (x t) := hg_nonneg (x t) (hx.1 t ht)
    have hy : 0 ≤ α₂ (g (x t₀)) := hα₂.isClassK.nonneg (hg_nonneg (x t₀) (hx.1 t₀ le_rfl))
    by_contra hnot
    have hlt := hα₁.isClassK.strictMonoOn (invClassKInfOn_nonneg hα₁' (α₂ (g (x t₀)))) hgt
      (not_le.mp hnot)
    rw [apply_invClassKInfOn hα₁' hy] at hlt
    linarith
  have hattr : ∀ δ > (0 : ℝ), ∀ r > (0 : ℝ), ∃ T > (0 : ℝ),
      ∀ {t₀ : ℝ} {x : ℝ → X}, Admissible t₀ x → g (x t₀) ≤ r →
        ∀ t ≥ t₀, T ≤ t - t₀ → g (x t) ≤ δ := by
    intro δ hδ r hr
    let c₀ : ℝ := α₁ (min δ r)
    let c₁ : ℝ := α₂ r
    have hc₀_pos : 0 < c₀ := hα₁.isClassK.pos (lt_min hδ hr)
    have hc₁_nonneg : 0 ≤ c₁ := hα₂.isClassK.nonneg hr.le
    let K : Set X := {z ∈ dom | V z ≤ c₁}
    let A : Set X := {z ∈ dom | c₀ ≤ V z ∧ V z ≤ c₁}
    have hA_comp : IsCompact A := by
      have hK_comp : IsCompact K := hV_comp c₁ hc₁_nonneg
      let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
      have hVK : ContinuousOn V K := hV_cont.mono fun _ hz ↦ hz.1
      have hcl : IsClosed {z : K | c₀ ≤ V z.1} :=
        isClosed_Ici.preimage (continuousOn_iff_continuous_domRestrict.mp hVK)
      have hA_eq : A = Subtype.val '' {z : K | c₀ ≤ V z.1} := by
        ext z; simp only [A, K, Set.mem_sep_iff, Set.mem_image, Subtype.exists]
        exact ⟨fun ⟨hz, hc₀, hc₁⟩ ↦ ⟨z, ⟨hz, hc₁⟩, hc₀, rfl⟩,
          fun ⟨_, ⟨hz, hc₁⟩, hc₀, hval⟩ ↦ hval ▸ ⟨hz, hc₀, hc₁⟩⟩
      rw [hA_eq]; exact hcl.isCompact.image continuous_subtype_val
    have hη_ex : ∃ η > (0 : ℝ), ∀ z ∈ A, η ≤ W z := by
      rcases A.eq_empty_or_nonempty with hemp | hne
      · exact ⟨1, zero_lt_one, fun z hz ↦ by simp [hemp] at hz⟩
      · obtain ⟨zStar, hzStar, hmin⟩ :=
          hA_comp.exists_isMinOn hne (hW_cont.mono fun _ hz ↦ hz.1)
        have hgz_ne : g zStar ≠ 0 := fun h0 ↦ by
          have hVz : V zStar ≤ 0 := by
            simpa [h0, hα₂.isClassK.map_zero] using (hV_bounds zStar hzStar.1).2
          linarith [hzStar.2.1]
        exact ⟨W zStar, hW_pos zStar hzStar.1 hgz_ne, fun z hz ↦ hmin hz⟩
    obtain ⟨η, hη_pos, hη_le⟩ := hη_ex
    refine ⟨c₁ / η + 1, add_pos_of_nonneg_of_pos (div_nonneg hc₁_nonneg hη_pos.le) zero_lt_one,
      fun {t₀ x} hx hg0 t ht hT ↦ ?_⟩
    by_contra hnot
    have hgt_δ : δ < g (x t) := not_le.mp hnot
    have hx_mem_A : ∀ s ∈ Set.Icc t₀ t, x s ∈ A := by
      intro s hs
      have hVs_lo : c₀ ≤ V (x s) := by
        have hc₀_le_Vt : c₀ ≤ V (x t) :=
          (hα₁.isClassK.monotoneOn (lt_min hδ hr).le (hg_nonneg (x t) (hx.1 t ht))
            ((min_le_left δ r).trans hgt_δ.le)).trans (hV_bounds (x t) (hx.1 t ht)).1
        exact hc₀_le_Vt.trans (hV_anti hx hs.1 ht hs.2)
      have hVs_hi : V (x s) ≤ c₁ := by
        have hVt0_le : V (x t₀) ≤ c₁ :=
          (hV_bounds (x t₀) (hx.1 t₀ le_rfl)).2.trans
            (hα₂.isClassK.monotoneOn (hg_nonneg (x t₀) (hx.1 t₀ le_rfl)) hr.le hg0)
        exact (hV_anti hx le_rfl hs.1 hs.1).trans hVt0_le
      exact ⟨hx.1 s hs.1, hVs_lo, hVs_hi⟩
    let ψ : ℝ → ℝ := fun s ↦ V (x s) + (η * s + 0)
    have hψ_cont : ContinuousOn ψ (Set.Icc t₀ t) :=
      (hx.2.1.mono Set.Icc_subset_Ici_self).add
        ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
    have hψ_anti : AntitoneOn ψ (Set.Icc t₀ t) :=
      Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc t₀ t) hψ_cont
        (countable_singleton t) fun s hs ↦ by
          change Real.lowerRightDini (fun u ↦ V (x u) + (η * u + 0)) s ≤ 0
          rw [Real.lowerRightDini_add_linear]
          obtain ⟨d, hd, hdle⟩ := hx.2.2 s hs.1.1
          have hdini := lowerRightDini_le_of_hasDerivWithinAt_Ici hd
            (hdle.trans (neg_le_neg (hη_le (x s) (hx_mem_A s hs.1))))
          have hzero : (-η : EReal) + (η : EReal) = 0 := by
            rw [← EReal.coe_neg, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero]
          exact (add_le_add_left hdini (η : EReal)).trans_eq hzero
    have hψ_le : ψ t ≤ ψ t₀ := hψ_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    dsimp only [ψ] at hψ_le
    have hVt_lo : 0 ≤ V (x t) := hc₀_pos.le.trans (hx_mem_A t ⟨ht, le_rfl⟩).2.1
    have hVt0_hi : V (x t₀) ≤ c₁ := (hx_mem_A t₀ ⟨le_rfl, ht⟩).2.2
    have h1 : η * (c₁ / η + 1) ≤ η * (t - t₀) := mul_le_mul_of_nonneg_left hT hη_pos.le
    have h2 : η * (c₁ / η + 1) = c₁ + η := by
      rw [mul_add, mul_one, mul_div_cancel₀ c₁ hη_pos.ne']
    linarith
  let S : ℝ → ℝ → Set ℝ := fun r s ↦
    {d : ℝ | ∃ (t₀ : ℝ) (x : ℝ → X) (t : ℝ),
      Admissible t₀ x ∧ g (x t₀) ≤ r ∧ t₀ ≤ t ∧ s ≤ t - t₀ ∧ d = g (x t)}
  let β₀ : ℝ → ℝ → ℝ := fun r s ↦ sSup (S r s)
  have hS_bdd : ∀ {r s : ℝ}, 0 ≤ r → ∀ d ∈ S r s, 0 ≤ d ∧ d ≤ α r := by
    rintro r s hr d ⟨t₀, x, t, hx, hg0, ht, _, rfl⟩
    refine ⟨hg_nonneg (x t) (hx.1 t ht), (hg_stab hx t ht).trans ?_⟩
    exact hα.isClassK.monotoneOn (hg_nonneg (x t₀) (hx.1 t₀ le_rfl)) hr hg0
  have hBdd : ∀ {r s : ℝ}, 0 ≤ r → BddAbove (S r s) := fun {r _} hr ↦
    ⟨α r, fun d hd ↦ (hS_bdd hr d hd).2⟩
  have hβ₀_bounds : ∀ {r s : ℝ}, 0 ≤ r → 0 ≤ β₀ r s ∧ β₀ r s ≤ α r := by
    intro r s hr
    rcases (S r s).eq_empty_or_nonempty with hemp | hne
    · simp [β₀, hemp, hα.isClassK.nonneg hr]
    · have ⟨d, hd⟩ := hne
      exact ⟨(hS_bdd hr d hd).1.trans (le_csSup (hBdd hr) hd),
        csSup_le hne fun d' hd' ↦ (hS_bdd hr d' hd').2⟩
  have hβ₀_mono : ∀ {r₁ r₂ s : ℝ}, 0 ≤ r₁ → r₁ ≤ r₂ → β₀ r₁ s ≤ β₀ r₂ s := by
    intro r₁ r₂ s hr₁ hrr
    rcases (S r₁ s).eq_empty_or_nonempty with hemp | hne
    · simp only [β₀, hemp, Real.sSup_empty]; exact (hβ₀_bounds (hr₁.trans hrr)).1
    · refine csSup_le_csSup (hBdd (hr₁.trans hrr)) hne ?_
      rintro d ⟨t₀, x, t, hx, hg0, ht, hs, rfl⟩
      exact ⟨t₀, x, t, hx, hg0.trans hrr, ht, hs, rfl⟩
  have hβ₀_anti : ∀ {r s₁ s₂ : ℝ}, 0 ≤ r → s₁ ≤ s₂ → β₀ r s₂ ≤ β₀ r s₁ := by
    intro r s₁ s₂ hr hss
    rcases (S r s₂).eq_empty_or_nonempty with hemp | hne
    · simp only [β₀, hemp, Real.sSup_empty]; exact (hβ₀_bounds hr).1
    · refine csSup_le_csSup (hBdd hr) hne ?_
      rintro d ⟨t₀, x, t, hx, hg0, ht, hs, rfl⟩
      exact ⟨t₀, x, t, hx, hg0, ht, hss.trans hs, rfl⟩
  have hβ₀_rel : Dynamics.IsRelaxedClassKL β₀ := by
    refine ⟨fun s _ ↦ ⟨fun r hr ↦ (hβ₀_bounds hr).1, fun a ha _ _ hab ↦ hβ₀_mono ha hab, ?_⟩,
      fun r hr ↦ ⟨fun _ _ _ _ hab ↦ hβ₀_anti hr hab, ?_⟩⟩
    · have hα_lim : Tendsto α (𝓝[>] 0) (𝓝 0) := by
        simpa [hα.isClassK.map_zero] using (hα.isClassK.continuousOn 0 le_rfl).tendsto.mono_left
          (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
      exact squeeze_zero'
        (eventually_nhdsWithin_of_forall fun r hr ↦ (hβ₀_bounds (Set.mem_Ioi.mp hr).le).1)
        (eventually_nhdsWithin_of_forall fun r hr ↦ (hβ₀_bounds (Set.mem_Ioi.mp hr).le).2) hα_lim
    · refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · refine ⟨0, fun s _ ↦ ?_⟩
        have h0 : β₀ 0 s = 0 := le_antisymm
          (by simpa [hα.isClassK.map_zero] using (hβ₀_bounds le_rfl).2) (hβ₀_bounds le_rfl).1
        simpa [h0] using hε
      · obtain ⟨T, _, hT⟩ := hattr (ε / 2) (half_pos hε) r hr_pos
        refine ⟨T, fun s hs ↦ ?_⟩
        have hle : β₀ r s ≤ ε / 2 := by
          rcases (S r s).eq_empty_or_nonempty with hemp | hne
          · simp [β₀, hemp, (half_pos hε).le]
          · refine csSup_le hne fun d ⟨t₀, x, t, hx, hg0, ht, hts, heq⟩ ↦ ?_
            rw [heq]; exact hT hx hg0 t ht (hs.trans hts)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hβ₀_bounds hr).1]; linarith
  obtain ⟨β, hβ, hβ_ge⟩ := exists_isClassKL_ge_of_isRelaxedClassKL hβ₀_rel
  refine ⟨β, hβ, fun t₀ x hx_dom hVx_cont hVx_dec t ht ↦ ?_⟩
  have hadm : Admissible t₀ x := ⟨hx_dom, hVx_cont, hVx_dec⟩
  have hg0 : 0 ≤ g (x t₀) := hg_nonneg (x t₀) (hx_dom t₀ le_rfl)
  have hd : g (x t) ∈ S (g (x t₀)) (t - t₀) := ⟨t₀, x, t, hadm, le_rfl, ht, le_rfl, rfl⟩
  exact (le_csSup (hBdd hg0) hd).trans (hβ_ge (g (x t₀)) hg0 (t - t₀) (sub_nonneg.mpr ht))

end Papers.arxiv_2609_36212
