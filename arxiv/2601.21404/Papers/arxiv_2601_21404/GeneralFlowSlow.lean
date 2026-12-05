module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. V. Podvigin, V. V. Ryzhikov, "The full
   diapason of convergence rates of Birkhoff averages for ergodic flows", arXiv:2601.21404,
   https://arxiv.org/abs/2601.21404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.ContinuousAperiodic
public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.ContinuousFlow
public import Papers.arxiv_2601_21404.MaximumRate

import Mathlib.NumberTheory.Real.Irrational
import Papers.arxiv_2601_21404.TorusWindingSlow

/-!
# Arbitrarily Slow Birkhoff Convergence for General Aperiodic Ergodic Flows

This module formalizes Section 4 (Theorem 4.1) of Podvigin and Ryzhikov (`arXiv:2601.21404`),
proving unconditionally under standard Lean axioms that for every aperiodic ergodic
measure-preserving flow on a countably separated probability space $(X, \mu)$ and every eventually
positive rate function $\varphi(t) \to 0$, there exists an integrable zero-mean observable
$f \in L^1(X, \mu)$ whose continuous-time Birkhoff averages satisfy
$\limsup_{t \to +\infty} |A(f, t, x)| / \varphi(t) = +\infty$ for $\mu$-almost every $x \in X$.

## Main declarations

- `Papers.arxiv_2601_21404.regSlowRate`: rate regularization
  $\tilde{\varphi}(t) = \max(\varphi(t), 1/\sqrt{t})$ ensuring
  $t \cdot \tilde{\varphi}(t) \to +\infty$ while $\tilde{\varphi}(t) \to 0$.
- `Papers.arxiv_2601_21404.towerSlice`, `Papers.arxiv_2601_21404.towerBlockFn`: time slices
  and zero-mean oscillating step blocks on continuous Rokhlin towers, together with uniform
  orbital-integral bounds and exact Birkhoff average evaluations.
- `Papers.arxiv_2601_21404.exists_integrable_zeroMean_slow_birkhoffAverage`,
  `Papers.arxiv_2601_21404.exists_integrable_zeroMean_slow_birkhoffAverage_of_flow`:
  existence of an integrable zero-mean observable realizing slower-than-$\varphi$ Birkhoff
  convergence almost everywhere for any aperiodic ergodic flow and eventually positive rate
  $\varphi(t) \to 0$.
- `Papers.arxiv_2601_21404.exists_integrable_zeroMean_slow_birkhoffAverage_nhdsGT`,
  `Papers.arxiv_2601_21404.exists_integrable_zeroMean_slow_birkhoffAverage_of_flow_nhdsGT`:
  specializations to rates converging to zero from the right (`Tendsto φ atTop (𝓝[>] 0)`).
- `Papers.arxiv_2601_21404.exists_slow_birkhoffAverage_torusLinear_one_sqrt_two`,
  `Papers.arxiv_2601_21404.exists_slow_birkhoffAverage_torusLinear_witness`:
  concrete instantiation for the irrational linear flow $(1, \sqrt{2})$ on the $2$-torus and
  zero-parameter non-vacuity witness at $\varphi(t) = 1 / \sqrt{t}$.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2601_21404

section RateRegularization

/-- Regularized comparison rate $\tilde{\varphi}(t) = \max(\varphi(t), 1 / \sqrt{t})$, which
majorizes $\varphi(t)$, still converges to $0$ as $t \to +\infty$, and satisfies
$t \cdot \tilde{\varphi}(t) \to +\infty$. -/
@[expose]
noncomputable def regSlowRate (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  max (φ t) (1 / Real.sqrt t)

/-- Definitional expansion of `regSlowRate`. -/
theorem regSlowRate_def (φ : ℝ → ℝ) (t : ℝ) :
    regSlowRate φ t = max (φ t) (1 / Real.sqrt t) := rfl

/-- Evaluation formula for `regSlowRate`. -/
@[simp]
theorem regSlowRate_apply (φ : ℝ → ℝ) (t : ℝ) :
    regSlowRate φ t = max (φ t) (1 / Real.sqrt t) := rfl

/-- For every `t > 0`, `0 < regSlowRate φ t`. -/
theorem regSlowRate_pos (φ : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    0 < regSlowRate φ t :=
  lt_of_lt_of_le (by positivity) (le_max_right _ _)

/-- `regSlowRate φ` majorizes `φ` pointwise. -/
theorem le_regSlowRate (φ : ℝ → ℝ) (t : ℝ) :
    φ t ≤ regSlowRate φ t :=
  le_max_left _ _

/-- If `φ t → 0` as `t → +∞`, then `regSlowRate φ t → 0` as `t → +∞`. -/
theorem tendsto_regSlowRate {φ : ℝ → ℝ} (hφ_lim : Tendsto φ atTop (𝓝 0)) :
    Tendsto (regSlowRate φ) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun t : ℝ ↦ 1 / Real.sqrt t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have hmax : Tendsto (fun t : ℝ ↦ max (φ t) (1 / Real.sqrt t)) atTop (𝓝 0) := by
    simpa only [max_self] using hφ_lim.max hsqrt
  exact hmax

/-- `t * regSlowRate φ t → +∞` as `t → +∞`. -/
theorem tendsto_mul_regSlowRate (φ : ℝ → ℝ) :
    Tendsto (fun t : ℝ ↦ t * regSlowRate φ t) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ Real.tendsto_sqrt_atTop
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
  have ht0 : 0 ≤ t := by linarith
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0
  have hle : 1 / Real.sqrt t ≤ regSlowRate φ t := le_max_right _ _
  calc Real.sqrt t
      = (Real.sqrt t * Real.sqrt t) * (1 / Real.sqrt t) := by
          have hs_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
          field_simp [hs_ne]
    _ = t * (1 / Real.sqrt t) := by rw [hsq]
    _ ≤ t * regSlowRate φ t := mul_le_mul_of_nonneg_left hle ht0

end RateRegularization

section TowerObservable

/-- Time slice $\bigcup_{u \in A} (u +ᵥ F)$ of a flow cross-section $F \subseteq X$ along
$A \subseteq \mathbb{R}$. -/
@[expose]
def towerSlice {X : Type*} [VAdd ℝ X] (F : Set X) (A : Set ℝ) : Set X :=
  ⋃ u ∈ A, (u +ᵥ · : X → X) '' F

/-- Definitional expansion of `towerSlice`. -/
theorem towerSlice_def {X : Type*} [VAdd ℝ X] (F : Set X) (A : Set ℝ) :
    towerSlice F A = ⋃ u ∈ A, (u +ᵥ · : X → X) '' F := rfl

/-- Membership characterization for `towerSlice`. -/
@[simp]
theorem mem_towerSlice_iff {X : Type*} [VAdd ℝ X] {F : Set X} {A : Set ℝ} {y : X} :
    y ∈ towerSlice F A ↔ ∃ u ∈ A, ∃ x ∈ F, u +ᵥ x = y := by
  simp only [towerSlice, mem_iUnion, mem_image, exists_prop]

/-- Zero-mean oscillating block function supported on a continuous Rokhlin tower of base `F`
and height `h`, taking `+a` on `[0, h/4)` and `-a` on `[h/2, 3h/4)`. -/
@[expose]
noncomputable def towerBlockFn {X : Type*} [VAdd ℝ X] (F : Set X) (h a : ℝ) (x : X) : ℝ :=
  (towerSlice F (Ico 0 (h / 4))).indicator (fun _ ↦ a) x -
    (towerSlice F (Ico (h / 2) (3 * h / 4))).indicator (fun _ ↦ a) x

/-- Definitional expansion of `towerBlockFn`. -/
theorem towerBlockFn_def {X : Type*} [VAdd ℝ X] (F : Set X) (h a : ℝ) :
    towerBlockFn F h a = fun x ↦
      (towerSlice F (Ico 0 (h / 4))).indicator (fun _ ↦ a) x -
        (towerSlice F (Ico (h / 2) (3 * h / 4))).indicator (fun _ ↦ a) x := rfl

/-- Pointwise evaluation formula for `towerBlockFn`. -/
@[simp]
theorem towerBlockFn_apply {X : Type*} [VAdd ℝ X] (F : Set X) (h a : ℝ) (x : X) :
    towerBlockFn F h a x =
      (towerSlice F (Ico 0 (h / 4))).indicator (fun _ ↦ a) x -
        (towerSlice F (Ico (h / 2) (3 * h / 4))).indicator (fun _ ↦ a) x := rfl

/-- Measurability of `towerBlockFn F h a` when the quarter-height tower slices are measurable. -/
theorem measurable_towerBlockFn {X : Type*} [MeasurableSpace X] [VAdd ℝ X]
    {F : Set X} {h : ℝ} (hh : 0 < h) (a : ℝ)
    (hslice : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Ico 0 h → MeasurableSet (towerSlice F A)) :
    Measurable (towerBlockFn F h a) := by
  have h1 : MeasurableSet (towerSlice F (Ico 0 (h / 4))) :=
    hslice (Ico 0 (h / 4)) measurableSet_Ico (Ico_subset_Ico_right (by linarith))
  have h2 : MeasurableSet (towerSlice F (Ico (h / 2) (3 * h / 4))) :=
    hslice (Ico (h / 2) (3 * h / 4)) measurableSet_Ico
      (Ico_subset_Ico (by linarith) (by linarith))
  exact (measurable_const.indicator h1).sub (measurable_const.indicator h2)

/-- Uniform pointwise bound `|towerBlockFn F h a x| ≤ a` whenever `0 ≤ a`. -/
theorem abs_towerBlockFn_le {X : Type*} [VAdd ℝ X] (F : Set X) (h : ℝ)
    {a : ℝ} (ha : 0 ≤ a) (x : X) :
    |towerBlockFn F h a x| ≤ a := by
  rw [towerBlockFn_apply]
  by_cases hx1 : x ∈ towerSlice F (Ico 0 (h / 4)) <;>
    by_cases hx2 : x ∈ towerSlice F (Ico (h / 2) (3 * h / 4)) <;>
    simp [hx1, hx2, abs_of_nonneg ha, ha]

private lemma towerBlockFn_eq_zero_of_notMem_tower {X : Type*} [VAdd ℝ X]
    {F : Set X} {h : ℝ} (hh : 0 < h) (a : ℝ) {x : X}
    (hx : x ∉ towerSlice F (Ico 0 h)) :
    towerBlockFn F h a x = 0 := by
  have hsub1 : towerSlice F (Ico 0 (h / 4)) ⊆ towerSlice F (Ico 0 h) := by
    rintro y hy
    obtain ⟨u, hu, z, hz, rfl⟩ := mem_towerSlice_iff.mp hy
    exact mem_towerSlice_iff.mpr ⟨u, Ico_subset_Ico_right (by linarith) hu, z, hz, rfl⟩
  have hsub2 : towerSlice F (Ico (h / 2) (3 * h / 4)) ⊆ towerSlice F (Ico 0 h) := by
    rintro y hy
    obtain ⟨u, hu, z, hz, rfl⟩ := mem_towerSlice_iff.mp hy
    exact mem_towerSlice_iff.mpr
      ⟨u, Ico_subset_Ico (by linarith) (by linarith) hu, z, hz, rfl⟩
  have hx1 : x ∉ towerSlice F (Ico 0 (h / 4)) := fun h1 ↦ hx (hsub1 h1)
  have hx2 : x ∉ towerSlice F (Ico (h / 2) (3 * h / 4)) := fun h2 ↦ hx (hsub2 h2)
  simp [towerBlockFn_apply, hx1, hx2]

/-- Spatial mean-zero property `∫ x, towerBlockFn F h a x ∂μ = 0` on a continuous Rokhlin tower. -/
theorem integral_towerBlockFn_eq_zero {X : Type*} [MeasurableSpace X] [VAdd ℝ X]
    {μ : Measure X} [IsFiniteMeasure μ] {F : Set X} {ν : Measure X}
    {h : ℝ} (hh : 0 < h) (a : ℝ)
    (hslice : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Ico 0 h →
      MeasurableSet (towerSlice F A) ∧ μ (towerSlice F A) = ν F * volume A) :
    ∫ x : X, towerBlockFn F h a x ∂μ = 0 := by
  obtain ⟨hm1, hμ1⟩ := hslice (Ico 0 (h / 4)) measurableSet_Ico
    (Ico_subset_Ico_right (by linarith))
  obtain ⟨hm2, hμ2⟩ := hslice (Ico (h / 2) (3 * h / 4)) measurableSet_Ico
    (Ico_subset_Ico (by linarith) (by linarith))
  have hint1 : Integrable ((towerSlice F (Ico 0 (h / 4))).indicator (fun _ ↦ a)) μ :=
    (integrable_const a).indicator hm1
  have hint2 : Integrable ((towerSlice F (Ico (h / 2) (3 * h / 4))).indicator (fun _ ↦ a)) μ :=
    (integrable_const a).indicator hm2
  rw [towerBlockFn_def, integral_sub hint1 hint2,
    integral_indicator_const a hm1, integral_indicator_const a hm2]
  have hvol_eq : μ (towerSlice F (Ico 0 (h / 4))) =
      μ (towerSlice F (Ico (h / 2) (3 * h / 4))) := by
    rw [hμ1, hμ2, Real.volume_Ico, Real.volume_Ico]
    congr 2
    ring
  rw [Measure.real, Measure.real, hvol_eq, sub_self]

private lemma towerSlice_coord_unique {X : Type*} [AddAction ℝ X]
    {F : Set X} {h : ℝ}
    (hdisj : ∀ t₁ ∈ Ico 0 h, ∀ t₂ ∈ Ico 0 h, t₁ ≠ t₂ →
      Disjoint ((t₁ +ᵥ · : X → X) '' F) ((t₂ +ᵥ · : X → X) '' F))
    {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Ico 0 h) (hu₂ : u₂ ∈ Ico 0 h)
    {z₁ z₂ : X} (hz₁ : z₁ ∈ F) (hz₂ : z₂ ∈ F)
    (heq : u₁ +ᵥ z₁ = u₂ +ᵥ z₂) :
    u₁ = u₂ ∧ z₁ = z₂ := by
  have hu_eq : u₁ = u₂ := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj u₁ hu₁ u₂ hu₂ hne) ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq.symm⟩
  subst hu_eq
  exact ⟨rfl, vadd_left_cancel u₁ heq⟩

private lemma towerBlockFn_vadd_eq_model {X : Type*} [AddAction ℝ X]
    {F : Set X} {h : ℝ} (hh : 0 < h) (a : ℝ)
    (hdisj : ∀ t₁ ∈ Ico 0 h, ∀ t₂ ∈ Ico 0 h, t₁ ≠ t₂ →
      Disjoint ((t₁ +ᵥ · : X → X) '' F) ((t₂ +ᵥ · : X → X) '' F))
    {z : X} (hz : z ∈ F) {v : ℝ} (hv : v ∈ Ico 0 h) :
    towerBlockFn F h a (v +ᵥ z) =
      (Ico 0 (h / 4)).indicator (fun _ ↦ a) v -
        (Ico (h / 2) (3 * h / 4)).indicator (fun _ ↦ a) v := by
  have hmem1 : v +ᵥ z ∈ towerSlice F (Ico 0 (h / 4)) ↔ v ∈ Ico 0 (h / 4) := by
    rw [mem_towerSlice_iff]
    refine ⟨?_, fun hv1 ↦ ⟨v, hv1, z, hz, rfl⟩⟩
    rintro ⟨u, hu, z', hz', heq⟩
    obtain ⟨rfl, _⟩ := towerSlice_coord_unique hdisj
      (Ico_subset_Ico_right (by linarith) hu) hv hz' hz heq
    exact hu
  have hmem2 : v +ᵥ z ∈ towerSlice F (Ico (h / 2) (3 * h / 4)) ↔ v ∈ Ico (h / 2) (3 * h / 4) := by
    rw [mem_towerSlice_iff]
    refine ⟨?_, fun hv2 ↦ ⟨v, hv2, z, hz, rfl⟩⟩
    rintro ⟨u, hu, z', hz', heq⟩
    obtain ⟨rfl, _⟩ := towerSlice_coord_unique hdisj
      (Ico_subset_Ico (by linarith) (by linarith) hu) hv hz' hz heq
    exact hu
  by_cases hv1 : v ∈ Ico 0 (h / 4) <;>
    by_cases hv2 : v ∈ Ico (h / 2) (3 * h / 4) <;>
    simp [towerBlockFn_apply, hmem1, hmem2, hv1, hv2]

private lemma integral_towerBlockFn_on_full_height {X : Type*} [AddAction ℝ X]
    {F : Set X} {h : ℝ} (hh : 0 < h) (a : ℝ)
    (hdisj : ∀ t₁ ∈ Ico 0 h, ∀ t₂ ∈ Ico 0 h, t₁ ≠ t₂ →
      Disjoint ((t₁ +ᵥ · : X → X) '' F) ((t₂ +ᵥ · : X → X) '' F))
    {r : ℝ} {x : X} (hrF : r +ᵥ x ∈ F) :
    ∫ s in Ico r (r + h), towerBlockFn F h a (s +ᵥ x) = 0 := by
  have hshift : ∫ s in Ico r (r + h), towerBlockFn F h a (s +ᵥ x) =
      ∫ v in Ico 0 h, towerBlockFn F h a ((r + v) +ᵥ x) := by
    rw [← integral_indicator measurableSet_Ico, ← integral_indicator measurableSet_Ico,
      ← integral_add_left_eq_self (fun s : ℝ ↦ (Ico r (r + h)).indicator
        (fun u : ℝ ↦ towerBlockFn F h a (u +ᵥ x)) s) r]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    by_cases hv : v ∈ Ico 0 h
    · have hrv : r + v ∈ Ico r (r + h) := ⟨le_add_of_nonneg_right hv.1, by linarith [hv.2]⟩
      simp [hv, hrv]
    · have hrv : r + v ∉ Ico r (r + h) := fun hmem ↦
        hv ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      simp [hv, hrv]
  rw [hshift]
  have hcongr : EqOn (fun v : ℝ ↦ towerBlockFn F h a ((r + v) +ᵥ x))
      (fun v : ℝ ↦ (Ico 0 (h / 4)).indicator (fun _ ↦ a) v -
        (Ico (h / 2) (3 * h / 4)).indicator (fun _ ↦ a) v) (Ico 0 h) := by
    intro v hv
    dsimp only
    rw [add_comm r v, add_vadd]
    exact towerBlockFn_vadd_eq_model hh a hdisj hrF hv
  rw [setIntegral_congr_fun measurableSet_Ico hcongr]
  have hint1 : IntegrableOn ((Ico 0 (h / 4)).indicator (fun _ ↦ a)) (Ico 0 h) volume :=
    ((integrableOn_const (hs := measure_Ico_lt_top.ne)).indicator measurableSet_Ico)
  have hint2 : IntegrableOn ((Ico (h / 2) (3 * h / 4)).indicator (fun _ ↦ a)) (Ico 0 h) volume :=
    ((integrableOn_const (hs := measure_Ico_lt_top.ne)).indicator measurableSet_Ico)
  rw [integral_sub hint1 hint2,
    setIntegral_indicator measurableSet_Ico, setIntegral_indicator measurableSet_Ico,
    inter_eq_right.mpr (Ico_subset_Ico_right (by linarith)),
    inter_eq_right.mpr (Ico_subset_Ico (by linarith) (by linarith)),
    setIntegral_const, setIntegral_const, Measure.real, Measure.real,
    Real.volume_Ico, Real.volume_Ico]
  simp only [smul_eq_mul]
  ring_nf

/-- Uniform orbital-integral bound: for every `x : X` and every `t > 0`, the orbital integral of
`towerBlockFn F h a` over `[0, t]` has absolute value at most `2 * a * h`, because every complete
height-`h` traversal of the tower integrates to zero and at most two boundary segments of length
`< h` can contribute. -/
theorem abs_flowOrbitalIntegral_towerBlockFn_le {X : Type*} [MeasurableSpace X]
    [AddAction ℝ X] [MeasurableVAdd₂ ℝ X]
    {F : Set X} {h : ℝ} (hh : 0 < h) {a : ℝ} (ha : 0 ≤ a)
    (hdisj : ∀ t₁ ∈ Ico 0 h, ∀ t₂ ∈ Ico 0 h, t₁ ≠ t₂ →
      Disjoint ((t₁ +ᵥ · : X → X) '' F) ((t₂ +ᵥ · : X → X) '' F))
    (hslice : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Ico 0 h → MeasurableSet (towerSlice F A))
    {t : ℝ} (ht : 0 < t) (x : X) :
    |flowOrbitalIntegral (fun s y ↦ s +ᵥ y) (towerBlockFn F h a) t x| ≤ 2 * a * h := by
  let g : ℝ → ℝ := fun s ↦ towerBlockFn F h a (s +ᵥ x)
  have hg_meas : Measurable g :=
    (measurable_towerBlockFn hh a hslice).comp (measurable_id.vadd measurable_const)
  have hg_bdd : ∀ s : ℝ, |g s| ≤ a := fun s ↦ abs_towerBlockFn_le F h ha (s +ᵥ x)
  let R : Set ℝ := {r : ℝ | r +ᵥ x ∈ F}
  have hR_sep : ∀ {r₁ r₂ : ℝ}, r₁ ∈ R → r₂ ∈ R → r₁ < r₂ → r₁ + h ≤ r₂ := by
    intro r₁ r₂ hr₁ hr₂ hlt
    by_contra! hlt_h
    have hv_mem : r₂ - r₁ ∈ Ico 0 h := ⟨sub_nonneg.mpr hlt.le, sub_lt_iff_lt_add'.mpr hlt_h⟩
    have h0_mem : (0 : ℝ) ∈ Ico 0 h := ⟨le_rfl, hh⟩
    have hv_ne : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have heq : (r₂ - r₁) +ᵥ (r₁ +ᵥ x) = (0 : ℝ) +ᵥ (r₂ +ᵥ x) := by
      rw [← add_vadd, sub_add_cancel, zero_vadd]
    exact Set.disjoint_left.mp (hdisj _ hv_mem _ h0_mem hv_ne)
      ⟨r₁ +ᵥ x, hr₁, rfl⟩ ⟨r₂ +ᵥ x, hr₂, heq.symm⟩
  let R_fin : Set ℝ := R ∩ Ioc (-h) t
  have hR_fin_finite : R_fin.Finite := by
    have hinj : Set.InjOn (fun r : ℝ ↦ ⌊r / h⌋) R_fin := by
      intro r₁ hr₁ r₂ hr₂ heq
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
      · exfalso
        have hstep : r₁ / h + 1 ≤ r₂ / h := by
          rw [div_add_one hh.ne']
          exact (div_le_div_iff_of_pos_right hh).mpr (hR_sep hr₁.1 hr₂.1 hlt)
        have hfl : ⌊r₁ / h⌋ + 1 ≤ ⌊r₂ / h⌋ := by
          rw [← Int.floor_add_one]
          exact Int.floor_mono hstep
        linarith
      · rfl
      · exfalso
        have hstep : r₂ / h + 1 ≤ r₁ / h := by
          rw [div_add_one hh.ne']
          exact (div_le_div_iff_of_pos_right hh).mpr (hR_sep hr₂.1 hr₁.1 hgt)
        have hfl : ⌊r₂ / h⌋ + 1 ≤ ⌊r₁ / h⌋ := by
          rw [← Int.floor_add_one]
          exact Int.floor_mono hstep
        linarith
    have himg : (fun r : ℝ ↦ ⌊r / h⌋) '' R_fin ⊆ ↑(Finset.Icc (-1 : ℤ) ⌊t / h⌋) := by
      rintro _ ⟨r, ⟨_, hr_lo, hr_hi⟩, rfl⟩
      rw [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨Int.le_floor.mpr ?_, Int.floor_mono ((div_le_div_iff_of_pos_right hh).mpr hr_hi)⟩
      rw [Int.cast_neg, Int.cast_one, le_div_iff₀ hh]
      linarith
    exact (Finset.finite_toSet _).subset himg |>.of_finite_image hinj
  let S : Finset ℝ := hR_fin_finite.toFinset
  have hS_disj : (S : Set ℝ).PairwiseDisjoint (fun r ↦ Ioc 0 t ∩ Ico r (r + h)) := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Finset.mem_coe, hR_fin_finite.mem_toFinset] at hr₁ hr₂
    refine Disjoint.mono inter_subset_right inter_subset_right
      (Set.disjoint_left.mpr fun s hs1 hs2 ↦ ?_)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hs1.2, hs2.1, hR_sep hr₁.1 hr₂.1 hlt]
    · linarith [hs2.2, hs1.1, hR_sep hr₂.1 hr₁.1 hgt]
  have hsupp : ∀ s ∈ Ioc 0 t \ ⋃ r ∈ S, Ioc 0 t ∩ Ico r (r + h), g s = 0 := by
    rintro s ⟨hs_Ioc, hs_notU⟩
    by_contra hne
    have hs_T : s +ᵥ x ∈ towerSlice F (Ico 0 h) := by
      by_contra hnotT
      exact hne (towerBlockFn_eq_zero_of_notMem_tower hh a hnotT)
    obtain ⟨u, hu, z, hz, heq⟩ := mem_towerSlice_iff.mp hs_T
    let r : ℝ := s - u
    have hrR : r ∈ R := by
      change (s - u) +ᵥ x ∈ F
      rw [sub_eq_add_neg, add_comm s (-u), add_vadd, ← heq, neg_vadd_vadd]
      exact hz
    have hr_mem : r ∈ S := by
      rw [hR_fin_finite.mem_toFinset]
      refine ⟨hrR, ?_, ?_⟩
      · have := hs_Ioc.1
        have := hu.2
        dsimp [r]
        linarith
      · have := hs_Ioc.2
        have := hu.1
        dsimp [r]
        linarith
    have hs_in : s ∈ Ico r (r + h) :=
      ⟨by dsimp [r]; linarith [hu.1], by dsimp [r]; linarith [hu.2]⟩
    exact hs_notU (mem_biUnion hr_mem ⟨hs_Ioc, hs_in⟩)
  have hint_g : IntegrableOn g (Ioc 0 t) volume :=
    IntegrableOn.of_bound measure_Ioc_lt_top hg_meas.aestronglyMeasurable a
      (Eventually.of_forall hg_bdd)
  have hU_sub : (⋃ r ∈ S, Ioc 0 t ∩ Ico r (r + h)) ⊆ Ioc 0 t :=
    iUnion₂_subset fun _ _ ↦ inter_subset_left
  have hU_meas : ∀ r ∈ S, MeasurableSet (Ioc 0 t ∩ Ico r (r + h)) :=
    fun _ _ ↦ measurableSet_Ioc.inter measurableSet_Ico
  have hsplit_union : ∫ s in Ioc 0 t, g s =
      ∫ s in ⋃ r ∈ S, Ioc 0 t ∩ Ico r (r + h), g s := by
    have hdisj_compl : Disjoint (⋃ r ∈ S, Ioc 0 t ∩ Ico r (r + h))
        (Ioc 0 t \ ⋃ r ∈ S, Ioc 0 t ∩ Ico r (r + h)) := disjoint_sdiff_self_right
    have hunion_eq : (⋃ r ∈ S, Ioc 0 t ∩ Ico r (r + h)) ∪
        (Ioc 0 t \ ⋃ r ∈ S, Ioc 0 t ∩ Ico r (r + h)) = Ioc 0 t :=
      union_sdiff_cancel hU_sub
    have hU_m : MeasurableSet (⋃ r ∈ S, Ioc 0 t ∩ Ico r (r + h)) :=
      Finset.measurableSet_biUnion S hU_meas
    conv_lhs => rw [← hunion_eq]
    rw [setIntegral_union hdisj_compl (measurableSet_Ioc.diff hU_m)
      (hint_g.mono_set hU_sub) (hint_g.mono_set sdiff_subset),
      setIntegral_eq_zero_of_forall_eq_zero hsupp, add_zero]
  rw [flowOrbitalIntegral_def, intervalIntegral.integral_of_le ht.le, hsplit_union,
    integral_biUnion_finset S hU_meas hS_disj (fun _ _ ↦ hint_g.mono_set inter_subset_left)]
  let Bdy : Finset ℝ := S.filter (fun r ↦ r ≤ 0 ∨ t < r + h)
  have hint_zero : ∀ r ∈ S, r ∉ Bdy → ∫ s in Ioc 0 t ∩ Ico r (r + h), g s = 0 := by
    intro r hrS hrNotBdy
    have hr_not_or : ¬(r ≤ 0 ∨ t < r + h) := fun h ↦
      hrNotBdy (Finset.mem_filter.mpr ⟨hrS, h⟩)
    rw [hR_fin_finite.mem_toFinset] at hrS
    have hr_pos : 0 < r := lt_of_not_ge fun h ↦ hr_not_or (Or.inl h)
    have hr_h_le : r + h ≤ t := le_of_not_gt fun h ↦ hr_not_or (Or.inr h)
    have heq_set : Ioc 0 t ∩ Ico r (r + h) = Ico r (r + h) :=
      inter_eq_right.mpr (fun s hs ↦ ⟨lt_of_lt_of_le hr_pos hs.1, hs.2.le.trans hr_h_le⟩)
    rw [heq_set]
    exact integral_towerBlockFn_on_full_height hh a hdisj hrS.1
  have hsum_bdy : ∑ r ∈ S, ∫ s in Ioc 0 t ∩ Ico r (r + h), g s =
      ∑ r ∈ Bdy, ∫ s in Ioc 0 t ∩ Ico r (r + h), g s := by
    rw [← Finset.sum_subset (Finset.filter_subset _ S) hint_zero]
  have hterm_le : ∀ r ∈ Bdy, |∫ s in Ioc 0 t ∩ Ico r (r + h), g s| ≤ a * h := by
    intro r _
    have hmeas_le : volume (Ioc 0 t ∩ Ico r (r + h)) ≤ ENNReal.ofReal h := by
      calc volume (Ioc 0 t ∩ Ico r (r + h))
          ≤ volume (Ico r (r + h)) := measure_mono inter_subset_right
        _ = ENNReal.ofReal h := by rw [Real.volume_Ico, add_sub_cancel_left]
    calc |∫ s in Ioc 0 t ∩ Ico r (r + h), g s|
        ≤ a * Measure.real volume (Ioc 0 t ∩ Ico r (r + h)) := by
          simpa only [Real.norm_eq_abs] using
            norm_setIntegral_le_of_norm_le_const (f := g) (C := a)
              (s := Ioc 0 t ∩ Ico r (r + h)) (μ := volume)
              (lt_of_le_of_lt hmeas_le ENNReal.ofReal_lt_top)
              (fun s _ ↦ by simpa only [Real.norm_eq_abs] using hg_bdd s)
      _ ≤ a * h := by
          gcongr
          exact ENNReal.toReal_le_of_le_ofReal hh.le hmeas_le
  have hcard_le : Bdy.card ≤ 2 := by
    let B1 : Finset ℝ := S.filter (fun r ↦ r ≤ 0)
    let B2 : Finset ℝ := S.filter (fun r ↦ t < r + h)
    have hsub_B : Bdy ⊆ B1 ∪ B2 := by
      intro r hr
      simp only [Bdy, B1, B2, Finset.mem_filter, Finset.mem_union] at hr ⊢
      rcases hr.2 with h1 | h2
      · exact Or.inl ⟨hr.1, h1⟩
      · exact Or.inr ⟨hr.1, h2⟩
    have hcard1 : B1.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ ↦ ?_
      obtain ⟨hr₁S, hr₁le⟩ := Finset.mem_filter.mp hr₁
      obtain ⟨hr₂S, hr₂le⟩ := Finset.mem_filter.mp hr₂
      rw [hR_fin_finite.mem_toFinset] at hr₁S hr₂S
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
      · exfalso
        have := hR_sep hr₁S.1 hr₂S.1 hlt
        have := hr₁S.2.1
        linarith
      · rfl
      · exfalso
        have := hR_sep hr₂S.1 hr₁S.1 hgt
        have := hr₂S.2.1
        linarith
    have hcard2 : B2.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ ↦ ?_
      obtain ⟨hr₁S, hr₁gt⟩ := Finset.mem_filter.mp hr₁
      obtain ⟨hr₂S, hr₂gt⟩ := Finset.mem_filter.mp hr₂
      rw [hR_fin_finite.mem_toFinset] at hr₁S hr₂S
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
      · exfalso
        have := hR_sep hr₁S.1 hr₂S.1 hlt
        have := hr₂S.2.2
        linarith
      · rfl
      · exfalso
        have := hR_sep hr₂S.1 hr₁S.1 hgt
        have := hr₁S.2.2
        linarith
    calc Bdy.card
        ≤ (B1 ∪ B2).card := Finset.card_le_card hsub_B
      _ ≤ B1.card + B2.card := Finset.card_union_le B1 B2
      _ ≤ 1 + 1 := add_le_add hcard1 hcard2
      _ = 2 := rfl
  rw [hsum_bdy]
  calc |∑ r ∈ Bdy, ∫ s in Ioc 0 t ∩ Ico r (r + h), g s|
      ≤ ∑ r ∈ Bdy, |∫ s in Ioc 0 t ∩ Ico r (r + h), g s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Bdy, a * h := Finset.sum_le_sum hterm_le
    _ = (Bdy.card : ℝ) * (a * h) := by simp
    _ ≤ 2 * (a * h) := by gcongr; exact_mod_cast hcard_le
    _ = 2 * a * h := by ring

/-- High-amplitude set `D(F, h, δ)` inside a continuous Rokhlin tower where the Birkhoff average
of `towerBlockFn F h a` at time `t = h * δ` has absolute value `a`. -/
@[expose]
noncomputable def towerHighSet {X : Type*} [VAdd ℝ X] (F : Set X) (h δ : ℝ) : Set X :=
  towerSlice F (Ico 0 ((1 / 4 - δ) * h) ∪ Ico (h / 2) ((3 / 4 - δ) * h))

/-- On `towerHighSet F h δ`, the Birkhoff average of `towerBlockFn F h a` at time `t = h * δ`
has absolute value `a`. -/
theorem abs_flowBirkhoffAverage_towerBlockFn_eq {X : Type*} [AddAction ℝ X]
    {F : Set X} {h δ a : ℝ} (hh : 0 < h) (hδ0 : 0 < δ) (ha : 0 ≤ a)
    (hdisj : ∀ t₁ ∈ Ico 0 h, ∀ t₂ ∈ Ico 0 h, t₁ ≠ t₂ →
      Disjoint ((t₁ +ᵥ · : X → X) '' F) ((t₂ +ᵥ · : X → X) '' F))
    {x : X} (hx : x ∈ towerHighSet F h δ) :
    |flowBirkhoffAverage (fun s y ↦ s +ᵥ y) (towerBlockFn F h a) (h * δ) x| = a := by
  let t : ℝ := h * δ
  have ht : 0 < t := mul_pos hh hδ0
  obtain ⟨u, hu_union, z, hz, rfl⟩ := mem_towerSlice_iff.mp hx
  have h_const_avg : ∀ c : ℝ,
      (∀ s ∈ Ioc 0 t, towerBlockFn F h a (s +ᵥ (u +ᵥ z)) = c) →
      flowBirkhoffAverage (fun s y ↦ s +ᵥ y) (towerBlockFn F h a) t (u +ᵥ z) = c := by
    intro c hc
    rw [flowBirkhoffAverage_def, flowOrbitalIntegral_def, intervalIntegral.integral_of_le ht.le,
      setIntegral_congr_fun measurableSet_Ioc hc, setIntegral_const, Measure.real,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht.le, smul_eq_mul, smul_eq_mul,
      inv_mul_cancel_left₀ ht.ne']
  rcases hu_union with hu1 | hu2
  · have hval : ∀ s ∈ Ioc 0 t, towerBlockFn F h a (s +ᵥ (u +ᵥ z)) = a := by
      intro s hs
      have hsu_mem : u + s ∈ Ico 0 h :=
        ⟨by linarith [hu1.1, hs.1], by
          have : u + s < (1 / 4 - δ) * h + h * δ := by linarith [hu1.2, hs.2]
          linarith⟩
      have hsu_1 : u + s ∈ Ico 0 (h / 4) :=
        ⟨hsu_mem.1, by
          have : u + s < (1 / 4 - δ) * h + h * δ := by linarith [hu1.2, hs.2]
          linarith⟩
      have hsu_2 : u + s ∉ Ico (h / 2) (3 * h / 4) := fun h2 ↦ by linarith [hsu_1.2, h2.1]
      have hvadd : s +ᵥ (u +ᵥ z) = (u + s) +ᵥ z := by rw [← add_vadd, add_comm s u]
      rw [hvadd, towerBlockFn_vadd_eq_model hh a hdisj hz hsu_mem]
      simp [hsu_1, hsu_2]
    rw [h_const_avg a hval, abs_of_nonneg ha]
  · have hval : ∀ s ∈ Ioc 0 t, towerBlockFn F h a (s +ᵥ (u +ᵥ z)) = -a := by
      intro s hs
      have hsu_mem : u + s ∈ Ico 0 h :=
        ⟨by linarith [hu2.1, hs.1], by
          have : u + s < (3 / 4 - δ) * h + h * δ := by linarith [hu2.2, hs.2]
          linarith⟩
      have hsu_2 : u + s ∈ Ico (h / 2) (3 * h / 4) :=
        ⟨by linarith [hu2.1, hs.1], by
          have : u + s < (3 / 4 - δ) * h + h * δ := by linarith [hu2.2, hs.2]
          linarith⟩
      have hsu_1 : u + s ∉ Ico 0 (h / 4) := fun h1 ↦ by linarith [h1.2, hsu_2.1]
      have hvadd : s +ᵥ (u +ᵥ z) = (u + s) +ᵥ z := by rw [← add_vadd, add_comm s u]
      rw [hvadd, towerBlockFn_vadd_eq_model hh a hdisj hz hsu_mem]
      simp [hsu_1, hsu_2]
    rw [h_const_avg (-a) hval, abs_neg, abs_of_nonneg ha]

/-- Measure lower bound for `towerHighSet F h δ` when the complement of the height-`h` tower
has `μ`-measure `< ENNReal.ofReal η` (`0 ≤ η ≤ 1`, `0 < δ ≤ 1 / 32`). -/
theorem measure_towerHighSet_ge {X : Type*} [MeasurableSpace X] [AddAction ℝ X]
    {μ : Measure X} [IsProbabilityMeasure μ] {F : Set X} {ν : Measure X}
    {h δ η : ℝ} (hh : 0 < h) (hδ0 : 0 < δ) (hδ_le : δ ≤ 1 / 32)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (htower_meas : MeasurableSet (towerSlice F (Ico 0 h)))
    (hcompl : μ (Set.univ \ towerSlice F (Ico 0 h)) < ENNReal.ofReal η)
    (hslice : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Ico 0 h →
      MeasurableSet (towerSlice F A) ∧ μ (towerSlice F A) = ν F * volume A) :
    ENNReal.ofReal ((1 - η) * (1 / 2 - 2 * δ)) ≤ μ (towerHighSet F h δ) := by
  let A_hi : Set ℝ := Ico 0 ((1 / 4 - δ) * h) ∪ Ico (h / 2) ((3 / 4 - δ) * h)
  have hA_meas : MeasurableSet A_hi := measurableSet_Ico.union measurableSet_Ico
  have hA_sub : A_hi ⊆ Ico 0 h := by
    rintro u (hu1 | hu2)
    · exact ⟨hu1.1, by nlinarith [hu1.2]⟩
    · exact ⟨by linarith [hu2.1], by nlinarith [hu2.2]⟩
  have hA_disj : Disjoint (Ico 0 ((1 / 4 - δ) * h)) (Ico (h / 2) ((3 / 4 - δ) * h)) :=
    Set.disjoint_left.mpr fun u hu1 hu2 ↦ by nlinarith [hu1.2, hu2.1]
  have hvol_A : volume A_hi = ENNReal.ofReal ((1 / 2 - 2 * δ) * h) := by
    rw [measure_union hA_disj measurableSet_Ico, Real.volume_Ico, Real.volume_Ico,
      ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
    congr 1
    ring
  have hμ_tower : ENNReal.ofReal (1 - η) ≤ ν F * ENNReal.ofReal h := by
    have htot : μ (towerSlice F (Ico 0 h)) + μ (Set.univ \ towerSlice F (Ico 0 h)) = 1 := by
      rw [← compl_eq_univ_sdiff]
      exact (measure_add_measure_compl htower_meas).trans measure_univ
    have hμ_T : μ (towerSlice F (Ico 0 h)) = ν F * ENNReal.ofReal h := by
      simpa only [Real.volume_Ico, sub_zero] using (hslice (Ico 0 h) measurableSet_Ico Subset.rfl).2
    rw [← hμ_T]
    have hle_sum : ENNReal.ofReal (1 - η) + ENNReal.ofReal η ≤
        μ (towerSlice F (Ico 0 h)) + μ (Set.univ \ towerSlice F (Ico 0 h)) := by
      rw [← ENNReal.ofReal_add (by linarith) hη0, sub_add_cancel, ENNReal.ofReal_one, htot]
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
      (hle_sum.trans (add_le_add_right hcompl.le _))
  rw [towerHighSet, (hslice A_hi hA_meas hA_sub).2, hvol_A,
    ENNReal.ofReal_mul (by linarith), mul_comm (1 / 2 - 2 * δ) h,
    ENNReal.ofReal_mul hh.le, ← mul_assoc]
  gcongr

end TowerObservable

section Theorem41

private noncomputable def seqDelta (n : ℕ) : ℝ :=
  1 / (32 * (2 : ℝ) ^ n)

private noncomputable def seqEta (n : ℕ) : ℝ :=
  1 / (8 * (2 : ℝ) ^ n)

private noncomputable def seqAmp (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℤ) ^ 2))

private lemma seqDelta_pos (n : ℕ) : 0 < seqDelta n := by
  dsimp [seqDelta]; positivity

private lemma seqDelta_le (n : ℕ) : seqDelta n ≤ 1 / 32 := by
  dsimp [seqDelta]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

private lemma seqEta_pos (n : ℕ) : 0 < seqEta n := by
  dsimp [seqEta]; positivity

private lemma seqEta_le (n : ℕ) : seqEta n ≤ 1 / 8 := by
  dsimp [seqEta]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

private lemma seqAmp_pos (n : ℕ) : 0 < seqAmp n := by
  dsimp [seqAmp]; positivity

private lemma seqAmp_le_one (n : ℕ) : seqAmp n ≤ 1 := by
  dsimp [seqAmp]
  have hexp : -(((n + 1 : ℕ) : ℤ) ^ 2) ≤ 0 := neg_nonpos.mpr (sq_nonneg _)
  exact zpow_le_one_of_nonpos₀ (by norm_num) hexp

private lemma seqAmp_shift_le (n k : ℕ) :
    seqAmp (n + 1 + k) ≤ seqAmp n * (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
  dsimp [seqAmp]
  have hexp_ge : ((n + 1 : ℕ) : ℤ) ^ 2 + 2 + (k : ℤ) ≤ ((n + 1 + k + 1 : ℕ) : ℤ) ^ 2 := by
    push_cast
    have hk_sq : (k : ℤ) ≤ (k : ℤ) ^ 2 := by
      rcases eq_or_lt_of_le (Nat.cast_nonneg k : (0 : ℤ) ≤ k) with hk0 | hkpos
      · rw [← hk0]; norm_num
      · nlinarith
    nlinarith [Nat.cast_nonneg (α := ℤ) n, Nat.cast_nonneg (α := ℤ) k]
  have hzpow_le : (2 : ℝ) ^ (-(((n + 1 + k + 1 : ℕ) : ℤ) ^ 2)) ≤
      (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℤ) ^ 2 + 2 + (k : ℤ))) :=
    zpow_le_zpow_right₀ (by norm_num) (neg_le_neg hexp_ge)
  refine hzpow_le.trans_eq ?_
  rw [neg_add, neg_add, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
  have h22 : (2 : ℝ) ^ (-(2 : ℤ)) = 1 / 4 := by norm_num
  have h2k : (2 : ℝ) ^ (-(k : ℤ)) = (1 / 2 : ℝ) ^ k := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    norm_num
  rw [h22, h2k]
  push_cast
  rfl

private lemma summable_seqAmp : Summable seqAmp := by
  have hcomp : ∀ k : ℕ, seqAmp k ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    dsimp [seqAmp]
    have hk : (k : ℤ) ≤ ((k + 1 : ℕ) : ℤ) ^ 2 := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℤ) k]
    calc (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℤ) ^ 2))
        ≤ (2 : ℝ) ^ (-(k : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (neg_le_neg hk)
      _ = (1 / 2 : ℝ) ^ k := by rw [zpow_neg, zpow_natCast, ← inv_pow]; norm_num
  exact Summable.of_nonneg_of_le (fun k ↦ (seqAmp_pos k).le) hcomp
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private lemma tsum_seqAmp_tail_le (n : ℕ) :
    (∑' k : ℕ, seqAmp (n + 1 + k)) ≤ seqAmp n / 2 := by
  have hsum_geom : Summable (fun k : ℕ ↦ seqAmp n * (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum_shift : Summable (fun k : ℕ ↦ seqAmp (n + 1 + k)) :=
    Summable.of_nonneg_of_le (fun k ↦ (seqAmp_pos _).le) (seqAmp_shift_le n) hsum_geom
  calc (∑' k : ℕ, seqAmp (n + 1 + k))
      ≤ ∑' k : ℕ, seqAmp n * (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k :=
        Summable.tsum_le_tsum (seqAmp_shift_le n) hsum_shift hsum_geom
    _ = seqAmp n * (1 / 4 : ℝ) * (∑' k : ℕ, (1 / 2 : ℝ) ^ k) := by rw [tsum_mul_left]
    _ = seqAmp n * (1 / 4 : ℝ) * 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
    _ = seqAmp n / 2 := by ring

private structure TowerStep (X : Type*) [MeasurableSpace X] [AddAction ℝ X]
    (μ : Measure X) (psi : ℝ → ℝ) (n : ℕ) where
  h : ℝ
  F : Set X
  ν : Measure X
  h_pos : 0 < h
  F_meas : MeasurableSet F
  ν_fin : IsFiniteMeasure ν
  ν_compl : ν Fᶜ = 0
  disj : ∀ t₁ ∈ Ico 0 h, ∀ t₂ ∈ Ico 0 h, t₁ ≠ t₂ →
    Disjoint ((t₁ +ᵥ · : X → X) '' F) ((t₂ +ᵥ · : X → X) '' F)
  tower_meas : MeasurableSet (towerSlice F (Ico 0 h))
  compl_lt : μ (Set.univ \ towerSlice F (Ico 0 h)) < ENNReal.ofReal (seqEta n)
  slice_prop : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Ico 0 h →
    MeasurableSet (towerSlice F A) ∧ μ (towerSlice F A) = ν F * volume A
  time_ge : (n : ℝ) ≤ h * seqDelta n
  rate_le : psi (h * seqDelta n) ≤ seqAmp n / (4 * ((n : ℝ) + 1))

private noncomputable def buildTowerPrefix {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {μ : Measure X} [IsProbabilityMeasure μ]
    [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ] [IsAperiodicVAdd ℝ X μ]
    {psi : ℝ → ℝ} (hpsi_lim : Tendsto psi atTop (𝓝 0)) :
    ∀ n : ℕ, {prev : ∀ m < n, TowerStep X μ psi m //
      ∀ (k : ℕ) (hk : k < n),
        2 * (∑ m ∈ (Finset.range k).attach,
          (prev m.1 (lt_trans (Finset.mem_range.mp m.2) hk)).h) /
          ((prev k hk).h * seqDelta k) ≤ seqAmp k / 4}
  | 0 => ⟨fun _ hm ↦ (Nat.not_lt_zero _ hm).elim, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
  | n + 1 =>
    let ih := buildTowerPrefix hpsi_lim n
    let prev := ih.1
    let htarget_pos : 0 < seqAmp n / (4 * ((n : ℝ) + 1)) := by
      have := seqAmp_pos n; positivity
    let hev : ∃ T₀ : ℝ, ∀ b : ℝ, T₀ ≤ b → psi b < seqAmp n / (4 * ((n : ℝ) + 1)) :=
      eventually_atTop.mp
        (tendsto_nhds.mp hpsi_lim (Iio (seqAmp n / (4 * ((n : ℝ) + 1)))) isOpen_Iio htarget_pos)
    let T₀ : ℝ := Classical.choose hev
    let hT₀ : ∀ b : ℝ, T₀ ≤ b → psi b < seqAmp n / (4 * ((n : ℝ) + 1)) := Classical.choose_spec hev
    let sumPrev : ℝ :=
      ∑ m ∈ (Finset.range n).attach, (prev m.1 (Finset.mem_range.mp m.2)).h
    let B_prev : ℝ := 8 * sumPrev / seqAmp n
    let T_req : ℝ := max (max (n : ℝ) T₀) (max 1 B_prev)
    let H : ℝ := T_req / seqDelta n
    let hT_req_pos : 0 < T_req := lt_of_lt_of_le zero_lt_one
      ((le_max_left 1 B_prev).trans (le_max_right _ _))
    let hH_pos : 0 < H := div_pos hT_req_pos (seqDelta_pos n)
    let ht_eq : H * seqDelta n = T_req := div_mul_cancel₀ T_req (seqDelta_pos n).ne'
    let hex := exists_continuous_rokhlin_tower (μ := μ) hH_pos
      (ENNReal.ofReal_pos.mpr (seqEta_pos n))
    let F : Set X := Classical.choose hex
    let ν : Measure X := Classical.choose (Classical.choose_spec hex)
    let hspec := Classical.choose_spec (Classical.choose_spec hex)
    let s : TowerStep X μ psi n :=
      ⟨H, F, ν, hH_pos, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1,
        hspec.2.2.2.2.1, hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1,
        by
          rw [ht_eq]
          exact (le_max_left (n : ℝ) T₀).trans (le_max_left _ _),
        by
          rw [ht_eq]
          exact (hT₀ T_req ((le_max_right (n : ℝ) T₀).trans (le_max_left _ _))).le⟩
    let prev' : ∀ m < n + 1, TowerStep X μ psi m := fun m hm ↦
      if hlt : m < n then prev m hlt
      else (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hlt) hm) ▸ s
    ⟨prev', fun k hk ↦ by
      by_cases hkn : k < n
      · have hsum_eq :
            (∑ m ∈ (Finset.range k).attach,
              (prev' m.1 (lt_trans (Finset.mem_range.mp m.2) hk)).h) =
            ∑ m ∈ (Finset.range k).attach,
              (prev m.1 (lt_trans (Finset.mem_range.mp m.2) hkn)).h := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          dsimp [prev']
          split_ifs with hlt
          · rfl
          · exact (hlt (lt_trans (Finset.mem_range.mp m.2) hkn)).elim
        have hk_eq : prev' k hk = prev k hkn := by
          dsimp [prev']
          split_ifs
          rfl
        rw [hsum_eq, hk_eq]
        exact ih.2 k hkn
      · have hkeq : k = n := Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hkn) hk
        revert hk
        rw [hkeq]
        intro hk
        have hsum_eq :
            (∑ m ∈ (Finset.range n).attach,
              (prev' m.1 (lt_trans (Finset.mem_range.mp m.2) hk)).h) = sumPrev := by
          dsimp [sumPrev]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          dsimp [prev']
          split_ifs with hlt
          · rfl
          · exact (hlt (Finset.mem_range.mp m.2)).elim
        have hk_eq : prev' n hk = s := by
          dsimp [prev']
          split_ifs with hlt
          · exact (Nat.lt_irrefl n hlt).elim
          · rfl
        rw [hsum_eq, hk_eq]
        change 2 * sumPrev / (H * seqDelta n) ≤ seqAmp n / 4
        rw [ht_eq]
        have hB_le : B_prev ≤ T_req := (le_max_right 1 B_prev).trans (le_max_right _ _)
        have ha_pos : 0 < seqAmp n := seqAmp_pos n
        have hmul : 8 * sumPrev ≤ T_req * seqAmp n := by
          rw [div_le_iff₀ ha_pos] at hB_le
          exact hB_le
        rw [div_le_div_iff₀ hT_req_pos (by norm_num)]
        linarith⟩

private lemma buildTowerPrefix_agree {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {μ : Measure X} [IsProbabilityMeasure μ]
    [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ] [IsAperiodicVAdd ℝ X μ]
    {psi : ℝ → ℝ} (hpsi_lim : Tendsto psi atTop (𝓝 0)) :
    ∀ (N n : ℕ) (hnN : n ≤ N) (m : ℕ) (hmn : m < n),
      (buildTowerPrefix (X := X) (μ := μ) hpsi_lim N).1 m (lt_of_lt_of_le hmn hnN) =
        (buildTowerPrefix (X := X) (μ := μ) hpsi_lim n).1 m hmn
  | 0, n, hnN, m, hmn => (Nat.not_lt_zero m (lt_of_lt_of_le hmn hnN)).elim
  | N + 1, n, hnN, m, hmn => by
      rcases eq_or_lt_of_le hnN with rfl | hltN
      · rfl
      · have hmN : m < N := lt_of_lt_of_le hmn (Nat.le_of_lt_succ hltN)
        have hstep :
            (buildTowerPrefix (X := X) (μ := μ) hpsi_lim (N + 1)).1 m
              (lt_of_lt_of_le hmn hnN) =
            (buildTowerPrefix (X := X) (μ := μ) hpsi_lim N).1 m hmN := by
          dsimp [buildTowerPrefix]
          split_ifs
          rfl
        exact hstep.trans
          (buildTowerPrefix_agree hpsi_lim N n (Nat.le_of_lt_succ hltN) m hmn)

/-- **Theorem 4.1 (`arXiv:2601.21404`)**: for every aperiodic ergodic measure-preserving
`ℝ`-action on a countably separated probability space $(X, \mu)$ and every eventually positive
rate function $\varphi(t) \to 0$, there exists an integrable zero-mean observable
$f \in L^1(X, \mu)$ such that $\limsup_{t \to +\infty} |A(f, t, x)| / \varphi(t) = +\infty$ for
$\mu$-almost every $x \in X$. -/
theorem exists_integrable_zeroMean_slow_birkhoffAverage {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {μ : Measure X} [IsProbabilityMeasure μ]
    [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ]
    [IsAperiodicVAdd ℝ X μ] (herg : IsErgodicSemiflow (fun t (x : X) ↦ t +ᵥ x) μ)
    {φ : ℝ → ℝ} (hφ_pos : ∀ᶠ t : ℝ in atTop, 0 < φ t) (hφ_lim : Tendsto φ atTop (𝓝 0)) :
    ∃ f : X → ℝ, Integrable f μ ∧ (∫ x, f x ∂μ = 0) ∧
      ∀ᵐ x ∂μ, HasSlowBirkhoffRate (fun t y ↦ t +ᵥ y) f φ x := by
  let psi : ℝ → ℝ := regSlowRate φ
  have hpsi_pos : ∀ t : ℝ, 0 < t → 0 < psi t := fun _ ht ↦ regSlowRate_pos φ ht
  have hpsi_lim : Tendsto psi atTop (𝓝 0) := tendsto_regSlowRate hφ_lim
  have hpsi_mul : Tendsto (fun t : ℝ ↦ t * psi t) atTop atTop := tendsto_mul_regSlowRate φ
  let step : ∀ n : ℕ, TowerStep X μ psi n :=
    fun n ↦ (buildTowerPrefix (X := X) (μ := μ) hpsi_lim (n + 1)).1 n (Nat.lt_succ_self n)
  have hprefix_bound : ∀ n : ℕ,
      2 * (∑ m ∈ Finset.range n, (step m).h) / ((step n).h * seqDelta n) ≤ seqAmp n / 4 := by
    intro n
    have hb := (buildTowerPrefix (X := X) (μ := μ) hpsi_lim (n + 1)).2 n (Nat.lt_succ_self n)
    have hsum_eq :
        (∑ m ∈ (Finset.range n).attach,
          ((buildTowerPrefix (X := X) (μ := μ) hpsi_lim (n + 1)).1 m.1
            (lt_trans (Finset.mem_range.mp m.2) (Nat.lt_succ_self n))).h) =
        ∑ m ∈ Finset.range n, (step m).h := by
      rw [← Finset.sum_attach (Finset.range n) (fun m ↦ (step m).h)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm1 : m.1 + 1 ≤ n + 1 := Nat.succ_le_succ (Finset.mem_range.mp m.2).le
      exact congrArg TowerStep.h
        (buildTowerPrefix_agree hpsi_lim (n + 1) (m.1 + 1) hm1 m.1 (Nat.lt_succ_self m.1))
    rwa [hsum_eq] at hb
  let fn : ℕ → X → ℝ := fun n x ↦ towerBlockFn (step n).F (step n).h (seqAmp n) x
  have hfn_meas : ∀ n : ℕ, Measurable (fn n) := fun n ↦
    measurable_towerBlockFn (step n).h_pos (seqAmp n) fun A hA hsub ↦
      ((step n).slice_prop A hA hsub).1
  have hfn_abs : ∀ (n : ℕ) (x : X), |fn n x| ≤ seqAmp n := fun n x ↦
    abs_towerBlockFn_le (step n).F (step n).h (seqAmp_pos n).le x
  have hfn_mean : ∀ n : ℕ, ∫ x : X, fn n x ∂μ = 0 := fun n ↦
    integral_towerBlockFn_eq_zero (step n).h_pos (seqAmp n) (step n).slice_prop
  let f : X → ℝ := fun x ↦ ∑' n : ℕ, fn n x
  have hf_meas : Measurable f := Measurable.tsum hfn_meas
  let C_bnd : ℝ := ∑' n : ℕ, seqAmp n
  have hf_bdd : ∀ x : X, |f x| ≤ C_bnd := fun x ↦ by
    simpa only [f, C_bnd, Real.norm_eq_abs] using
      (norm_tsum_le_tsum_norm (summable_seqAmp.of_nonneg_of_le
        (fun n ↦ norm_nonneg (fn n x))
        (fun n ↦ by simpa only [Real.norm_eq_abs] using hfn_abs n x))).trans
        (Summable.tsum_le_tsum
          (fun n ↦ by simpa only [Real.norm_eq_abs] using hfn_abs n x)
          (summable_seqAmp.of_nonneg_of_le (fun n ↦ norm_nonneg _)
            (fun n ↦ by simpa only [Real.norm_eq_abs] using hfn_abs n x))
          summable_seqAmp)
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable C_bnd (Eventually.of_forall hf_bdd)
  have hf_mean : ∫ x : X, f x ∂μ = 0 := by
    have hsum_lintegral : (∑' n : ℕ, ∫⁻ x : X, ‖fn n x‖ₑ ∂μ) ≠ ⊤ := by
      have hle : ∀ n : ℕ, ∫⁻ x : X, ‖fn n x‖ₑ ∂μ ≤ ENNReal.ofReal (seqAmp n) := fun n ↦ by
        calc ∫⁻ x : X, ‖fn n x‖ₑ ∂μ
            ≤ ∫⁻ _x : X, ENNReal.ofReal (seqAmp n) ∂μ :=
              lintegral_mono fun x ↦ ofReal_norm (fn n x) ▸
                ENNReal.ofReal_le_ofReal (hfn_abs n x)
          _ = ENNReal.ofReal (seqAmp n) := by simp
      have htsum_le : (∑' n : ℕ, ∫⁻ x : X, ‖fn n x‖ₑ ∂μ) ≤
          ∑' n : ℕ, ENNReal.ofReal (seqAmp n) :=
        tsum_le_tsum hle
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (seqAmp_pos n).le) summable_seqAmp] at htsum_le
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_le
    rw [integral_tsum (fun n ↦ (hfn_meas n).aestronglyMeasurable) hsum_lintegral]
    simp [hfn_mean]
  let D_set : ℕ → Set X := fun n ↦ towerHighSet (step n).F (step n).h (seqDelta n)
  have hD_meas : ∀ n : ℕ, MeasurableSet (D_set n) := fun n ↦ by
    refine ((step n).slice_prop _ (measurableSet_Ico.union measurableSet_Ico) ?_).1
    rintro u (hu1 | hu2)
    · have := seqDelta_pos n
      have := (step n).h_pos
      exact ⟨hu1.1, by nlinarith [hu1.2]⟩
    · have := seqDelta_pos n
      have := (step n).h_pos
      exact ⟨by linarith [hu2.1], by nlinarith [hu2.2]⟩
  have hD_pos : ∀ n : ℕ, ENNReal.ofReal (49 / 128) ≤ μ (D_set n) := fun n ↦ by
    have hge := measure_towerHighSet_ge (μ := μ) (step n).h_pos (seqDelta_pos n)
      (seqDelta_le n) (seqEta_pos n).le ((seqEta_le n).trans (by norm_num))
      (step n).tower_meas (step n).compl_lt (step n).slice_prop
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hge
    have h1 : (7 : ℝ) / 8 ≤ 1 - seqEta n := by linarith [seqEta_le n]
    have h2 : (7 : ℝ) / 16 ≤ 1 / 2 - 2 * seqDelta n := by linarith [seqDelta_le n]
    nlinarith
  let B_tail : ℕ → Set X := fun N ↦ ⋃ n ≥ N, D_set n
  let F_lim : Set X := ⋂ N : ℕ, B_tail N
  have hF_lim_pos : 0 < μ F_lim := by
    have hB_meas : ∀ N : ℕ, MeasurableSet (B_tail N) := fun N ↦
      MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hD_meas n
    have hB_anti : Antitone B_tail := fun M N hMN ↦
      iUnion₂_mono' fun n hn ↦ ⟨n, hMN.trans hn, Subset.rfl⟩
    have hB_ge : ∀ N : ℕ, ENNReal.ofReal (49 / 128) ≤ μ (B_tail N) := fun N ↦
      (hD_pos N).trans (measure_mono fun x hx ↦ mem_iUnion₂.mpr ⟨N, le_rfl, hx⟩)
    have htend := MeasureTheory.tendsto_measure_iInter_atTop
      (fun N ↦ (hB_meas N).nullMeasurableSet) hB_anti ⟨0, measure_ne_top μ _⟩
    have hinf_ge : ENNReal.ofReal (49 / 128) ≤ ⨅ N : ℕ, μ (B_tail N) :=
      le_iInf hB_ge
    have hmu_eq : μ F_lim = ⨅ N : ℕ, μ (B_tail N) := tendsto_nhds_unique htend
      (tendsto_atTop_iInf fun _ _ hle ↦ measure_mono (hB_anti hle))
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) (hmu_eq ▸ hinf_ge)
  have hF_slow : ∀ x ∈ F_lim, HasSlowBirkhoffRate (fun t y ↦ t +ᵥ y) f psi x := by
    intro x hx
    rw [hasSlowBirkhoffRate_iff]
    intro M
    rw [frequently_atTop]
    intro B
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max M B)
    have hx_tail : x ∈ B_tail N₀ := mem_iInter.mp hx N₀
    rcases mem_iUnion₂.mp hx_tail with ⟨n, hn_ge, hx_Dn⟩
    let tn : ℝ := (step n).h * seqDelta n
    have htn_pos : 0 < tn := mul_pos (step n).h_pos (seqDelta_pos n)
    have htn_ge_B : B ≤ tn := by
      have hN₀_n : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      exact (le_max_right M B).trans (hN₀.trans (hN₀_n.trans (step n).time_ge))
    have havg_tsum : flowBirkhoffAverage (fun s y ↦ s +ᵥ y) f tn x =
        ∑' m : ℕ, flowBirkhoffAverage (fun s y ↦ s +ᵥ y) (fn m) tn x := by
      rw [flowBirkhoffAverage_def, flowOrbitalIntegral_def,
        intervalIntegral.integral_of_le htn_pos.le]
      have hsum_lint : (∑' m : ℕ, ∫⁻ s : ℝ in Ioc 0 tn, ‖fn m (s +ᵥ x)‖ₑ ∂volume) ≠ ⊤ := by
        have hle : ∀ m : ℕ, ∫⁻ s : ℝ in Ioc 0 tn, ‖fn m (s +ᵥ x)‖ₑ ∂volume ≤
            ENNReal.ofReal (seqAmp m * tn) := fun m ↦ by
          calc ∫⁻ s : ℝ in Ioc 0 tn, ‖fn m (s +ᵥ x)‖ₑ ∂volume
              ≤ ∫⁻ _s : ℝ in Ioc 0 tn, ENNReal.ofReal (seqAmp m) ∂volume :=
                lintegral_mono fun s ↦ ofReal_norm (fn m (s +ᵥ x)) ▸
                  ENNReal.ofReal_le_ofReal (hfn_abs m (s +ᵥ x))
            _ = ENNReal.ofReal (seqAmp m) * volume (Ioc 0 tn) := by simp
            _ = ENNReal.ofReal (seqAmp m * tn) := by
                rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul (seqAmp_pos m).le]
        have hsum_s : Summable (fun m : ℕ ↦ seqAmp m * tn) := summable_seqAmp.mul_right tn
        have htsum_le : (∑' m : ℕ, ∫⁻ s : ℝ in Ioc 0 tn, ‖fn m (s +ᵥ x)‖ₑ ∂volume) ≤
            ∑' m : ℕ, ENNReal.ofReal (seqAmp m * tn) :=
          tsum_le_tsum hle
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (seqAmp_pos m).le htn_pos.le)
          hsum_s] at htsum_le
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_le
      have hmeas_s : ∀ m : ℕ, AEStronglyMeasurable (fun s : ℝ ↦ fn m (s +ᵥ x))
          (volume.restrict (Ioc 0 tn)) := fun m ↦
        ((hfn_meas m).comp (measurable_id.vadd measurable_const)).aestronglyMeasurable
      rw [integral_tsum hmeas_s hsum_lint, smul_eq_mul, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [flowBirkhoffAverage_def, flowOrbitalIntegral_def,
        intervalIntegral.integral_of_le htn_pos.le, smul_eq_mul]
    have hterm_le : ∀ m : ℕ,
        |flowBirkhoffAverage (fun s y ↦ s +ᵥ y) (fn m) tn x| ≤ seqAmp m := fun m ↦ by
      rw [flowBirkhoffAverage_def, flowOrbitalIntegral_def,
        intervalIntegral.integral_of_le htn_pos.le, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.mpr htn_pos)]
      calc tn⁻¹ * |∫ s : ℝ in Ioc 0 tn, fn m (s +ᵥ x)|
          ≤ tn⁻¹ * (seqAmp m * Measure.real volume (Ioc 0 tn)) := by
            gcongr
            simpa only [Real.norm_eq_abs] using
              norm_setIntegral_le_of_norm_le_const
                (f := fun s : ℝ ↦ fn m (s +ᵥ x)) (C := seqAmp m) (s := Ioc 0 tn) (μ := volume)
                measure_Ioc_lt_top
                (fun s _ ↦ by simpa only [Real.norm_eq_abs] using hfn_abs m (s +ᵥ x))
        _ = tn⁻¹ * (tn * seqAmp m) := by
            rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal htn_pos.le,
              mul_comm (seqAmp m) tn]
        _ = seqAmp m := inv_mul_cancel_left₀ htn_pos.ne' _
    have hsum_avg : Summable (fun m : ℕ ↦ flowBirkhoffAverage (fun s y ↦ s +ᵥ y) (fn m) tn x) :=
      Summable.of_norm_bounded summable_seqAmp fun m ↦ by
        simpa only [Real.norm_eq_abs] using hterm_le m
    have hdecomp : flowBirkhoffAverage (fun s y ↦ s +ᵥ y) f tn x =
        (∑ m ∈ Finset.range n, flowBirkhoffAverage (fun s y ↦ s +ᵥ y) (fn m) tn x) +
          flowBirkhoffAverage (fun s y ↦ s +ᵥ y) (fn n) tn x +
          (∑' k : ℕ, flowBirkhoffAverage (fun s y ↦ s +ᵥ y) (fn (n + 1 + k)) tn x) := by
      rw [havg_tsum, ← hsum_avg.sum_add_tsum_nat_add (n + 1), Finset.sum_range_succ]
      simp_rw [Nat.add_comm _ (n + 1)]
    have hpref_le :
        |∑ m ∈ Finset.range n, flowBirkhoffAverage (fun s y ↦ s +ᵥ y) (fn m) tn x| ≤
          seqAmp n / 4 := by
      calc |∑ m ∈ Finset.range n, flowBirkhoffAverage (fun s y ↦ s +ᵥ y) (fn m) tn x|
          ≤ ∑ m ∈ Finset.range n, |flowBirkhoffAverage (fun s y ↦ s +ᵥ y) (fn m) tn x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.range n, (2 * (step m).h) / tn := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [flowBirkhoffAverage_def, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr htn_pos),
              ← div_eq_inv_mul]
            have horb := abs_flowOrbitalIntegral_towerBlockFn_le (step m).h_pos (seqAmp_pos m).le
              (step m).disj (fun A hA hsub ↦ ((step m).slice_prop A hA hsub).1) htn_pos x
            have ha_le1 : 2 * seqAmp m * (step m).h ≤ 2 * (step m).h := by
              nlinarith [seqAmp_le_one m, (step m).h_pos]
            exact div_le_div_of_nonneg_right (horb.trans ha_le1) htn_pos.le
        _ = 2 * (∑ m ∈ Finset.range n, (step m).h) / ((step n).h * seqDelta n) := by
            rw [← Finset.sum_div, ← Finset.mul_sum]
        _ ≤ seqAmp n / 4 := hprefix_bound n
    have htail_le :
        |∑' k : ℕ, flowBirkhoffAverage (fun s y ↦ s +ᵥ y) (fn (n + 1 + k)) tn x| ≤
          seqAmp n / 2 := by
      have hsum_tail : Summable
          (fun k : ℕ ↦ flowBirkhoffAverage (fun s y ↦ s +ᵥ y) (fn (n + 1 + k)) tn x) :=
        hsum_avg.comp_injective (fun _ _ h ↦ by omega)
      have hsum_norm : Summable
          (fun k : ℕ ↦ ‖flowBirkhoffAverage (fun s y ↦ s +ᵥ y) (fn (n + 1 + k)) tn x‖) :=
        hsum_tail.norm
      calc |∑' k : ℕ, flowBirkhoffAverage (fun s y ↦ s +ᵥ y) (fn (n + 1 + k)) tn x|
          ≤ ∑' k : ℕ, |flowBirkhoffAverage (fun s y ↦ s +ᵥ y) (fn (n + 1 + k)) tn x| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm
        _ ≤ ∑' k : ℕ, seqAmp (n + 1 + k) :=
            Summable.tsum_le_tsum (fun k ↦ hterm_le (n + 1 + k))
              (by simpa only [Real.norm_eq_abs] using hsum_norm)
              (summable_seqAmp.comp_injective (fun _ _ h ↦ by omega))
        _ ≤ seqAmp n / 2 := tsum_seqAmp_tail_le n
    have hmain_eq : |flowBirkhoffAverage (fun s y ↦ s +ᵥ y) (fn n) tn x| = seqAmp n :=
      abs_flowBirkhoffAverage_towerBlockFn_eq (step n).h_pos (seqDelta_pos n)
        (seqAmp_pos n).le (step n).disj hx_Dn
    have hlow : seqAmp n / 4 ≤ |flowBirkhoffAverage (fun s y ↦ s +ᵥ y) f tn x| := by
      rw [hdecomp]
      set A := ∑ m ∈ Finset.range n, flowBirkhoffAverage (fun s y ↦ s +ᵥ y) (fn m) tn x
      set B := flowBirkhoffAverage (fun s y ↦ s +ᵥ y) (fn n) tn x
      set C := ∑' k : ℕ, flowBirkhoffAverage (fun s y ↦ s +ᵥ y) (fn (n + 1 + k)) tn x
      have htri : |B| ≤ |A + B + C| + |A| + |C| := by
        calc |B|
            = |(A + B + C) - A - C| := by ring_nf
          _ ≤ |(A + B + C) - A| + |C| := abs_sub _ _
          _ ≤ |A + B + C| + |A| + |C| := by linarith [abs_sub (A + B + C) A]
      linarith
    have hquot_gt : M < |flowBirkhoffAverage (fun s y ↦ s +ᵥ y) f tn x| / psi tn := by
      have hpsi_tn_pos : 0 < psi tn := hpsi_pos tn htn_pos
      have hrate := (step n).rate_le
      have hnum_nonneg : 0 ≤ seqAmp n / 4 := div_nonneg (seqAmp_pos n).le (by norm_num)
      have hdiv1 : (seqAmp n / 4) / (seqAmp n / (4 * ((n : ℝ) + 1))) ≤
          (seqAmp n / 4) / psi tn :=
        div_le_div_of_nonneg_left hnum_nonneg hpsi_tn_pos hrate
      have hdiv2 : (seqAmp n / 4) / psi tn ≤
          |flowBirkhoffAverage (fun s y ↦ s +ᵥ y) f tn x| / psi tn :=
        div_le_div_of_nonneg_right hlow hpsi_tn_pos.le
      have hcancel : (seqAmp n / 4) / (seqAmp n / (4 * ((n : ℝ) + 1))) = (n : ℝ) + 1 := by
        have ha_ne : seqAmp n ≠ 0 := (seqAmp_pos n).ne'
        have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [ha_ne, hn1_ne]
      have hN₀_n : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      have hM_le_N₀ : M ≤ (N₀ : ℝ) := (le_max_left M B).trans hN₀
      linarith
    exact ⟨tn, htn_ge_B, hquot_gt⟩
  have hae_psi : ∀ᵐ x ∂μ, HasSlowBirkhoffRate (fun t y ↦ t +ᵥ y) f psi x :=
    ae_hasSlowBirkhoffRate_of_ergodic
      (fun _ _ _ _ y ↦ by rw [add_comm, add_vadd])
      measurable_vadd herg hf_meas hf_bdd hpsi_pos hpsi_mul hF_lim_pos hF_slow
  refine ⟨f, hf_int, hf_mean, ?_⟩
  filter_upwards [hae_psi] with x hx
  exact hasSlowBirkhoffRate_of_le hφ_pos
    (Eventually.of_forall fun t ↦ le_regSlowRate φ t) hx

/-- Specialization of `exists_integrable_zeroMean_slow_birkhoffAverage` to rates converging to
zero from the right ($\varphi(t) \to +0$ as $t \to +\infty$). -/
theorem exists_integrable_zeroMean_slow_birkhoffAverage_nhdsGT {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {μ : Measure X} [IsProbabilityMeasure μ]
    [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ]
    [IsAperiodicVAdd ℝ X μ] (herg : IsErgodicSemiflow (fun t (x : X) ↦ t +ᵥ x) μ)
    {φ : ℝ → ℝ} (hφ : Tendsto φ atTop (𝓝[>] 0)) :
    ∃ f : X → ℝ, Integrable f μ ∧ (∫ x, f x ∂μ = 0) ∧
      ∀ᵐ x ∂μ, HasSlowBirkhoffRate (fun t y ↦ t +ᵥ y) f φ x :=
  exists_integrable_zeroMean_slow_birkhoffAverage herg
    (tendsto_nhdsWithin_iff.mp hφ).2 (tendsto_nhdsWithin_iff.mp hφ).1

/-- **Theorem 4.1 (`arXiv:2601.21404`), explicit flow form**: for any jointly measurable
aperiodic ergodic measure-preserving flow $T : \mathbb{R} \to X \to X$ on a countably separated
probability space $(X, \mu)$ and any eventually positive rate $\varphi(t) \to 0$, there exists an
integrable zero-mean observable $f \in L^1(X, \mu)$ with
$\limsup_{t \to +\infty} |A(f, t, x)| / \varphi(t) = +\infty$ for $\mu$-almost every $x \in X$. -/
theorem exists_integrable_zeroMean_slow_birkhoffAverage_of_flow {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : ℝ → X → X} (h0 : ∀ x : X, T 0 x = x)
    (hadd : ∀ s t : ℝ, ∀ x : X, T (s + t) x = T t (T s x))
    (hT_meas : Measurable (Function.uncurry T))
    (hT_mp : ∀ t : ℝ, MeasurePreserving (T t) μ μ)
    (hT_aper : μ {x : X | ∃ t : ℝ, t ≠ 0 ∧ T t x = x} = 0)
    (herg : IsErgodicSemiflow T μ)
    {φ : ℝ → ℝ} (hφ_pos : ∀ᶠ t : ℝ in atTop, 0 < φ t) (hφ_lim : Tendsto φ atTop (𝓝 0)) :
    ∃ f : X → ℝ, Integrable f μ ∧ (∫ x, f x ∂μ = 0) ∧
      ∀ᵐ x ∂μ, HasSlowBirkhoffRate T f φ x := by
  let instAct : AddAction ℝ X :=
    { vadd := fun t x ↦ T t x
      zero_vadd := h0
      add_vadd := fun s t x ↦ by
        change T (s + t) x = T s (T t x)
        rw [add_comm s t, hadd] }
  let instMeasVAdd : @MeasurableVAdd₂ ℝ X instAct.toVAdd _ _ := ⟨hT_meas⟩
  let instInv : @VAddInvariantMeasure ℝ X instAct.toVAdd _ μ :=
    ⟨fun t s hs ↦ (hT_mp t).measure_preimage hs.nullMeasurableSet⟩
  let instAper : @IsAperiodicVAdd ℝ X _ instAct.toVAdd μ :=
    (@isAperiodicVAdd_iff_measure_exists_ne_zero_vadd_eq ℝ X _ _ instAct μ).mpr hT_aper
  exact @exists_integrable_zeroMean_slow_birkhoffAverage X _ _ μ _ instAct
    instMeasVAdd instInv instAper herg φ hφ_pos hφ_lim

/-- Specialization of `exists_integrable_zeroMean_slow_birkhoffAverage_of_flow` to rates
converging to zero from the right ($\varphi(t) \to +0$ as $t \to +\infty$). -/
theorem exists_integrable_zeroMean_slow_birkhoffAverage_of_flow_nhdsGT {X : Type*}
    [MeasurableSpace X] [MeasurableSpace.CountablySeparated X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : ℝ → X → X} (h0 : ∀ x : X, T 0 x = x)
    (hadd : ∀ s t : ℝ, ∀ x : X, T (s + t) x = T t (T s x))
    (hT_meas : Measurable (Function.uncurry T))
    (hT_mp : ∀ t : ℝ, MeasurePreserving (T t) μ μ)
    (hT_aper : μ {x : X | ∃ t : ℝ, t ≠ 0 ∧ T t x = x} = 0)
    (herg : IsErgodicSemiflow T μ)
    {φ : ℝ → ℝ} (hφ : Tendsto φ atTop (𝓝[>] 0)) :
    ∃ f : X → ℝ, Integrable f μ ∧ (∫ x, f x ∂μ = 0) ∧
      ∀ᵐ x ∂μ, HasSlowBirkhoffRate T f φ x :=
  exists_integrable_zeroMean_slow_birkhoffAverage_of_flow h0 hadd hT_meas hT_mp hT_aper herg
    (tendsto_nhdsWithin_iff.mp hφ).2 (tendsto_nhdsWithin_iff.mp hφ).1

/-- **Concrete witness on `UnitAddTorus (Fin 2)`**: unconditionally under standard Lean axioms,
the irrational linear flow $(1, \sqrt{2})$ on $\mathbb{T}^2$ with Haar probability measure
`volume` is ergodic and aperiodic, so every eventually positive rate $\varphi(t) \to 0$ admits an
integrable zero-mean observable $f \in L^1(\mathbb{T}^2)$ with slower-than-$\varphi$ Birkhoff
convergence almost everywhere. -/
theorem exists_slow_birkhoffAverage_torusLinear_one_sqrt_two
    {φ : ℝ → ℝ} (hφ_pos : ∀ᶠ t : ℝ in atTop, 0 < φ t) (hφ_lim : Tendsto φ atTop (𝓝 0)) :
    ∃ f : UnitAddTorus (Fin 2) → ℝ, Integrable f volume ∧ (∫ x, f x = 0) ∧
      ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 2))),
        HasSlowBirkhoffRate
          (fun t y ↦
            @VAdd.vadd ℝ (UnitAddTorus (Fin 2))
              (torusLinearAddAction ![1, Real.sqrt 2]).toVAdd t y)
          f φ x := by
  have hflow : torusWindingFlow (Real.sqrt 2) = fun t (x : UnitAddTorus (Fin 2)) ↦
      @VAdd.vadd ℝ (UnitAddTorus (Fin 2)) (torusLinearAddAction ![1, Real.sqrt 2]).toVAdd t x :=
    funext fun t ↦ funext fun x ↦ torusWindingFlow_def (Real.sqrt 2) t x
  have herg : IsErgodicSemiflow
      (fun t (x : UnitAddTorus (Fin 2)) ↦
        @VAdd.vadd ℝ (UnitAddTorus (Fin 2)) (torusLinearAddAction ![1, Real.sqrt 2]).toVAdd t x)
      volume :=
    hflow ▸ isErgodicSemiflow_torusWindingFlow irrational_sqrt_two
  exact @exists_integrable_zeroMean_slow_birkhoffAverage (UnitAddTorus (Fin 2)) _ _ volume _
    (torusLinearAddAction ![1, Real.sqrt 2])
    (measurableVAdd₂_torusLinear ![1, Real.sqrt 2])
    (vaddInvariantMeasure_torusLinear ![1, Real.sqrt 2])
    isAperiodicVAdd_torusLinear_one_sqrt_two
    herg φ hφ_pos hφ_lim

/-- Concrete zero-parameter non-vacuity witness instantiating
`exists_slow_birkhoffAverage_torusLinear_one_sqrt_two` at the rate
$\varphi(t) = 1 / \sqrt{t} \to +0$. -/
theorem exists_slow_birkhoffAverage_torusLinear_witness :
    ∃ f : UnitAddTorus (Fin 2) → ℝ, Integrable f volume ∧ (∫ x, f x = 0) ∧
      ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 2))),
        HasSlowBirkhoffRate
          (fun t y ↦
            @VAdd.vadd ℝ (UnitAddTorus (Fin 2))
              (torusLinearAddAction ![1, Real.sqrt 2]).toVAdd t y)
          f (fun t ↦ 1 / Real.sqrt t) x := by
  refine exists_slow_birkhoffAverage_torusLinear_one_sqrt_two ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact one_div_pos.mpr (Real.sqrt_pos.mpr ht)
  · exact tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop

end Theorem41

end Papers.arxiv_2601_21404
