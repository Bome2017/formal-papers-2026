module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, Louis Shuo Wang, "From Flows to
   Maps: Sampling Laws for Attractor Intensity and Bounded-Noise Escape", arXiv:2608.02933,
   https://arxiv.org/abs/2608.02933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.NhdsSet
public import Papers.arxiv_2608_02933.Defs

import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2608_02933.AnisotropicSampling
import Papers.arxiv_2608_02933.Sampling

/-!
# Block Intensity, Numerical Discretization Stability, and Attractor Continuation

Quantitative numerical discretization and continuation theory for localized block intensities in
`arXiv:2608.02933v1` (*From Flows to Maps: Sampling Laws for Attractor Intensity and Bounded-Noise
Escape*), proved under standard Lean axioms:

1. **Discrete and continuous block intensities and finiteness**: `discreteBlockIntensityENNReal`,
   `discreteBlockIntensity`, `continuousBlockIntensityENNReal`, `continuousBlockIntensity`, and
   finiteness on bounded/compact blocks in nontrivial normed spaces.
2. **Comparison with unrestricted intensity and exact block sampling laws**: monotonicity
   $\mu_B(A) \le \mu(A)$, full-intensity realization when $B \Subset \mathcal{D}(A)$ contains all
   subcritical reachable closures inside $\mathrm{int}\,B$, two-sided exact sampling bounds
   $\frac{h \mu_B(A)}{1 + L h} \le \mu_{h, B}^\phi(A) \le \alpha_h(\mu_B(A))$, small-step limit,
   and $O(h)$ rate.
3. **Lipschitz stability of block intensity under map perturbation**: first-exit inductive orbit
   containment on $B$ and $|\mu_B(F; S) - \mu_B(G; S)| \le \delta$.
4. **Fixed-seed numerical intensity**: one-step defect perturbations of order $h^{q + 1}$ on $B$
   and normalized $O(h + h^q)$ convergence to $\mu_B(A)$ and $\mu(A)$.
5. **Numerical intensity with attractor continuation and equilibrium-preserving methods**:
   Hausdorff seed comparison $|\mu_{h, B}^\Psi(A_h) - \mu_{h, B}^\phi(A)| \le \delta_h +
   M_h \eta_h$, $M_h = e^{L h}$ for globally $L$-Lipschitz vector fields, asymptotic
   $O(h + h^q)$ bounds, and specialization to equilibrium-preserving schemes on $A = \{a\}$.

## Main declarations

* `Papers.«arxiv-2608.02933».discreteBlockIntensityENNReal`, `discreteBlockIntensity`,
  `discreteBlockIntensityENNReal_ne_top`, `continuousBlockIntensityENNReal`,
  `continuousBlockIntensity`, `continuousBlockIntensityENNReal_ne_top`
* `Papers.«arxiv-2608.02933».continuousBlockIntensity_le_continuousIntensity`,
  `continuousBlockIntensity_eq_continuousIntensity`, `sampledBlockIntensity_bounds`,
  `sampledBlockIntensity_div_sub_isBigO_id`, `tendsto_sampledBlockIntensity_div`
* `Papers.«arxiv-2608.02933».discreteReachableSet_subset_of_norm_sub_le_on_block`,
  `abs_discreteBlockIntensity_sub_le`, `abs_discreteBlockIntensity_sub_le_sSup`
* `Papers.«arxiv-2608.02933».abs_fixed_seed_discreteBlockIntensity_sub_le`,
  `fixed_seed_discreteBlockIntensity_div_sub_isBigO`,
  `fixed_seed_discreteBlockIntensity_div_sub_continuousIntensity_isBigO`
* `Papers.«arxiv-2608.02933».lipschitzWith_forwardFlow`,
  `abs_discreteBlockIntensity_sub_le_of_hausdorffDist`,
  `numerical_intensity_attractor_continuation`, `numerical_intensity_div_sub_isBigO`,
  `numerical_intensity_div_sub_continuousIntensity_isBigO`,
  `forwardFlow_eq_self_of_eq_zero`, `equilibrium_preserving_numerical_intensity`,
  `equilibrium_preserving_numerical_intensity_full`

## Source correspondence

* `1arxiv.tex` (`arXiv:2608.02933v1`):
  `\label{eq:block-sampling-bounds}`, `\label{thm:block-intensity-map-stability}`,
  `\label{eq:numerical-one-step-defect}`, `\label{cor:fixed-seed-numerical-intensity}`,
  `\label{eq:fixed-seed-intensity-error}`, `\label{thm:numerical-intensity}`,
  `\label{eq:numerical-attractor-intensity-error}`, `\label{cor:equilibrium-preserving}`.

## Formalization notes

None.
-/

public section
noncomputable section

open Asymptotics Bornology Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_02933

/-! ## 1. Discrete and Continuous Block Intensities and Finiteness -/

section DiscreteBlockIntensity
variable {E : Type*} [NormedAddCommGroup E]

/-- Extended-real **$B$-block discrete intensity** $\mu_B(G; S) \in [0, \infty]$ of a map `G` from
seed set `S`, taking the supremum over $\varepsilon \ge 0$ with
$\overline{\mathcal{P}_\varepsilon^G(S)} \subseteq \mathrm{int}\, B$. -/
def discreteBlockIntensityENNReal (B : Set E) (G : E → E) (S : Set E) : ℝ≥0∞ :=
  sSup { z : ℝ≥0∞ | ∃ ε : ℝ, 0 ≤ ε ∧ z = ENNReal.ofReal ε ∧
    closure (discreteReachableSet G ε S) ⊆ interior B }

/-- Defining equality for `discreteBlockIntensityENNReal`. -/
theorem discreteBlockIntensityENNReal_def (B : Set E) (G : E → E) (S : Set E) :
    discreteBlockIntensityENNReal B G S = sSup { z : ℝ≥0∞ | ∃ ε : ℝ, 0 ≤ ε ∧
      z = ENNReal.ofReal ε ∧ closure (discreteReachableSet G ε S) ⊆ interior B } := by rfl

/-- Real-valued **$B$-block discrete intensity** $\mu_B(G; S)$. -/
def discreteBlockIntensity (B : Set E) (G : E → E) (S : Set E) : ℝ :=
  (discreteBlockIntensityENNReal B G S).toReal

/-- Defining equality for `discreteBlockIntensity`. -/
theorem discreteBlockIntensity_def (B : Set E) (G : E → E) (S : Set E) :
    discreteBlockIntensity B G S = (discreteBlockIntensityENNReal B G S).toReal := by rfl

/-- Nonnegativity of `discreteBlockIntensity`. -/
theorem discreteBlockIntensity_nonneg (B : Set E) (G : E → E) (S : Set E) :
    0 ≤ discreteBlockIntensity B G S := by
  rw [discreteBlockIntensity_def]; exact ENNReal.toReal_nonneg

section DiscreteBlockBounds
variable {B : Set E} {G : E → E} {S : Set E}

/-- Admissible perturbation amplitudes bound `discreteBlockIntensityENNReal` from below. -/
theorem ofReal_le_discreteBlockIntensityENNReal {ε : ℝ} (hε : 0 ≤ ε)
    (hadm : closure (discreteReachableSet G ε S) ⊆ interior B) :
    ENNReal.ofReal ε ≤ discreteBlockIntensityENNReal B G S := by
  rw [discreteBlockIntensityENNReal_def]; exact le_sSup ⟨ε, hε, rfl, hadm⟩

/-- Real lower bound on `discreteBlockIntensity` from an admissible perturbation amplitude. -/
theorem le_discreteBlockIntensity_of_admissible {ε : ℝ} (hε : 0 ≤ ε)
    (hfin : discreteBlockIntensityENNReal B G S ≠ ⊤)
    (hadm : closure (discreteReachableSet G ε S) ⊆ interior B) :
    ε ≤ discreteBlockIntensity B G S := by
  rw [discreteBlockIntensity_def]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp (ofReal_le_discreteBlockIntensityENNReal hε hadm)

/-- Subcritical amplitudes below `discreteBlockIntensityENNReal` keep reachable closures in
`interior B`. -/
theorem admissible_of_lt_discreteBlockIntensityENNReal {ε : ℝ} (hε : 0 ≤ ε)
    (hlt : ENNReal.ofReal ε < discreteBlockIntensityENNReal B G S) :
    closure (discreteReachableSet G ε S) ⊆ interior B := by
  rw [discreteBlockIntensityENNReal_def] at hlt
  obtain ⟨_, ⟨ε', _, rfl, hsub⟩, hlt'⟩ := lt_sSup_iff.mp hlt
  exact (closure_mono (discreteReachableSet_mono
    (((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε).mp hlt').le) Subset.rfl)).trans hsub

/-- Subcritical amplitudes below `discreteBlockIntensity` keep reachable closures in
`interior B`. -/
theorem admissible_of_lt_discreteBlockIntensity {ε : ℝ} (hε : 0 ≤ ε)
    (hlt : ε < discreteBlockIntensity B G S) :
    closure (discreteReachableSet G ε S) ⊆ interior B := by
  have hne : discreteBlockIntensityENNReal B G S ≠ ⊤ := fun htop ↦ by
    rw [discreteBlockIntensity_def, htop, ENNReal.toReal_top] at hlt; linarith
  rw [discreteBlockIntensity_def] at hlt
  exact admissible_of_lt_discreteBlockIntensityENNReal hε
    ((ENNReal.ofReal_lt_iff_lt_toReal hε hne).mpr hlt)

/-- Upper bound criterion for `discreteBlockIntensity`. -/
theorem discreteBlockIntensity_le_of_forall {M : ℝ} (hM : 0 ≤ M)
    (hub : ∀ ε : ℝ, 0 ≤ ε → closure (discreteReachableSet G ε S) ⊆ interior B → ε ≤ M) :
    discreteBlockIntensity B G S ≤ M := by
  rw [discreteBlockIntensity_def, discreteBlockIntensityENNReal_def]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (sSup_le ?_)).trans_eq
    (ENNReal.toReal_ofReal hM)
  rintro _ ⟨ε, hε, rfl, hadm⟩; exact ENNReal.ofReal_le_ofReal (hub ε hε hadm)
end DiscreteBlockBounds

/-- Finiteness of `discreteBlockIntensityENNReal` for bounded `B` and nonempty `S` in a
nontrivial real normed space: a single step reaches `ball (G x₀) ε`, exiting `B` for large `ε`. -/
theorem discreteBlockIntensityENNReal_ne_top_of_isBounded [NormedSpace ℝ E] [Nontrivial E]
    {B : Set E} (hB : IsBounded B) (G : E → E) {S : Set E} (hS : S.Nonempty) :
    discreteBlockIntensityENNReal B G S ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hS; obtain ⟨R, hR⟩ := hB.subset_closedBall (G x₀)
  obtain ⟨v, hv⟩ := exists_ne (0 : E); have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let M : ℝ := max R 0 + 1; have hM_pos : 0 < M := by positivity
  have hle : discreteBlockIntensityENNReal B G S ≤ ENNReal.ofReal M := by
    rw [discreteBlockIntensityENNReal_def]; refine sSup_le ?_
    rintro _ ⟨ε, _, rfl, hadm⟩; refine ENNReal.ofReal_le_ofReal (by_contra fun hnot ↦ ?_)
    have hgt : M < ε := not_le.mp hnot; have hε_pos : 0 < ε := hM_pos.trans hgt
    let y : E := G x₀ + (M / ‖v‖) • v
    have hy_dist : dist y (G x₀) = M := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hM_pos.le hv_pos.le), div_mul_cancel₀ M hv_pos.ne']
    have hy_step : y ∈ discreteExactReachable G ε S 1 := by
      rw [discreteExactReachable_succ_of_pos G hε_pos S 0]
      exact mem_iUnion₂.mpr ⟨x₀, hx₀, by rw [mem_ball, hy_dist]; exact hgt⟩
    have hy_B : y ∈ B :=
      interior_subset (hadm (subset_closure (mem_discreteReachableSet_iff.mpr ⟨1, hy_step⟩)))
    linarith [hy_dist ▸ mem_closedBall.mp (hR hy_B), le_max_left R 0]
  exact (hle.trans_lt ENNReal.ofReal_lt_top).ne

/-- Finiteness of `discreteBlockIntensityENNReal` for compact `B` and nonempty `S`. -/
theorem discreteBlockIntensityENNReal_ne_top [NormedSpace ℝ E] [Nontrivial E]
    {B : Set E} (hB : IsCompact B) (G : E → E) {S : Set E} (hS : S.Nonempty) :
    discreteBlockIntensityENNReal B G S ≠ ⊤ :=
  discreteBlockIntensityENNReal_ne_top_of_isBounded hB.isBounded G hS
end DiscreteBlockIntensity

section ContinuousBlockIntensity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extended-real **$B$-block continuous intensity** $\mu_B(A) \in [0, \infty]$ of `A` under `f`,
taking the supremum over $r \ge 0$ with $\overline{\mathcal{P}_r(A)} \subseteq \mathrm{int}\, B$.
-/
def continuousBlockIntensityENNReal (B : Set E) (f : E → E) (A : Set E) : ℝ≥0∞ :=
  sSup { z : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ z = ENNReal.ofReal r ∧
    closure (reachableSet f r A) ⊆ interior B }

/-- Defining equality for `continuousBlockIntensityENNReal`. -/
theorem continuousBlockIntensityENNReal_def (B : Set E) (f : E → E) (A : Set E) :
    continuousBlockIntensityENNReal B f A = sSup { z : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧
      z = ENNReal.ofReal r ∧ closure (reachableSet f r A) ⊆ interior B } := by rfl

/-- Real-valued **$B$-block continuous intensity** $\mu_B(A)$. -/
def continuousBlockIntensity (B : Set E) (f : E → E) (A : Set E) : ℝ :=
  (continuousBlockIntensityENNReal B f A).toReal

/-- Defining equality for `continuousBlockIntensity`. -/
theorem continuousBlockIntensity_def (B : Set E) (f : E → E) (A : Set E) :
    continuousBlockIntensity B f A = (continuousBlockIntensityENNReal B f A).toReal := by rfl

/-- Nonnegativity of `continuousBlockIntensity`. -/
theorem continuousBlockIntensity_nonneg (B : Set E) (f : E → E) (A : Set E) :
    0 ≤ continuousBlockIntensity B f A := by
  rw [continuousBlockIntensity_def]; exact ENNReal.toReal_nonneg

section ContinuousBlockBounds
variable {B : Set E} {f : E → E} {A : Set E}

/-- Admissible control amplitudes bound `continuousBlockIntensityENNReal` from below. -/
theorem ofReal_le_continuousBlockIntensityENNReal {r : ℝ} (hr : 0 ≤ r)
    (hadm : closure (reachableSet f r A) ⊆ interior B) :
    ENNReal.ofReal r ≤ continuousBlockIntensityENNReal B f A := by
  rw [continuousBlockIntensityENNReal_def]; exact le_sSup ⟨r, hr, rfl, hadm⟩

/-- Real lower bound on `continuousBlockIntensity` from an admissible control amplitude. -/
theorem le_continuousBlockIntensity_of_admissible {r : ℝ} (hr : 0 ≤ r)
    (hfin : continuousBlockIntensityENNReal B f A ≠ ⊤)
    (hadm : closure (reachableSet f r A) ⊆ interior B) :
    r ≤ continuousBlockIntensity B f A := by
  rw [continuousBlockIntensity_def]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp
    (ofReal_le_continuousBlockIntensityENNReal hr hadm)

/-- Subcritical amplitudes below `continuousBlockIntensityENNReal` keep reachable closures in
`interior B`. -/
theorem admissible_of_lt_continuousBlockIntensityENNReal {r : ℝ} (hr : 0 ≤ r)
    (hlt : ENNReal.ofReal r < continuousBlockIntensityENNReal B f A) :
    closure (reachableSet f r A) ⊆ interior B := by
  rw [continuousBlockIntensityENNReal_def] at hlt
  obtain ⟨_, ⟨r', _, rfl, hsub⟩, hlt'⟩ := lt_sSup_iff.mp hlt
  exact (closure_mono (reachableSet_mono
    (((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr).mp hlt').le) Subset.rfl)).trans hsub

/-- Subcritical amplitudes below `continuousBlockIntensity` keep reachable closures in
`interior B`. -/
theorem admissible_of_lt_continuousBlockIntensity {r : ℝ} (hr : 0 ≤ r)
    (hlt : r < continuousBlockIntensity B f A) :
    closure (reachableSet f r A) ⊆ interior B := by
  have hne : continuousBlockIntensityENNReal B f A ≠ ⊤ := fun htop ↦ by
    rw [continuousBlockIntensity_def, htop, ENNReal.toReal_top] at hlt; linarith
  rw [continuousBlockIntensity_def] at hlt
  exact admissible_of_lt_continuousBlockIntensityENNReal hr
    ((ENNReal.ofReal_lt_iff_lt_toReal hr hne).mpr hlt)

/-- Upper bound criterion for `continuousBlockIntensity`. -/
theorem continuousBlockIntensity_le_of_forall {M : ℝ} (hM : 0 ≤ M)
    (hub : ∀ r : ℝ, 0 ≤ r → closure (reachableSet f r A) ⊆ interior B → r ≤ M) :
    continuousBlockIntensity B f A ≤ M := by
  rw [continuousBlockIntensity_def, continuousBlockIntensityENNReal_def]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (sSup_le ?_)).trans_eq
    (ENNReal.toReal_ofReal hM)
  rintro _ ⟨r, hr, rfl, hadm⟩; exact ENNReal.ofReal_le_ofReal (hub r hr hadm)
end ContinuousBlockBounds

/-- Finiteness of `continuousBlockIntensityENNReal` for continuous `f`, bounded `B`, and nonempty
`A` in a nontrivial Banach space: driving along a straight segment from `x₀ ∈ A` exits `B` in unit
time for sufficiently large control amplitude. -/
theorem continuousBlockIntensityENNReal_ne_top_of_isBounded [CompleteSpace E] [Nontrivial E]
    {B : Set E} (hB : IsBounded B) {f : E → E} (hf : Continuous f) {A : Set E}
    (hA : A.Nonempty) : continuousBlockIntensityENNReal B f A ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hA; obtain ⟨R, hR⟩ := hB.subset_closedBall x₀
  obtain ⟨v, hv⟩ := exists_ne (0 : E); have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let D : ℝ := max R 0 + 1; have hD_pos : 0 < D := by positivity
  let z : E := (D / ‖v‖) • v; let γ : ℝ → E := fun s ↦ x₀ + s • z
  let u : ℝ → E := fun s ↦ z - f (γ s)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hu_cont : Continuous u := continuous_const.sub (hf.comp hγ_cont)
  obtain ⟨C_u, hCu⟩ := (isCompact_Icc.image hu_cont.norm).isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max C_u 0 + 1; have hM_pos : 0 < M := by positivity
  have hle : continuousBlockIntensityENNReal B f A ≤ ENNReal.ofReal M := by
    rw [continuousBlockIntensityENNReal_def]; refine sSup_le ?_
    rintro _ ⟨r, _, rfl, hadm⟩; refine ENNReal.ofReal_le_ofReal (by_contra fun hnot ↦ ?_)
    have hgt : M < r := not_le.mp hnot; have hr_pos : 0 < r := hM_pos.trans hgt
    have hu_m : AEStronglyMeasurable u (volume.restrict (Icc 0 1)) :=
      hu_cont.continuousOn.aestronglyMeasurable measurableSet_Icc
    have hu_adm : u ∈ admissibleControls r 1 := by
      rw [mem_admissibleControls_of_pos hr_pos]; refine ⟨hu_m, ?_⟩
      rw [eLpNorm_exponent_top hu_m]
      have hae : ∀ᵐ s ∂volume.restrict (Icc 0 1), ‖u s‖ ≤ max C_u 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have hmem : ‖u s‖ ∈ closedBall (0 : ℝ) C_u := hCu ⟨s, hs, rfl⟩
        rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (norm_nonneg _)] at hmem
        exact hmem.trans (le_max_left C_u 0)
      exact (eLpNormEssSup_le_of_ae_bound hae).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by dsimp only [M] at hgt; linarith))
    have hγ_sol : IsControlledTrajectoryOn f u x₀ 1 γ := by
      rw [isControlledTrajectoryOn_iff]; refine ⟨zero_le_one, hγ_cont.continuousOn, fun s _ ↦ ?_⟩
      have hsum : ∀ τ, f (γ τ) + u τ = z := fun τ ↦ by dsimp only [u]; abel
      simp_rw [hsum]; rw [intervalIntegral.integral_const, sub_zero]
    have hy_reach : γ 1 ∈ reachableSet f r A := mem_reachableSet_iff.mpr
      ⟨1, zero_le_one, mem_exactReachableSet_iff.mpr ⟨x₀, hx₀, u, hu_adm, γ, hγ_sol, rfl⟩⟩
    have hy_B : γ 1 ∈ B := interior_subset (hadm (subset_closure hy_reach))
    have hy_dist : dist (γ 1) x₀ = D := by
      dsimp only [γ, z]; rw [one_smul, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hD_pos.le hv_pos.le), div_mul_cancel₀ D hv_pos.ne']
    linarith [hy_dist ▸ mem_closedBall.mp (hR hy_B), le_max_left R 0]
  exact (hle.trans_lt ENNReal.ofReal_lt_top).ne

/-- Finiteness of `continuousBlockIntensityENNReal` for continuous `f`, compact `B`, and nonempty
`A` in a nontrivial Banach space. -/
theorem continuousBlockIntensityENNReal_ne_top [CompleteSpace E] [Nontrivial E]
    {B : Set E} (hB : IsCompact B) {f : E → E} (hf : Continuous f) {A : Set E} (hA : A.Nonempty) :
    continuousBlockIntensityENNReal B f A ≠ ⊤ :=
  continuousBlockIntensityENNReal_ne_top_of_isBounded hB.isBounded hf hA
end ContinuousBlockIntensity

/-! ## 2. Comparison with Unrestricted Intensity and Exact Block Sampling Bounds -/

section BlockComparisonAndSampling
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extended-real block-intensity monotonicity $\mu_B(A) \le \mu(A)$ whenever
`CompactlyContained B (basin f A)`. -/
theorem continuousBlockIntensityENNReal_le_continuousIntensityENNReal {B A : Set E} {f : E → E}
    (hB : CompactlyContained B (basin f A)) :
    continuousBlockIntensityENNReal B f A ≤ continuousIntensityENNReal f A := by
  rw [continuousBlockIntensityENNReal_def]; refine sSup_le ?_
  rintro _ ⟨r, hr, rfl, hadm⟩
  exact ofReal_le_continuousIntensityENNReal hr ⟨B, hB, hadm.trans interior_subset⟩

/-- Real-valued block-intensity monotonicity $\mu_B(A) \le \mu(A)$ whenever
`CompactlyContained B (basin f A)` and `continuousIntensityENNReal f A ≠ ⊤`. -/
theorem continuousBlockIntensity_le_continuousIntensity {B A : Set E} {f : E → E}
    (hB : CompactlyContained B (basin f A)) (hfin : continuousIntensityENNReal f A ≠ ⊤) :
    continuousBlockIntensity B f A ≤ continuousIntensity f A := by
  rw [continuousBlockIntensity_def, continuousIntensity_def]
  exact ENNReal.toReal_mono hfin (continuousBlockIntensityENNReal_le_continuousIntensityENNReal hB)

/-- Extended-real full-intensity realization $\mu_B(A) = \mu(A)$ when $B \Subset \mathcal{D}(A)$
contains the closure of every subcritical reachable set inside $\mathrm{int}\, B$. -/
theorem continuousBlockIntensityENNReal_eq_continuousIntensityENNReal {B A : Set E} {f : E → E}
    (hB : CompactlyContained B (basin f A))
    (hsub : ∀ r : ℝ, 0 < r → ENNReal.ofReal r < continuousIntensityENNReal f A →
      closure (reachableSet f r A) ⊆ interior B) :
    continuousBlockIntensityENNReal B f A = continuousIntensityENNReal f A := by
  refine le_antisymm (continuousBlockIntensityENNReal_le_continuousIntensityENNReal hB) ?_
  rw [continuousIntensityENNReal_def]; refine sSup_le ?_; rintro _ ⟨r₀, hr₀, rfl, hadm⟩
  rcases hr₀.eq_or_lt with rfl | hr₀_pos; · simp
  have hr₀_le := ofReal_le_continuousIntensityENNReal hr₀_pos.le hadm
  by_contra hnot
  have hlt_M : continuousBlockIntensityENNReal B f A < ENNReal.ofReal r₀ := not_le.mp hnot
  have hM_ne : continuousBlockIntensityENNReal B f A ≠ ⊤ := (hlt_M.trans ENNReal.ofReal_lt_top).ne
  let m : ℝ := (continuousBlockIntensityENNReal B f A).toReal
  have hm_lt : m < r₀ := by
    rwa [← ENNReal.ofReal_lt_ofReal_iff hr₀_pos, ENNReal.ofReal_toReal hM_ne]
  let r : ℝ := (m + r₀) / 2
  have hm_nn : 0 ≤ m := ENNReal.toReal_nonneg
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hr_lt_r₀ : r < r₀ := by dsimp only [r]; linarith
  have hr_sub : closure (reachableSet f r A) ⊆ interior B :=
    hsub r hr_pos (((ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mpr hr_lt_r₀).trans_le hr₀_le)
  have hr_le_m : r ≤ m := (ENNReal.ofReal_le_iff_le_toReal hM_ne).mp
    (ofReal_le_continuousBlockIntensityENNReal hr_pos.le hr_sub)
  dsimp only [r] at hr_le_m; linarith

/-- Real-valued full-intensity realization $\mu_B(A) = \mu(A)$ when $B \Subset \mathcal{D}(A)$,
$\mu(A) < \infty$, and every subcritical $0 < r < \mu(A)$ satisfies
$\overline{\mathcal{P}_r(A)} \subseteq \mathrm{int}\, B$. -/
theorem continuousBlockIntensity_eq_continuousIntensity {B A : Set E} {f : E → E}
    (hB : CompactlyContained B (basin f A)) (hfin : continuousIntensityENNReal f A ≠ ⊤)
    (hsub : ∀ r : ℝ, 0 < r → r < continuousIntensity f A →
      closure (reachableSet f r A) ⊆ interior B) :
    continuousBlockIntensity B f A = continuousIntensity f A := by
  rw [continuousBlockIntensity_def, continuousIntensity_def]; congr 1
  refine continuousBlockIntensityENNReal_eq_continuousIntensityENNReal hB fun r hr hlt ↦
    hsub r hr (continuousIntensity_def f A ▸ (ENNReal.ofReal_lt_iff_lt_toReal hr.le hfin).mp hlt)

section ExactBlockSampling
variable [CompleteSpace E] [Nontrivial E]

/-- Extended-real upper sampling bound for `discreteBlockIntensityENNReal B (forwardFlow f h) A`.
-/
theorem discreteBlockIntensityENNReal_forwardFlow_le_ofReal_alphaStep {B A : Set E} {f : E → E}
    {L : ℝ≥0} (hf : LipschitzWith L f) (hB : IsCompact B) (hA_ne : A.Nonempty)
    (hA_inv : ∀ t ≥ 0, forwardFlow f t '' A = A) {h : ℝ} (hh : 0 < h) :
    discreteBlockIntensityENNReal B (forwardFlow f h) A ≤
      ENNReal.ofReal (alphaStep L h (continuousBlockIntensity B f A)) := by
  have hc_fin := continuousBlockIntensityENNReal_ne_top hB hf.continuous hA_ne
  rw [discreteBlockIntensityENNReal_def]; refine sSup_le ?_; rintro _ ⟨ε, hε, rfl, hadm⟩
  rcases hε.eq_or_lt with rfl | hε_pos; · simp
  let r : ℝ := ε / alphaStep L h 1
  have hr_pos : 0 < r := div_pos hε_pos (alphaStep_pos L.coe_nonneg hh zero_lt_one)
  have halpha_r : alphaStep L h r = ε := alphaStep_div_one L.coe_nonneg hh ε
  have hinc := reachableSet_subset_discreteReachableSet_forwardFlow hf hA_inv hr_pos hh
  rw [halpha_r] at hinc
  have hr_le : r ≤ continuousBlockIntensity B f A :=
    le_continuousBlockIntensity_of_admissible hr_pos.le hc_fin ((closure_mono hinc).trans hadm)
  exact ENNReal.ofReal_le_ofReal (halpha_r ▸ alphaStep_mono L.coe_nonneg hh.le hr_le)

/-- **Exact block-sampling bounds**: two-sided bounds
$\frac{h \mu_B(A)}{1 + L h} \le \mu_{h, B}^\phi(A) \le \alpha_h(\mu_B(A))$ on a compact block `B`.
-/
theorem sampledBlockIntensity_bounds {B A : Set E} {f : E → E} {L : ℝ≥0}
    (hf : LipschitzWith L f) (hB : IsCompact B) (hA_ne : A.Nonempty)
    (hA_inv : ∀ t ≥ 0, forwardFlow f t '' A = A) {h : ℝ} (hh : 0 < h) :
    h * continuousBlockIntensity B f A / (1 + (L : ℝ) * h) ≤
        discreteBlockIntensity B (forwardFlow f h) A ∧
      discreteBlockIntensity B (forwardFlow f h) A ≤
        alphaStep L h (continuousBlockIntensity B f A) := by
  refine ⟨?_, ?_⟩
  · rcases (continuousBlockIntensity_nonneg B f A).eq_or_lt with h0 | hμ_pos
    · rw [← h0, mul_zero, zero_div]; exact discreteBlockIntensity_nonneg B _ A
    have hden : 0 < 1 + (L : ℝ) * h := by positivity
    let M : ℝ := h * continuousBlockIntensity B f A / (1 + (L : ℝ) * h)
    have hd_fin := discreteBlockIntensityENNReal_ne_top hB (forwardFlow f h) hA_ne
    refine le_of_forall_lt_imp_le_of_dense fun ε hεM ↦ ?_
    rcases le_or_gt ε 0 with hε_np | hε_pos
    · exact hε_np.trans (discreteBlockIntensity_nonneg B _ A)
    have hbeta_lt : betaStep L h ε < continuousBlockIntensity B f A := by
      have hfac : 1 / h + (L : ℝ) = (1 + (L : ℝ) * h) / h := by field_simp [hh.ne']
      calc betaStep L h ε = ((1 + (L : ℝ) * h) / h) * ε := by rw [betaStep_def, hfac]
        _ < ((1 + (L : ℝ) * h) / h) * M := mul_lt_mul_of_pos_left hεM (div_pos hden hh)
        _ = continuousBlockIntensity B f A := by dsimp only [M]; field_simp [hh.ne', hden.ne']
    have hsub := admissible_of_lt_continuousBlockIntensity
      (betaStep_nonneg L.coe_nonneg hh hε_pos.le) hbeta_lt
    exact le_discreteBlockIntensity_of_admissible hε_pos.le hd_fin
      ((closure_mono (discreteReachableSet_forwardFlow_subset_reachableSet hf hh hε_pos A)).trans
        hsub)
  · rw [discreteBlockIntensity_def]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (discreteBlockIntensityENNReal_forwardFlow_le_ofReal_alphaStep hf hB hA_ne hA_inv hh)
    rwa [ENNReal.toReal_ofReal
      (alphaStep_nonneg L.coe_nonneg hh.le (continuousBlockIntensity_nonneg B f A))] at hle

/-- **First-order convergence of sampled block intensity**:
$\mu_{h, B}^\phi(A) / h - \mu_B(A) = O(h)$ as $h \to 0^+$. -/
theorem sampledBlockIntensity_div_sub_isBigO_id {B A : Set E} {f : E → E} {L : ℝ≥0}
    (hf : LipschitzWith L f) (hB : IsCompact B) (hA_ne : A.Nonempty)
    (hA_inv : ∀ t ≥ 0, forwardFlow f t '' A = A) :
    (fun h ↦ discreteBlockIntensity B (forwardFlow f h) A / h - continuousBlockIntensity B f A)
      =O[𝓝[>] 0] id :=
  div_sub_isBigO_id_of_step_bounds L.coe_nonneg (continuousBlockIntensity_nonneg B f A)
    fun _ hh ↦ sampledBlockIntensity_bounds hf hB hA_ne hA_inv hh

/-- **Small-step limit of sampled block intensity**: $\mu_{h, B}^\phi(A) / h \to \mu_B(A)$ as
$h \to 0^+$. -/
theorem tendsto_sampledBlockIntensity_div {B A : Set E} {f : E → E} {L : ℝ≥0}
    (hf : LipschitzWith L f) (hB : IsCompact B) (hA_ne : A.Nonempty)
    (hA_inv : ∀ t ≥ 0, forwardFlow f t '' A = A) :
    Tendsto (fun h ↦ discreteBlockIntensity B (forwardFlow f h) A / h) (𝓝[>] 0)
      (𝓝 (continuousBlockIntensity B f A)) := by
  have hzero : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hsub := (sampledBlockIntensity_div_sub_isBigO_id hf hB hA_ne hA_inv).trans_tendsto hzero
  simpa only [sub_add_cancel, zero_add] using hsub.add_const (continuousBlockIntensity B f A)
end ExactBlockSampling
end BlockComparisonAndSampling

/-! ## 3. Lipschitz Stability of Block Intensity Under Map Perturbation -/

section MapStability
variable {E : Type*} [NormedAddCommGroup E]

/-- **First-exit inductive orbit containment on a block**: if `‖F x - G x‖ ≤ δ` for all `x ∈ B`
and `discreteReachableSet F (ε + δ) S ⊆ B` (`ε > 0`, `δ ≥ 0`), then no `ε`-perturbed `G`-orbit from
`S` can exit `B`, and `discreteReachableSet G ε S ⊆ discreteReachableSet F (ε + δ) S`. -/
theorem discreteReachableSet_subset_of_norm_sub_le_on_block {B S : Set E} {F G : E → E}
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) (hFG : ∀ x ∈ B, ‖F x - G x‖ ≤ δ)
    (htrap : discreteReachableSet F (ε + δ) S ⊆ B) :
    discreteReachableSet G ε S ⊆ discreteReachableSet F (ε + δ) S := by
  have hεd : 0 < ε + δ := by linarith
  have hstep : ∀ k : ℕ,
      discreteExactReachable G ε S k ⊆ discreteExactReachable F (ε + δ) S k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [discreteExactReachable_succ_of_pos G hε, discreteExactReachable_succ_of_pos F hεd]
      intro y hy; obtain ⟨x, hx, hy_ball⟩ := mem_iUnion₂.mp hy
      have hxF : x ∈ discreteExactReachable F (ε + δ) S k := ih hx
      have hxB : x ∈ B := htrap (mem_discreteReachableSet_iff.mpr ⟨k, hxF⟩)
      rw [mem_ball, dist_eq_norm] at hy_ball
      have hdist : dist y (F x) < ε + δ := by
        rw [dist_eq_norm]
        calc ‖y - F x‖ = ‖(y - G x) + (G x - F x)‖ := by congr 1; abel
          _ ≤ ‖y - G x‖ + ‖G x - F x‖ := norm_add_le _ _
          _ = ‖y - G x‖ + ‖F x - G x‖ := by rw [norm_sub_rev (G x) (F x)]
          _ < ε + δ := add_lt_add_of_lt_of_le hy_ball (hFG x hxB)
      exact mem_iUnion₂.mpr ⟨x, hxF, mem_ball.mpr hdist⟩
  rw [discreteReachableSet_def, discreteReachableSet_def]; exact iUnion_mono hstep

variable [NormedSpace ℝ E] [Nontrivial E]

/-- One-sided block-intensity perturbation inequality `μ_B(F; S) - μ_B(G; S) ≤ δ` on compact `B`.
-/
theorem discreteBlockIntensity_sub_le {B S : Set E} {F G : E → E} {δ : ℝ}
    (hB : IsCompact B) (hS_ne : S.Nonempty) (hSB : S ⊆ interior B)
    (hFG : ∀ x ∈ B, ‖F x - G x‖ ≤ δ) :
    discreteBlockIntensity B F S - discreteBlockIntensity B G S ≤ δ := by
  have ⟨x₀, hx₀⟩ := hS_ne
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hFG x₀ (interior_subset (hSB hx₀)))
  have hG_fin := discreteBlockIntensityENNReal_ne_top hB G hS_ne
  suffices discreteBlockIntensity B F S - δ ≤ discreteBlockIntensity B G S by linarith
  rcases le_or_gt (discreteBlockIntensity B F S - δ) 0 with hnp | hpos
  · exact hnp.trans (discreteBlockIntensity_nonneg B G S)
  · refine le_of_forall_lt_imp_le_of_dense fun ε hε_lt ↦ ?_
    rcases le_or_gt ε 0 with hε_np | hε_pos
    · exact hε_np.trans (discreteBlockIntensity_nonneg B G S)
    have hεd : 0 < ε + δ := by linarith
    have hlt_F : ε + δ < discreteBlockIntensity B F S := by linarith
    have hadm_F := admissible_of_lt_discreteBlockIntensity hεd.le hlt_F
    have htrap : discreteReachableSet F (ε + δ) S ⊆ B :=
      subset_closure.trans (hadm_F.trans interior_subset)
    have hinc := discreteReachableSet_subset_of_norm_sub_le_on_block hε_pos hδ hFG htrap
    exact le_discreteBlockIntensity_of_admissible hε_pos.le hG_fin
      ((closure_mono hinc).trans hadm_F)

/-- **Lipschitz stability of block intensity**: if `B` is compact, `S` is nonempty with
`S ⊆ interior B`, and `‖F x - G x‖ ≤ δ` for all `x ∈ B`, then
`|discreteBlockIntensity B F S - discreteBlockIntensity B G S| ≤ δ`. -/
theorem abs_discreteBlockIntensity_sub_le {B S : Set E} {F G : E → E} {δ : ℝ}
    (hB : IsCompact B) (hS_ne : S.Nonempty) (hSB : S ⊆ interior B)
    (hFG : ∀ x ∈ B, ‖F x - G x‖ ≤ δ) :
    |discreteBlockIntensity B F S - discreteBlockIntensity B G S| ≤ δ := by
  rw [abs_sub_le_iff]
  exact ⟨discreteBlockIntensity_sub_le hB hS_ne hSB hFG,
    discreteBlockIntensity_sub_le hB hS_ne hSB fun x hx ↦ norm_sub_rev (G x) (F x) ▸ hFG x hx⟩

/-- Supremum formulation of **Lipschitz stability of block intensity** for maps `F, G` continuous
on compact `B`: `sSup ((fun x ↦ ‖F x - G x‖) '' B) ≤ δ` implies
`|discreteBlockIntensity B F S - discreteBlockIntensity B G S| ≤ δ`. -/
theorem abs_discreteBlockIntensity_sub_le_sSup {B S : Set E} {F G : E → E} {δ : ℝ}
    (hB : IsCompact B) (hF : ContinuousOn F B) (hG : ContinuousOn G B)
    (hS_ne : S.Nonempty) (hSB : S ⊆ interior B)
    (hFG : sSup ((fun x ↦ ‖F x - G x‖) '' B) ≤ δ) :
    |discreteBlockIntensity B F S - discreteBlockIntensity B G S| ≤ δ := by
  have hbdd : BddAbove ((fun x ↦ ‖F x - G x‖) '' B) :=
    (hB.image_of_continuousOn (hF.sub hG).norm).isBounded.bddAbove
  exact abs_discreteBlockIntensity_sub_le hB hS_ne hSB fun x hx ↦
    (le_csSup hbdd ⟨x, hx, rfl⟩).trans hFG
end MapStability

/-! ## 4. Fixed-Seed Numerical Intensity -/

section FixedSeedNumericalIntensity

private lemma div_sub_isBigO_add_pow_of_abs_sub_isBigO {g₁ g₂ : ℝ → ℝ} {μ : ℝ} {q : ℕ}
    (hsamp : (fun h : ℝ ↦ g₁ h / h - μ) =O[𝓝[>] 0] id)
    (hpert : (fun h : ℝ ↦ g₂ h - g₁ h) =O[𝓝[>] 0] (fun h ↦ h ^ (q + 1))) :
    (fun h : ℝ ↦ g₂ h / h - μ) =O[𝓝[>] 0] (fun h ↦ h + h ^ q) := by
  obtain ⟨c₁, hc₁⟩ := hsamp.bound; obtain ⟨c₂, hc₂⟩ := hpert.bound
  let C : ℝ := max c₁ 0 + max c₂ 0; refine IsBigO.of_bound C ?_
  filter_upwards [self_mem_nhdsWithin, hc₁, hc₂] with h (hh : 0 < h) hb₁ hb₂
  have hhq_pos : 0 < h ^ q := pow_pos hh q; have hsum_pos : 0 < h + h ^ q := add_pos hh hhq_pos
  rw [id_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hh] at hb₁
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hh (q + 1)), pow_succ] at hb₂
  have hdiv₂ : |g₂ h / h - g₁ h / h| ≤ max c₂ 0 * h ^ q := by
    rw [← sub_div, abs_div, abs_of_pos hh]
    exact (div_le_iff₀ hh).mpr <| hb₂.trans <| by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left c₂ 0) hhq_pos.le) hh.le
  have hdiv₁ : |g₁ h / h - μ| ≤ max c₁ 0 * h :=
    hb₁.trans (mul_le_mul_of_nonneg_right (le_max_left c₁ 0) hh.le)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hsum_pos]
  calc |g₂ h / h - μ| = |(g₂ h / h - g₁ h / h) + (g₁ h / h - μ)| := by congr 1; ring
    _ ≤ |g₂ h / h - g₁ h / h| + |g₁ h / h - μ| := abs_add_le _ _
    _ ≤ max c₂ 0 * h ^ q + max c₁ 0 * h := add_le_add hdiv₂ hdiv₁
    _ ≤ max c₂ 0 * (h + h ^ q) + max c₁ 0 * (h + h ^ q) :=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith) (le_max_right c₂ 0))
          (mul_le_mul_of_nonneg_left (by linarith) (le_max_right c₁ 0))
    _ = C * (h + h ^ q) := by dsimp only [C]; ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- **Fixed-seed numerical intensity error**: under one-step defect
`‖Ψ x - forwardFlow f h x‖ ≤ C_B * h ^ (q + 1)` on `B`, the numerical and exact discrete block
intensities from `A` differ by at most `C_B * h ^ (q + 1)`. -/
theorem abs_fixed_seed_discreteBlockIntensity_sub_le {B A : Set E} {f Ψ : E → E} {C_B h : ℝ}
    {q : ℕ} (hB : IsCompact B) (hA_ne : A.Nonempty) (hAB : A ⊆ interior B)
    (hdef : ∀ x ∈ B, ‖Ψ x - forwardFlow f h x‖ ≤ C_B * h ^ (q + 1)) :
    |discreteBlockIntensity B Ψ A - discreteBlockIntensity B (forwardFlow f h) A| ≤
      C_B * h ^ (q + 1) :=
  abs_discreteBlockIntensity_sub_le hB hA_ne hAB hdef

/-- **Fixed-seed numerical intensity convergence rate**: if a one-step approximation `Ψ h` has
order `q` on `B`, then $\mu_{h, B}^\Psi(A) / h - \mu_B(A) = O(h + h^q)$ as $h \to 0^+$. -/
theorem fixed_seed_discreteBlockIntensity_div_sub_isBigO [CompleteSpace E] {B A : Set E}
    {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f) {Ψ : ℝ → E → E} {C_B : ℝ} {q : ℕ}
    (hB : IsCompact B) (hA_ne : A.Nonempty) (hAB : A ⊆ interior B)
    (hA_inv : ∀ t ≥ 0, forwardFlow f t '' A = A)
    (hdef : ∀ h > 0, ∀ x ∈ B, ‖Ψ h x - forwardFlow f h x‖ ≤ C_B * h ^ (q + 1)) :
    (fun h ↦ discreteBlockIntensity B (Ψ h) A / h - continuousBlockIntensity B f A)
      =O[𝓝[>] 0] (fun h ↦ h + h ^ q) := by
  refine div_sub_isBigO_add_pow_of_abs_sub_isBigO
    (sampledBlockIntensity_div_sub_isBigO_id hf hB hA_ne hA_inv) (IsBigO.of_bound (max C_B 0) ?_)
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hbd := abs_fixed_seed_discreteBlockIntensity_sub_le hB hA_ne hAB (hdef h hh)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hh (q + 1))]
  exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_left C_B 0) (pow_pos hh (q + 1)).le)

/-- **Fixed-seed numerical intensity convergence to unrestricted intensity**: when `B` realizes
`continuousBlockIntensity B f A = continuousIntensity f A`,
$\mu_{h, B}^\Psi(A) / h - \mu(A) = O(h + h^q)$ as $h \to 0^+$. -/
theorem fixed_seed_discreteBlockIntensity_div_sub_continuousIntensity_isBigO [CompleteSpace E]
    {B A : Set E} {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f) {Ψ : ℝ → E → E} {C_B : ℝ}
    {q : ℕ} (hB : IsCompact B) (hA_ne : A.Nonempty) (hAB : A ⊆ interior B)
    (hA_inv : ∀ t ≥ 0, forwardFlow f t '' A = A)
    (hdef : ∀ h > 0, ∀ x ∈ B, ‖Ψ h x - forwardFlow f h x‖ ≤ C_B * h ^ (q + 1))
    (hfull : continuousBlockIntensity B f A = continuousIntensity f A) :
    (fun h ↦ discreteBlockIntensity B (Ψ h) A / h - continuousIntensity f A)
      =O[𝓝[>] 0] (fun h ↦ h + h ^ q) := by
  rw [← hfull]; exact fixed_seed_discreteBlockIntensity_div_sub_isBigO hf hB hA_ne hAB hA_inv hdef
end FixedSeedNumericalIntensity

/-! ## 5. Numerical Intensity with Attractor Continuation -/

section AttractorContinuation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Under global `L`-Lipschitz continuity on a Banach space, the exact time-`h` map
`forwardFlow f h` (`h ≥ 0`) is Lipschitz with constant `Real.exp (L * h)`. -/
theorem lipschitzWith_forwardFlow [CompleteSpace E] {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f)
    {h : ℝ} (hh : 0 ≤ h) :
    LipschitzWith (Real.exp ((L : ℝ) * h)).toNNReal (forwardFlow f h) := by
  have heq : forwardFlow f h = TauCeti.flowOfLipschitz f hf h :=
    funext (forwardFlow_eq_flowOfLipschitz hf hh)
  have hlip_flow := TauCeti.lipschitzWith_flowOfLipschitz hf h
  rwa [abs_of_nonneg hh, ← heq] at hlip_flow

omit [NormedSpace ℝ E] in
private lemma discreteExactReachable_succ_subset_of_seed_and_step {B S₁ S₂ : Set E}
    {G₁ G₂ : E → E} {ε Δ : ℝ} (hε : 0 < ε) (hΔ : 0 ≤ Δ)
    (hseed : ∀ s₁ ∈ S₁, ∃ s₂ ∈ S₂, ‖G₁ s₁ - G₂ s₂‖ ≤ Δ)
    (hstep : ∀ x ∈ B, ‖G₁ x - G₂ x‖ ≤ Δ)
    (htrap : discreteReachableSet G₂ (ε + Δ) S₂ ⊆ B) (m : ℕ) :
    discreteExactReachable G₁ ε S₁ (m + 1) ⊆
      discreteExactReachable G₂ (ε + Δ) S₂ (m + 1) := by
  have hεΔ : 0 < ε + Δ := by linarith
  induction m with
  | zero =>
    rw [discreteExactReachable_succ_of_pos G₁ hε, discreteExactReachable_succ_of_pos G₂ hεΔ]
    intro y hy; obtain ⟨s₁, hs₁, hy_ball⟩ := mem_iUnion₂.mp hy
    obtain ⟨s₂, hs₂, hG₁₂⟩ := hseed s₁ hs₁; rw [mem_ball, dist_eq_norm] at hy_ball
    have hdist : dist y (G₂ s₂) < ε + Δ := by
      rw [dist_eq_norm]
      calc ‖y - G₂ s₂‖ = ‖(y - G₁ s₁) + (G₁ s₁ - G₂ s₂)‖ := by congr 1; abel
        _ ≤ ‖y - G₁ s₁‖ + ‖G₁ s₁ - G₂ s₂‖ := norm_add_le _ _
        _ < ε + Δ := add_lt_add_of_lt_of_le hy_ball hG₁₂
    exact mem_iUnion₂.mpr ⟨s₂, hs₂, mem_ball.mpr hdist⟩
  | succ m ih =>
    rw [discreteExactReachable_succ_of_pos G₁ hε, discreteExactReachable_succ_of_pos G₂ hεΔ]
    intro y hy; obtain ⟨x, hx, hy_ball⟩ := mem_iUnion₂.mp hy
    have hx₂ : x ∈ discreteExactReachable G₂ (ε + Δ) S₂ (m + 1) := ih hx
    have hxB : x ∈ B := htrap (mem_discreteReachableSet_iff.mpr ⟨m + 1, hx₂⟩)
    rw [mem_ball, dist_eq_norm] at hy_ball
    have hdist : dist y (G₂ x) < ε + Δ := by
      rw [dist_eq_norm]
      calc ‖y - G₂ x‖ = ‖(y - G₁ x) + (G₁ x - G₂ x)‖ := by congr 1; abel
        _ ≤ ‖y - G₁ x‖ + ‖G₁ x - G₂ x‖ := norm_add_le _ _
        _ < ε + Δ := add_lt_add_of_lt_of_le hy_ball (hstep x hxB)
    exact mem_iUnion₂.mpr ⟨x, hx₂, mem_ball.mpr hdist⟩

private lemma discreteBlockIntensity_sub_le_of_seed_and_step [Nontrivial E]
    {B S₁ S₂ : Set E} {G₁ G₂ : E → E} {Δ : ℝ} (hB : IsCompact B)
    (hS₁_cl : IsClosed S₁) (hS₁_ne : S₁.Nonempty) (hS₁B : S₁ ⊆ interior B)
    (hΔ : 0 ≤ Δ) (hseed : ∀ s₁ ∈ S₁, ∃ s₂ ∈ S₂, ‖G₁ s₁ - G₂ s₂‖ ≤ Δ)
    (hstep : ∀ x ∈ B, ‖G₁ x - G₂ x‖ ≤ Δ) :
    discreteBlockIntensity B G₂ S₂ - discreteBlockIntensity B G₁ S₁ ≤ Δ := by
  have hfin₁ := discreteBlockIntensityENNReal_ne_top hB G₁ hS₁_ne
  suffices discreteBlockIntensity B G₂ S₂ - Δ ≤ discreteBlockIntensity B G₁ S₁ by linarith
  rcases le_or_gt (discreteBlockIntensity B G₂ S₂ - Δ) 0 with hnp | hpos
  · exact hnp.trans (discreteBlockIntensity_nonneg B G₁ S₁)
  · refine le_of_forall_lt_imp_le_of_dense fun ε hε_lt ↦ ?_
    rcases le_or_gt ε 0 with hε_np | hε_pos
    · exact hε_np.trans (discreteBlockIntensity_nonneg B G₁ S₁)
    have hεΔ : 0 < ε + Δ := by linarith
    have hlt₂ : ε + Δ < discreteBlockIntensity B G₂ S₂ := by linarith
    have hadm₂ := admissible_of_lt_discreteBlockIntensity hεΔ.le hlt₂
    have htrap : discreteReachableSet G₂ (ε + Δ) S₂ ⊆ B :=
      subset_closure.trans (hadm₂.trans interior_subset)
    have hinc : discreteReachableSet G₁ ε S₁ ⊆ S₁ ∪ discreteReachableSet G₂ (ε + Δ) S₂ := by
      intro y hy; obtain ⟨k, hyk⟩ := mem_discreteReachableSet_iff.mp hy
      cases k with
      | zero => exact Or.inl hyk
      | succ m => exact Or.inr (mem_discreteReachableSet_iff.mpr ⟨m + 1,
          discreteExactReachable_succ_subset_of_seed_and_step hε_pos hΔ hseed hstep htrap m hyk⟩)
    have hcl_sub : closure (discreteReachableSet G₁ ε S₁) ⊆ interior B := by
      refine (closure_mono hinc).trans ?_
      rw [closure_union, hS₁_cl.closure_eq]; exact union_subset hS₁B hadm₂
    exact le_discreteBlockIntensity_of_admissible hε_pos.le hfin₁ hcl_sub

variable [Nontrivial E]

/-- **Two-map, two-seed block-intensity comparison via Hausdorff distance**: if `B`, `A`, and
`A_h` are compact, `A` and `A_h` are nonempty with `A ∪ A_h ⊆ interior B`, `‖Ψ x - F x‖ ≤ δ` on
`B`, `F` is `M`-Lipschitz on a neighborhood `U` of `A ∪ A_h`, and
`Metric.hausdorffDist A_h A ≤ η`, then
`|discreteBlockIntensity B Ψ A_h - discreteBlockIntensity B F A| ≤ δ + M * η`. -/
theorem abs_discreteBlockIntensity_sub_le_of_hausdorffDist {B A A_h U : Set E} {Ψ F : E → E}
    {M : ℝ≥0} {δ η : ℝ} (hB : IsCompact B) (hA : IsCompact A) (hAh : IsCompact A_h)
    (hA_ne : A.Nonempty) (hAh_ne : A_h.Nonempty) (hAB : A ∪ A_h ⊆ interior B)
    (hFG : ∀ x ∈ B, ‖Ψ x - F x‖ ≤ δ) (hU : U ∈ 𝓝ˢ (A ∪ A_h)) (hF_lip : LipschitzOnWith M F U)
    (hhd : Metric.hausdorffDist A_h A ≤ η) :
    |discreteBlockIntensity B Ψ A_h - discreteBlockIntensity B F A| ≤ δ + (M : ℝ) * η := by
  have hAU : A ⊆ U := subset_union_left.trans (subset_of_mem_nhdsSet hU)
  have hAhU : A_h ⊆ U := subset_union_right.trans (subset_of_mem_nhdsSet hU)
  have hAB_sub : A ⊆ interior B := subset_union_left.trans hAB
  have hAhB_sub : A_h ⊆ interior B := subset_union_right.trans hAB
  have ⟨a₀, ha₀⟩ := hA_ne
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hFG a₀ (interior_subset (hAB_sub ha₀)))
  have hMη : 0 ≤ (M : ℝ) * η := mul_nonneg M.coe_nonneg (hausdorffDist_nonneg.trans hhd)
  have hΔ : 0 ≤ δ + (M : ℝ) * η := add_nonneg hδ hMη
  have hfin_hd : hausdorffEDist A_h A ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hAh_ne hA_ne hAh.isBounded hA.isBounded
  have hseed₁ : ∀ a_h ∈ A_h, ∃ a ∈ A, ‖Ψ a_h - F a‖ ≤ δ + (M : ℝ) * η := fun a_h hah ↦ by
    obtain ⟨a, ha, hdist_eq⟩ := hA.exists_infDist_eq_dist hA_ne a_h
    have hda : dist a_h a ≤ η := hdist_eq ▸ (infDist_le_hausdorffDist_of_mem hah hfin_hd).trans hhd
    have hFa : ‖F a_h - F a‖ ≤ (M : ℝ) * η :=
      (dist_eq_norm (F a_h) (F a) ▸ hF_lip.dist_le_mul a_h (hAhU hah) a (hAU ha)).trans
        (mul_le_mul_of_nonneg_left hda M.coe_nonneg)
    refine ⟨a, ha, ?_⟩
    calc ‖Ψ a_h - F a‖ = ‖(Ψ a_h - F a_h) + (F a_h - F a)‖ := by congr 1; abel
      _ ≤ ‖Ψ a_h - F a_h‖ + ‖F a_h - F a‖ := norm_add_le _ _
      _ ≤ δ + (M : ℝ) * η := add_le_add (hFG a_h (interior_subset (hAhB_sub hah))) hFa
  have hseed₂ : ∀ a ∈ A, ∃ a_h ∈ A_h, ‖F a - Ψ a_h‖ ≤ δ + (M : ℝ) * η := fun a ha ↦ by
    obtain ⟨a_h, hah, hdist_eq⟩ := hAh.exists_infDist_eq_dist hAh_ne a
    have hfin_symm : hausdorffEDist A A_h ≠ ⊤ := by rwa [hausdorffEDist_comm]
    have hda : dist a a_h ≤ η := hdist_eq ▸ (infDist_le_hausdorffDist_of_mem ha hfin_symm).trans
      (hausdorffDist_comm.trans_le hhd)
    have hFa : ‖F a - F a_h‖ ≤ (M : ℝ) * η :=
      (dist_eq_norm (F a) (F a_h) ▸ hF_lip.dist_le_mul a (hAU ha) a_h (hAhU hah)).trans
        (mul_le_mul_of_nonneg_left hda M.coe_nonneg)
    refine ⟨a_h, hah, ?_⟩
    calc ‖F a - Ψ a_h‖ = ‖(F a - F a_h) + (F a_h - Ψ a_h)‖ := by congr 1; abel
      _ ≤ ‖F a - F a_h‖ + ‖F a_h - Ψ a_h‖ := norm_add_le _ _
      _ = ‖F a - F a_h‖ + ‖Ψ a_h - F a_h‖ := by rw [norm_sub_rev (F a_h) (Ψ a_h)]
      _ ≤ (M : ℝ) * η + δ := add_le_add hFa (hFG a_h (interior_subset (hAhB_sub hah)))
      _ = δ + (M : ℝ) * η := add_comm _ _
  rw [abs_sub_le_iff]
  exact ⟨discreteBlockIntensity_sub_le_of_seed_and_step hB hA.isClosed hA_ne hAB_sub hΔ hseed₂
      fun x hx ↦ by rw [norm_sub_rev]; exact (hFG x hx).trans (le_add_of_nonneg_right hMη),
    discreteBlockIntensity_sub_le_of_seed_and_step hB hAh.isClosed hAh_ne hAhB_sub hΔ hseed₁
      fun x hx ↦ (hFG x hx).trans (le_add_of_nonneg_right hMη)⟩

/-- **Numerical intensity with attractor continuation**: for a common trapping block
`B ⋐ basin f A` with `A ∪ A_h ⊆ interior B`, one-step error `δ_h` on `B`, `M_h`-Lipschitz exact
time-`h` map on a neighborhood `U` of `A ∪ A_h`, and Hausdorff distance `d_H(A_h, A) ≤ η_h`,
both $\mu_B(A) \le \mu(A)$ and
$|\mu_{h, B}^\Psi(A_h) - \mu_{h, B}^\phi(A)| \le \delta_h + M_h \eta_h$ hold. -/
theorem numerical_intensity_attractor_continuation {B A A_h U : Set E} {f Ψ : E → E} {M_h : ℝ≥0}
    {h δ_h η_h : ℝ} (hB : CompactlyContained B (basin f A)) (hA : IsCompact A)
    (hAh : IsCompact A_h) (hA_ne : A.Nonempty) (hAh_ne : A_h.Nonempty)
    (hAB : A ∪ A_h ⊆ interior B) (hFG : ∀ x ∈ B, ‖Ψ x - forwardFlow f h x‖ ≤ δ_h)
    (hU : U ∈ 𝓝ˢ (A ∪ A_h)) (hF_lip : LipschitzOnWith M_h (forwardFlow f h) U)
    (hhd : Metric.hausdorffDist A_h A ≤ η_h) :
    continuousBlockIntensityENNReal B f A ≤ continuousIntensityENNReal f A ∧
      |discreteBlockIntensity B Ψ A_h - discreteBlockIntensity B (forwardFlow f h) A| ≤
        δ_h + (M_h : ℝ) * η_h :=
  ⟨continuousBlockIntensityENNReal_le_continuousIntensityENNReal hB,
    abs_discreteBlockIntensity_sub_le_of_hausdorffDist hB.isCompact hA hAh hA_ne hAh_ne hAB hFG hU
      hF_lip hhd⟩

/-- **Asymptotic numerical intensity rate with attractor continuation**: if
$\delta_h + M_h \eta_h = O(h^{q + 1})$, then
$\mu_{h, B}^\Psi(A_h) / h - \mu_B(A) = O(h + h^q)$ as $h \to 0^+$. -/
theorem numerical_intensity_div_sub_isBigO [CompleteSpace E] {B A : Set E} {A_h U : ℝ → Set E}
    {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f) {Ψ : ℝ → E → E} {M : ℝ → ℝ≥0} {δ η : ℝ → ℝ}
    {q : ℕ} (hB : IsCompact B) (hA : IsCompact A) (hA_ne : A.Nonempty)
    (hA_inv : ∀ t ≥ 0, forwardFlow f t '' A = A)
    (hcont : ∀ᶠ h in 𝓝[>] 0, IsCompact (A_h h) ∧ (A_h h).Nonempty ∧
      A ∪ A_h h ⊆ interior B ∧ (∀ x ∈ B, ‖Ψ h x - forwardFlow f h x‖ ≤ δ h) ∧
      U h ∈ 𝓝ˢ (A ∪ A_h h) ∧ LipschitzOnWith (M h) (forwardFlow f h) (U h) ∧
      Metric.hausdorffDist (A_h h) A ≤ η h)
    (hrate : (fun h ↦ δ h + (M h : ℝ) * η h) =O[𝓝[>] 0] (fun h ↦ h ^ (q + 1))) :
    (fun h ↦ discreteBlockIntensity B (Ψ h) (A_h h) / h - continuousBlockIntensity B f A)
      =O[𝓝[>] 0] (fun h ↦ h + h ^ q) := by
  refine div_sub_isBigO_add_pow_of_abs_sub_isBigO
    (sampledBlockIntensity_div_sub_isBigO_id hf hB hA_ne hA_inv) ?_
  obtain ⟨c, hc⟩ := hrate.bound; refine IsBigO.of_bound c ?_
  filter_upwards [hcont, hc] with h hh hch
  obtain ⟨hAh, hAh_ne, hAB, hFG, hU, hF_lip, hhd⟩ := hh
  have hbd := abs_discreteBlockIntensity_sub_le_of_hausdorffDist hB hA hAh hA_ne hAh_ne hAB hFG hU
    hF_lip hhd
  rw [Real.norm_eq_abs] at hch ⊢; exact (hbd.trans (le_abs_self _)).trans hch

/-- **Full-intensity asymptotic rate with attractor continuation**: if additionally
`continuousBlockIntensity B f A = continuousIntensity f A`, then
$\mu_{h, B}^\Psi(A_h) / h - \mu(A) = O(h + h^q)$ as $h \to 0^+$. -/
theorem numerical_intensity_div_sub_continuousIntensity_isBigO [CompleteSpace E] {B A : Set E}
    {A_h U : ℝ → Set E} {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f) {Ψ : ℝ → E → E}
    {M : ℝ → ℝ≥0} {δ η : ℝ → ℝ} {q : ℕ} (hB : IsCompact B) (hA : IsCompact A)
    (hA_ne : A.Nonempty) (hA_inv : ∀ t ≥ 0, forwardFlow f t '' A = A)
    (hcont : ∀ᶠ h in 𝓝[>] 0, IsCompact (A_h h) ∧ (A_h h).Nonempty ∧
      A ∪ A_h h ⊆ interior B ∧ (∀ x ∈ B, ‖Ψ h x - forwardFlow f h x‖ ≤ δ h) ∧
      U h ∈ 𝓝ˢ (A ∪ A_h h) ∧ LipschitzOnWith (M h) (forwardFlow f h) (U h) ∧
      Metric.hausdorffDist (A_h h) A ≤ η h)
    (hrate : (fun h ↦ δ h + (M h : ℝ) * η h) =O[𝓝[>] 0] (fun h ↦ h ^ (q + 1)))
    (hfull : continuousBlockIntensity B f A = continuousIntensity f A) :
    (fun h ↦ discreteBlockIntensity B (Ψ h) (A_h h) / h - continuousIntensity f A)
      =O[𝓝[>] 0] (fun h ↦ h + h ^ q) := by
  rw [← hfull]; exact numerical_intensity_div_sub_isBigO hf hB hA hA_ne hA_inv hcont hrate
end AttractorContinuation

/-! ## 6. Equilibrium-Preserving Numerical Methods -/

section EquilibriumPreserving
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An equilibrium `f a = 0` of a locally Lipschitz vector field `f` is fixed by `forwardFlow f t`
for every `t : ℝ`. -/
theorem forwardFlow_eq_self_of_eq_zero {f : E → E} (hlip : LocallyLipschitz f) {a : E}
    (ha : f a = 0) (t : ℝ) : forwardFlow f t a = a := by
  rcases le_or_gt t 0 with ht | ht
  · exact forwardFlow_of_nonpos f ht a
  · have hsol : ODE.IsGlobalForwardODESol f univ a (fun _ ↦ a) :=
      ⟨rfl, fun _ _ ↦ trivial, fun s _ ↦ by
        simpa only [ha] using (hasDerivAt_const s a).hasDerivWithinAt⟩
    exact (eq_forwardFlow_of_isGlobalForwardODESol hlip hsol ht.le).symm

/-- Forward invariance of a singleton equilibrium `{a}` under `forwardFlow f t`. -/
theorem image_forwardFlow_singleton_of_apply_eq_zero {f : E → E} (hlip : LocallyLipschitz f)
    {a : E} (ha : f a = 0) (t : ℝ) : forwardFlow f t '' ({a} : Set E) = {a} := by
  rw [image_singleton, forwardFlow_eq_self_of_eq_zero hlip ha t]

variable [CompleteSpace E] [Nontrivial E]

/-- **Equilibrium-preserving numerical intensity**: if `a ∈ interior B` is an equilibrium
(`f a = 0`), the one-step scheme `Ψ` preserves equilibria (`f a = 0 → Ψ h a = a`), and `Ψ` has
one-step order `q` on compact `B`, then the continued equilibrium seed `Ψ h '' {a}` equals `{a}`
with zero Hausdorff error, `|μ_{h, B}^Ψ({a}) - μ_{h, B}^ϕ({a})| ≤ C_B * h ^ (q + 1)`, and
`μ_{h, B}^Ψ({a}) / h - μ_B({a}) = O(h + h^q)` as `h → 0⁺`. -/
theorem equilibrium_preserving_numerical_intensity {B : Set E} {f : E → E} {L : ℝ≥0}
    (hf : LipschitzWith L f) {Ψ : ℝ → E → E} {a : E} {C_B : ℝ} {q : ℕ}
    (hB : IsCompact B) (ha_mem : a ∈ interior B) (ha_eq : f a = 0)
    (hpres : ∀ h > 0, f a = 0 → Ψ h a = a)
    (hdef : ∀ h > 0, ∀ x ∈ B, ‖Ψ h x - forwardFlow f h x‖ ≤ C_B * h ^ (q + 1)) :
    (∀ h > 0, Ψ h '' ({a} : Set E) = {a} ∧
        Metric.hausdorffDist (Ψ h '' ({a} : Set E)) {a} = 0) ∧
      (∀ h > 0,
        |discreteBlockIntensity B (Ψ h) {a} -
          discreteBlockIntensity B (forwardFlow f h) {a}| ≤ C_B * h ^ (q + 1)) ∧
      (fun h ↦ discreteBlockIntensity B (Ψ h) {a} / h - continuousBlockIntensity B f {a})
        =O[𝓝[>] 0] (fun h ↦ h + h ^ q) := by
  have hseed : ∀ h > 0, Ψ h '' ({a} : Set E) = {a} ∧
      Metric.hausdorffDist (Ψ h '' ({a} : Set E)) {a} = 0 := fun h hh ↦ by
    have himg : Ψ h '' ({a} : Set E) = {a} := by rw [image_singleton, hpres h hh ha_eq]
    exact ⟨himg, by rw [himg, hausdorffDist_self_zero]⟩
  have hinv : ∀ t ≥ 0, forwardFlow f t '' ({a} : Set E) = {a} :=
    fun t _ ↦ image_forwardFlow_singleton_of_apply_eq_zero hf.locallyLipschitz ha_eq t
  have hcont : ∀ᶠ h in 𝓝[>] 0, IsCompact (Ψ h '' ({a} : Set E)) ∧
      (Ψ h '' ({a} : Set E)).Nonempty ∧ ({a} ∪ Ψ h '' ({a} : Set E)) ⊆ interior B ∧
      (∀ x ∈ B, ‖Ψ h x - forwardFlow f h x‖ ≤ C_B * h ^ (q + 1)) ∧
      univ ∈ 𝓝ˢ (({a} : Set E) ∪ Ψ h '' ({a} : Set E)) ∧
      LipschitzOnWith (Real.exp ((L : ℝ) * h)).toNNReal (forwardFlow f h) univ ∧
      Metric.hausdorffDist (Ψ h '' ({a} : Set E)) {a} ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [(hseed h hh).1, union_self]
    exact ⟨isCompact_singleton, singleton_nonempty a, singleton_subset_iff.mpr ha_mem,
      hdef h hh, Filter.univ_mem, lipschitzOnWith_univ.mpr (lipschitzWith_forwardFlow hf hh.le),
      hausdorffDist_self_zero.le⟩
  have hrate : (fun h : ℝ ↦ C_B * h ^ (q + 1) +
      ((Real.exp ((L : ℝ) * h)).toNNReal : ℝ) * 0) =O[𝓝[>] 0] (fun h ↦ h ^ (q + 1)) := by
    simpa only [mul_zero, add_zero] using
      (isBigO_refl (fun h : ℝ ↦ h ^ (q + 1)) (𝓝[>] 0)).const_mul_left C_B
  have hasymp_img := numerical_intensity_div_sub_isBigO hf hB isCompact_singleton
    (singleton_nonempty a) hinv hcont hrate
  refine ⟨hseed, fun h hh ↦ abs_fixed_seed_discreteBlockIntensity_sub_le hB (singleton_nonempty a)
    (singleton_subset_iff.mpr ha_mem) (hdef h hh), hasymp_img.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h); rw [(hseed h hh).1]

/-- **Full-intensity equilibrium-preserving numerical rate**: if additionally
`continuousBlockIntensity B f {a} = continuousIntensity f {a}`, then
`μ_{h, B}^Ψ({a}) / h - μ({a}) = O(h + h^q)` as `h → 0⁺`. -/
theorem equilibrium_preserving_numerical_intensity_full {B : Set E} {f : E → E} {L : ℝ≥0}
    (hf : LipschitzWith L f) {Ψ : ℝ → E → E} {a : E} {C_B : ℝ} {q : ℕ}
    (hB : IsCompact B) (ha_mem : a ∈ interior B) (ha_eq : f a = 0)
    (hpres : ∀ h > 0, f a = 0 → Ψ h a = a)
    (hdef : ∀ h > 0, ∀ x ∈ B, ‖Ψ h x - forwardFlow f h x‖ ≤ C_B * h ^ (q + 1))
    (hfull : continuousBlockIntensity B f {a} = continuousIntensity f {a}) :
    (fun h ↦ discreteBlockIntensity B (Ψ h) {a} / h - continuousIntensity f {a})
      =O[𝓝[>] 0] (fun h ↦ h + h ^ q) := by
  rw [← hfull]; exact (equilibrium_preserving_numerical_intensity hf hB ha_mem ha_eq hpres hdef).2.2
end EquilibriumPreserving

end Papers.arxiv_2608_02933
