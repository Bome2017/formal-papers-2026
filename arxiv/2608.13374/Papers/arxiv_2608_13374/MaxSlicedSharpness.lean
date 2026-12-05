module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Niles-Weed, Jacob Shkrob, "Nearly
   sharp comparison results for sliced and max-sliced Wasserstein distances",
   arXiv:2608.13374 (v1), https://arxiv.org/abs/2608.13374. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13374.ProjectedPerturbation
public import Papers.arxiv_2608_13374.RealProjectivePacking
public import Papers.arxiv_2608_13374.ShiftEstimate

import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Sharpness of the Hölder Exponent $\frac{2}{d + 2}$ for Max-Sliced $1$-Wasserstein Distance

This module completes Section 2 and proves Theorem 1.1 (`\label{thm: sharp exp}`) of
`arXiv:2608.13374v1`: for $d \ge 2$, superimposing moment-matched normal perturbations of disks
along a projective $\varepsilon$-packing of $\mathbb{RP}^{d - 1}$ with shifts in $B_{1/4}(0)$
yields $\mu_\varepsilon, \nu_\varepsilon \in \mathcal{P}(B_1(0))$ with
$W_1(\mu_\varepsilon, \nu_\varepsilon) \gtrsim_d \varepsilon^{2 - 2 / d}$ and
$\widetilde{W}_{1, 1}(\mu_\varepsilon, \nu_\varepsilon) \lesssim_d \varepsilon^{(d + 1) - 2 / d}$,
proving optimality of $\beta = \frac{2}{d + 2}$ in
$W_1(\mu, \nu) \le C \widetilde{W}_{1, 1}(\mu, \nu)^\beta$ on $B_R(0)$ ($R > 0$).

## Main declarations

- `slabUnionSet`, `slabUnionSet_subset_closedBall_one`: slab union $\mathcal{E}^{(\rho)}$ and
  containment in `Metric.closedBall 0 1`.
- `superimposedSignedMeasure`, `superimposedMass`, `one_le_superimposedMass`,
  `superimposedMass_le`, `exists_superimposedMass_bounds`, `superimposedPosProbMeasure`,
  `superimposedNegProbMeasure`: signed measure $\sigma_\varepsilon$, normalizing mass
  $1 \le M_\varepsilon \le C_g$ (`\label{lem: norm const}`), and $\mu_\varepsilon,
  \nu_\varepsilon$.
- `le_wassersteinEDist_superimposedProbMeasure`,
  `maxSlicedWassersteinEDist_superimposedProbMeasure_le`,
  `exists_scale_separated_measures_closedBall_one`,
  `exists_scale_separated_measures_closedBall_one_toReal`: scale separation
  (`\label{eq: contrad scale}`).
- `exists_maxSliced_holder_lower_bound`, `exists_maxSliced_holder_lower_bound_toReal`,
  `maxSliced_holder_exponent_le_two_div_add_two`,
  `maxSliced_holder_exponent_le_two_div_add_two_toReal`,
  `maxSliced_holder_exponent_le_two_div_add_two_closedBall`,
  `maxSliced_holder_exponent_le_two_div_add_two_closedBall_toReal`,
  `maxSliced_sharp_holder_exponent`: Theorem 1.1 (`\label{thm: sharp exp}`).

## Source correspondence

- `main_ams.tex` (`arXiv:2608.13374v1`): Theorem 1.1
  (`\label{thm: sharp exp}`, lines 110–117 & 227–251); Section 2.2 (lines 472–490 & Lemma 2.5,
  `\label{lem: norm const}`, lines 528–546); Section 2.3 (lines 547–580).

-/

public section
noncomputable section

open MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2608_13374

/-! ### 1. Union of cylindrical slabs and unit-ball containment -/

section SlabUnion

/-- Union $\mathcal{E}^{(\rho)} := \bigcup_{j = 1}^m (D(u_j, z_j, r) + [-\rho, \rho] u_j)$ of $m$
cylindrical disk slabs in `EuclideanSpace ℝ (Fin d)`. -/
def slabUnionSet (d m : ℕ) (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r ρ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ j : Fin m, diskSlab d (u j) (z j) r ρ

/-- Definitional equation for `slabUnionSet`. -/
theorem slabUnionSet_def (d m : ℕ) (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r ρ : ℝ) :
    slabUnionSet d m u z r ρ = ⋃ j : Fin m, diskSlab d (u j) (z j) r ρ := by rw [slabUnionSet]

/-- Membership characterization for `slabUnionSet`. -/
@[simp, grind =]
theorem mem_slabUnionSet_iff {d m : ℕ} {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {z : Fin m → EuclideanSpace ℝ (Fin d)} {r ρ : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ slabUnionSet d m u z r ρ ↔ ∃ j : Fin m, x ∈ diskSlab d (u j) (z j) r ρ := by
  rw [slabUnionSet_def, mem_iUnion]

/-- Each constituent slab `diskSlab d (u j) (z j) r ρ` is contained in `slabUnionSet`. -/
theorem subset_slabUnionSet {d m : ℕ} (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r ρ : ℝ) (j : Fin m) :
    diskSlab d (u j) (z j) r ρ ⊆ slabUnionSet d m u z r ρ :=
  fun _ hx ↦ mem_slabUnionSet_iff.mpr ⟨j, hx⟩

/-- `diskUnionSet d m u z r` is contained in `slabUnionSet d m u z r ρ`. -/
theorem diskUnionSet_subset_slabUnionSet (d m : ℕ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r ρ : ℝ) :
    diskUnionSet d m u z r ⊆ slabUnionSet d m u z r ρ := fun _ hx ↦
  let ⟨j, hj⟩ := mem_diskUnionSet_iff.mp hx
  subset_slabUnionSet u z r ρ j (diskSet_subset_diskSlab d (u j) (z j) r ρ hj)

/-- Compactness of `slabUnionSet`. -/
theorem isCompact_slabUnionSet (d m : ℕ) (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r ρ : ℝ) : IsCompact (slabUnionSet d m u z r ρ) := by
  rw [slabUnionSet_def]; exact isCompact_iUnion fun j ↦ isCompact_diskSlab d (u j) (z j) r ρ

/-- Closedness of `slabUnionSet`. -/
theorem isClosed_slabUnionSet (d m : ℕ) (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r ρ : ℝ) : IsClosed (slabUnionSet d m u z r ρ) :=
  (isCompact_slabUnionSet d m u z r ρ).isClosed

/-- Boundedness of `slabUnionSet`. -/
theorem isBounded_slabUnionSet (d m : ℕ) (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r ρ : ℝ) :
    Bornology.IsBounded (slabUnionSet d m u z r ρ) :=
  (isCompact_slabUnionSet d m u z r ρ).isBounded

/-- Measurability of `slabUnionSet`. -/
theorem measurableSet_slabUnionSet (d m : ℕ) (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r ρ : ℝ) : MeasurableSet (slabUnionSet d m u z r ρ) :=
  (isClosed_slabUnionSet d m u z r ρ).measurableSet

/-- Unit-ball containment of `slabUnionSet` when $z_j \in B_{1/4}(0)$, $\rho \ge 0$, and
$\frac{1}{4} + \rho + r \le 1$. -/
theorem slabUnionSet_subset_closedBall_one {d m : ℕ}
    {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1} {z : Fin m → EuclideanSpace ℝ (Fin d)}
    (hz : ∀ j : Fin m, z j ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 4))
    {r ρ : ℝ} (hρ : 0 ≤ ρ) (hrρ : 1 / 4 + ρ + r ≤ 1) :
    slabUnionSet d m u z r ρ ⊆ Metric.closedBall 0 1 := fun _ hx ↦ by
  obtain ⟨j, hj⟩ := mem_slabUnionSet_iff.mp hx
  have hzj : ‖z j‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz j
  exact diskSlab_subset_closedBall_zero_one d (u j) hzj hρ (by linarith) hj

end SlabUnion

/-! ### 2. Superimposed signed measure and normalizing constant (Lemma 2.5) -/

section SuperimposedMeasure

private lemma toSignedMeasure_add_jordan {X : Type*} [MeasurableSpace X]
    (σ₁ σ₂ : SignedMeasure X) : σ₁ + σ₂ =
      (σ₁.toJordanDecomposition.posPart + σ₂.toJordanDecomposition.posPart).toSignedMeasure -
      (σ₁.toJordanDecomposition.negPart + σ₂.toJordanDecomposition.negPart).toSignedMeasure := by
  rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add, add_sub_add_comm]
  exact congr_arg₂ (· + ·) σ₁.toSignedMeasure_toJordanDecomposition.symm
    σ₂.toSignedMeasure_toJordanDecomposition.symm

private lemma totalVariation_add_le {X : Type*} [MeasurableSpace X] (σ₁ σ₂ : SignedMeasure X) :
    (σ₁ + σ₂).totalVariation ≤ σ₁.totalVariation + σ₂.totalVariation := by
  rw [SignedMeasure.totalVariation, toSignedMeasure_add_jordan σ₁ σ₂,
    Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  refine (add_le_add Measure.sub_le Measure.sub_le).trans_eq ?_
  simp only [SignedMeasure.totalVariation]; abel_nf

private lemma totalVariation_sum_le {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (σ : ι → SignedMeasure X) :
    (∑ i ∈ s, σ i).totalVariation ≤ ∑ i ∈ s, (σ i).totalVariation := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [SignedMeasure.totalVariation_zero]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact (totalVariation_add_le (σ a) _).trans (add_le_add le_rfl ih)

private lemma totalVariation_real_smul_nonneg {X : Type*} [MeasurableSpace X] {c : ℝ} (hc : 0 ≤ c)
    (σ : SignedMeasure X) : (c • σ).totalVariation = c.toNNReal • σ.totalVariation := by
  rw [SignedMeasure.totalVariation, SignedMeasure.toJordanDecomposition_smul_real,
    σ.toJordanDecomposition.real_smul_posPart_nonneg c hc,
    σ.toJordanDecomposition.real_smul_negPart_nonneg c hc, ← smul_add,
    SignedMeasure.totalVariation]

private lemma measure_sum_apply {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (μ : ι → Measure X) (A : Set X) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, add_apply, ih]

private lemma signedMeasure_sum_apply {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (σ : ι → SignedMeasure X) {A : Set X} : (∑ i ∈ s, σ i) A = ∑ i ∈ s, σ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, add_apply, ih]

private lemma integral_posPart_sub_negPart_of_toSignedMeasure_sub {X : Type*} [MeasurableSpace X]
    {σ : SignedMeasure X} {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hσ : σ = μ.toSignedMeasure - ν.toSignedMeasure) {f : X → ℝ} (hfμ : Integrable f μ)
    (hfν : Integrable f ν) :
    ∫ x, f x ∂σ.toJordanDecomposition.posPart - ∫ x, f x ∂σ.toJordanDecomposition.negPart =
      ∫ x, f x ∂μ - ∫ x, f x ∂ν := by
  subst hσ; rw [Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  have hadd_sm : ((μ - ν) + ν).toSignedMeasure = ((ν - μ) + μ).toSignedMeasure := by
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add,
      add_comm (ν - μ).toSignedMeasure]
    exact (sub_eq_sub_iff_add_eq_add.mp
      (Measure.sub_toSignedMeasure_eq_toSignedMeasure_sub (μ := μ) (ν := ν))).symm
  have hint := congr_arg (fun κ : Measure X ↦ ∫ x, f x ∂κ)
    (Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp hadd_sm)
  rw [integral_add_measure (hfμ.mono_measure Measure.sub_le) hfν,
    integral_add_measure (hfν.mono_measure Measure.sub_le) hfμ] at hint; linarith

private lemma integral_posPart_sub_negPart_add {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {σ₁ σ₂ : SignedMeasure X}
    (h₁ : TauCeti.HasFiniteMoment 1 σ₁.totalVariation)
    (h₂ : TauCeti.HasFiniteMoment 1 σ₂.totalVariation) {f : X → ℝ} (hf : LipschitzWith 1 f) :
    ∫ x, f x ∂(σ₁ + σ₂).toJordanDecomposition.posPart -
      ∫ x, f x ∂(σ₁ + σ₂).toJordanDecomposition.negPart =
      (∫ x, f x ∂σ₁.toJordanDecomposition.posPart - ∫ x, f x ∂σ₁.toJordanDecomposition.negPart) +
      (∫ x, f x ∂σ₂.toJordanDecomposition.posPart -
        ∫ x, f x ∂σ₂.toJordanDecomposition.negPart) := by
  obtain ⟨h₁p, h₁n⟩ := (hasFiniteMoment_totalVariation_iff 1 σ₁).mp h₁
  obtain ⟨h₂p, h₂n⟩ := (hasFiniteMoment_totalVariation_iff 1 σ₂).mp h₂
  have hi₁p := h₁p.integrable_of_lipschitzWith hf; have hi₁n := h₁n.integrable_of_lipschitzWith hf
  have hi₂p := h₂p.integrable_of_lipschitzWith hf; have hi₂n := h₂n.integrable_of_lipschitzWith hf
  rw [integral_posPart_sub_negPart_of_toSignedMeasure_sub (toSignedMeasure_add_jordan σ₁ σ₂)
      (hi₁p.add_measure hi₂p) (hi₁n.add_measure hi₂n),
    integral_add_measure hi₁p hi₂p, integral_add_measure hi₁n hi₂n]; ring

private lemma hasFiniteMoment_and_integral_posPart_sub_negPart_sum {X ι : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {s : Finset ι}
    (hs : s.Nonempty) (σ : ι → SignedMeasure X)
    (h : ∀ i ∈ s, TauCeti.HasFiniteMoment 1 (σ i).totalVariation) {f : X → ℝ}
    (hf : LipschitzWith 1 f) : TauCeti.HasFiniteMoment 1 (∑ i ∈ s, σ i).totalVariation ∧
      (∫ x, f x ∂(∑ i ∈ s, σ i).toJordanDecomposition.posPart -
        ∫ x, f x ∂(∑ i ∈ s, σ i).toJordanDecomposition.negPart) =
        ∑ i ∈ s, (∫ x, f x ∂(σ i).toJordanDecomposition.posPart -
          ∫ x, f x ∂(σ i).toJordanDecomposition.negPart) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h a (Finset.mem_singleton_self a)
  | cons a t hat _ ih =>
    have ha := h a (Finset.mem_cons_self a t)
    obtain ⟨ht, hsum⟩ := ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi)
    obtain ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.mp (ha.add_measure ht)
    rw [Finset.sum_cons, Finset.sum_cons]
    exact ⟨TauCeti.hasFiniteMoment_def.mpr ⟨x₀, hx₀.mono_measure (totalVariation_add_le _ _)⟩,
      (integral_posPart_sub_negPart_add ha ht hf).trans (congr_arg _ hsum)⟩

private lemma integral_posPart_sub_negPart_sum {X ι : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (s : Finset ι) (σ : ι → SignedMeasure X)
    (h : ∀ i ∈ s, TauCeti.HasFiniteMoment 1 (σ i).totalVariation) {f : X → ℝ}
    (hf : LipschitzWith 1 f) : ∫ x, f x ∂(∑ i ∈ s, σ i).toJordanDecomposition.posPart -
      ∫ x, f x ∂(∑ i ∈ s, σ i).toJordanDecomposition.negPart =
      ∑ i ∈ s, (∫ x, f x ∂(σ i).toJordanDecomposition.posPart -
        ∫ x, f x ∂(σ i).toJordanDecomposition.negPart) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [SignedMeasure.toJordanDecomposition_zero]
  · exact (hasFiniteMoment_and_integral_posPart_sub_negPart_sum hs σ h hf).2

private lemma integral_posPart_sub_negPart_real_smul {X : Type*} [MeasurableSpace X] {c : ℝ}
    (hc : 0 ≤ c) (σ : SignedMeasure X) (f : X → ℝ) :
    ∫ x, f x ∂(c • σ).toJordanDecomposition.posPart -
      ∫ x, f x ∂(c • σ).toJordanDecomposition.negPart =
      c * (∫ x, f x ∂σ.toJordanDecomposition.posPart -
        ∫ x, f x ∂σ.toJordanDecomposition.negPart) := by
  rw [SignedMeasure.toJordanDecomposition_smul_real,
    σ.toJordanDecomposition.real_smul_posPart_nonneg c hc,
    σ.toJordanDecomposition.real_smul_negPart_nonneg c hc,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul, Real.coe_toNNReal c hc, ← mul_sub]

/-- Superimposed signed measure $\sigma_\varepsilon := \frac{1}{m} \sum_{i = 1}^m
(\lambda^{(\rho)}_{(u_i, z_i, r)} - \lambda_{(u_i, z_i, r)})$ on `EuclideanSpace ℝ (Fin d)`. -/
def superimposedSignedMeasure (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ) (hg : IsMomentWeight d g) (m : ℕ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    SignedMeasure (EuclideanSpace ℝ (Fin d)) :=
  (m : ℝ)⁻¹ • ∑ i : Fin m, (diskPerturbedSignedMeasure d hd g hg (u i) (z i) r hr ρ -
    (diskMeasure d hd (u i) (z i) r hr).toSignedMeasure)

/-- Definitional equation for `superimposedSignedMeasure`. -/
theorem superimposedSignedMeasure_def (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ) (hg : IsMomentWeight d g)
    (m : ℕ) (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    superimposedSignedMeasure d hd g hg m u z r hr ρ =
      (m : ℝ)⁻¹ • ∑ i : Fin m, (diskPerturbedSignedMeasure d hd g hg (u i) (z i) r hr ρ -
        (diskMeasure d hd (u i) (z i) r hr).toSignedMeasure) := by rw [superimposedSignedMeasure]

/-- Zero total mass $\sigma_\varepsilon(\mathbb{R}^d) = 0$ of `superimposedSignedMeasure`. -/
@[simp, grind =]
theorem superimposedSignedMeasure_univ (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ) (hg : IsMomentWeight d g)
    (m : ℕ) (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    superimposedSignedMeasure d hd g hg m u z r hr ρ Set.univ = 0 := by
  rw [superimposedSignedMeasure_def, smul_apply, signedMeasure_sum_apply]; simp

/-- The total variation of `superimposedSignedMeasure` vanishes outside `slabUnionSet`. -/
@[simp, grind =]
theorem totalVariation_superimposedSignedMeasure_compl_slabUnionSet_eq_zero
    (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ) (hg : IsMomentWeight d g) (m : ℕ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    (superimposedSignedMeasure d hd g hg m u z r hr ρ).totalVariation
      (slabUnionSet d m u z r ρ)ᶜ = 0 := by
  rw [superimposedSignedMeasure_def,
    totalVariation_real_smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)), smul_apply]
  have hsum0 : (∑ i : Fin m, (diskPerturbedSignedMeasure d hd g hg (u i) (z i) r hr ρ -
      (diskMeasure d hd (u i) (z i) r hr).toSignedMeasure)).totalVariation
      (slabUnionSet d m u z r ρ)ᶜ = 0 := by
    refine nonpos_iff_eq_zero.mp ((totalVariation_sum_le Finset.univ _ _).trans ?_)
    rw [measure_sum_apply]
    exact le_of_eq (Finset.sum_eq_zero fun i _ ↦
      measure_mono_null (compl_subset_compl.mpr (subset_slabUnionSet u z r ρ i))
        (totalVariation_diskPerturbedSignedMeasure_sub_compl_diskSlab_eq_zero
          d hd g hg (u i) (z i) r hr ρ))
  rw [hsum0, smul_zero]

/-- Finite `p`-moment of the total variation of `superimposedSignedMeasure`. -/
theorem hasFiniteMoment_totalVariation_superimposedSignedMeasure (p : ℝ≥0∞)
    (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ) (hg : IsMomentWeight d g) (m : ℕ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    TauCeti.HasFiniteMoment p
      (superimposedSignedMeasure d hd g hg m u z r hr ρ).totalVariation :=
  TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 (isBounded_slabUnionSet d m u z r ρ)
    (ae_iff.mpr (totalVariation_superimposedSignedMeasure_compl_slabUnionSet_eq_zero
      d hd g hg m u z r hr ρ))

/-- Normalizing mass $M_\varepsilon := \sigma_\varepsilon^+(\mathbb{R}^d)$ of
`superimposedSignedMeasure`. -/
def superimposedMass (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ) (hg : IsMomentWeight d g) (m : ℕ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) : ℝ≥0∞ :=
  (superimposedSignedMeasure d hd g hg m u z r hr ρ).toJordanDecomposition.posPart Set.univ

/-- Definitional equation for `superimposedMass`. -/
theorem superimposedMass_def (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ) (hg : IsMomentWeight d g) (m : ℕ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    superimposedMass d hd g hg m u z r hr ρ =
      (superimposedSignedMeasure d hd g hg m u z r hr ρ).toJordanDecomposition.posPart Set.univ :=
  by rw [superimposedMass]

/-- Positive and negative Jordan parts of `superimposedSignedMeasure` have equal total mass. -/
theorem superimposedMass_eq_negPart_univ (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ)
    (hg : IsMomentWeight d g) (m : ℕ) (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    superimposedMass d hd g hg m u z r hr ρ =
      (superimposedSignedMeasure d hd g hg m u z r hr ρ).toJordanDecomposition.negPart Set.univ :=
  by
  have hreal := (superimposedSignedMeasure d hd g hg m u z r hr ρ
    ).apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ
  rwa [superimposedSignedMeasure_univ, eq_comm, sub_eq_zero, measureReal_eq_measureReal_iff]
    at hreal

/-- `superimposedMass` is always finite. -/
theorem superimposedMass_ne_top (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ) (hg : IsMomentWeight d g) (m : ℕ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    superimposedMass d hd g hg m u z r hr ρ ≠ ∞ := measure_ne_top _ _

/-- **Upper bound on the total positive Jordan mass of the superimposed signed measure:**
$M_\varepsilon \le 1 + \int_{-1}^1 |g(s)|\,ds$. -/
theorem superimposedMass_le (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ) (hg : IsMomentWeight d g) (m : ℕ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    superimposedMass d hd g hg m u z r hr ρ ≤
      ENNReal.ofReal (1 + ∫ s in Set.Icc (-1 : ℝ) 1, |g s|) := by
  rw [superimposedMass_def]
  refine (Measure.le_add_right (ν' :=
    (superimposedSignedMeasure d hd g hg m u z r hr ρ).toJordanDecomposition.negPart)
    le_rfl Set.univ).trans ?_
  rw [← SignedMeasure.totalVariation, superimposedSignedMeasure_def,
    totalVariation_real_smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)), smul_apply,
    ENNReal.smul_def]
  have hL1_nonneg : 0 ≤ ∫ s in Set.Icc (-1 : ℝ) 1, |g s| :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hsum_le : (∑ i : Fin m, (diskPerturbedSignedMeasure d hd g hg (u i) (z i) r hr ρ -
          (diskMeasure d hd (u i) (z i) r hr).toSignedMeasure)).totalVariation Set.univ ≤
        (m : ℝ≥0∞) * ENNReal.ofReal (1 + ∫ s in Set.Icc (-1 : ℝ) 1, |g s|) := by
      refine (totalVariation_sum_le Finset.univ _ Set.univ).trans ?_; rw [measure_sum_apply]
      exact (Finset.sum_le_sum fun i _ ↦ (totalVariation_diskPerturbedSignedMeasure_sub_univ_le
        d hd g hg (u i) (z i) r hr ρ).trans_eq
        (by rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hL1_nonneg])).trans_eq
        (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
    have hcoe : (((m : ℝ)⁻¹).toNNReal : ℝ≥0∞) = ENNReal.ofReal (m : ℝ)⁻¹ := rfl
    rw [hcoe]; refine (mul_le_mul_right hsum_le _).trans_eq ?_
    rw [← ENNReal.ofReal_natCast m, ← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg m)),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), ENNReal.ofReal_one, one_mul]

/-- **Lower bound on the total positive Jordan mass of the superimposed signed measure:** when
$m \ge 1$, $\rho \ne 0$, and $u_i \ne \pm u_j$ for $i \ne j$, `superimposedSignedMeasure` assigns
mass $-1$ to `diskUnionSet d m u z r`, so $1 \le M_\varepsilon$. -/
theorem one_le_superimposedMass {d : ℕ} (hd : 2 ≤ d) (g : ℝ → ℝ) (hg : IsMomentWeight d g)
    {m : ℕ} (hm : 1 ≤ m) {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : ∀ i j : Fin m, i ≠ j → u i ≠ u j ∧ u i ≠ -u j)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) {ρ : ℝ} (hρ : ρ ≠ 0) :
    1 ≤ superimposedMass d hd g hg m u z r hr ρ := by
  let D := diskUnionSet d m u z r
  have hD_meas : MeasurableSet D := measurableSet_diskUnionSet d m u z r
  have hpert_D : ∀ i : Fin m,
      diskPerturbedSignedMeasure d hd g hg (u i) (z i) r hr ρ D = 0 := fun i ↦ by
    refine SignedMeasure.null_of_totalVariation_zero _ (nonpos_iff_eq_zero.mp ?_)
    rw [show D = ⋃ j : Fin m, diskSet d (u j) (z j) r from diskUnionSet_def d m u z r]
    refine (measure_iUnion_fintype_le _ _).trans_eq (Finset.sum_eq_zero fun j _ ↦ ?_)
    by_cases hji : j = i
    · subst hji; exact totalVariation_diskPerturbedSignedMeasure_diskSet_eq_zero
        d hd g hg (u j) (z j) r hr hρ
    · exact totalVariation_diskPerturbedSignedMeasure_diskSet_nonparallel_eq_zero
        d hd g hg (u i) (u j) (hu j i hji) (z i) (z j) r r hr ρ
  have hdisk_D : ∀ i : Fin m,
      (diskMeasure d hd (u i) (z i) r hr).toSignedMeasure D = 1 := fun i ↦ by
    have h1 : diskMeasure d hd (u i) (z i) r hr D = 1 :=
      le_antisymm prob_le_one ((diskMeasure_diskSet_eq_one d hd (u i) (z i) r hr).symm.le.trans
        (measure_mono (subset_diskUnionSet u z r i)))
    rw [Measure.toSignedMeasure_apply_measurable hD_meas, measureReal_def, h1, ENNReal.toReal_one]
  let σ := superimposedSignedMeasure d hd g hg m u z r hr ρ
  have hσ_D : σ D = -1 := by
    dsimp only [σ]; rw [superimposedSignedMeasure_def, smul_apply, signedMeasure_sum_apply,
      smul_eq_mul]
    have hterm : ∀ i : Fin m, (diskPerturbedSignedMeasure d hd g hg (u i) (z i) r hr ρ -
        (diskMeasure d hd (u i) (z i) r hr).toSignedMeasure) D = -1 := fun i ↦ by
      rw [_root_.sub_apply, hpert_D i, hdisk_D i, zero_sub]
    simp_rw [hterm]; rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_neg_one, mul_neg,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne')]
  have hdecomp := σ.apply_eq_posPart_real_sub_negPart_real hD_meas; rw [hσ_D] at hdecomp
  have hneg_ge : 1 ≤ (σ.toJordanDecomposition.negPart D).toReal := by
    rw [← measureReal_def]
    linarith [measureReal_nonneg (μ := σ.toJordanDecomposition.posPart) (s := D)]
  rw [superimposedMass_eq_negPart_univ, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_toReal (measure_ne_top (σ.toJordanDecomposition.negPart) Set.univ)]
  exact ENNReal.ofReal_le_ofReal
    (hneg_ge.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ D))))

/-- Under the hypotheses of `one_le_superimposedMass`, `superimposedMass` is nonzero. -/
theorem superimposedMass_ne_zero {d : ℕ} (hd : 2 ≤ d) (g : ℝ → ℝ) (hg : IsMomentWeight d g)
    {m : ℕ} (hm : 1 ≤ m) {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : ∀ i j : Fin m, i ≠ j → u i ≠ u j ∧ u i ≠ -u j)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) {ρ : ℝ} (hρ : ρ ≠ 0) :
    superimposedMass d hd g hg m u z r hr ρ ≠ 0 :=
  ne_of_gt (zero_lt_one.trans_le (one_le_superimposedMass hd g hg hm hu z r hr hρ))

/-- **Two-sided bounds on the normalizing Jordan mass $M_\varepsilon$:** $1 \le M_\varepsilon \le
C_g$ for projectively distinct directions and $\rho > 0$. -/
theorem exists_superimposedMass_bounds (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ)
    (hg : IsMomentWeight d g) :
    ∃ C_g : ℝ, 0 < C_g ∧ ∀ {m : ℕ}, 1 ≤ m →
      ∀ {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1},
        (∀ i j : Fin m, i ≠ j → u i ≠ u j ∧ u i ≠ -u j) →
        ∀ (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) {ρ : ℝ}, 0 < ρ →
          1 ≤ (superimposedMass d hd g hg m u z r hr ρ).toReal ∧
            (superimposedMass d hd g hg m u z r hr ρ).toReal ≤ C_g := by
  let C_g : ℝ := 1 + ∫ s in Set.Icc (-1 : ℝ) 1, |g s|
  have hL1_nonneg : 0 ≤ ∫ s in Set.Icc (-1 : ℝ) 1, |g s| :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _
  refine ⟨C_g, by linarith, fun {m} hm {u} hu z r hr {ρ} hρ ↦ ⟨?_, ?_⟩⟩
  · simpa using ENNReal.toReal_mono (superimposedMass_ne_top d hd g hg m u z r hr ρ)
      (one_le_superimposedMass hd g hg hm hu z r hr hρ.ne')
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (superimposedMass_le d hd g hg m u z r hr ρ)).trans_eq (ENNReal.toReal_ofReal (by linarith))

/-- Normalized positive measure $\mu_\varepsilon := \sigma_\varepsilon^+ / M_\varepsilon$. -/
def superimposedPosProbMeasure (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ) (hg : IsMomentWeight d g) (m : ℕ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (superimposedMass d hd g hg m u z r hr ρ)⁻¹ •
    (superimposedSignedMeasure d hd g hg m u z r hr ρ).toJordanDecomposition.posPart

/-- Definitional equation for `superimposedPosProbMeasure`. -/
theorem superimposedPosProbMeasure_def (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ) (hg : IsMomentWeight d g)
    (m : ℕ) (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    superimposedPosProbMeasure d hd g hg m u z r hr ρ =
      (superimposedMass d hd g hg m u z r hr ρ)⁻¹ •
        (superimposedSignedMeasure d hd g hg m u z r hr ρ).toJordanDecomposition.posPart := by
  rw [superimposedPosProbMeasure]

/-- Normalized negative measure $\nu_\varepsilon := \sigma_\varepsilon^- / M_\varepsilon$. -/
def superimposedNegProbMeasure (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ) (hg : IsMomentWeight d g) (m : ℕ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (superimposedMass d hd g hg m u z r hr ρ)⁻¹ •
    (superimposedSignedMeasure d hd g hg m u z r hr ρ).toJordanDecomposition.negPart

/-- Definitional equation for `superimposedNegProbMeasure`. -/
theorem superimposedNegProbMeasure_def (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ) (hg : IsMomentWeight d g)
    (m : ℕ) (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    superimposedNegProbMeasure d hd g hg m u z r hr ρ =
      (superimposedMass d hd g hg m u z r hr ρ)⁻¹ •
        (superimposedSignedMeasure d hd g hg m u z r hr ρ).toJordanDecomposition.negPart := by
  rw [superimposedNegProbMeasure]

/-- `superimposedPosProbMeasure` is a probability measure for projectively distinct directions. -/
theorem isProbabilityMeasure_superimposedPosProbMeasure {d : ℕ} (hd : 2 ≤ d) (g : ℝ → ℝ)
    (hg : IsMomentWeight d g) {m : ℕ} (hm : 1 ≤ m)
    {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : ∀ i j : Fin m, i ≠ j → u i ≠ u j ∧ u i ≠ -u j)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) {ρ : ℝ} (hρ : ρ ≠ 0) :
    IsProbabilityMeasure (superimposedPosProbMeasure d hd g hg m u z r hr ρ) :=
  ⟨by rw [superimposedPosProbMeasure_def, smul_apply, smul_eq_mul, ← superimposedMass_def]
      exact ENNReal.inv_mul_cancel (superimposedMass_ne_zero hd g hg hm hu z r hr hρ)
        (superimposedMass_ne_top d hd g hg m u z r hr ρ)⟩

/-- `superimposedNegProbMeasure` is a probability measure for projectively distinct directions. -/
theorem isProbabilityMeasure_superimposedNegProbMeasure {d : ℕ} (hd : 2 ≤ d) (g : ℝ → ℝ)
    (hg : IsMomentWeight d g) {m : ℕ} (hm : 1 ≤ m)
    {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : ∀ i j : Fin m, i ≠ j → u i ≠ u j ∧ u i ≠ -u j)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) {ρ : ℝ} (hρ : ρ ≠ 0) :
    IsProbabilityMeasure (superimposedNegProbMeasure d hd g hg m u z r hr ρ) :=
  ⟨by rw [superimposedNegProbMeasure_def, smul_apply, smul_eq_mul,
        ← superimposedMass_eq_negPart_univ]
      exact ENNReal.inv_mul_cancel (superimposedMass_ne_zero hd g hg hm hu z r hr hρ)
        (superimposedMass_ne_top d hd g hg m u z r hr ρ)⟩

/-- Finite `p`-moment of `superimposedPosProbMeasure`. -/
theorem hasFiniteMoment_superimposedPosProbMeasure (p : ℝ≥0∞) {d : ℕ} (hd : 2 ≤ d) (g : ℝ → ℝ)
    (hg : IsMomentWeight d g) {m : ℕ} (hm : 1 ≤ m)
    {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : ∀ i j : Fin m, i ≠ j → u i ≠ u j ∧ u i ≠ -u j)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) {ρ : ℝ} (hρ : ρ ≠ 0) :
    TauCeti.HasFiniteMoment p (superimposedPosProbMeasure d hd g hg m u z r hr ρ) := by
  rw [superimposedPosProbMeasure_def]
  exact ((hasFiniteMoment_totalVariation_iff p _).mp
    (hasFiniteMoment_totalVariation_superimposedSignedMeasure p d hd g hg m u z r hr ρ)
    ).1.smul_measure (ENNReal.inv_ne_top.mpr (superimposedMass_ne_zero hd g hg hm hu z r hr hρ))

/-- Finite `p`-moment of `superimposedNegProbMeasure`. -/
theorem hasFiniteMoment_superimposedNegProbMeasure (p : ℝ≥0∞) {d : ℕ} (hd : 2 ≤ d) (g : ℝ → ℝ)
    (hg : IsMomentWeight d g) {m : ℕ} (hm : 1 ≤ m)
    {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : ∀ i j : Fin m, i ≠ j → u i ≠ u j ∧ u i ≠ -u j)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) {ρ : ℝ} (hρ : ρ ≠ 0) :
    TauCeti.HasFiniteMoment p (superimposedNegProbMeasure d hd g hg m u z r hr ρ) := by
  rw [superimposedNegProbMeasure_def]
  exact ((hasFiniteMoment_totalVariation_iff p _).mp
    (hasFiniteMoment_totalVariation_superimposedSignedMeasure p d hd g hg m u z r hr ρ)
    ).2.smul_measure (ENNReal.inv_ne_top.mpr (superimposedMass_ne_zero hd g hg hm hu z r hr hρ))

/-- `superimposedPosProbMeasure` assigns mass `0` to `(slabUnionSet d m u z r ρ)ᶜ`. -/
theorem superimposedPosProbMeasure_compl_slabUnionSet_eq_zero (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ)
    (hg : IsMomentWeight d g) (m : ℕ) (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    superimposedPosProbMeasure d hd g hg m u z r hr ρ (slabUnionSet d m u z r ρ)ᶜ = 0 := by
  have htv := totalVariation_superimposedSignedMeasure_compl_slabUnionSet_eq_zero
    d hd g hg m u z r hr ρ
  rw [SignedMeasure.totalVariation, add_apply, add_eq_zero] at htv
  rw [superimposedPosProbMeasure_def, smul_apply, smul_eq_mul, htv.1, mul_zero]

/-- `superimposedNegProbMeasure` assigns mass `0` to `(slabUnionSet d m u z r ρ)ᶜ`. -/
theorem superimposedNegProbMeasure_compl_slabUnionSet_eq_zero (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ)
    (hg : IsMomentWeight d g) (m : ℕ) (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    superimposedNegProbMeasure d hd g hg m u z r hr ρ (slabUnionSet d m u z r ρ)ᶜ = 0 := by
  have htv := totalVariation_superimposedSignedMeasure_compl_slabUnionSet_eq_zero
    d hd g hg m u z r hr ρ
  rw [SignedMeasure.totalVariation, add_apply, add_eq_zero] at htv
  rw [superimposedNegProbMeasure_def, smul_apply, smul_eq_mul, htv.2, mul_zero]

/-- `superimposedPosProbMeasure` assigns mass `0` outside `Metric.closedBall 0 1`. -/
theorem superimposedPosProbMeasure_compl_closedBall_one_eq_zero {d : ℕ} (hd : 2 ≤ d) (g : ℝ → ℝ)
    (hg : IsMomentWeight d g) {m : ℕ} {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {z : Fin m → EuclideanSpace ℝ (Fin d)}
    (hz : ∀ j : Fin m, z j ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 4))
    {r : ℝ} (hr : 0 < r) {ρ : ℝ} (hρ : 0 ≤ ρ) (hrρ : 1 / 4 + ρ + r ≤ 1) :
    superimposedPosProbMeasure d hd g hg m u z r hr ρ (Metric.closedBall 0 1)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.mpr (slabUnionSet_subset_closedBall_one hz hρ hrρ))
    (superimposedPosProbMeasure_compl_slabUnionSet_eq_zero d hd g hg m u z r hr ρ)

/-- `superimposedNegProbMeasure` assigns mass `0` outside `Metric.closedBall 0 1`. -/
theorem superimposedNegProbMeasure_compl_closedBall_one_eq_zero {d : ℕ} (hd : 2 ≤ d) (g : ℝ → ℝ)
    (hg : IsMomentWeight d g) {m : ℕ} {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {z : Fin m → EuclideanSpace ℝ (Fin d)}
    (hz : ∀ j : Fin m, z j ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 4))
    {r : ℝ} (hr : 0 < r) {ρ : ℝ} (hρ : 0 ≤ ρ) (hrρ : 1 / 4 + ρ + r ≤ 1) :
    superimposedNegProbMeasure d hd g hg m u z r hr ρ (Metric.closedBall 0 1)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.mpr (slabUnionSet_subset_closedBall_one hz hρ hrρ))
    (superimposedNegProbMeasure_compl_slabUnionSet_eq_zero d hd g hg m u z r hr ρ)

/-- Support inclusion $\mathrm{supp}(\mu_\varepsilon) \subseteq B_1(0)$. -/
theorem support_superimposedPosProbMeasure_subset_closedBall_one {d : ℕ} (hd : 2 ≤ d) (g : ℝ → ℝ)
    (hg : IsMomentWeight d g) {m : ℕ} {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {z : Fin m → EuclideanSpace ℝ (Fin d)}
    (hz : ∀ j : Fin m, z j ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 4))
    {r : ℝ} (hr : 0 < r) {ρ : ℝ} (hρ : 0 ≤ ρ) (hrρ : 1 / 4 + ρ + r ≤ 1) :
    (superimposedPosProbMeasure d hd g hg m u z r hr ρ).support ⊆ Metric.closedBall 0 1 :=
  Measure.support_subset_of_isClosed Metric.isClosed_closedBall
    (ae_iff.mpr (superimposedPosProbMeasure_compl_closedBall_one_eq_zero hd g hg hz hr hρ hrρ))

/-- Support inclusion $\mathrm{supp}(\nu_\varepsilon) \subseteq B_1(0)$. -/
theorem support_superimposedNegProbMeasure_subset_closedBall_one {d : ℕ} (hd : 2 ≤ d) (g : ℝ → ℝ)
    (hg : IsMomentWeight d g) {m : ℕ} {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {z : Fin m → EuclideanSpace ℝ (Fin d)}
    (hz : ∀ j : Fin m, z j ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 4))
    {r : ℝ} (hr : 0 < r) {ρ : ℝ} (hρ : 0 ≤ ρ) (hrρ : 1 / 4 + ρ + r ≤ 1) :
    (superimposedNegProbMeasure d hd g hg m u z r hr ρ).support ⊆ Metric.closedBall 0 1 :=
  Measure.support_subset_of_isClosed Metric.isClosed_closedBall
    (ae_iff.mpr (superimposedNegProbMeasure_compl_closedBall_one_eq_zero hd g hg hz hr hρ hrρ))

end SuperimposedMeasure

/-! ### 3. Wasserstein lower bound, max-sliced upper bound, and scale separation -/

section ScaleSeparation

private lemma signedMeasure_map_sum {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Finset ι) (σ : ι → SignedMeasure X) {φ : X → Y} (hφ : Measurable φ) :
    ((∑ i ∈ s, σ i).map φ : SignedMeasure Y) = ∑ i ∈ s, ((σ i).map φ : SignedMeasure Y) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext A hA; simp
  | insert a t hat ih =>
    ext A hA; rw [Finset.sum_insert hat, Finset.sum_insert hat, VectorMeasure.map_apply _ hφ hA,
      add_apply, add_apply, VectorMeasure.map_apply _ hφ hA, ← ih,
      VectorMeasure.map_apply _ hφ hA]

private lemma totalVariation_map_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (σ : SignedMeasure X) {φ : X → Y} (hφ : Measurable φ) :
    SignedMeasure.totalVariation (σ.map φ) ≤ σ.totalVariation.map φ := by
  have hmap_meas : ∀ (μ : Measure X) [IsFiniteMeasure μ],
      (μ.toSignedMeasure.map φ : SignedMeasure Y) = (μ.map φ).toSignedMeasure := fun μ _ ↦ by
    ext A hA
    rw [VectorMeasure.map_apply _ hφ hA, Measure.toSignedMeasure_apply_measurable (hφ hA),
      Measure.toSignedMeasure_apply_measurable hA, Measure.real, Measure.real,
      Measure.map_apply hφ hA]
  have hdecomp : (σ.map φ : SignedMeasure Y) =
      (σ.toJordanDecomposition.posPart.map φ).toSignedMeasure -
        (σ.toJordanDecomposition.negPart.map φ).toSignedMeasure := by
    conv_lhs => rw [← σ.toSignedMeasure_toJordanDecomposition]
    change ((σ.toJordanDecomposition.posPart.toSignedMeasure -
      σ.toJordanDecomposition.negPart.toSignedMeasure).map φ : SignedMeasure Y) = _
    have hsub : ∀ (v₁ v₂ : SignedMeasure X),
        ((v₁ - v₂).map φ : SignedMeasure Y) = v₁.map φ - v₂.map φ := fun v₁ v₂ ↦ by
      ext A hA; simp [VectorMeasure.map_apply _ hφ hA]
    rw [hsub, hmap_meas, hmap_meas]
  rw [hdecomp, SignedMeasure.totalVariation, Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  refine (add_le_add Measure.sub_le Measure.sub_le).trans_eq ?_
  rw [← Measure.map_add _ _ hφ]; rfl

private lemma toSignedMeasure_sub_map_eq_smul_map
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {σ : SignedMeasure X} {M : ℝ≥0∞}
    {μ ν : Measure X} (hμ : μ = M⁻¹ • σ.toJordanDecomposition.posPart)
    (hν : ν = M⁻¹ • σ.toJordanDecomposition.negPart) {φ : X → Y} (hφ : Measurable φ)
    [IsFiniteMeasure (μ.map φ)] [IsFiniteMeasure (ν.map φ)] :
    ((μ.map φ).toSignedMeasure - (ν.map φ).toSignedMeasure : SignedMeasure Y) =
      M.toReal⁻¹ • (σ.map φ : SignedMeasure Y) := by
  ext A hA; rw [_root_.sub_apply, Measure.toSignedMeasure_apply_measurable hA,
    Measure.toSignedMeasure_apply_measurable hA, measureReal_def, measureReal_def,
    Measure.map_apply hφ hA, Measure.map_apply hφ hA, hμ, hν, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← mul_sub, smul_apply, VectorMeasure.map_apply _ hφ hA, smul_eq_mul, ← measureReal_def,
    ← measureReal_def, ← σ.apply_eq_posPart_real_sub_negPart_real (hφ hA)]

private lemma exists_shell_index {a : ℕ → ℝ} {x : ℝ} {L : ℕ} (h0 : a 0 < x) (hL : x ≤ a L) :
    ∃ ℓ < L, a ℓ < x ∧ x ≤ a (ℓ + 1) := by
  induction L with
  | zero => linarith
  | succ n ih =>
    by_cases hle : x ≤ a n
    · obtain ⟨ℓ, hℓ, h1, h2⟩ := ih hle; exact ⟨ℓ, Nat.lt_succ_of_lt hℓ, h1, h2⟩
    · exact ⟨n, Nat.lt_succ_self n, lt_of_not_ge hle, hL⟩

private lemma integrable_diskMeasure_setIntegral_Icc {d : ℕ} (hd : 2 ≤ d)
    (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (z : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) {H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hH : Continuous (Function.uncurry H)) :
    Integrable (fun x ↦ ∫ s in Set.Icc (-1 : ℝ) 1, H x s) (diskMeasure d hd u z r hr) := by
  have hcont : Continuous (fun x ↦ ∫ s in Set.Icc (-1 : ℝ) 1, H x s) := by
    have heq : (fun x ↦ ∫ s in Set.Icc (-1 : ℝ) 1, H x s) =
        fun x ↦ ∫ s in (-1 : ℝ)..1, H x s := by
      ext x; rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
    rw [heq]; exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop) (-1) 1
  obtain ⟨B, hB⟩ := (isCompact_diskSet d u z r).exists_bound_of_continuousOn hcont.continuousOn
  have hae : ∀ᵐ x ∂diskMeasure d hd u z r hr, x ∈ diskSet d u z r :=
    ae_iff.mpr (diskMeasure_compl_diskSet_eq_zero d hd u z r hr)
  exact Integrable.of_bound hcont.aestronglyMeasurable (max B 0)
    (hae.mono fun x hx ↦ (hB x hx).trans (le_max_left _ _))

/-- **Kantorovich–Rubinstein lower bound for the superimposed probability pair:** testing against
`diskUnionDist d m u z r` yields $W_1(\mu_\varepsilon, \nu_\varepsilon) \ge C_g^{-1}(c_g \rho -
\mathcal{D}_{\mathcal{Z}})$. -/
theorem le_wassersteinEDist_superimposedProbMeasure
    {d : ℕ} (hd : 2 ≤ d) (g : ℝ → ℝ) (hg : IsMomentWeight d g) {m : ℕ} (hm : 1 ≤ m)
    {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : ∀ i j : Fin m, i ≠ j → u i ≠ u j ∧ u i ≠ -u j)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) {ρ : ℝ} (hρ : 0 < ρ) :
    ENNReal.ofReal ((1 + ∫ s in Set.Icc (-1 : ℝ) 1, |g s|)⁻¹ *
        ((∫ s in Set.Icc (-1 : ℝ) 1, |s| * g s) * ρ - shiftDiscrepancy d hd g m u z r hr ρ)) ≤
      TauCeti.wassersteinEDist 1 (superimposedPosProbMeasure d hd g hg m u z r hr ρ)
        (superimposedNegProbMeasure d hd g hg m u z r hr ρ) := by
  let σ := superimposedSignedMeasure d hd g hg m u z r hr ρ
  obtain ⟨hpos_mom, hneg_mom⟩ := (hasFiniteMoment_totalVariation_iff 1 σ).mp
    (hasFiniteMoment_totalVariation_superimposedSignedMeasure 1 d hd g hg m u z r hr ρ)
  have hM0 : σ.toJordanDecomposition.posPart Set.univ ≠ 0 := by
    rw [← superimposedMass_def]; exact superimposedMass_ne_zero hd g hg hm hu z r hr hρ.ne'
  rw [superimposedPosProbMeasure_def, superimposedNegProbMeasure_def, superimposedMass_def,
    wassersteinEDist_one_inv_smul_posPart_negPart
      (superimposedSignedMeasure_univ d hd g hg m u z r hr ρ) hM0 hpos_mom hneg_mom]
  let C_g : ℝ := 1 + ∫ s in Set.Icc (-1 : ℝ) 1, |g s|
  have hL1_nonneg : 0 ≤ ∫ s in Set.Icc (-1 : ℝ) 1, |g s| :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _
  have hCg_pos : 0 < C_g := by dsimp [C_g]; linarith
  have hM_inv : ENNReal.ofReal C_g⁻¹ ≤ (σ.toJordanDecomposition.posPart Set.univ)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hCg_pos, ← superimposedMass_def]
    exact ENNReal.inv_le_inv.mpr (superimposedMass_le d hd g hg m u z r hr ρ)
  let Φ := diskUnionDist d m u z r
  have hΦ_lip : LipschitzWith 1 Φ := lipschitzWith_diskUnionDist d m u z r
  have hΦ_kr : ENNReal.ofReal (∫ x, Φ x ∂σ.toJordanDecomposition.posPart -
      ∫ x, Φ x ∂σ.toJordanDecomposition.negPart) ≤ krNorm σ := le_krNorm σ hΦ_lip
  have hg_cont : Continuous g := hg.continuous
  have hΦ_cont : Continuous Φ := continuous_diskUnionDist d m u z r
  let cg : ℝ := ∫ s in Set.Icc (-1 : ℝ) 1, |s| * g s
  have hsum_int : ∫ x, Φ x ∂σ.toJordanDecomposition.posPart -
      ∫ x, Φ x ∂σ.toJordanDecomposition.negPart =
      (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ x, (∫ s in Set.Icc (-1 : ℝ) 1,
        g s * (Φ (x + (s * ρ) • (u i : EuclideanSpace ℝ (Fin d))) - Φ x))
        ∂diskMeasure d hd (u i) (z i) r hr := by
    dsimp only [σ]
    rw [superimposedSignedMeasure_def,
      integral_posPart_sub_negPart_real_smul (inv_nonneg.mpr (Nat.cast_nonneg m)),
      integral_posPart_sub_negPart_sum Finset.univ _
        (fun i _ ↦ hasFiniteMoment_totalVariation_diskPerturbedSignedMeasure_sub
          1 d hd g hg (u i) (z i) r hr ρ) hΦ_lip]
    exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦
      integral_posPart_sub_negPart_diskPerturbedSignedMeasure_sub
        d hd g hg (u i) (z i) r hr ρ hΦ_lip)
  have hterm_ge : ∀ i : Fin m,
      cg * ρ - ∫ x, (∫ s in Set.Icc (-1 : ℝ) 1,
          |g s| * |Φ (x + (s * ρ) • (u i : EuclideanSpace ℝ (Fin d))) - ρ * (|s|)|)
        ∂diskMeasure d hd (u i) (z i) r hr ≤
      ∫ x, (∫ s in Set.Icc (-1 : ℝ) 1,
          g s * (Φ (x + (s * ρ) • (u i : EuclideanSpace ℝ (Fin d))) - Φ x))
        ∂diskMeasure d hd (u i) (z i) r hr := fun i ↦ by
    let F₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∫ s in Set.Icc (-1 : ℝ) 1,
      |g s| * |Φ (x + (s * ρ) • (u i : EuclideanSpace ℝ (Fin d))) - ρ * (|s|)|
    let F₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∫ s in Set.Icc (-1 : ℝ) 1,
      g s * (Φ (x + (s * ρ) • (u i : EuclideanSpace ℝ (Fin d))) - Φ x)
    have hF₁_int := integrable_diskMeasure_setIntegral_Icc hd (u i) (z i) hr
      (H := fun x s ↦ |g s| * |Φ (x + (s * ρ) • (u i : EuclideanSpace ℝ (Fin d))) - ρ * (|s|)|)
      (by fun_prop)
    have hF₂_int := integrable_diskMeasure_setIntegral_Icc hd (u i) (z i) hr
      (H := fun x s ↦ g s * (Φ (x + (s * ρ) • (u i : EuclideanSpace ℝ (Fin d))) - Φ x))
      (by fun_prop)
    have hae_disk : ∀ᵐ x ∂diskMeasure d hd (u i) (z i) r hr, x ∈ diskSet d (u i) (z i) r :=
      ae_iff.mpr (diskMeasure_compl_diskSet_eq_zero d hd (u i) (z i) r hr)
    have hpt : ∀ x ∈ diskSet d (u i) (z i) r, cg * ρ - F₁ x ≤ F₂ x := fun x hx ↦ by
      have hΦx : Φ x = 0 := diskUnionDist_eq_zero_of_mem_diskSet hx
      let δ : ℝ → ℝ := fun s ↦ Φ (x + (s * ρ) • (u i : EuclideanSpace ℝ (Fin d))) - ρ * (|s|)
      have hδ_cont : Continuous δ := by dsimp [δ]; fun_prop
      have hsplit : F₂ x = cg * ρ + ∫ s in Set.Icc (-1 : ℝ) 1, g s * δ s := by
        dsimp [F₂]
        have hrew : (fun s ↦ g s * (Φ (x + (s * ρ) • (u i : EuclideanSpace ℝ (Fin d))) - Φ x)) =
            fun s ↦ |s| * g s * ρ + g s * δ s := by ext s; rw [hΦx]; dsimp [δ]; ring
        rw [hrew, integral_add (Continuous.integrableOn_Icc (by fun_prop))
          (Continuous.integrableOn_Icc (by fun_prop)), integral_mul_const]
      have habs_le : |∫ s in Set.Icc (-1 : ℝ) 1, g s * δ s| ≤ F₁ x :=
        (Real.norm_eq_abs _).symm.le.trans ((norm_integral_le_integral_norm _).trans_eq
          (setIntegral_congr_ae measurableSet_Icc (Filter.Eventually.of_forall fun s _ ↦ by
            simp only [Real.norm_eq_abs, abs_mul, δ])))
      linarith [neg_abs_le (∫ s in Set.Icc (-1 : ℝ) 1, g s * δ s)]
    let _ := isProbabilityMeasure_diskMeasure d hd (u i) (z i) r hr
    have hint_le := integral_mono_ae ((integrable_const (cg * ρ)).sub hF₁_int) hF₂_int
      (hae_disk.mono hpt)
    rwa [Pi.sub_def, integral_sub (integrable_const _) hF₁_int, integral_const, Measure.real,
      measure_univ, ENNReal.toReal_one, one_smul] at hint_le
  have havg_ge : cg * ρ - shiftDiscrepancy d hd g m u z r hr ρ ≤
      ∫ x, Φ x ∂σ.toJordanDecomposition.posPart -
        ∫ x, Φ x ∂σ.toJordanDecomposition.negPart := by
    rw [hsum_int, shiftDiscrepancy_def]
    have hconst_avg : (m : ℝ)⁻¹ * ∑ _i : Fin m, (cg * ρ) = cg * ρ := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'), one_mul]
    rw [← hconst_avg, ← mul_sub, ← Finset.sum_sub_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_ge i)
      (inv_nonneg.mpr (Nat.cast_nonneg m))
  refine (?_ : _ ≤ ENNReal.ofReal C_g⁻¹ *
      ENNReal.ofReal (cg * ρ - shiftDiscrepancy d hd g m u z r hr ρ)).trans
    (mul_le_mul' hM_inv ((ENNReal.ofReal_le_ofReal havg_ge).trans hΦ_kr))
  by_cases hpos_diff : 0 ≤ cg * ρ - shiftDiscrepancy d hd g m u z r hr ρ
  · rw [ENNReal.ofReal_mul (inv_nonneg.mpr hCg_pos.le)]
  · rw [ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos
      (inv_nonneg.mpr hCg_pos.le) (le_of_not_ge hpos_diff))]; exact zero_le

/-- **Max-sliced $1$-Wasserstein upper bound via dyadic shell counting:** for projectively
distinct directions $u_1, \dots, u_m$ satisfying $|\{i : \sqrt{1 - \langle u_i, \theta \rangle^2}
\le R\}| \le (\tilde c R / \varepsilon)^{d - 1}$ for $R \ge \varepsilon$ and $\rho = r
\varepsilon$, $\widetilde{W}_{1, 1}(\mu_\varepsilon, \nu_\varepsilon) \le C r \varepsilon / m$. -/
theorem maxSlicedWassersteinEDist_superimposedProbMeasure_le
    (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ) (hg : IsMomentWeight d g) {ctilde : ℝ} (hct : 0 < ctilde) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m →
      ∀ {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1},
        (∀ i j : Fin m, i ≠ j → u i ≠ u j ∧ u i ≠ -u j) → ∀ {ε : ℝ}, 0 < ε →
          (∀ (θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {R : ℝ}, ε ≤ R →
            ((Finset.univ.filter fun i : Fin m ↦
              Real.sqrt (1 - ⟪(u i : EuclideanSpace ℝ (Fin d)),
                (θ : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2) ≤ R).card : ℝ) ≤
              (ctilde * R / ε) ^ (d - 1)) →
          ∀ (z : Fin m → EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r),
            MeasureTheory.maxSlicedWassersteinEDist 1
              (superimposedPosProbMeasure d hd g hg m u z r hr (r * ε))
              (superimposedNegProbMeasure d hd g hg m u z r hr (r * ε)) ≤
              ENNReal.ofReal ((m : ℝ)⁻¹ * C * (r * ε)) := by
  obtain ⟨C_proj, hCp_pos, hproj⟩ :=
    exists_krNorm_map_euclideanSliceMap_diskPerturbedSignedMeasure_sub_le_ofReal d hd g hg
  let C : ℝ := 3 * C_proj * (2 * ctilde) ^ (d - 1)
  refine ⟨C, by positivity, fun {m} hm {u} hu {ε} hε hloc z {r} hr ↦ ?_⟩
  have hρ : 0 < r * ε := mul_pos hr hε
  let μ := superimposedPosProbMeasure d hd g hg m u z r hr (r * ε)
  let ν := superimposedNegProbMeasure d hd g hg m u z r hr (r * ε)
  let _ := isProbabilityMeasure_superimposedPosProbMeasure hd g hg hm hu z r hr hρ.ne'
  let _ := isProbabilityMeasure_superimposedNegProbMeasure hd g hg hm hu z r hr hρ.ne'
  have hμ_mom := hasFiniteMoment_superimposedPosProbMeasure 1 hd g hg hm hu z r hr hρ.ne'
  have hν_mom := hasFiniteMoment_superimposedNegProbMeasure 1 hd g hg hm hu z r hr hρ.ne'
  rw [maxSlicedWassersteinEDist_eq_iSup_sphere]
  refine iSup_le fun θ ↦ ?_
  have hm_slice := measurable_euclideanSliceMap d θ
  have hlip_slice := lipschitzWith_euclideanSliceMap d θ
  let _ : IsProbabilityMeasure (μ.map (euclideanSliceMap d θ)) :=
    (Measure.isProbabilityMeasure_map_iff hm_slice.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure (ν.map (euclideanSliceMap d θ)) :=
    (Measure.isProbabilityMeasure_map_iff hm_slice.aemeasurable).2 inferInstance
  have hμ_map_mom := hμ_mom.map (fun _ ↦ measurable_edist_right) hm_slice hlip_slice
  have hν_map_mom := hν_mom.map (fun _ ↦ measurable_edist_right) hm_slice hlip_slice
  rw [← krNorm_toSignedMeasure_sub_eq_wassersteinEDist_one
    (by rw [measure_univ, measure_univ]) hμ_map_mom hν_map_mom]
  let σ := superimposedSignedMeasure d hd g hg m u z r hr (r * ε)
  let M := superimposedMass d hd g hg m u z r hr (r * ε)
  have hM_real_ge : 1 ≤ M.toReal := by
    simpa using ENNReal.toReal_mono (superimposedMass_ne_top d hd g hg m u z r hr (r * ε))
      (one_le_superimposedMass hd g hg hm hu z r hr hρ.ne')
  have hM_inv_le : ENNReal.ofReal M.toReal⁻¹ ≤ 1 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ hM_real_ge)
  have hmap_diff : ((μ.map (euclideanSliceMap d θ)).toSignedMeasure -
      (ν.map (euclideanSliceMap d θ)).toSignedMeasure : SignedMeasure ℝ) =
      M.toReal⁻¹ • (σ.map (euclideanSliceMap d θ) : SignedMeasure ℝ) :=
    toSignedMeasure_sub_map_eq_smul_map
      (superimposedPosProbMeasure_def d hd g hg m u z r hr (r * ε))
      (superimposedNegProbMeasure_def d hd g hg m u z r hr (r * ε)) hm_slice
  let σ_i : Fin m → SignedMeasure (EuclideanSpace ℝ (Fin d)) := fun i ↦
    diskPerturbedSignedMeasure d hd g hg (u i) (z i) r hr (r * ε) -
      (diskMeasure d hd (u i) (z i) r hr).toSignedMeasure
  have hσ_map : (σ.map (euclideanSliceMap d θ) : SignedMeasure ℝ) =
      (m : ℝ)⁻¹ • ∑ i : Fin m, ((σ_i i).map (euclideanSliceMap d θ) : SignedMeasure ℝ) := by
    dsimp only [σ]
    rw [superimposedSignedMeasure_def, VectorMeasure.map_smul, signedMeasure_map_sum _ _ hm_slice]
  have hσi_map_mom : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      TauCeti.HasFiniteMoment 1
        (SignedMeasure.totalVariation ((σ_i i).map (euclideanSliceMap d θ))) := fun i _ ↦ by
    have htv_mom := (hasFiniteMoment_totalVariation_diskPerturbedSignedMeasure_sub
      1 d hd g hg (u i) (z i) r hr (r * ε)).map
      (fun _ ↦ measurable_edist_right) hm_slice hlip_slice
    obtain ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.mp htv_mom
    exact TauCeti.hasFiniteMoment_def.mpr
      ⟨x₀, hx₀.mono_measure (totalVariation_map_le _ hm_slice)⟩
  rw [hmap_diff, krNorm_smul (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  refine (mul_le_mul' hM_inv_le le_rfl).trans ?_
  rw [one_mul, hσ_map, krNorm_smul (inv_nonneg.mpr (Nat.cast_nonneg m))]
  refine (mul_le_mul_right (krNorm_sum_le Finset.univ _ hσi_map_mom) _).trans ?_
  let β_fn : Fin m → ℝ := fun i ↦
    Real.sqrt (1 - ⟪(u i : EuclideanSpace ℝ (Fin d)), (θ : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2)
  let w : Fin m → ℝ := fun i ↦
    if β_fn i = 0 then ε else min ε (ε ^ (d + 2) / β_fn i ^ (d + 1))
  have hw_nonneg : ∀ i : Fin m, 0 ≤ w i := fun i ↦ by
    dsimp [w]; split_ifs
    · exact hε.le
    · exact le_min hε.le (div_nonneg (pow_nonneg hε.le _) (pow_nonneg (Real.sqrt_nonneg _) _))
  have hsum_proj : ∑ i : Fin m, krNorm (((σ_i i).map (euclideanSliceMap d θ) : SignedMeasure ℝ)) ≤
      ENNReal.ofReal (C_proj * r * ∑ i : Fin m, w i) := by
    calc ∑ i : Fin m, krNorm (((σ_i i).map (euclideanSliceMap d θ) : SignedMeasure ℝ))
        ≤ ∑ i : Fin m, ENNReal.ofReal (C_proj * r * w i) :=
          Finset.sum_le_sum fun i _ ↦ hproj θ (u i) (z i) r hr ε hε
      _ = ENNReal.ofReal (C_proj * r * ∑ i : Fin m, w i) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (by positivity) (hw_nonneg i),
            ← Finset.mul_sum]
  let L : ℕ := ⌈1 / ε⌉₊
  have h1_le_pow : 1 ≤ (2 : ℝ) ^ L * ε := by
    have hpow_ge : (L : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
    calc (1 : ℝ) = (1 / ε) * ε := by field_simp [hε.ne']
      _ ≤ (L : ℝ) * ε := mul_le_mul_of_nonneg_right (Nat.le_ceil (1 / ε)) hε.le
      _ ≤ (2 : ℝ) ^ L * ε := mul_le_mul_of_nonneg_right hpow_ge hε.le
  let S₀ : Finset (Fin m) := Finset.univ.filter fun i ↦ β_fn i ≤ ε
  let S_shell : ℕ → Finset (Fin m) := fun ℓ ↦
    Finset.univ.filter fun i ↦ (2 : ℝ) ^ ℓ * ε < β_fn i ∧ β_fn i ≤ (2 : ℝ) ^ (ℓ + 1) * ε
  let q_decay : ℝ := ((2 : ℝ) ^ (d + 1))⁻¹
  have hpt_shell : ∀ i : Fin m,
      w i ≤ (if i ∈ S₀ then ε else 0) +
        ∑ ℓ ∈ Finset.range L, if i ∈ S_shell ℓ then q_decay ^ ℓ * ε else 0 := fun i ↦ by
    have hshell_nonneg : ∀ ℓ ∈ Finset.range L,
        (0 : ℝ) ≤ if i ∈ S_shell ℓ then q_decay ^ ℓ * ε else 0 := fun ℓ _ ↦ by
      split_ifs <;> positivity
    by_cases hi0 : β_fn i ≤ ε
    · have himem : i ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩
      have hwi_le : w i ≤ ε := by dsimp [w]; split_ifs <;> simp
      simp only [himem, ↓reduceIte]
      exact (by linarith : w i ≤ ε + 0).trans
        (add_le_add le_rfl (Finset.sum_nonneg hshell_nonneg))
    · push Not at hi0
      have hβ_le_one : β_fn i ≤ 1 := Real.sqrt_le_one.mpr
        (by nlinarith [sq_nonneg ⟪(u i : EuclideanSpace ℝ (Fin d)),
          (θ : EuclideanSpace ℝ (Fin d))⟫_ℝ])
      obtain ⟨ℓ₀, hℓ₀_lt, hlo, hhi⟩ := exists_shell_index
        (a := fun ℓ ↦ (2 : ℝ) ^ ℓ * ε) (by simpa using hi0) (hβ_le_one.trans h1_le_pow)
      have hmem_shell : i ∈ S_shell ℓ₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlo, hhi⟩
      have hβ_pos : 0 < β_fn i := hε.trans hi0
      have hwi_le : w i ≤ q_decay ^ ℓ₀ * ε := by
        dsimp [w]; simp only [hβ_pos.ne', ↓reduceIte]
        refine (min_le_right _ _).trans ?_
        have hpow_lt : ((2 : ℝ) ^ ℓ₀ * ε) ^ (d + 1) ≤ β_fn i ^ (d + 1) :=
          pow_le_pow_left₀ (by positivity) hlo.le (d + 1)
        calc ε ^ (d + 2) / β_fn i ^ (d + 1)
            ≤ ε ^ (d + 2) / ((2 : ℝ) ^ ℓ₀ * ε) ^ (d + 1) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_lt
          _ = q_decay ^ ℓ₀ * ε := by
              dsimp [q_decay]; rw [mul_pow, pow_succ ε (d + 1), ← pow_mul, mul_comm ℓ₀ (d + 1),
                pow_mul, inv_pow]; field_simp [hε.ne']
      calc w i ≤ 0 + (if i ∈ S_shell ℓ₀ then q_decay ^ ℓ₀ * ε else 0) := by
            rw [zero_add]; simp only [hmem_shell, ↓reduceIte]; exact hwi_le
        _ ≤ (if i ∈ S₀ then ε else 0) +
              ∑ ℓ ∈ Finset.range L, if i ∈ S_shell ℓ then q_decay ^ ℓ * ε else 0 :=
            add_le_add (by split_ifs <;> positivity)
              (Finset.single_le_sum hshell_nonneg (Finset.mem_range.mpr hℓ₀_lt))
  have hboole : ∀ (T : Finset (Fin m)) (c : ℝ),
      (∑ i : Fin m, if i ∈ T then c else 0) = (T.card : ℝ) * c := fun T c ↦ by
    rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ T) = T by ext; simp,
      Finset.sum_const, nsmul_eq_mul]
  have hsum_w : ∑ i : Fin m, w i ≤ (3 * (2 * ctilde) ^ (d - 1)) * ε := by
    have h1 : ∑ i : Fin m, w i ≤ (S₀.card : ℝ) * ε +
        ∑ ℓ ∈ Finset.range L, ((S_shell ℓ).card : ℝ) * (q_decay ^ ℓ * ε) := by
      refine (Finset.sum_le_sum fun i _ ↦ hpt_shell i).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.range L),
        hboole S₀ ε]
      exact congr_arg _ (Finset.sum_congr rfl fun ℓ _ ↦ hboole (S_shell ℓ) (q_decay ^ ℓ * ε))
    have hS0_le : (S₀.card : ℝ) ≤ (2 * ctilde) ^ (d - 1) := by
      refine (hloc θ le_rfl).trans ?_
      rw [mul_div_cancel_right₀ ctilde hε.ne']
      exact pow_le_pow_left₀ hct.le (by linarith) (d - 1)
    have hshell_term : ∀ ℓ ∈ Finset.range L, ((S_shell ℓ).card : ℝ) * (q_decay ^ ℓ * ε) ≤
        (2 * ctilde) ^ (d - 1) * (1 / 4 : ℝ) ^ ℓ * ε := fun ℓ _ ↦ by
      have hR_ge : ε ≤ (2 : ℝ) ^ (ℓ + 1) * ε :=
        le_mul_of_one_le_left hε.le (one_le_pow₀ (by norm_num))
      have hsub_filter : S_shell ℓ ⊆
          Finset.univ.filter (fun i : Fin m ↦ β_fn i ≤ (2 : ℝ) ^ (ℓ + 1) * ε) := fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.2⟩
      have hcard_shell : ((S_shell ℓ).card : ℝ) ≤
          (2 * ctilde) ^ (d - 1) * ((2 : ℝ) ^ (d - 1)) ^ ℓ :=
        (Nat.cast_le.mpr (Finset.card_le_card hsub_filter)).trans ((hloc θ hR_ge).trans_eq (by
          rw [← mul_assoc, mul_div_cancel_right₀ _ hε.ne', pow_succ (2 : ℝ) ℓ,
            show ctilde * ((2 : ℝ) ^ ℓ * 2) = (2 * ctilde) * (2 : ℝ) ^ ℓ by ring,
            mul_pow, ← pow_mul, mul_comm ℓ (d - 1), pow_mul]))
      have hratio : (2 : ℝ) ^ (d - 1) * q_decay = 1 / 4 := by
        dsimp [q_decay]; rw [show d + 1 = (d - 1) + 2 by omega, pow_add]; field_simp; norm_num
      exact (mul_le_mul_of_nonneg_right hcard_shell (by positivity)).trans_eq
        (by rw [← hratio, mul_pow]; ring)
    have hgeom : ∑ ℓ ∈ Finset.range L, (1 / 4 : ℝ) ^ ℓ ≤ 4 / 3 := by
      rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
      have hrew : ((1 / 4 : ℝ) ^ L - 1) / (1 / 4 - 1) = 4 / 3 - (4 / 3) * (1 / 4 : ℝ) ^ L := by
        ring
      linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ L by positivity]
    calc ∑ i : Fin m, w i
        ≤ (2 * ctilde) ^ (d - 1) * ε * (1 + ∑ ℓ ∈ Finset.range L, (1 / 4 : ℝ) ^ ℓ) :=
          (h1.trans (add_le_add (mul_le_mul_of_nonneg_right hS0_le hε.le)
            (Finset.sum_le_sum hshell_term))).trans_eq
            (by simp_rw [mul_assoc ((2 * ctilde) ^ (d - 1)), ← Finset.mul_sum, ← Finset.sum_mul]
                ring)
      _ ≤ (3 * (2 * ctilde) ^ (d - 1)) * ε := by
          have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 + ∑ ℓ ∈ Finset.range L,
            (1 / 4 : ℝ) ^ ℓ ≤ 1 + 4 / 3) (show 0 ≤ (2 * ctilde) ^ (d - 1) * ε by positivity)
          linarith [show 0 ≤ (2 * ctilde) ^ (d - 1) * ε by positivity]
  refine (mul_le_mul_right hsum_proj _).trans ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg m))]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum_w (by positivity))
    (inv_nonneg.mpr (Nat.cast_nonneg m))).trans_eq (by dsimp [C]; ring))

/-- **Scale-separated adversarial pair on the unit ball:** for every $d \ge 2$, there exist
$\varepsilon_0 > 0$, $\kappa > 0$, and $\kappa' > 0$ such that for every $0 < \varepsilon <
\varepsilon_0$, there exist probability measures $\mu, \nu \in \mathcal{P}(B_1(0))$ with
$W_1(\mu, \nu) \ge \kappa \varepsilon^{2 - 2 / d}$ and
$\widetilde{W}_{1, 1}(\mu, \nu) \le \kappa' \varepsilon^{(d + 1) - 2 / d}$. -/
theorem exists_scale_separated_measures_closedBall_one {d : ℕ} (hd : 2 ≤ d) :
    ∃ ε₀ > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ κ' > (0 : ℝ),
      ∀ ⦃ε : ℝ⦄, 0 < ε → ε < ε₀ →
        ∃ μ ν : Measure (EuclideanSpace ℝ (Fin d)),
          IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
          μ (Metric.closedBall 0 1)ᶜ = 0 ∧ ν (Metric.closedBall 0 1)ᶜ = 0 ∧
          μ.support ⊆ Metric.closedBall 0 1 ∧ ν.support ⊆ Metric.closedBall 0 1 ∧
          ENNReal.ofReal (κ * ε ^ (2 - 2 / (d : ℝ))) ≤ TauCeti.wassersteinEDist 1 μ ν ∧
          MeasureTheory.maxSlicedWassersteinEDist 1 μ ν ≤
            ENNReal.ofReal (κ' * ε ^ ((d : ℝ) + 1 - 2 / (d : ℝ))) := by
  obtain ⟨g, hg⟩ := exists_isMomentWeight d
  obtain ⟨C_shift, hCsh_pos, hshift⟩ := exists_shifts_shiftDiscrepancy_le d hd g hg
  obtain ⟨C_msw, hCmsw_pos, hmsw⟩ :=
    maxSlicedWassersteinEDist_superimposedProbMeasure_le d hd g hg (by norm_num : (0 : ℝ) < 12)
  let cg : ℝ := ∫ s in Set.Icc (-1 : ℝ) 1, |s| * g s
  have hcg_pos : 0 < cg := hg.integral_abs_mul_pos
  let C_g : ℝ := 1 + ∫ s in Set.Icc (-1 : ℝ) 1, |g s|
  have hL1_nonneg : 0 ≤ ∫ s in Set.Icc (-1 : ℝ) 1, |g s| :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _
  have hCg_pos : 0 < C_g := by dsimp [C_g]; linarith
  let D_const : ℝ := C_shift * (1 / 2 : ℝ) ^ (d - 1)
  have hD_pos : 0 < D_const := by positivity
  let a : ℝ := min (1 / 4) ((cg / (2 * D_const)) ^ (1 / (d : ℝ)))
  have ha_pos : 0 < a := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have ha_le_quarter : a ≤ 1 / 4 := min_le_left _ _
  have hd_ge_two : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have ha_pow_le : D_const * a ^ d ≤ cg / 2 := by
    have hpow : a ^ d ≤ cg / (2 * D_const) := by
      rw [← Real.rpow_natCast a d]
      calc a ^ (d : ℝ) ≤ ((cg / (2 * D_const)) ^ (1 / (d : ℝ))) ^ (d : ℝ) :=
            Real.rpow_le_rpow ha_pos.le (min_le_right _ _) hd_pos.le
        _ = cg / (2 * D_const) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd_pos.ne', Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left hpow hD_pos.le).trans_eq (by field_simp [hD_pos.ne'])
  let κ : ℝ := C_g⁻¹ * (a * cg / 2); let κ' : ℝ := (2 : ℝ) ^ d * C_msw * a
  refine ⟨1 / 4, by norm_num, κ, by positivity, κ', by positivity, fun {ε} hε hε_lt ↦ ?_⟩
  have hε_lt_one : ε < 1 := by linarith
  let X : ℝ := ((1 / 2 : ℝ) / ε) ^ (d - 1)
  have hbase_gt_two : 2 < (1 / 2 : ℝ) / ε := by rw [lt_div_iff₀ hε]; linarith
  have hX_ge_two : 2 ≤ X := (pow_one (2 : ℝ)).symm.le.trans
    ((pow_le_pow_right₀ (by norm_num) (by omega)).trans
      (pow_le_pow_left₀ (by norm_num) hbase_gt_two.le (d - 1)))
  have hex_pack : ∃ (m : ℕ), (m : ℝ) ≤ X ∧ X < (m : ℝ) + 1 ∧ 1 ≤ m ∧
      ∃ u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∀ i j : Fin m, i ≠ j → u i ≠ u j ∧ u i ≠ -u j) ∧
        (∀ (θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {R : ℝ}, ε ≤ R →
          ((Finset.univ.filter fun i : Fin m ↦
            Real.sqrt (1 - ⟪(u i : EuclideanSpace ℝ (Fin d)),
              (θ : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2) ≤ R).card : ℝ) ≤
            (12 * R / ε) ^ (d - 1)) := by
    obtain ⟨u, _, hu_np, hloc⟩ := exists_sphere_projDist_packing_explicit hd hε hε_lt_one
    exact ⟨⌊X⌋₊, Nat.floor_le (by positivity), Nat.lt_floor_add_one X,
      Nat.le_floor (by norm_num; linarith), u, hu_np, hloc⟩
  obtain ⟨m, hm_le, hm_lt, hm_ge_one, u, hu_nonpar, hloc⟩ := hex_pack
  have hm_ge_half : X / 2 ≤ (m : ℝ) := by linarith
  let r : ℝ := a * ε ^ (((d : ℝ) - 2) / (d : ℝ)); let ρ : ℝ := r * ε
  have hr_pos : 0 < r := mul_pos ha_pos (Real.rpow_pos_of_pos hε _)
  have hρ_pos : 0 < ρ := mul_pos hr_pos hε; have hρ_lt_r : ρ < r := by dsimp [ρ]; nlinarith
  have hr_le_quarter : r ≤ 1 / 4 := (mul_le_mul ha_le_quarter
    (Real.rpow_le_one hε.le hε_lt_one.le (div_nonneg (by linarith) hd_pos.le))
    (by positivity) (by norm_num)).trans_eq (mul_one _)
  have hrρ_ball : 1 / 4 + ρ + r ≤ 1 := by linarith
  obtain ⟨z, hz_ball, hz_disc⟩ := hshift m u hr_pos hρ_pos hρ_lt_r
  let μ := superimposedPosProbMeasure d hd g hg m u z r hr_pos ρ
  let ν := superimposedNegProbMeasure d hd g hg m u z r hr_pos ρ
  have hρ_eq : ρ = a * ε ^ (2 - 2 / (d : ℝ)) := by
    calc ρ = a * (ε ^ (((d : ℝ) - 2) / (d : ℝ)) * ε ^ (1 : ℝ)) := by
          dsimp [ρ, r]; rw [Real.rpow_one, mul_assoc]
      _ = a * ε ^ (2 - 2 / (d : ℝ)) := by
          rw [← Real.rpow_add hε]; congr 2; field_simp [hd_pos.ne']; ring
  have hd_sub_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hmρr_le : (m : ℝ) * ρ * r ^ (d - 1) ≤ (1 / 2 : ℝ) ^ (d - 1) * a ^ d := by
    have hX_eq : X = (1 / 2 : ℝ) ^ (d - 1) * ε ^ (-((d : ℝ) - 1)) := by
      dsimp [X]; rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast ε (d - 1),
        ← Real.rpow_neg hε.le, hd_sub_cast]
    have hr_pow : r ^ (d - 1) =
        a ^ (d - 1) * ε ^ ((((d : ℝ) - 2) / (d : ℝ)) * ((d : ℝ) - 1)) := by
      dsimp [r]; rw [mul_pow, ← Real.rpow_natCast (ε ^ (((d : ℝ) - 2) / (d : ℝ))) (d - 1),
        ← Real.rpow_mul hε.le, hd_sub_cast]
    calc (m : ℝ) * ρ * r ^ (d - 1) ≤ X * ρ * r ^ (d - 1) := by gcongr
      _ = (1 / 2 : ℝ) ^ (d - 1) * a ^ d *
            ε ^ (-((d : ℝ) - 1) + (2 - 2 / (d : ℝ)) +
              (((d : ℝ) - 2) / (d : ℝ)) * ((d : ℝ) - 1)) := by
            rw [hX_eq, hρ_eq, hr_pow]
            have had : a * a ^ (d - 1) = a ^ d := by
              rw [← pow_succ' a (d - 1), Nat.sub_add_cancel (by omega)]
            calc _ = (1 / 2 : ℝ) ^ (d - 1) * (a * a ^ (d - 1)) *
                  (ε ^ (-((d : ℝ) - 1)) * ε ^ (2 - 2 / (d : ℝ)) *
                    ε ^ ((((d : ℝ) - 2) / (d : ℝ)) * ((d : ℝ) - 1))) := by ring
              _ = _ := by rw [had, ← Real.rpow_add hε, ← Real.rpow_add hε]
      _ = (1 / 2 : ℝ) ^ (d - 1) * a ^ d := by
            rw [show -((d : ℝ) - 1) + (2 - 2 / (d : ℝ)) +
                (((d : ℝ) - 2) / (d : ℝ)) * ((d : ℝ) - 1) = 0 by field_simp [hd_pos.ne']; ring,
              Real.rpow_zero, mul_one]
  have hdisc_le : shiftDiscrepancy d hd g m u z r hr_pos ρ ≤ (cg / 2) * ρ :=
    ((by linarith [hz_disc] : shiftDiscrepancy d hd g m u z r hr_pos ρ ≤
      (C_shift * ((m : ℝ) * ρ * r ^ (d - 1))) * ρ).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmρr_le hCsh_pos.le)
        hρ_pos.le).trans_eq (by dsimp [D_const]; ring))).trans
      (mul_le_mul_of_nonneg_right ha_pow_le hρ_pos.le)
  have hW_lower : ENNReal.ofReal (κ * ε ^ (2 - 2 / (d : ℝ))) ≤
      TauCeti.wassersteinEDist 1 μ ν := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans
      (le_wassersteinEDist_superimposedProbMeasure hd g hg hm_ge_one hu_nonpar z hr_pos hρ_pos)
    exact (by rw [hρ_eq]; dsimp [κ]; ring :
      κ * ε ^ (2 - 2 / (d : ℝ)) = C_g⁻¹ * ((cg / 2) * ρ)).le.trans
      (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hCg_pos.le))
  have hMSW_upper : MeasureTheory.maxSlicedWassersteinEDist 1 μ ν ≤
      ENNReal.ofReal (κ' * ε ^ ((d : ℝ) + 1 - 2 / (d : ℝ))) := by
    refine (hmsw hm_ge_one hu_nonpar hε hloc z hr_pos).trans (ENNReal.ofReal_le_ofReal ?_)
    have hminv_le : (m : ℝ)⁻¹ ≤ (2 : ℝ) ^ d * ε ^ ((d : ℝ) - 1) := by
      refine (inv_anti₀ (by linarith) hm_ge_half).trans_eq ?_
      have h12 : (1 / 2 : ℝ) / ε = (2 * ε)⁻¹ := by field_simp [hε.ne']
      dsimp [X]; rw [h12, inv_pow, inv_div, div_inv_eq_mul, mul_pow, ← mul_assoc,
        show (2 : ℝ) * (2 : ℝ) ^ (d - 1) = (2 : ℝ) ^ d by
          conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ'],
        ← Real.rpow_natCast ε (d - 1), hd_sub_cast]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hminv_le hCmsw_pos.le)
      hρ_pos.le).trans_eq (by
        rw [hρ_eq]; dsimp [κ']
        calc ((2 : ℝ) ^ d * ε ^ ((d : ℝ) - 1)) * C_msw * (a * ε ^ (2 - 2 / (d : ℝ)))
            = ((2 : ℝ) ^ d * C_msw * a) * (ε ^ ((d : ℝ) - 1) * ε ^ (2 - 2 / (d : ℝ))) := by ring
          _ = ((2 : ℝ) ^ d * C_msw * a) * ε ^ ((d : ℝ) + 1 - 2 / (d : ℝ)) := by
              rw [← Real.rpow_add hε]; congr 2; ring)
  exact ⟨μ, ν,
    isProbabilityMeasure_superimposedPosProbMeasure hd g hg hm_ge_one hu_nonpar z r hr_pos
      hρ_pos.ne',
    isProbabilityMeasure_superimposedNegProbMeasure hd g hg hm_ge_one hu_nonpar z r hr_pos
      hρ_pos.ne',
    superimposedPosProbMeasure_compl_closedBall_one_eq_zero hd g hg hz_ball hr_pos hρ_pos.le
      hrρ_ball,
    superimposedNegProbMeasure_compl_closedBall_one_eq_zero hd g hg hz_ball hr_pos hρ_pos.le
      hrρ_ball,
    support_superimposedPosProbMeasure_subset_closedBall_one hd g hg hz_ball hr_pos hρ_pos.le
      hrρ_ball,
    support_superimposedNegProbMeasure_subset_closedBall_one hd g hg hz_ball hr_pos hρ_pos.le
      hrρ_ball, hW_lower, hMSW_upper⟩

private lemma wassersteinEDist_one_ne_top_of_compl_closedBall_eq_zero
    {d : ℕ} {R : ℝ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Metric.closedBall 0 R)ᶜ = 0) (hν : ν (Metric.closedBall 0 R)ᶜ = 0) :
    TauCeti.wassersteinEDist 1 μ ν ≠ ∞ :=
  (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 Metric.isBounded_closedBall
      (ae_iff.mpr hμ))).mp
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 Metric.isBounded_closedBall (ae_iff.mpr hν))

/-- Real-valued (`toReal`) form of `exists_scale_separated_measures_closedBall_one`. -/
theorem exists_scale_separated_measures_closedBall_one_toReal {d : ℕ} (hd : 2 ≤ d) :
    ∃ ε₀ > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ κ' > (0 : ℝ), ∀ ⦃ε : ℝ⦄, 0 < ε → ε < ε₀ →
      ∃ μ ν : Measure (EuclideanSpace ℝ (Fin d)),
        IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        μ (Metric.closedBall 0 1)ᶜ = 0 ∧ ν (Metric.closedBall 0 1)ᶜ = 0 ∧
        μ.support ⊆ Metric.closedBall 0 1 ∧ ν.support ⊆ Metric.closedBall 0 1 ∧
        κ * ε ^ (2 - 2 / (d : ℝ)) ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal ∧
        (MeasureTheory.maxSlicedWassersteinEDist 1 μ ν).toReal ≤
          κ' * ε ^ ((d : ℝ) + 1 - 2 / (d : ℝ)) := by
  obtain ⟨ε₀, hε₀, κ, hκ, κ', hκ', hpair⟩ := exists_scale_separated_measures_closedBall_one hd
  refine ⟨ε₀, hε₀, κ, hκ, κ', hκ', fun {ε} hε hε_lt ↦ ?_⟩
  obtain ⟨μ, ν, hμp, hνp, hμc, hνc, hμs, hνs, hW, hM⟩ := hpair hε hε_lt
  let _ := hμp; let _ := hνp
  have hlo := ENNReal.toReal_mono
    (wassersteinEDist_one_ne_top_of_compl_closedBall_eq_zero hμc hνc) hW
  rw [ENNReal.toReal_ofReal (mul_nonneg hκ.le (Real.rpow_nonneg hε.le _))] at hlo
  have hhi := ENNReal.toReal_mono ENNReal.ofReal_ne_top hM
  rw [ENNReal.toReal_ofReal (mul_nonneg hκ'.le (Real.rpow_nonneg hε.le _))] at hhi
  exact ⟨μ, ν, hμp, hνp, hμc, hνc, hμs, hνs, hlo, hhi⟩

end ScaleSeparation

/-! ### 4. Theorem 1.1: Sharpness of the Hölder exponent $\frac{2}{d + 2}$ -/

section MainTheorem

/-- **Sharp small-scale Hölder separation between full and max-sliced $1$-Wasserstein distances on
the unit ball:** for every $d \ge 2$, there exist $C_d > 0$ and $\varrho_d > 0$ such that for
every $\varrho \in (0, \varrho_d]$, there exist $\mu, \nu \in \mathcal{P}(B_1(0))$ satisfying
$W_1(\mu, \nu) \ge \varrho$ and $\widetilde{W}_{1, 1}(\mu, \nu) \le C_d \varrho^{1 + d / 2}$. -/
theorem exists_maxSliced_holder_lower_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_d > (0 : ℝ), ∃ ϱ_d > (0 : ℝ), ∀ ϱ ∈ Set.Ioc 0 ϱ_d,
      ∃ μ ν : Measure (EuclideanSpace ℝ (Fin d)),
        IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        μ (Metric.closedBall 0 1)ᶜ = 0 ∧ ν (Metric.closedBall 0 1)ᶜ = 0 ∧
        μ.support ⊆ Metric.closedBall 0 1 ∧ ν.support ⊆ Metric.closedBall 0 1 ∧
        ENNReal.ofReal ϱ ≤ TauCeti.wassersteinEDist 1 μ ν ∧
        MeasureTheory.maxSlicedWassersteinEDist 1 μ ν ≤
          ENNReal.ofReal (C_d * ϱ ^ (1 + (d : ℝ) / 2)) := by
  obtain ⟨ε₀, hε₀, κ, hκ, κ', hκ', hpair⟩ := exists_scale_separated_measures_closedBall_one hd
  let p_exp : ℝ := 2 - 2 / (d : ℝ)
  have hd_ge_two : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hp_pos : 0 < p_exp := by
    have hdiv_le : 2 / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr hd_ge_two
    dsimp [p_exp]; linarith
  let ϱ_d : ℝ := κ * (ε₀ / 2) ^ p_exp; let C_d : ℝ := κ' * (κ⁻¹) ^ (1 + (d : ℝ) / 2)
  refine ⟨C_d, mul_pos hκ' (Real.rpow_pos_of_pos (inv_pos.mpr hκ) _),
    ϱ_d, mul_pos hκ (Real.rpow_pos_of_pos (by positivity) _), fun ϱ hϱ_mem ↦ ?_⟩
  obtain ⟨hϱ_pos, hϱ_le⟩ := mem_Ioc.mp hϱ_mem
  let ε : ℝ := (ϱ / κ) ^ (1 / p_exp)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos (div_pos hϱ_pos hκ) _
  have hε_lt : ε < ε₀ := by
    have hdiv_le : ϱ / κ ≤ (ε₀ / 2) ^ p_exp := by
      rw [div_le_iff₀ hκ]; dsimp [ϱ_d] at hϱ_le; linarith
    calc ε ≤ ((ε₀ / 2) ^ p_exp) ^ (1 / p_exp) :=
          Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)
      _ = ε₀ / 2 := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ < ε₀ := by linarith
  obtain ⟨μ, ν, hμp, hνp, hμc, hνc, hμs, hνs, hW, hM⟩ := hpair hε_pos hε_lt
  have hW_eq : κ * ε ^ p_exp = ϱ := by
    dsimp [ε]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one,
      mul_div_cancel₀ _ hκ.ne']
  have hM_eq : κ' * ε ^ ((d : ℝ) + 1 - 2 / (d : ℝ)) = C_d * ϱ ^ (1 + (d : ℝ) / 2) := by
    have hexp : (1 / p_exp) * ((d : ℝ) + 1 - 2 / (d : ℝ)) = 1 + (d : ℝ) / 2 := by
      rw [one_div_mul_eq_div, div_eq_iff hp_pos.ne']; dsimp [p_exp]; field_simp [hd_pos.ne']; ring
    dsimp [ε, C_d]; rw [← Real.rpow_mul (by positivity), hexp, div_eq_inv_mul,
      Real.mul_rpow (inv_nonneg.mpr hκ.le) hϱ_pos.le, mul_assoc]
  rw [hW_eq] at hW; rw [hM_eq] at hM; exact ⟨μ, ν, hμp, hνp, hμc, hνc, hμs, hνs, hW, hM⟩

/-- Real-valued (`toReal`) form of `exists_maxSliced_holder_lower_bound`. -/
theorem exists_maxSliced_holder_lower_bound_toReal {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_d > (0 : ℝ), ∃ ϱ_d > (0 : ℝ), ∀ ϱ ∈ Set.Ioc 0 ϱ_d,
      ∃ μ ν : Measure (EuclideanSpace ℝ (Fin d)),
        IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        μ (Metric.closedBall 0 1)ᶜ = 0 ∧ ν (Metric.closedBall 0 1)ᶜ = 0 ∧
        μ.support ⊆ Metric.closedBall 0 1 ∧ ν.support ⊆ Metric.closedBall 0 1 ∧
        ϱ ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal ∧
        (MeasureTheory.maxSlicedWassersteinEDist 1 μ ν).toReal ≤ C_d * ϱ ^ (1 + (d : ℝ) / 2) := by
  obtain ⟨C_d, hCd, ϱ_d, hϱd, hbound⟩ := exists_maxSliced_holder_lower_bound hd
  refine ⟨C_d, hCd, ϱ_d, hϱd, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨μ, ν, hμp, hνp, hμc, hνc, hμs, hνs, hW, hM⟩ := hbound ϱ hϱ
  let _ := hμp; let _ := hνp; have hϱ_pos : 0 < ϱ := (mem_Ioc.mp hϱ).1
  have hlo := ENNReal.toReal_mono
    (wassersteinEDist_one_ne_top_of_compl_closedBall_eq_zero hμc hνc) hW
  rw [ENNReal.toReal_ofReal hϱ_pos.le] at hlo
  have hhi := ENNReal.toReal_mono ENNReal.ofReal_ne_top hM
  rw [ENNReal.toReal_ofReal (mul_nonneg hCd.le (Real.rpow_nonneg hϱ_pos.le _))] at hhi
  exact ⟨μ, ν, hμp, hνp, hμc, hνc, hμs, hνs, hlo, hhi⟩

private lemma maxSliced_holder_exponent_le_of_toReal_closedBall
    {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) {β C : ℝ}
    (hcomp : ∀ (μ ν : Measure (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      μ.support ⊆ Metric.closedBall 0 R → ν.support ⊆ Metric.closedBall 0 R →
      (TauCeti.wassersteinEDist 1 μ ν).toReal ≤
        C * (MeasureTheory.maxSlicedWassersteinEDist 1 μ ν).toReal ^ β) :
    β ≤ 2 / ((d : ℝ) + 2) := by
  by_contra! hlt
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hβ_pos : 0 < β := (by positivity : (0 : ℝ) < 2 / ((d : ℝ) + 2)).trans hlt
  let γ : ℝ := β * (1 + (d : ℝ) / 2) - 1
  have hγ_pos : 0 < γ := by
    have h2 := mul_lt_mul_of_pos_right hlt (show (0 : ℝ) < ((d : ℝ) + 2) / 2 by positivity)
    have hcancel : (2 / ((d : ℝ) + 2)) * (((d : ℝ) + 2) / 2) = 1 := by field_simp
    dsimp [γ]; rw [show 1 + (d : ℝ) / 2 = ((d : ℝ) + 2) / 2 by ring]; linarith
  obtain ⟨C_d, hCd, ϱ_d, hϱd, hlow⟩ := exists_maxSliced_holder_lower_bound hd
  let C_pos : ℝ := max C 1
  have hCpos : 0 < C_pos := lt_of_lt_of_le one_pos (le_max_right C 1)
  let K : ℝ := R⁻¹ * C_pos * (R * C_d) ^ β
  have hK_pos : 0 < K :=
    mul_pos (mul_pos (inv_pos.mpr hR) hCpos) (Real.rpow_pos_of_pos (mul_pos hR hCd) _)
  let ϱ : ℝ := min ϱ_d ((1 / (2 * K)) ^ (1 / γ))
  have hϱ_pos : 0 < ϱ := lt_min hϱd (Real.rpow_pos_of_pos (by positivity) _)
  obtain ⟨μ, ν, hμp, hνp, hμc, hνc, _, _, hW, hM⟩ := hlow ϱ ⟨hϱ_pos, min_le_left _ _⟩
  let _ := hμp; let _ := hνp
  let S_map : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := (R • ·)
  let Sinv_map : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := (R⁻¹ • ·)
  have hS_meas : Measurable S_map := measurable_const_smul R
  have hSinv_meas : Measurable Sinv_map := measurable_const_smul R⁻¹
  let μR := μ.map S_map; let νR := ν.map S_map
  let _ : IsProbabilityMeasure μR :=
    (Measure.isProbabilityMeasure_map_iff hS_meas.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure νR :=
    (Measure.isProbabilityMeasure_map_iff hS_meas.aemeasurable).2 inferInstance
  have hpre_ball : S_map ⁻¹' (Metric.closedBall 0 R)ᶜ ⊆ (Metric.closedBall 0 1)ᶜ := by
    intro x hx hmem; apply hx; dsimp [S_map]
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    rw [Metric.mem_closedBall, dist_zero_right] at hmem; exact mul_le_of_le_one_right hR.le hmem
  have hscale : ∀ κ : Measure (EuclideanSpace ℝ (Fin d)), κ (Metric.closedBall 0 1)ᶜ = 0 →
      (κ.map S_map) (Metric.closedBall 0 R)ᶜ = 0 ∧
        (κ.map S_map).support ⊆ Metric.closedBall 0 R ∧ (κ.map S_map).map Sinv_map = κ :=
    fun κ hκc ↦ by
      have hc : (κ.map S_map) (Metric.closedBall 0 R)ᶜ = 0 := by
        rw [Measure.map_apply hS_meas Metric.isClosed_closedBall.measurableSet.compl]
        exact measure_mono_null hpre_ball hκc
      refine ⟨hc, Measure.support_subset_of_isClosed Metric.isClosed_closedBall (ae_iff.mpr hc),
        by rw [Measure.map_map hSinv_meas hS_meas,
          show Sinv_map ∘ S_map = id by ext x; simp [Sinv_map, S_map, smul_smul, hR.ne'],
          Measure.map_id]⟩
  obtain ⟨hμR_compl, hμR_supp, hμ_inv⟩ := hscale μ hμc
  obtain ⟨hνR_compl, hνR_supp, hν_inv⟩ := hscale ν hνc
  have hSinv_lip : LipschitzWith ⟨R⁻¹, inv_nonneg.mpr hR.le⟩ Sinv_map :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      change dist (R⁻¹ • x) (R⁻¹ • y) ≤ R⁻¹ * dist x y
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hR]
  have hWR_ge : R * ϱ ≤ (TauCeti.wassersteinEDist 1 μR νR).toReal := by
    have hW_le : TauCeti.wassersteinEDist 1 μ ν ≤
        ENNReal.ofReal R⁻¹ * TauCeti.wassersteinEDist 1 μR νR := by
      conv_lhs => rw [← hμ_inv, ← hν_inv]
      refine (TauCeti.wassersteinEDist_map_le_mul measurable_edist hSinv_meas hSinv_lip
        μR νR).trans_eq (by rw [ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr hR.le)]; rfl)
    have hmul := mul_le_mul_right (hW.trans hW_le) (ENNReal.ofReal R)
    rw [← ENNReal.ofReal_mul hR.le, ← mul_assoc, ← ENNReal.ofReal_mul hR.le,
      mul_inv_cancel₀ hR.ne', ENNReal.ofReal_one, one_mul] at hmul
    have h1 := ENNReal.toReal_mono
      (wassersteinEDist_one_ne_top_of_compl_closedBall_eq_zero hμR_compl hνR_compl) hmul
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hMR_le : (MeasureTheory.maxSlicedWassersteinEDist 1 μR νR).toReal ≤
      R * C_d * ϱ ^ (1 + (d : ℝ) / 2) := by
    have hMR_enn : MeasureTheory.maxSlicedWassersteinEDist 1 μR νR ≤
        ENNReal.ofReal (R * C_d * ϱ ^ (1 + (d : ℝ) / 2)) := by
      rw [maxSlicedWassersteinEDist_eq_iSup_sphere]; refine iSup_le fun θ ↦ ?_
      have hm_th := measurable_euclideanSliceMap d θ
      let _ : IsProbabilityMeasure (μ.map (euclideanSliceMap d θ)) :=
        (Measure.isProbabilityMeasure_map_iff hm_th.aemeasurable).2 inferInstance
      let _ : IsProbabilityMeasure (ν.map (euclideanSliceMap d θ)) :=
        (Measure.isProbabilityMeasure_map_iff hm_th.aemeasurable).2 inferInstance
      have hcomp_slice : euclideanSliceMap d θ ∘ S_map =
          (fun t : ℝ ↦ R * t) ∘ euclideanSliceMap d θ := by
        ext x; simp [S_map, real_inner_smul_right]
      have hm_mul : Measurable (fun t : ℝ ↦ R * t) := by fun_prop
      have hlip_mul : LipschitzWith ⟨R, hR.le⟩ (fun t : ℝ ↦ R * t) :=
        LipschitzWith.of_dist_le_mul fun a b ↦ by
          change dist (R * a) (R * b) ≤ R * dist a b
          rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hR]
      rw [Measure.map_map hm_th hS_meas, Measure.map_map hm_th hS_meas, hcomp_slice,
        ← Measure.map_map hm_mul hm_th, ← Measure.map_map hm_mul hm_th]
      have hth_le : TauCeti.wassersteinEDist 1 (μ.map (euclideanSliceMap d θ))
            (ν.map (euclideanSliceMap d θ)) ≤
          MeasureTheory.maxSlicedWassersteinEDist 1 μ ν := by
        rw [maxSlicedWassersteinEDist_eq_iSup_sphere]
        exact le_iSup (fun θ' ↦ TauCeti.wassersteinEDist 1 (μ.map (euclideanSliceMap d θ'))
          (ν.map (euclideanSliceMap d θ'))) θ
      calc TauCeti.wassersteinEDist 1 ((μ.map (euclideanSliceMap d θ)).map (fun t ↦ R * t))
              ((ν.map (euclideanSliceMap d θ)).map (fun t ↦ R * t))
          ≤ ENNReal.ofReal R * TauCeti.wassersteinEDist 1
              (μ.map (euclideanSliceMap d θ)) (ν.map (euclideanSliceMap d θ)) :=
            (TauCeti.wassersteinEDist_map_le_mul measurable_edist hm_mul hlip_mul _ _).trans_eq
              (by rw [ENNReal.ofReal_eq_coe_nnreal hR.le]; rfl)
        _ ≤ ENNReal.ofReal (R * C_d * ϱ ^ (1 + (d : ℝ) / 2)) := by
            rw [mul_assoc, ENNReal.ofReal_mul hR.le]; exact mul_le_mul_right (hth_le.trans hM) _
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hMR_enn
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hchain : R * ϱ ≤ C_pos * (R * C_d * ϱ ^ (1 + (d : ℝ) / 2)) ^ β :=
    hWR_ge.trans ((hcomp μR νR inferInstance inferInstance hμR_supp hνR_supp).trans
      ((mul_le_mul_of_nonneg_right (le_max_left C 1)
        (Real.rpow_nonneg ENNReal.toReal_nonneg _)).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ENNReal.toReal_nonneg hMR_le hβ_pos.le) hCpos.le)))
  have h1_le_K : 1 ≤ K * ϱ ^ γ := by
    have hmul_inv := mul_le_mul_of_nonneg_left hchain (inv_nonneg.mpr hR.le)
    rw [inv_mul_cancel_left₀ hR.ne'] at hmul_inv
    have hrhs : R⁻¹ * (C_pos * (R * C_d * ϱ ^ (1 + (d : ℝ) / 2)) ^ β) = K * (ϱ * ϱ ^ γ) := by
      rw [Real.mul_rpow (mul_nonneg hR.le hCd.le) (Real.rpow_nonneg hϱ_pos.le _),
        ← Real.rpow_mul hϱ_pos.le, show (1 + (d : ℝ) / 2) * β = 1 + γ by dsimp [γ]; ring,
        Real.rpow_add hϱ_pos 1 γ, Real.rpow_one]; dsimp [K]; ring
    rw [hrhs] at hmul_inv
    have hdiv := mul_le_mul_of_nonneg_right hmul_inv (inv_nonneg.mpr hϱ_pos.le)
    rwa [mul_inv_cancel₀ hϱ_pos.ne',
      show K * (ϱ * ϱ ^ γ) * ϱ⁻¹ = K * ϱ ^ γ by field_simp [hϱ_pos.ne']] at hdiv
  have hK_le_half : K * ϱ ^ γ ≤ 1 / 2 := by
    have hpow_le : ϱ ^ γ ≤ 1 / (2 * K) :=
      (Real.rpow_le_rpow hϱ_pos.le (min_le_right _ _) hγ_pos.le).trans_eq
        (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ_pos.ne', Real.rpow_one])
    exact (mul_le_mul_of_nonneg_left hpow_le hK_pos.le).trans_eq (by field_simp [hK_pos.ne'])
  linarith

/-- **Optimality of the Hölder exponent $\beta = \frac{2}{d + 2}$ on any closed ball $B_R(0)$,
$R > 0$ (`ℝ≥0∞` form):** for $d \ge 2$, any uniform comparison
$W_1(\mu, \nu) \le C \widetilde{W}_{1, 1}(\mu, \nu)^\beta$ on $\mathcal{P}(B_R(0))$ satisfies
$\beta \le \frac{2}{d + 2}$. -/
theorem maxSliced_holder_exponent_le_two_div_add_two_closedBall
    {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) {β : ℝ}
    (hcomp : ∃ C : ℝ, ∀ (μ ν : Measure (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      μ.support ⊆ Metric.closedBall 0 R → ν.support ⊆ Metric.closedBall 0 R →
      TauCeti.wassersteinEDist 1 μ ν ≤
        ENNReal.ofReal C * MeasureTheory.maxSlicedWassersteinEDist 1 μ ν ^ β) :
    β ≤ 2 / ((d : ℝ) + 2) := by
  by_contra! hlt
  have hβ_pos : 0 < β := (by positivity : (0 : ℝ) < 2 / ((d : ℝ) + 2)).trans hlt
  obtain ⟨C, hC⟩ := hcomp
  have hle := maxSliced_holder_exponent_le_of_toReal_closedBall hd hR (C := max C 0)
    fun μ ν hμp hνp hμs hνs ↦ by
      let _ := hμp; let _ := hνp
      have hW_top := wassersteinEDist_one_ne_top_of_compl_closedBall_eq_zero
        (measure_mono_null (compl_subset_compl.mpr hμs) μ.measure_compl_support)
        (measure_mono_null (compl_subset_compl.mpr hνs) ν.measure_compl_support)
      have hM_top : MeasureTheory.maxSlicedWassersteinEDist 1 μ ν ≠ ∞ :=
        ne_top_of_le_ne_top hW_top
          (maxSlicedWassersteinEDist_le_wassersteinEDist_of_isProbabilityMeasure 1 μ ν)
      have hrhs_top := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hβ_pos.le hM_top) (a := ENNReal.ofReal C)
      have htr := ENNReal.toReal_mono hrhs_top (hC μ ν hμp hνp hμs hνs)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal', ← ENNReal.toReal_rpow] at htr
  linarith

/-- Real-valued (`toReal`) optimality of $\beta = \frac{2}{d + 2}$ on $B_R(0)$, $R > 0$. -/
theorem maxSliced_holder_exponent_le_two_div_add_two_closedBall_toReal
    {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) {β : ℝ}
    (hcomp : ∃ C : ℝ, ∀ (μ ν : Measure (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      μ.support ⊆ Metric.closedBall 0 R → ν.support ⊆ Metric.closedBall 0 R →
      (TauCeti.wassersteinEDist 1 μ ν).toReal ≤
        C * (MeasureTheory.maxSlicedWassersteinEDist 1 μ ν).toReal ^ β) :
    β ≤ 2 / ((d : ℝ) + 2) := by
  obtain ⟨C, hC⟩ := hcomp; exact maxSliced_holder_exponent_le_of_toReal_closedBall hd hR hC

/-- **Optimality of the Hölder exponent $\beta = \frac{2}{d + 2}$ on the closed unit ball:** for
$d \ge 2$, any uniform comparison $W_1(\mu, \nu) \le C \widetilde{W}_{1, 1}(\mu, \nu)^\beta$ on
$\mathcal{P}(B_1(0))$ satisfies $\beta \le \frac{2}{d + 2}$. -/
theorem maxSliced_holder_exponent_le_two_div_add_two {d : ℕ} (hd : 2 ≤ d) {β : ℝ}
    (hcomp : ∃ C : ℝ, ∀ (μ ν : Measure (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      μ.support ⊆ Metric.closedBall 0 1 → ν.support ⊆ Metric.closedBall 0 1 →
      TauCeti.wassersteinEDist 1 μ ν ≤
        ENNReal.ofReal C * MeasureTheory.maxSlicedWassersteinEDist 1 μ ν ^ β) :
    β ≤ 2 / ((d : ℝ) + 2) :=
  maxSliced_holder_exponent_le_two_div_add_two_closedBall hd one_pos hcomp

/-- Real-valued (`toReal`) form of `maxSliced_holder_exponent_le_two_div_add_two` on $B_1(0)$. -/
theorem maxSliced_holder_exponent_le_two_div_add_two_toReal {d : ℕ} (hd : 2 ≤ d) {β : ℝ}
    (hcomp : ∃ C : ℝ, ∀ (μ ν : Measure (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      μ.support ⊆ Metric.closedBall 0 1 → ν.support ⊆ Metric.closedBall 0 1 →
      (TauCeti.wassersteinEDist 1 μ ν).toReal ≤
        C * (MeasureTheory.maxSlicedWassersteinEDist 1 μ ν).toReal ^ β) :
    β ≤ 2 / ((d : ℝ) + 2) :=
  maxSliced_holder_exponent_le_two_div_add_two_closedBall_toReal hd one_pos hcomp

/-- **Sharpness of the Hölder exponent $\frac{2}{d + 2}$ for max-sliced $1$-Wasserstein distance on
the unit ball:** combines small-scale adversarial pairs on $B_1(0)$ with the optimality bound
$\beta \le \frac{2}{d + 2}$ when $d \ge 2$. -/
theorem maxSliced_sharp_holder_exponent {d : ℕ} (hd : 2 ≤ d) :
    (∃ C_d > (0 : ℝ), ∃ ϱ_d > (0 : ℝ), ∀ ϱ ∈ Set.Ioc 0 ϱ_d,
      ∃ μ ν : Measure (EuclideanSpace ℝ (Fin d)),
        IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        μ (Metric.closedBall 0 1)ᶜ = 0 ∧ ν (Metric.closedBall 0 1)ᶜ = 0 ∧
        μ.support ⊆ Metric.closedBall 0 1 ∧ ν.support ⊆ Metric.closedBall 0 1 ∧
        ENNReal.ofReal ϱ ≤ TauCeti.wassersteinEDist 1 μ ν ∧
        MeasureTheory.maxSlicedWassersteinEDist 1 μ ν ≤
          ENNReal.ofReal (C_d * ϱ ^ (1 + (d : ℝ) / 2))) ∧
    (∀ {β : ℝ}, (∃ C : ℝ, ∀ (μ ν : Measure (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      μ.support ⊆ Metric.closedBall 0 1 → ν.support ⊆ Metric.closedBall 0 1 →
      TauCeti.wassersteinEDist 1 μ ν ≤
        ENNReal.ofReal C * MeasureTheory.maxSlicedWassersteinEDist 1 μ ν ^ β) →
      β ≤ 2 / ((d : ℝ) + 2)) :=
  ⟨exists_maxSliced_holder_lower_bound hd, fun hcomp ↦
    maxSliced_holder_exponent_le_two_div_add_two hd hcomp⟩

end MainTheorem
end Papers.arxiv_2608_13374
