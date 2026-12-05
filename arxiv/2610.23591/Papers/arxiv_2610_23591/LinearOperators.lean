module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Nikov, Leonardo Tolomeo, "Gaussian
   measures under the Navier-Stokes and heat flows are mutually singular", arXiv:2610.23591,
   https://arxiv.org/abs/2610.23591. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23591.Sobolev
public import Papers.arxiv_2610_23591.Distributions
public import Papers.arxiv_2610_23591.GaussianPairings
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Linear Operators, Distributional Borel Embedding, Leray Projection, and Heat Semigroup

This module formalizes the distributional embedding of homogeneous periodic Sobolev spaces
$\dot{H}^s(\mathbb{T}^d) \hookrightarrow \mathscr{D}'(\mathbb{T}^d)$ and its Lusin-free Borel
measurable embedding, the Leray projection $\Pi$ and divergence-free Sobolev
subspaces, the periodic heat semigroup $S(t) = \mathrm{e}^{t\Delta}$ and parabolic smoothing
estimates, and the Sobolev differential operators $\nabla$, $\nabla\cdot$, and $\Delta$ from
Section 1.2 and Section 5.2 of Niko Nikov and
Leonardo Tolomeo, *"Gaussian measures under the Navier-Stokes and heat flows are mutually
singular"*, `arXiv:2610.23591`.

## Main declarations

* `Hdot.toDist`, `Hdot.continuous_toDist`, `Hdot.measurableSet_range_toDist`,
  `Hdot.measurableEmbedding_toDist`: distributional embedding of $\dot{H}^s(\mathbb{T}^d)$ into
  $\mathscr{D}'(\mathbb{T}^d)$ and its Borel measurable embedding.
* `lerayProj`, `IsDivFree`, `HdotDiv`: Leray orthogonal projection $\Pi$, divergence-free
  predicate, and closed Borel divergence-free
  Sobolev submodule.
* `heatSemigroup`, `heatSemigroupTo`, `norm_heatSemigroupTo_add_one_le`,
  `exists_norm_heatSemigroupTo_le_of_ge`: periodic heat propagator $S(t) = \mathrm{e}^{t\Delta}$,
  strong/joint continuity, and parabolic smoothing bounds.
* `vecGradHdot`, `matDivHdot`, `torusLaplacian`: bounded Sobolev gradient, matrix divergence, and
  vector Laplacian operators with integration-by-parts identities.

## Source correspondence

* `draft_34_submission.tex` (`arXiv:2610.23591`):
  Section 1.2 (`\label{subsec:notation}`, lines 256–307) and Section 5.2 (`\label{subsec:pf
  pf}`, line 1207).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_23591

open MeasureTheory Complex UnitAddTorus Filter
open scoped BigOperators Real InnerProductSpace ComplexConjugate Topology ENNReal ContDiff

/-! ### 1. Distributional Embedding of `Hdot` and `(M1)` Borel Embedding -/

/-- Polynomial-growth bound on the Fourier modes of any $u \in \dot{H}^s(\mathbb{T}^d)$. -/
theorem Hdot.norm_fourierCoeff_le_poly {d : ℕ} {s : ℝ} (u : Hdot d s) (n : Fin d → ℤ) :
    ‖Hdot.fourierCoeff u n‖ ≤ ‖u‖ * (1 + (freqSq n : ℝ)) ^ ⌈max (-s / 2) 0⌉₊ := by
  set N : ℕ := ⌈max (-s / 2) 0⌉₊
  by_cases hn : n = 0
  · subst hn; simp only [Hdot.fourierCoeff_zero, norm_zero]; positivity
  · have h1 : (1 : ℝ) ≤ (freqSq n : ℝ) := Nat.one_le_cast.mpr (one_le_freqSq_iff.mpr hn)
    have hpos : 0 < (freqSq n : ℝ) := lt_of_lt_of_le zero_lt_one h1
    have hN : -s ≤ ((2 * N : ℕ) : ℝ) := by
      have := (le_max_left (-s / 2) 0).trans (Nat.le_ceil _); push_cast; linarith
    have hrpow : (freqSq n : ℝ) ^ (-s) ≤ ((1 + (freqSq n : ℝ)) ^ N) ^ 2 :=
      calc (freqSq n : ℝ) ^ (-s)
          ≤ (freqSq n : ℝ) ^ ((2 * N : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hN
        _ = ((freqSq n : ℝ) ^ N) ^ 2 := by rw [Real.rpow_natCast, pow_mul']
        _ ≤ ((1 + (freqSq n : ℝ)) ^ N) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) N) 2
    have hsq : ‖Hdot.fourierCoeff u n‖ ^ 2 ≤ (‖u‖ * (1 + (freqSq n : ℝ)) ^ N) ^ 2 :=
      calc ‖Hdot.fourierCoeff u n‖ ^ 2
          = (freqSq n : ℝ) ^ (-s) * ((freqSq n : ℝ) ^ s * ‖Hdot.fourierCoeff u n‖ ^ 2) := by
              rw [← mul_assoc, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ (freqSq n : ℝ) ^ (-s) * ‖u‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (Hdot.norm_fourierCoeff_sq_le hn u)
                (Real.rpow_nonneg hpos.le _)
        _ ≤ ((1 + (freqSq n : ℝ)) ^ N) ^ 2 * ‖u‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hrpow (sq_nonneg _)
        _ = (‖u‖ * (1 + (freqSq n : ℝ)) ^ N) ^ 2 := by ring
    nlinarith [norm_nonneg (Hdot.fourierCoeff u n),
      show 0 ≤ ‖u‖ * (1 + (freqSq n : ℝ)) ^ N by positivity]

/-- Canonical embedding of $\dot{H}^s(\mathbb{T}^d)$ into the periodic vector distribution space
$\mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$ via Fourier mode synthesis. -/
def Hdot.toDist {d : ℕ} {s : ℝ} (u : Hdot d s) : PeriodicVecDist d :=
  PeriodicVecDist.ofTemperedModes (Hdot.fourierCoeff u)
    ⟨⌈max (-s / 2) 0⌉₊, ‖u‖, Hdot.norm_fourierCoeff_le_poly u⟩

theorem Hdot.toDist_def {d : ℕ} {s : ℝ} (u : Hdot d s) :
    Hdot.toDist u =
      PeriodicVecDist.ofTemperedModes (Hdot.fourierCoeff u)
        ⟨⌈max (-s / 2) 0⌉₊, ‖u‖, Hdot.norm_fourierCoeff_le_poly u⟩ := by rfl

@[simp]
theorem Hdot.toDist_apply {d : ℕ} {s : ℝ} (u : Hdot d s) (φ : SmoothVec d) :
    Hdot.toDist u φ = ∑' n : Fin d → ℤ, (⟪Hdot.fourierCoeff u n, vecFourierCoeff φ.1 n⟫_ℂ).re :=
  PeriodicVecDist.ofTemperedModes_apply (Hdot.fourierCoeff u) _ φ

@[simp]
theorem Hdot.distFourierCoeff_toDist {d : ℕ} {s : ℝ} (u : Hdot d s) (n : Fin d → ℤ) :
    distFourierCoeff (Hdot.toDist u) n = Hdot.fourierCoeff u n :=
  distFourierCoeff_ofTemperedModes (Hdot.fourierCoeff u) _ (Hdot.cvecConj_fourierCoeff u) n

/-- The distributional embedding $\dot{H}^s(\mathbb{T}^d) \hookrightarrow
\mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$ is injective. -/
theorem Hdot.toDist_injective {d : ℕ} {s : ℝ} :
    Function.Injective (Hdot.toDist (d := d) (s := s)) := fun _ _ huv ↦
  Hdot.ext_fourierCoeff fun n ↦ by simpa using congrArg (fun T ↦ distFourierCoeff T n) huv

@[simp] theorem Hdot.toDist_zero {d : ℕ} {s : ℝ} : Hdot.toDist (0 : Hdot d s) = 0 :=
  PeriodicVecDist.ext_fourierCoeff fun _ ↦ by simp

@[simp] theorem Hdot.toDist_add {d : ℕ} {s : ℝ} (u v : Hdot d s) :
    Hdot.toDist (u + v) = Hdot.toDist u + Hdot.toDist v :=
  PeriodicVecDist.ext_fourierCoeff fun _ ↦ by simp [distFourierCoeff_add]

@[simp] theorem Hdot.toDist_neg {d : ℕ} {s : ℝ} (u : Hdot d s) :
    Hdot.toDist (-u) = -Hdot.toDist u :=
  PeriodicVecDist.ext_fourierCoeff fun _ ↦ by simp [distFourierCoeff_neg]

@[simp] theorem Hdot.toDist_sub {d : ℕ} {s : ℝ} (u v : Hdot d s) :
    Hdot.toDist (u - v) = Hdot.toDist u - Hdot.toDist v :=
  PeriodicVecDist.ext_fourierCoeff fun _ ↦ by simp [distFourierCoeff_sub]

@[simp] theorem Hdot.toDist_smul {d : ℕ} {s : ℝ} (r : ℝ) (u : Hdot d s) :
    Hdot.toDist (r • u) = r • Hdot.toDist u :=
  PeriodicVecDist.ext_fourierCoeff fun _ ↦ by simp [distFourierCoeff_smul]

@[simp] theorem Hdot.toDist_embed {d : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : Hdot d s₂) :
    Hdot.toDist (Hdot.embed h u) = Hdot.toDist u :=
  PeriodicVecDist.ext_fourierCoeff fun _ ↦ by simp

@[simp] theorem Hdot.toDist_ofSmooth {d : ℕ} (s : ℝ) (f : Torus d → Vec d) (hf : IsSmoothVec f)
    (h0 : vecFourierCoeff f 0 = 0) :
    Hdot.toDist (Hdot.ofSmooth s f hf h0) = PeriodicVecDist.ofSmooth f hf :=
  PeriodicVecDist.ext_fourierCoeff fun _ ↦ by simp

private def rieszTestVec {d : ℕ} (s : ℝ) (φ : SmoothVec d) : Hdot d s :=
  let G : HdotMat d (-s - 1) := HdotMat.ofSmooth (-s - 1) (torusVecGrad φ.1)
    φ.isSmooth.torusVecGrad (by ext p; rw [matFourierCoeff_torusVecGrad φ.isSmooth]; simp)
  let c : (Fin d → ℤ) → CVec d :=
    fun n ↦ if n = 0 then 0 else ((freqSq n : ℝ) ^ (-s)) • vecFourierCoeff φ.1 n
  Hdot.ofFourierModes c (by simp [c])
    (fun n ↦ by
      by_cases hn : n = 0
      · subst hn; simp [c]
      · simp [c, hn, neg_ne_zero.mpr hn, cvecConj_vecFourierCoeff])
    (by
      refine (HdotMat.summable_fourierCoeff G).congr fun n ↦ ?_
      by_cases hn : n = 0
      · subst hn; simp [c, G]
      · have hpos : 0 < (freqSq n : ℝ) := Nat.cast_pos.mpr (freqSq_pos_iff.mpr hn)
        simp only [G, HdotMat.fourierCoeff_ofSmooth,
          norm_matFourierCoeff_torusVecGrad_sq φ.isSmooth n, c, hn, ↓reduceIte, norm_smul,
          Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), mul_pow]
        rw [← mul_assoc, ← Real.rpow_add_one hpos.ne' (-s - 1), ← mul_assoc,
          ← Real.rpow_natCast ((freqSq n : ℝ) ^ (-s)) 2, ← Real.rpow_mul hpos.le,
          ← Real.rpow_add hpos]
        ring_nf)

private theorem toDist_apply_eq_inner {d : ℕ} {s : ℝ} (u : Hdot d s) (φ : SmoothVec d) :
    Hdot.toDist u φ = ⟪u, rieszTestVec s φ⟫_ℝ := by
  rw [Hdot.toDist_apply, Hdot.inner_eq_tsum]; congr 1; funext n
  by_cases hn : n = 0
  · subst hn; simp
  · have hpos : 0 < (freqSq n : ℝ) := Nat.cast_pos.mpr (freqSq_pos_iff.mpr hn)
    have hcoeff : Hdot.fourierCoeff (rieszTestVec s φ) n =
        ((freqSq n : ℝ) ^ (-s)) • vecFourierCoeff φ.1 n := by
      rw [rieszTestVec, Hdot.fourierCoeff_ofFourierModes]; simp [hn]
    have hsmul : (((freqSq n : ℝ) ^ (-s)) • vecFourierCoeff φ.1 n : CVec d) =
        (((freqSq n : ℝ) ^ (-s) : ℝ) : ℂ) • vecFourierCoeff φ.1 n := by
      ext i; simp [Complex.real_smul]
    rw [hcoeff, hsmul, inner_smul_right]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [← mul_assoc, ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, one_mul]

/-- The distributional embedding $\dot{H}^s(\mathbb{T}^d) \hookrightarrow
\mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$ is continuous into the weak-$*$ topology. -/
theorem Hdot.continuous_toDist {d : ℕ} {s : ℝ} :
    Continuous (Hdot.toDist (d := d) (s := s)) := by
  refine continuous_induced_rng.mpr (continuous_pi fun φ ↦ ?_)
  change Continuous fun u : Hdot d s ↦ Hdot.toDist u φ
  rw [funext fun u ↦ toDist_apply_eq_inner u φ]
  exact continuous_id.inner continuous_const

/-- Fourier characterization of the range of `Hdot.toDist` inside
$\mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$. -/
theorem Hdot.mem_range_toDist_iff {d : ℕ} {s : ℝ} {T : PeriodicVecDist d} :
    T ∈ Set.range (Hdot.toDist (d := d) (s := s)) ↔
      distFourierCoeff T 0 = 0 ∧
        Summable fun n : Fin d → ℤ ↦ (freqSq n : ℝ) ^ s * ‖distFourierCoeff T n‖ ^ 2 :=
  ⟨fun ⟨u, hu⟩ ↦ hu ▸ ⟨by simp, by simpa using Hdot.summable_fourierCoeff u⟩,
    fun ⟨h0, hsum⟩ ↦
      ⟨Hdot.ofFourierModes (distFourierCoeff T) h0 (cvecConj_distFourierCoeff T) hsum,
        PeriodicVecDist.ext_fourierCoeff fun _ ↦ by simp⟩⟩

private theorem summable_nonneg_iff_forall_finset {α : Type*} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    Summable f ↔ ∃ M : ℕ, ∀ F : Finset α, ∑ x ∈ F, f x ≤ (M : ℝ) :=
  ⟨fun hsum ↦ ⟨⌈∑' x, f x⌉₊, fun F ↦ (hsum.sum_le_tsum F (fun x _ ↦ hf x)).trans (Nat.le_ceil _)⟩,
    fun ⟨_, hM⟩ ↦ summable_of_sum_le hf hM⟩

/-- Property `(M1)` (range part): the image of $\dot{H}^s(\mathbb{T}^d)$ under `Hdot.toDist` is a
Borel subset of $\mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$. -/
theorem Hdot.measurableSet_range_toDist {d : ℕ} {s : ℝ} :
    MeasurableSet (Set.range (Hdot.toDist (d := d) (s := s))) := by
  have heq : Set.range (Hdot.toDist (d := d) (s := s)) =
      {T | distFourierCoeff T 0 = 0} ∩
        ⋃ M : ℕ, ⋂ F : Finset (Fin d → ℤ),
          {T | ∑ n ∈ F, (freqSq n : ℝ) ^ s * ‖distFourierCoeff T n‖ ^ 2 ≤ (M : ℝ)} := by
    ext T; rw [Hdot.mem_range_toDist_iff, summable_nonneg_iff_forall_finset (fun _ ↦ by positivity)]
    simp [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter]
  rw [heq]
  refine MeasurableSet.inter
    ((isClosed_eq ((continuous_apply 0).comp continuous_distFourierCoeff)
      continuous_const).measurableSet)
    (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun F ↦ ?_)
  exact (Finset.measurable_sum F fun n _ ↦
    ((((continuous_apply n).comp continuous_distFourierCoeff).measurable.norm).pow_const
      2).const_mul _) measurableSet_Iic

private def ofDistOrZero {d : ℕ} {s : ℝ} (T : PeriodicVecDist d) : Hdot d s := by
  classical
  exact if h : distFourierCoeff T 0 = 0 ∧
      Summable (fun n : Fin d → ℤ ↦ (freqSq n : ℝ) ^ s * ‖distFourierCoeff T n‖ ^ 2) then
    Hdot.ofFourierModes (distFourierCoeff T) h.1 (cvecConj_distFourierCoeff T) h.2
  else 0

private theorem ofDistOrZero_toDist {d : ℕ} {s : ℝ} (u : Hdot d s) :
    ofDistOrZero (s := s) (Hdot.toDist u) = u := by
  rw [ofDistOrZero]; split_ifs with h
  · exact Hdot.ext_fourierCoeff fun n ↦ by simp
  · exact False.elim (h ⟨by simp, by simpa using Hdot.summable_fourierCoeff u⟩)

private theorem measurable_fourierCoeff_ofDistOrZero {d : ℕ} {s : ℝ} (n : Fin d → ℤ) :
    Measurable (fun T : PeriodicVecDist d ↦ Hdot.fourierCoeff (ofDistOrZero (s := s) T) n) := by
  classical
  have heq : (fun T : PeriodicVecDist d ↦ Hdot.fourierCoeff (ofDistOrZero (s := s) T) n) =
      fun T ↦ if T ∈ Set.range (Hdot.toDist (d := d) (s := s))
        then distFourierCoeff T n else 0 := funext fun T ↦ by
    rw [ofDistOrZero]; split_ifs with h1 h2 h2
    · simp
    · exact False.elim (h2 (Hdot.mem_range_toDist_iff.mpr h1))
    · exact False.elim (h1 (Hdot.mem_range_toDist_iff.mp h2))
    · simp
  rw [heq]
  exact Measurable.ite Hdot.measurableSet_range_toDist
    (((continuous_apply n).comp continuous_distFourierCoeff).measurable) measurable_const

private theorem measurable_ofDistOrZero {d : ℕ} {s : ℝ} :
    Measurable (ofDistOrZero (d := d) (s := s)) := by
  let B : Set (Set (Hdot d s)) :=
    {U | ∃ (u₀ : Hdot d s) (r : ℝ), 0 < r ∧ U = Metric.ball u₀ r}
  have hbasis : TopologicalSpace.IsTopologicalBasis B :=
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (fun _ ⟨_, _, _, hU⟩ ↦ hU ▸ Metric.isOpen_ball)
      (fun u U hu hU ↦ by
        obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU u hu
        exact ⟨Metric.ball u r, ⟨u, r, hr, rfl⟩, Metric.mem_ball_self hr, hsub⟩)
  have hborel : (inferInstance : MeasurableSpace (Hdot d s)) = MeasurableSpace.generateFrom B := by
    rw [BorelSpace.measurable_eq (α := Hdot d s), hbasis.borel_eq_generateFrom]
  have hiff : Measurable (ofDistOrZero (d := d) (s := s)) ↔
      @Measurable _ _ _ (MeasurableSpace.generateFrom B) (ofDistOrZero (d := d) (s := s)) := by
    rw [← hborel]
  rw [hiff]; refine measurable_generateFrom ?_; rintro U ⟨u₀, r, hr, rfl⟩
  have hball : ofDistOrZero (d := d) (s := s) ⁻¹' Metric.ball u₀ r =
      ⋃ k : ℕ, {T : PeriodicVecDist d |
        ‖ofDistOrZero (s := s) T - u₀‖ ≤ r * (k : ℝ) / ((k : ℝ) + 1)} := by
    ext T
    simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hlt
      obtain ⟨k, hk⟩ := exists_nat_gt (r / (r - ‖ofDistOrZero (s := s) T - u₀‖))
      have hpos : 0 < r - ‖ofDistOrZero (s := s) T - u₀‖ := sub_pos.mpr hlt
      have hk' : r < (r - ‖ofDistOrZero (s := s) T - u₀‖) * ((k : ℝ) + 1) := by
        have := (div_lt_iff₀ hpos).mp (hk.trans (lt_add_one (k : ℝ))); linarith
      exact ⟨k, (le_div_iff₀ (by positivity)).mpr (by linarith)⟩
    · rintro ⟨k, hk⟩
      have hlt' : r * (k : ℝ) / ((k : ℝ) + 1) < r :=
        (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
      linarith
  rw [hball]
  refine MeasurableSet.iUnion fun k ↦ ?_
  set R : ℝ := r * (k : ℝ) / ((k : ℝ) + 1)
  have hR : 0 ≤ R := by positivity
  have heq : {T : PeriodicVecDist d | ‖ofDistOrZero (s := s) T - u₀‖ ≤ R} =
      ⋂ F : Finset (Fin d → ℤ),
        {T : PeriodicVecDist d |
          ∑ n ∈ F, (freqSq n : ℝ) ^ s *
            ‖Hdot.fourierCoeff (ofDistOrZero (s := s) T) n - Hdot.fourierCoeff u₀ n‖ ^ 2 ≤
            R ^ 2} := by
    ext T; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    set v : Hdot d s := ofDistOrZero (s := s) T - u₀
    have hsq_iff : ‖v‖ ≤ R ↔ ‖v‖ ^ 2 ≤ R ^ 2 :=
      ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg v) h 2, fun h ↦ by nlinarith [norm_nonneg v]⟩
    rw [hsq_iff, Hdot.norm_sq_eq_tsum v]
    exact ⟨fun h F ↦ by
        simpa [v] using
          ((Hdot.summable_fourierCoeff v).sum_le_tsum F (fun _ _ ↦ by positivity)).trans h,
      fun h ↦ Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun F ↦ by simpa [v] using h F⟩
  rw [heq]
  exact MeasurableSet.iInter fun F ↦
    (Finset.measurable_sum F fun n _ ↦
      ((((measurable_fourierCoeff_ofDistOrZero n).sub_const _).norm).pow_const 2).const_mul _)
      measurableSet_Iic

/-- Property `(M1)`: the distributional inclusion
$\dot{H}^s(\mathbb{T}^d) \hookrightarrow \mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$ is a Borel
measurable embedding; in particular, $\dot{H}^s(\mathbb{T}^d)$ is a Borel subset of
$\mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$ whose Borel $\sigma$-algebra coincides with the subspace
trace of the Borel $\sigma$-algebra of $\mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$. -/
theorem Hdot.measurableEmbedding_toDist {d : ℕ} {s : ℝ} :
    MeasurableEmbedding (Hdot.toDist (d := d) (s := s)) := by
  refine ⟨Hdot.toDist_injective, Hdot.continuous_toDist.measurable, fun A hA ↦ ?_⟩
  have himg : Hdot.toDist '' A =
      Set.range (Hdot.toDist (d := d) (s := s)) ∩ ofDistOrZero (s := s) ⁻¹' A := by
    ext T; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_range, Set.mem_preimage]
    exact ⟨fun ⟨u, huA, hEq⟩ ↦ ⟨⟨u, hEq⟩, hEq ▸ by simpa [ofDistOrZero_toDist] using huA⟩,
      fun ⟨⟨u, hEq⟩, hpre⟩ ↦ ⟨u, by simpa [← hEq, ofDistOrZero_toDist] using hpre, hEq⟩⟩
  rw [himg]
  exact Hdot.measurableSet_range_toDist.inter (measurable_ofDistOrZero hA)

/-! ### 2. Leray Projection `lerayProj` and Divergence-Free Subspace -/

private theorem norm_hdot_le_of_fourier {d : ℕ} {s₁ s₂ C : ℝ} (hC : 0 ≤ C) {u : Hdot d s₁}
    {v : Hdot d s₂}
    (hbd : ∀ n : Fin d → ℤ,
      (freqSq n : ℝ) ^ s₂ * ‖Hdot.fourierCoeff v n‖ ^ 2 ≤
        C ^ 2 * ((freqSq n : ℝ) ^ s₁ * ‖Hdot.fourierCoeff u n‖ ^ 2)) :
    ‖v‖ ≤ C * ‖u‖ := by
  have hsq : ‖v‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [Hdot.norm_sq_eq_tsum, mul_pow, Hdot.norm_sq_eq_tsum u, ← tsum_mul_left]
    exact Summable.tsum_le_tsum hbd (Hdot.summable_fourierCoeff v)
      ((Hdot.summable_fourierCoeff u).mul_left (C ^ 2))
  nlinarith [norm_nonneg v, mul_nonneg hC (norm_nonneg u)]

private def mkHdotCLM {d : ℕ} {s₁ s₂ : ℝ} (m : (Fin d → ℤ) → CVec d → CVec d)
    (hm0 : m 0 0 = 0) (hadd : ∀ n u v, m n (u + v) = m n u + m n v)
    (hsmul : ∀ n (r : ℝ) v, m n (r • v) = r • m n v)
    (hherm : ∀ n v, cvecConj (m n v) = m (-n) (cvecConj v)) (C : ℝ) (hC : 0 ≤ C)
    (hbd : ∀ (u : Hdot d s₁) (n : Fin d → ℤ),
      (freqSq n : ℝ) ^ s₂ * ‖m n (Hdot.fourierCoeff u n)‖ ^ 2 ≤
        C ^ 2 * ((freqSq n : ℝ) ^ s₁ * ‖Hdot.fourierCoeff u n‖ ^ 2)) :
    Hdot d s₁ →L[ℝ] Hdot d s₂ :=
  let elem (u : Hdot d s₁) : Hdot d s₂ :=
    Hdot.ofFourierModes (fun n ↦ m n (Hdot.fourierCoeff u n))
      (by rw [Hdot.fourierCoeff_zero, hm0]) (fun n ↦ by rw [hherm, Hdot.cvecConj_fourierCoeff])
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (hbd u)
        ((Hdot.summable_fourierCoeff u).mul_left (C ^ 2)))
  LinearMap.mkContinuous
    { toFun := elem
      map_add' := fun u v ↦ Hdot.ext_fourierCoeff fun n ↦ by simp [elem, hadd]
      map_smul' := fun r u ↦ Hdot.ext_fourierCoeff fun n ↦ by simp [elem, hsmul] }
    C fun u ↦ norm_hdot_le_of_fourier hC fun n ↦ by simpa [elem] using hbd u n

private theorem fourierCoeff_mkHdotCLM {d : ℕ} {s₁ s₂ : ℝ} (m : (Fin d → ℤ) → CVec d → CVec d)
    (hm0 : m 0 0 = 0) (hadd : ∀ n u v, m n (u + v) = m n u + m n v)
    (hsmul : ∀ n (r : ℝ) v, m n (r • v) = r • m n v)
    (hherm : ∀ n v, cvecConj (m n v) = m (-n) (cvecConj v)) (C : ℝ) (hC : 0 ≤ C)
    (hbd : ∀ (u : Hdot d s₁) (n : Fin d → ℤ),
      (freqSq n : ℝ) ^ s₂ * ‖m n (Hdot.fourierCoeff u n)‖ ^ 2 ≤
        C ^ 2 * ((freqSq n : ℝ) ^ s₁ * ‖Hdot.fourierCoeff u n‖ ^ 2))
    (u : Hdot d s₁) (n : Fin d → ℤ) :
    Hdot.fourierCoeff (mkHdotCLM m hm0 hadd hsmul hherm C hC hbd u) n =
      m n (Hdot.fourierCoeff u n) :=
  Hdot.fourierCoeff_ofFourierModes _ _ _ _ n

private theorem modeProjVec_real_smul {d : ℕ} (n : Fin d → ℤ) (r : ℝ) (v : CVec d) :
    modeProjVec n (r • v) = r • modeProjVec n v := by
  have heq (w : CVec d) : (r • w : CVec d) = (r : ℂ) • w := by ext i; simp [Complex.real_smul]
  rw [heq, heq, modeProjVec_smul]

/-- Leray orthogonal projection $\Pi : \dot{H}^s(\mathbb{T}^d) \to \dot{H}^s(\mathbb{T}^d)$ onto
divergence-free periodic vector fields. -/
def lerayProj {d : ℕ} {s : ℝ} : Hdot d s →L[ℝ] Hdot d s :=
  mkHdotCLM modeProjVec (by simp) modeProjVec_add modeProjVec_real_smul (fun _ _ ↦ by simp)
    1 zero_le_one fun u n ↦ by
      rw [one_pow, one_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_modeProjVec_le n (Hdot.fourierCoeff u n)) 2)
        (by positivity)

@[simp]
theorem fourierCoeff_lerayProj {d : ℕ} {s : ℝ} (u : Hdot d s) (n : Fin d → ℤ) :
    Hdot.fourierCoeff (lerayProj u) n = modeProjVec n (Hdot.fourierCoeff u n) :=
  fourierCoeff_mkHdotCLM _ _ _ _ _ _ _ _ u n

/-- Contraction bound $\|\Pi u\|_{\dot{H}^s} \le \|u\|_{\dot{H}^s}$ for the Leray projection. -/
theorem norm_lerayProj_le {d : ℕ} {s : ℝ} (u : Hdot d s) : ‖lerayProj u‖ ≤ ‖u‖ := by
  simpa using norm_hdot_le_of_fourier zero_le_one fun n ↦ by
    rw [one_pow, one_mul, fourierCoeff_lerayProj]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_modeProjVec_le n _) 2) (by positivity)

@[simp]
theorem lerayProj_idem {d : ℕ} {s : ℝ} (u : Hdot d s) :
    lerayProj (lerayProj u) = lerayProj u :=
  Hdot.ext_fourierCoeff fun n ↦ by simp

/-- Self-adjointness $\langle \Pi u, v \rangle_{\dot{H}^s} = \langle u, \Pi v \rangle_{\dot{H}^s}$
of the Leray projection. -/
theorem inner_lerayProj_left {d : ℕ} {s : ℝ} (u v : Hdot d s) :
    ⟪lerayProj u, v⟫_ℝ = ⟪u, lerayProj v⟫_ℝ := by
  rw [Hdot.inner_eq_tsum, Hdot.inner_eq_tsum]; congr 1; funext n; simp [inner_modeProjVec_left]

@[simp]
theorem lerayProj_embed {d : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : Hdot d s₂) :
    Hdot.embed h (lerayProj u) = lerayProj (Hdot.embed h u) :=
  Hdot.ext_fourierCoeff fun n ↦ by simp

/-- Divergence-freeness predicate $\hat{u}(n) \cdot n = 0$ on $\dot{H}^s(\mathbb{T}^d)$. -/
def IsDivFree {d : ℕ} {s : ℝ} (u : Hdot d s) : Prop :=
  ∀ n : Fin d → ℤ, cvecDot (Hdot.fourierCoeff u n) (freqCVec n) = 0

theorem isDivFree_def {d : ℕ} {s : ℝ} (u : Hdot d s) :
    IsDivFree u ↔ ∀ n : Fin d → ℤ, cvecDot (Hdot.fourierCoeff u n) (freqCVec n) = 0 := Iff.rfl

@[simp] theorem isDivFree_zero {d : ℕ} {s : ℝ} : IsDivFree (0 : Hdot d s) := fun _ ↦ by simp

@[simp] theorem isDivFree_lerayProj {d : ℕ} {s : ℝ} (u : Hdot d s) : IsDivFree (lerayProj u) :=
  fun _ ↦ by simp

/-- A Sobolev vector field $u \in \dot{H}^s(\mathbb{T}^d)$ is divergence-free if and only if
$\Pi u = u$. -/
theorem isDivFree_iff_lerayProj_eq_self {d : ℕ} {s : ℝ} {u : Hdot d s} :
    IsDivFree u ↔ lerayProj u = u := by
  constructor
  · intro hu; refine Hdot.ext_fourierCoeff fun n ↦ ?_
    rw [fourierCoeff_lerayProj, modeProjVec_def]; split_ifs with hn
    · subst hn; simp
    · simp [hu n]
  · intro h; rw [← h]; exact isDivFree_lerayProj u

@[simp] theorem isDivFree_embed_iff {d : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) {u : Hdot d s₂} :
    IsDivFree (Hdot.embed h u) ↔ IsDivFree u := by simp [isDivFree_def]

/-- Divergence-freeness in $\dot{H}^s(\mathbb{T}^d)$ agrees with distributional divergence-freeness
in $\mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$. -/
theorem isDivFree_iff_isDivFreeDist {d : ℕ} {s : ℝ} {u : Hdot d s} :
    IsDivFree u ↔ IsDivFreeDist u.toDist := by simp [isDivFree_def]

/-- A smooth mean-zero vector field is divergence-free in $\dot{H}^s(\mathbb{T}^d)$ if and only if
its classical periodic divergence `torusDiv f` vanishes identically. -/
theorem isDivFree_ofSmooth_iff {d : ℕ} {s : ℝ} {f : Torus d → Vec d} (hf : IsSmoothVec f)
    (h0 : vecFourierCoeff f 0 = 0) :
    IsDivFree (Hdot.ofSmooth s f hf h0) ↔ torusDiv f = 0 := by
  constructor
  · intro hdiv
    have hceq := TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
      ((isSmoothScalar_def _).mp hf.torusDiv)
      ((isSmoothScalar_def _).mp (isSmoothScalar_zero (d := d))) fun n ↦ by
        have hn := hdiv n; rw [Hdot.fourierCoeff_ofSmooth] at hn
        rw [mFourierCoeff_torusDiv hf n, hn]; simp [mFourierCoeff]
    funext z; simpa using congrArg Complex.re (congrFun hceq z)
  · intro hdiv n; rw [Hdot.fourierCoeff_ofSmooth]
    have hm := mFourierCoeff_torusDiv hf n; rw [hdiv] at hm
    have h0' : I * cvecDot (vecFourierCoeff f n) (freqCVec n) = 0 := by
      simpa [mFourierCoeff] using hm.symm
    exact (mul_eq_zero.mp h0').resolve_left Complex.I_ne_zero

/-- Closed $\mathbb{R}$-submodule $\dot{H}^s_{\mathrm{div}}(\mathbb{T}^d)$ of divergence-free
homogeneous Sobolev vector fields. -/
def HdotDiv (d : ℕ) (s : ℝ) : Submodule ℝ (Hdot d s) where
  carrier := {u | IsDivFree u}
  zero_mem' := isDivFree_zero
  add_mem' {u v} hu hv := isDivFree_iff_lerayProj_eq_self.mpr <| by
    rw [map_add, isDivFree_iff_lerayProj_eq_self.mp hu, isDivFree_iff_lerayProj_eq_self.mp hv]
  smul_mem' r u hu := isDivFree_iff_lerayProj_eq_self.mpr <| by
    rw [map_smul, isDivFree_iff_lerayProj_eq_self.mp hu]

@[simp] theorem mem_hdotDiv_iff {d : ℕ} {s : ℝ} {u : Hdot d s} :
    u ∈ HdotDiv d s ↔ IsDivFree u := Iff.rfl

/-- The divergence-free Sobolev submodule $\dot{H}^s_{\mathrm{div}}(\mathbb{T}^d)$ is closed in
$\dot{H}^s(\mathbb{T}^d)$. -/
theorem isClosed_hdotDiv {d : ℕ} {s : ℝ} : IsClosed (HdotDiv d s : Set (Hdot d s)) := by
  rw [show (HdotDiv d s : Set (Hdot d s)) = {u | lerayProj u = u} from
    Set.ext fun _ ↦ isDivFree_iff_lerayProj_eq_self]
  exact isClosed_eq lerayProj.continuous continuous_id

/-- The set of divergence-free fields in $\dot{H}^s(\mathbb{T}^d)$ is Borel measurable. -/
theorem measurableSet_isDivFree {d : ℕ} {s : ℝ} :
    MeasurableSet {u : Hdot d s | IsDivFree u} := isClosed_hdotDiv.measurableSet

/-! ### 3. Heat Semigroup `heatSemigroup` and Parabolic Smoothing -/

private theorem exp_neg_max_le_one {d : ℕ} (t : ℝ) (n : Fin d → ℤ) :
    Real.exp (-max t 0 * (freqSq n : ℝ)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith [le_max_right t 0, Nat.cast_nonneg (α := ℝ) (freqSq n)])

/-- Periodic heat propagator $S(t) = \mathrm{e}^{\max(t, 0)\Delta} : \dot{H}^s(\mathbb{T}^d) \to
\dot{H}^s(\mathbb{T}^d)$ acting by Fourier multiplier $\mathrm{e}^{-\max(t, 0)|n|^2}$. -/
def heatSemigroup {d : ℕ} {s : ℝ} (t : ℝ) : Hdot d s →L[ℝ] Hdot d s :=
  mkHdotCLM (fun n v ↦ Real.exp (-max t 0 * (freqSq n : ℝ)) • v) (by simp)
    (fun _ _ _ ↦ smul_add _ _ _) (fun _ _ _ ↦ smul_comm _ _ _) (fun _ _ ↦ by simp)
    1 zero_le_one fun u n ↦ by
      rw [one_pow, one_mul]
      have hle : ‖Real.exp (-max t 0 * (freqSq n : ℝ)) • Hdot.fourierCoeff u n‖ ≤
          ‖Hdot.fourierCoeff u n‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_left (norm_nonneg _) (exp_neg_max_le_one t n)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) (by positivity)

/-- Fourier multiplier formula for `heatSemigroup` at arbitrary $t \in \mathbb{R}$. -/
theorem fourierCoeff_heatSemigroup {d : ℕ} {s : ℝ} (t : ℝ) (u : Hdot d s) (n : Fin d → ℤ) :
    Hdot.fourierCoeff (heatSemigroup t u) n =
      Real.exp (-max t 0 * (freqSq n : ℝ)) • Hdot.fourierCoeff u n :=
  fourierCoeff_mkHdotCLM _ _ _ _ _ _ _ _ u n

@[simp]
theorem fourierCoeff_heatSemigroup_of_nonneg {d : ℕ} {s t : ℝ} (ht : 0 ≤ t) (u : Hdot d s)
    (n : Fin d → ℤ) :
    Hdot.fourierCoeff (heatSemigroup t u) n =
      Real.exp (-t * (freqSq n : ℝ)) • Hdot.fourierCoeff u n := by
  rw [fourierCoeff_heatSemigroup, max_eq_left ht]

@[simp] theorem heatSemigroup_zero {d : ℕ} {s : ℝ} (u : Hdot d s) : heatSemigroup 0 u = u :=
  Hdot.ext_fourierCoeff fun n ↦ by simp

/-- For $t \le 0$, the clamped heat propagator `heatSemigroup t` acts as the identity. -/
theorem heatSemigroup_of_nonpos {d : ℕ} {s t : ℝ} (ht : t ≤ 0) (u : Hdot d s) :
    heatSemigroup t u = u :=
  Hdot.ext_fourierCoeff fun n ↦ by simp [fourierCoeff_heatSemigroup, max_eq_right ht]

/-- Semigroup law $S(t_1 + t_2) u = S(t_1)(S(t_2) u)$ for $t_1, t_2 \ge 0$. -/
theorem heatSemigroup_add {d : ℕ} {s t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (u : Hdot d s) :
    heatSemigroup (t₁ + t₂) u = heatSemigroup t₁ (heatSemigroup t₂ u) :=
  Hdot.ext_fourierCoeff fun n ↦ by
    rw [fourierCoeff_heatSemigroup_of_nonneg (add_nonneg ht₁ ht₂),
      fourierCoeff_heatSemigroup_of_nonneg ht₁, fourierCoeff_heatSemigroup_of_nonneg ht₂,
      smul_smul, ← Real.exp_add]
    exact congrArg (· • Hdot.fourierCoeff u n) (congrArg Real.exp (by ring))

/-- Contraction bound $\|S(t) u\|_{\dot{H}^s} \le \|u\|_{\dot{H}^s}$ on
$\dot{H}^s(\mathbb{T}^d)$. -/
theorem norm_heatSemigroup_le {d : ℕ} {s : ℝ} (t : ℝ) (u : Hdot d s) :
    ‖heatSemigroup t u‖ ≤ ‖u‖ := by
  simpa using norm_hdot_le_of_fourier zero_le_one fun n ↦ by
    rw [one_pow, one_mul, fourierCoeff_heatSemigroup]
    have hle : ‖Real.exp (-max t 0 * (freqSq n : ℝ)) • Hdot.fourierCoeff u n‖ ≤
        ‖Hdot.fourierCoeff u n‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (exp_neg_max_le_one t n)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) (by positivity)

private theorem inner_real_smul_cvec {d : ℕ} (r : ℝ) (u v : CVec d) :
    ⟪r • u, v⟫_ℂ = ⟪u, r • v⟫_ℂ := by
  have heq (w : CVec d) : (r • w : CVec d) = (r : ℂ) • w := by ext i; simp [Complex.real_smul]
  rw [heq, heq, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

/-- Self-adjointness $\langle S(t) u, v \rangle_{\dot{H}^s} =
\langle u, S(t) v \rangle_{\dot{H}^s}$ of the heat propagator. -/
theorem inner_heatSemigroup_self_adjoint {d : ℕ} {s : ℝ} (t : ℝ) (u v : Hdot d s) :
    ⟪heatSemigroup t u, v⟫_ℝ = ⟪u, heatSemigroup t v⟫_ℝ := by
  rw [Hdot.inner_eq_tsum, Hdot.inner_eq_tsum]; congr 1; funext n
  simp only [fourierCoeff_heatSemigroup, inner_real_smul_cvec]

@[simp] theorem lerayProj_heatSemigroup {d : ℕ} {s : ℝ} (t : ℝ) (u : Hdot d s) :
    lerayProj (heatSemigroup t u) = heatSemigroup t (lerayProj u) :=
  Hdot.ext_fourierCoeff fun n ↦ by simp [fourierCoeff_heatSemigroup, modeProjVec_real_smul]

/-- The heat propagator preserves divergence-freeness. -/
theorem isDivFree_heatSemigroup {d : ℕ} {s : ℝ} (t : ℝ) {u : Hdot d s} (hu : IsDivFree u) :
    IsDivFree (heatSemigroup t u) := by
  rw [isDivFree_iff_lerayProj_eq_self] at hu ⊢; rw [lerayProj_heatSemigroup, hu]

@[simp] theorem heatSemigroup_embed {d : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (t : ℝ) (u : Hdot d s₂) :
    Hdot.embed h (heatSemigroup t u) = heatSemigroup t (Hdot.embed h u) :=
  Hdot.ext_fourierCoeff fun n ↦ by simp [fourierCoeff_heatSemigroup]

/-- Strong continuity $t \mapsto S(t) u$ of the heat propagator on all of $\mathbb{R}$. -/
theorem continuous_heatSemigroup_apply {d : ℕ} {s : ℝ} (u : Hdot d s) :
    Continuous (fun t : ℝ ↦ heatSemigroup t u) := by
  rw [continuous_iff_continuousAt]; intro t₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let f : ℝ → (Fin d → ℤ) → ℝ := fun t n ↦
    (Real.exp (-max t 0 * (freqSq n : ℝ)) - Real.exp (-max t₀ 0 * (freqSq n : ℝ))) ^ 2 *
      ((freqSq n : ℝ) ^ s * ‖Hdot.fourierCoeff u n‖ ^ 2)
  have htsum : ∀ t : ℝ, ‖heatSemigroup t u - heatSemigroup t₀ u‖ ^ 2 = ∑' n, f t n := fun t ↦ by
    rw [Hdot.norm_sq_eq_tsum]; congr 1; funext n
    rw [Hdot.fourierCoeff_sub, fourierCoeff_heatSemigroup, fourierCoeff_heatSemigroup, ← sub_smul,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have htend_sq : Tendsto (fun t : ℝ ↦ ‖heatSemigroup t u - heatSemigroup t₀ u‖ ^ 2)
      (𝓝 t₀) (𝓝 0) := by
    simp_rw [htsum]; rw [show (0 : ℝ) = ∑' _ : Fin d → ℤ, (0 : ℝ) by simp]
    refine tendsto_tsum_of_dominated_convergence ((Hdot.summable_fourierCoeff u).mul_left 4)
      (fun n ↦ ?_) (Eventually.of_forall fun t n ↦ ?_)
    · have hc : Continuous (fun t : ℝ ↦ f t n) := by dsimp only [f]; fun_prop
      simpa [f] using (hc.continuousAt (x := t₀)).tendsto
    · rw [Real.norm_of_nonneg (by dsimp only [f]; positivity)]
      exact mul_le_mul_of_nonneg_right
        (by nlinarith [Real.exp_pos (-max t 0 * (freqSq n : ℝ)), exp_neg_max_le_one t n,
          Real.exp_pos (-max t₀ 0 * (freqSq n : ℝ)), exp_neg_max_le_one t₀ n])
        (by positivity)
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp htend_sq

/-- Joint continuity $(t, u) \mapsto S(t) u$ of the heat propagator on
$\mathbb{R} \times \dot{H}^s(\mathbb{T}^d)$. -/
theorem continuous_heatSemigroup_pair {d : ℕ} {s : ℝ} :
    Continuous (fun p : ℝ × Hdot d s ↦ heatSemigroup p.1 p.2) := by
  rw [Metric.continuous_iff]; rintro ⟨t₀, u₀⟩ ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ₁, hδ₁, ht⟩ :=
    Metric.continuousAt_iff.mp (continuous_heatSemigroup_apply u₀).continuousAt (ε / 2) hε2
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁ hε2, fun ⟨t, u⟩ hp ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hp
  have ht' : ‖heatSemigroup t u₀ - heatSemigroup t₀ u₀‖ < ε / 2 := by
    simpa [dist_eq_norm] using ht (lt_of_lt_of_le hp.1 (min_le_left _ _))
  have hu' : ‖heatSemigroup t (u - u₀)‖ < ε / 2 := (norm_heatSemigroup_le t _).trans_lt
    (by simpa [dist_eq_norm] using lt_of_lt_of_le hp.2 (min_le_right _ _))
  have hsplit : heatSemigroup t u - heatSemigroup t₀ u₀ =
      heatSemigroup t (u - u₀) + (heatSemigroup t u₀ - heatSemigroup t₀ u₀) := by
    rw [map_sub]; abel
  rw [dist_eq_norm, hsplit]
  exact ((norm_add_le _ _).trans_lt (add_lt_add hu' ht')).trans_eq (add_halves ε)

private def smoothBoundConst (s₁ s₂ t : ℝ) : ℝ :=
  Real.sqrt (((⌈max (s₂ - s₁) 0⌉₊ : ℝ) / (2 * t)) ^ ⌈max (s₂ - s₁) 0⌉₊)

private theorem mode_heatSemigroupTo_le {d : ℕ} (s₁ s₂ : ℝ) {t : ℝ} (ht : 0 < t)
    (u : Hdot d s₁) (n : Fin d → ℤ) :
    (freqSq n : ℝ) ^ s₂ * ‖Real.exp (-t * (freqSq n : ℝ)) • Hdot.fourierCoeff u n‖ ^ 2 ≤
      (smoothBoundConst s₁ s₂ t) ^ 2 * ((freqSq n : ℝ) ^ s₁ * ‖Hdot.fourierCoeff u n‖ ^ 2) := by
  by_cases hn : n = 0
  · subst hn; simp
  · have h1 : (1 : ℝ) ≤ (freqSq n : ℝ) := Nat.one_le_cast.mpr (one_le_freqSq_iff.mpr hn)
    have hpos : 0 < (freqSq n : ℝ) := lt_of_lt_of_le zero_lt_one h1
    set k : ℕ := ⌈max (s₂ - s₁) 0⌉₊
    have hxk : (freqSq n : ℝ) ^ (s₂ - s₁) ≤ (freqSq n : ℝ) ^ k :=
      (Real.rpow_le_rpow_of_exponent_le h1 ((le_max_left _ _).trans (Nat.le_ceil _))).trans_eq
        (Real.rpow_natCast _ k)
    have hk_bd : (freqSq n : ℝ) ^ k * Real.exp (-2 * t * (freqSq n : ℝ)) ≤
        (smoothBoundConst s₁ s₂ t) ^ 2 := by
      rw [smoothBoundConst, Real.sq_sqrt (by positivity)]
      by_cases hk0 : k = 0
      · have hk' : ⌈max (s₂ - s₁) 0⌉₊ = 0 := hk0
        rw [hk0, hk', pow_zero, pow_zero, one_mul]
        exact Real.exp_le_one_iff.mpr (by nlinarith)
      · have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
        set y : ℝ := 2 * t * (freqSq n : ℝ) / (k : ℝ)
        have hy_exp : y ^ k ≤ Real.exp (2 * t * (freqSq n : ℝ)) :=
          (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp y]) k).trans_eq
            ((Real.exp_nat_mul y k).symm.trans
              (congrArg Real.exp (mul_div_cancel₀ (2 * t * (freqSq n : ℝ)) hk_pos.ne')))
        have hprod : (2 * t / (k : ℝ)) ^ k *
            ((freqSq n : ℝ) ^ k * Real.exp (-2 * t * (freqSq n : ℝ))) ≤ 1 := by
          have hy_pow : (2 * t / (k : ℝ)) ^ k * (freqSq n : ℝ) ^ k = y ^ k := by
            dsimp only [y]; rw [← mul_pow, div_mul_eq_mul_div]
          calc (2 * t / (k : ℝ)) ^ k *
                  ((freqSq n : ℝ) ^ k * Real.exp (-2 * t * (freqSq n : ℝ)))
              = y ^ k * Real.exp (-2 * t * (freqSq n : ℝ)) := by rw [← mul_assoc, hy_pow]
            _ ≤ Real.exp (2 * t * (freqSq n : ℝ)) * Real.exp (-2 * t * (freqSq n : ℝ)) :=
                mul_le_mul_of_nonneg_right hy_exp (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add]; simp
        have hinv : ((k : ℝ) / (2 * t)) ^ k * (2 * t / (k : ℝ)) ^ k = 1 := by
          rw [← mul_pow, show ((k : ℝ) / (2 * t)) * (2 * t / (k : ℝ)) = 1 by
            field_simp [hk_pos.ne', ht.ne'], one_pow]
        calc (freqSq n : ℝ) ^ k * Real.exp (-2 * t * (freqSq n : ℝ))
            = ((k : ℝ) / (2 * t)) ^ k *
                ((2 * t / (k : ℝ)) ^ k *
                  ((freqSq n : ℝ) ^ k * Real.exp (-2 * t * (freqSq n : ℝ)))) := by
                rw [← mul_assoc, hinv, one_mul]
          _ ≤ ((k : ℝ) / (2 * t)) ^ k * 1 := mul_le_mul_of_nonneg_left hprod (by positivity)
          _ = ((k : ℝ) / (2 * t)) ^ k := mul_one _
    have hbd := (mul_le_mul_of_nonneg_right hxk (Real.exp_pos _).le).trans hk_bd
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul _ 2,
      show ((2 : ℕ) : ℝ) * (-t * (freqSq n : ℝ)) = -2 * t * (freqSq n : ℝ) by push_cast; ring,
      show (freqSq n : ℝ) ^ s₂ = (freqSq n : ℝ) ^ (s₂ - s₁) * (freqSq n : ℝ) ^ s₁ by
        rw [← Real.rpow_add hpos, sub_add_cancel]]
    calc (freqSq n : ℝ) ^ (s₂ - s₁) * (freqSq n : ℝ) ^ s₁ *
            (Real.exp (-2 * t * (freqSq n : ℝ)) * ‖Hdot.fourierCoeff u n‖ ^ 2)
        = ((freqSq n : ℝ) ^ (s₂ - s₁) * Real.exp (-2 * t * (freqSq n : ℝ))) *
            ((freqSq n : ℝ) ^ s₁ * ‖Hdot.fourierCoeff u n‖ ^ 2) := by ring
      _ ≤ (smoothBoundConst s₁ s₂ t) ^ 2 *
            ((freqSq n : ℝ) ^ s₁ * ‖Hdot.fourierCoeff u n‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hbd (by positivity)

/-- Parabolic smoothing operator $S(t) : \dot{H}^{s_1}(\mathbb{T}^d) \to
\dot{H}^{s_2}(\mathbb{T}^d)$ for any $s_1, s_2 \in \mathbb{R}$ and $t > 0$. -/
def heatSemigroupTo {d : ℕ} (s₁ s₂ : ℝ) {t : ℝ} (ht : 0 < t) : Hdot d s₁ →L[ℝ] Hdot d s₂ :=
  mkHdotCLM (fun n v ↦ Real.exp (-t * (freqSq n : ℝ)) • v) (by simp)
    (fun _ _ _ ↦ smul_add _ _ _) (fun _ _ _ ↦ smul_comm _ _ _) (fun _ _ ↦ by simp)
    (smoothBoundConst s₁ s₂ t) (Real.sqrt_nonneg _) (mode_heatSemigroupTo_le s₁ s₂ ht)

@[simp]
theorem fourierCoeff_heatSemigroupTo {d : ℕ} (s₁ s₂ : ℝ) {t : ℝ} (ht : 0 < t) (u : Hdot d s₁)
    (n : Fin d → ℤ) :
    Hdot.fourierCoeff (heatSemigroupTo s₁ s₂ ht u) n =
      Real.exp (-t * (freqSq n : ℝ)) • Hdot.fourierCoeff u n :=
  fourierCoeff_mkHdotCLM _ _ _ _ _ _ _ _ u n

@[simp] theorem heatSemigroupTo_self {d : ℕ} (s : ℝ) {t : ℝ} (ht : 0 < t) (u : Hdot d s) :
    heatSemigroupTo s s ht u = heatSemigroup t u := Hdot.ext_fourierCoeff fun _ ↦ by simp [ht.le]

@[simp] theorem embed_heatSemigroupTo {d : ℕ} {s₁ s₂ s₃ : ℝ} (h : s₂ ≤ s₃) {t : ℝ} (ht : 0 < t)
    (u : Hdot d s₁) :
    Hdot.embed h (heatSemigroupTo s₁ s₃ ht u) = heatSemigroupTo s₁ s₂ ht u :=
  Hdot.ext_fourierCoeff fun _ ↦ by simp

@[simp] theorem heatSemigroupTo_embed {d : ℕ} {s₁ s₂ s₃ : ℝ} (h : s₁ ≤ s₂) {t : ℝ} (ht : 0 < t)
    (u : Hdot d s₂) :
    heatSemigroupTo s₁ s₃ ht (Hdot.embed h u) = heatSemigroupTo s₂ s₃ ht u :=
  Hdot.ext_fourierCoeff fun _ ↦ by simp

@[simp] theorem lerayProj_heatSemigroupTo {d : ℕ} (s₁ s₂ : ℝ) {t : ℝ} (ht : 0 < t)
    (u : Hdot d s₁) :
    lerayProj (heatSemigroupTo s₁ s₂ ht u) = heatSemigroupTo s₁ s₂ ht (lerayProj u) :=
  Hdot.ext_fourierCoeff fun _ ↦ by simp [modeProjVec_real_smul]

/-- Parabolic smoothing preserves divergence-freeness. -/
theorem isDivFree_heatSemigroupTo {d : ℕ} (s₁ s₂ : ℝ) {t : ℝ} (ht : 0 < t) {u : Hdot d s₁}
    (hu : IsDivFree u) : IsDivFree (heatSemigroupTo s₁ s₂ ht u) := by
  rw [isDivFree_iff_lerayProj_eq_self] at hu ⊢; rw [lerayProj_heatSemigroupTo, hu]

@[simp] theorem toDist_heatSemigroupTo {d : ℕ} (s₁ s₂ : ℝ) {t : ℝ} (ht : 0 < t) (u : Hdot d s₁) :
    Hdot.toDist (heatSemigroupTo s₁ s₂ ht u) = Hdot.toDist (heatSemigroup t u) :=
  PeriodicVecDist.ext_fourierCoeff fun _ ↦ by simp [ht.le]

/-- First-order parabolic smoothing bound $\|S(t) u\|_{\dot{H}^{s+1}} \le (2t)^{-1/2}
\|u\|_{\dot{H}^s}$ for $t > 0$. -/
theorem norm_heatSemigroupTo_add_one_le {d : ℕ} (s : ℝ) {t : ℝ} (ht : 0 < t) (u : Hdot d s) :
    ‖heatSemigroupTo s (s + 1) ht u‖ ≤ (Real.sqrt (2 * t))⁻¹ * ‖u‖ := by
  have hconst : smoothBoundConst s (s + 1) t = (Real.sqrt (2 * t))⁻¹ := by
    have hceil : ⌈max (s + 1 - s) 0⌉₊ = 1 := by rw [add_sub_cancel_left]; norm_num
    rw [smoothBoundConst, hceil]; simp [Real.sqrt_inv]
  rw [← hconst]
  exact norm_hdot_le_of_fourier (Real.sqrt_nonneg _) fun n ↦ by
    rw [fourierCoeff_heatSemigroupTo]
    exact mode_heatSemigroupTo_le s (s + 1) ht u n

/-- Arbitrary-order parabolic smoothing bound uniform on $[t_1, \infty)$ for any $t_1 > 0$. -/
theorem exists_norm_heatSemigroupTo_le_of_ge {d : ℕ} (s₁ s₂ : ℝ) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    ∃ C > 0, ∀ (t : ℝ) (ht : t₁ ≤ t) (u : Hdot d s₁),
      ‖heatSemigroupTo s₁ s₂ (lt_of_lt_of_le ht₁ ht) u‖ ≤ C * ‖u‖ := by
  set k : ℕ := ⌈max (s₂ - s₁) 0⌉₊
  have hpos : 0 < smoothBoundConst s₁ s₂ t₁ := by
    rw [smoothBoundConst, Real.sqrt_pos]
    by_cases hk0 : k = 0
    · simp [k, hk0]
    · exact pow_pos (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) (by positivity)) k
  refine ⟨smoothBoundConst s₁ s₂ t₁, hpos, fun t ht u ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ht₁ ht
  have hbd : ‖heatSemigroupTo s₁ s₂ ht_pos u‖ ≤ smoothBoundConst s₁ s₂ t * ‖u‖ :=
    norm_hdot_le_of_fourier (Real.sqrt_nonneg _) fun n ↦ by
      rw [fourierCoeff_heatSemigroupTo]
      exact mode_heatSemigroupTo_le s₁ s₂ ht_pos u n
  have hmono : smoothBoundConst s₁ s₂ t ≤ smoothBoundConst s₁ s₂ t₁ :=
    Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)) _)
  exact hbd.trans (mul_le_mul_of_nonneg_right hmono (norm_nonneg u))

/-! ### 4. Sobolev Differential Operators (`vecGradHdot`, `matDivHdot`, `torusLaplacian`) -/

private def vecGradMode {d : ℕ} (v : CVec d) (n : Fin d → ℤ) : CMat d :=
  WithLp.toLp 2 fun p : Fin d × Fin d ↦ I * (n p.1 : ℂ) * v p.2

private theorem norm_vecGradMode_sq {d : ℕ} (v : CVec d) (n : Fin d → ℤ) :
    ‖vecGradMode v n‖ ^ 2 = (freqSq n : ℝ) * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fintype.sum_prod_type, cast_freqSq_real, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [vecGradMode, PiLp.toLp_apply, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_intCast, mul_pow, sq_abs]

private theorem vecGradMode_energy_eq {d : ℕ} {s : ℝ} (u : Hdot d (s + 1)) (n : Fin d → ℤ) :
    (freqSq n : ℝ) ^ s * ‖vecGradMode (Hdot.fourierCoeff u n) n‖ ^ 2 =
      (freqSq n : ℝ) ^ (s + 1) * ‖Hdot.fourierCoeff u n‖ ^ 2 := by
  by_cases hn : n = 0
  · subst hn; have h0 : vecGradMode (Hdot.fourierCoeff u 0) 0 = 0 := by ext p; simp [vecGradMode]
    rw [h0, Hdot.fourierCoeff_zero, norm_zero]; simp
  · have hpos : 0 < (freqSq n : ℝ) := Nat.cast_pos.mpr (freqSq_pos_iff.mpr hn)
    rw [norm_vecGradMode_sq, ← mul_assoc, ← Real.rpow_add_one hpos.ne' s]

private def vecGradElem {d : ℕ} {s : ℝ} (u : Hdot d (s + 1)) : HdotMat d s :=
  HdotMat.ofFourierModes (fun n ↦ vecGradMode (Hdot.fourierCoeff u n) n)
    (by ext p; simp [vecGradMode])
    (fun n ↦ by
      ext p; have hc := congrArg (fun w : CVec d ↦ w p.2) (Hdot.cvecConj_fourierCoeff u n)
      simp only [cvecConj_apply] at hc
      simp only [cmatConj_apply, vecGradMode, PiLp.toLp_apply, map_mul, conj_I, map_intCast, hc,
        Pi.neg_apply, Int.cast_neg]; ring)
    ((Hdot.summable_fourierCoeff u).congr fun n ↦ (vecGradMode_energy_eq u n).symm)

/-- Bounded Sobolev vector gradient $\nabla : \dot{H}^{s+1}(\mathbb{T}^d) \to
\dot{H}^s(\mathbb{T}^d; (\mathbb{R}^d)^{\otimes 2})$. -/
def vecGradHdot {d : ℕ} {s : ℝ} : Hdot d (s + 1) →L[ℝ] HdotMat d s :=
  LinearMap.mkContinuous
    { toFun := vecGradElem
      map_add' := fun u v ↦ HdotMat.ext_fourierCoeff fun n ↦ by
        ext p; simp [vecGradElem, vecGradMode]; ring
      map_smul' := fun r u ↦ HdotMat.ext_fourierCoeff fun n ↦ by
        ext p; simp [vecGradElem, vecGradMode, Complex.real_smul]; ring }
    1 fun u ↦ by
      change ‖vecGradElem u‖ ≤ 1 * ‖u‖; rw [one_mul]
      have hsq : ‖vecGradElem u‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [HdotMat.norm_sq_eq_tsum, Hdot.norm_sq_eq_tsum u]
        simp only [vecGradElem, HdotMat.fourierCoeff_ofFourierModes, vecGradMode_energy_eq]
      nlinarith [norm_nonneg (vecGradElem u), norm_nonneg u]

@[simp]
theorem fourierCoeff_vecGradHdot_apply {d : ℕ} {s : ℝ} (u : Hdot d (s + 1)) (n : Fin d → ℤ)
    (p : Fin d × Fin d) :
    HdotMat.fourierCoeff (vecGradHdot u) n p = I * (n p.1 : ℂ) * Hdot.fourierCoeff u n p.2 := by
  change HdotMat.fourierCoeff (vecGradElem u) n p = _
  rw [vecGradElem, HdotMat.fourierCoeff_ofFourierModes]; rfl

/-- Isometric identity $\|\nabla u\|_{\dot{H}^s} = \|u\|_{\dot{H}^{s+1}}$ on homogeneous Sobolev
spaces. -/
@[simp]
theorem norm_vecGradHdot {d : ℕ} {s : ℝ} (u : Hdot d (s + 1)) : ‖vecGradHdot u‖ = ‖u‖ := by
  have hmode : ∀ n,
      HdotMat.fourierCoeff (vecGradHdot u) n = vecGradMode (Hdot.fourierCoeff u n) n :=
    fun n ↦ by ext p; simp [vecGradMode]
  have hsq : ‖vecGradHdot u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [HdotMat.norm_sq_eq_tsum, Hdot.norm_sq_eq_tsum u]
    congr 1; funext n; rw [hmode n, vecGradMode_energy_eq]
  nlinarith [norm_nonneg (vecGradHdot u), norm_nonneg u]

@[simp] theorem vecGradHdot_embed {d : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : Hdot d (s₂ + 1)) :
    vecGradHdot (Hdot.embed (by linarith : s₁ + 1 ≤ s₂ + 1) u) =
      HdotMat.embed h (vecGradHdot u) :=
  HdotMat.ext_fourierCoeff fun n ↦ by ext p; simp

/-- Mean-zero property of the classical gradient of any smooth periodic vector field. -/
theorem matFourierCoeff_torusVecGrad_zero {d : ℕ} {u : Torus d → Vec d} (hu : IsSmoothVec u) :
    matFourierCoeff (torusVecGrad u) 0 = 0 := by
  ext p; rw [matFourierCoeff_torusVecGrad hu]; simp

/-- Compatibility of `vecGradHdot` with `torusVecGrad` on smooth mean-zero vector fields. -/
theorem vecGradHdot_ofSmooth {d : ℕ} {s : ℝ} (u : Torus d → Vec d) (hu : IsSmoothVec u)
    (hu0 : vecFourierCoeff u 0 = 0) :
    vecGradHdot (Hdot.ofSmooth (s + 1) u hu hu0) =
      HdotMat.ofSmooth s (torusVecGrad u) hu.torusVecGrad (matFourierCoeff_torusVecGrad_zero hu) :=
  HdotMat.ext_fourierCoeff fun n ↦ by
    ext p; rw [fourierCoeff_vecGradHdot_apply, HdotMat.fourierCoeff_ofSmooth,
      Hdot.fourierCoeff_ofSmooth, matFourierCoeff_torusVecGrad hu]

private def matDivMode {d : ℕ} (M : CMat d) (n : Fin d → ℤ) : CVec d :=
  WithLp.toLp 2 fun i : Fin d ↦ ∑ j : Fin d, I * (n j : ℂ) * M (j, i)

private theorem norm_matDivMode_sq_le {d : ℕ} (M : CMat d) (n : Fin d → ℤ) :
    ‖matDivMode M n‖ ^ 2 ≤ (freqSq n : ℝ) * ‖M‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fintype.sum_prod_type]
  have hcol : ∀ i : Fin d, ‖matDivMode M n i‖ ^ 2 ≤
      (freqSq n : ℝ) * ∑ j : Fin d, ‖M (j, i)‖ ^ 2 := fun i ↦ by
    let col : CVec d := WithLp.toLp 2 fun j ↦ M (j, i)
    have hdot : matDivMode M n i = I * cvecDot (freqCVec n) col := by
      simp only [matDivMode, PiLp.toLp_apply, cvecDot_def, freqCVec_apply, col, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hcol_sq : ‖col‖ ^ 2 = ∑ j : Fin d, ‖M (j, i)‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    calc ‖matDivMode M n i‖ ^ 2
        = ‖cvecDot (freqCVec n) col‖ ^ 2 := by rw [hdot, norm_mul, Complex.norm_I, one_mul]
      _ ≤ (‖freqCVec n‖ * ‖col‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_cvecDot_le _ _) 2
      _ = (freqSq n : ℝ) * ∑ j : Fin d, ‖M (j, i)‖ ^ 2 := by rw [mul_pow, norm_freqCVec_sq, hcol_sq]
  calc ∑ i : Fin d, ‖matDivMode M n i‖ ^ 2
      ≤ ∑ i : Fin d, (freqSq n : ℝ) * ∑ j : Fin d, ‖M (j, i)‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hcol i
    _ = (freqSq n : ℝ) * ∑ j : Fin d, ∑ i : Fin d, ‖M (j, i)‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]

private theorem matDivMode_energy_le {d : ℕ} {s : ℝ} (F : HdotMat d (s + 1)) (n : Fin d → ℤ) :
    (freqSq n : ℝ) ^ s * ‖matDivMode (HdotMat.fourierCoeff F n) n‖ ^ 2 ≤
      (freqSq n : ℝ) ^ (s + 1) * ‖HdotMat.fourierCoeff F n‖ ^ 2 := by
  by_cases hn : n = 0
  · subst hn; have h0 : matDivMode (HdotMat.fourierCoeff F 0) 0 = 0 := by ext i; simp [matDivMode]
    rw [h0, HdotMat.fourierCoeff_zero, norm_zero]; simp
  · have hpos : 0 < (freqSq n : ℝ) := Nat.cast_pos.mpr (freqSq_pos_iff.mpr hn)
    calc (freqSq n : ℝ) ^ s * ‖matDivMode (HdotMat.fourierCoeff F n) n‖ ^ 2
        ≤ (freqSq n : ℝ) ^ s * ((freqSq n : ℝ) * ‖HdotMat.fourierCoeff F n‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (norm_matDivMode_sq_le _ n) (by positivity)
      _ = (freqSq n : ℝ) ^ (s + 1) * ‖HdotMat.fourierCoeff F n‖ ^ 2 := by
          rw [← mul_assoc, ← Real.rpow_add_one hpos.ne' s]

private def matDivElem {d : ℕ} {s : ℝ} (F : HdotMat d (s + 1)) : Hdot d s :=
  Hdot.ofFourierModes (fun n ↦ matDivMode (HdotMat.fourierCoeff F n) n)
    (by ext i; simp [matDivMode])
    (fun n ↦ by
      ext i; simp only [cvecConj_apply, matDivMode, PiLp.toLp_apply, map_sum, map_mul, conj_I,
        map_intCast, Pi.neg_apply, Int.cast_neg]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hc := congrArg (fun M : CMat d ↦ M (j, i)) (HdotMat.cmatConj_fourierCoeff F n)
      simp only [cmatConj_apply] at hc; rw [hc]; ring)
    (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (matDivMode_energy_le F)
      (HdotMat.summable_fourierCoeff F))

/-- Bounded Sobolev matrix divergence $\nabla\cdot :
\dot{H}^{s+1}(\mathbb{T}^d; (\mathbb{R}^d)^{\otimes 2}) \to \dot{H}^s(\mathbb{T}^d)$. -/
def matDivHdot {d : ℕ} {s : ℝ} : HdotMat d (s + 1) →L[ℝ] Hdot d s :=
  LinearMap.mkContinuous
    { toFun := matDivElem
      map_add' := fun F G ↦ Hdot.ext_fourierCoeff fun n ↦ by
        ext i; simp [matDivElem, matDivMode, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r F ↦ Hdot.ext_fourierCoeff fun n ↦ by
        ext i; simp only [RingHom.id_apply, Hdot.fourierCoeff_smul, matDivElem,
          Hdot.fourierCoeff_ofFourierModes, HdotMat.fourierCoeff_smul, matDivMode,
          PiLp.toLp_apply, PiLp.smul_apply, Complex.real_smul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
    1 fun F ↦ by
      change ‖matDivElem F‖ ≤ 1 * ‖F‖; rw [one_mul]
      have hsq : ‖matDivElem F‖ ^ 2 ≤ ‖F‖ ^ 2 := by
        rw [Hdot.norm_sq_eq_tsum, HdotMat.norm_sq_eq_tsum F]
        simp only [matDivElem, Hdot.fourierCoeff_ofFourierModes]
        exact Summable.tsum_le_tsum (matDivMode_energy_le F)
          (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (matDivMode_energy_le F)
            (HdotMat.summable_fourierCoeff F))
          (HdotMat.summable_fourierCoeff F)
      nlinarith [norm_nonneg (matDivElem F), norm_nonneg F]

@[simp]
theorem fourierCoeff_matDivHdot_apply {d : ℕ} {s : ℝ} (F : HdotMat d (s + 1)) (n : Fin d → ℤ)
    (i : Fin d) :
    Hdot.fourierCoeff (matDivHdot F) n i =
      ∑ j : Fin d, I * (n j : ℂ) * HdotMat.fourierCoeff F n (j, i) := by
  change Hdot.fourierCoeff (matDivElem F) n i = _
  rw [matDivElem, Hdot.fourierCoeff_ofFourierModes]; rfl

/-- Contraction bound $\|\nabla\cdot F\|_{\dot{H}^s} \le \|F\|_{\dot{H}^{s+1}}$ for `matDivHdot`. -/
theorem norm_matDivHdot_le_self {d : ℕ} {s : ℝ} (F : HdotMat d (s + 1)) :
    ‖matDivHdot F‖ ≤ ‖F‖ := by
  have hsq : ‖matDivHdot F‖ ^ 2 ≤ ‖F‖ ^ 2 := by
    rw [Hdot.norm_sq_eq_tsum, HdotMat.norm_sq_eq_tsum F]
    have hmode : ∀ n,
        Hdot.fourierCoeff (matDivHdot F) n = matDivMode (HdotMat.fourierCoeff F n) n :=
      fun n ↦ by ext i; simp [matDivMode]
    simp_rw [hmode]
    exact Summable.tsum_le_tsum (matDivMode_energy_le F)
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (matDivMode_energy_le F)
        (HdotMat.summable_fourierCoeff F))
      (HdotMat.summable_fourierCoeff F)
  nlinarith [norm_nonneg (matDivHdot F), norm_nonneg F]

/-- Dimension-scaled norm bound $\|\nabla\cdot F\|_{\dot{H}^s} \le \sqrt{d}\,\|F\|_{\dot{H}^{s+1}}$
for `matDivHdot`. -/
theorem norm_matDivHdot_le {d : ℕ} {s : ℝ} (F : HdotMat d (s + 1)) :
    ‖matDivHdot F‖ ≤ Real.sqrt d * ‖F‖ := by
  by_cases hd : d = 0
  · subst hd
    have hz : matDivHdot F = 0 := Hdot.ext_fourierCoeff fun _ ↦ by ext i; exact Fin.elim0 i
    simp [hz]
  · have h1 : (1 : ℝ) ≤ Real.sqrt d :=
      (Real.sqrt_one.symm).trans_le
        (Real.sqrt_le_sqrt (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hd)))
    calc ‖matDivHdot F‖ ≤ 1 * ‖F‖ := by simpa using norm_matDivHdot_le_self F
      _ ≤ Real.sqrt d * ‖F‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg F)

@[simp] theorem matDivHdot_embed {d : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (F : HdotMat d (s₂ + 1)) :
    matDivHdot (HdotMat.embed (by linarith : s₁ + 1 ≤ s₂ + 1) F) =
      Hdot.embed h (matDivHdot F) :=
  Hdot.ext_fourierCoeff fun n ↦ by ext i; simp

/-- Mean-zero property of the classical matrix divergence of any smooth periodic matrix field. -/
theorem vecFourierCoeff_torusMatDiv_zero {d : ℕ} {F : Torus d → Mat d} (hF : IsSmoothMat F) :
    vecFourierCoeff (torusMatDiv F) 0 = 0 := by
  ext i; rw [vecFourierCoeff_torusMatDiv hF]; simp

/-- Compatibility of `matDivHdot` with `torusMatDiv` on smooth mean-zero matrix fields. -/
theorem matDivHdot_ofSmooth {d : ℕ} {s : ℝ} (F : Torus d → Mat d) (hF : IsSmoothMat F)
    (hF0 : matFourierCoeff F 0 = 0) :
    matDivHdot (HdotMat.ofSmooth (s + 1) F hF hF0) =
      Hdot.ofSmooth s (torusMatDiv F) hF.torusMatDiv (vecFourierCoeff_torusMatDiv_zero hF) :=
  Hdot.ext_fourierCoeff fun n ↦ by
    ext i; rw [fourierCoeff_matDivHdot_apply, Hdot.fourierCoeff_ofSmooth,
      HdotMat.fourierCoeff_ofSmooth, vecFourierCoeff_torusMatDiv hF]

/-- Integration by parts $\langle u, \nabla\cdot F \rangle_{\dot{H}^s} =
-\langle \nabla u, F \rangle_{\dot{H}^s}$ on homogeneous Sobolev spaces. -/
theorem inner_matDivHdot_right {d : ℕ} {s : ℝ} {u : Hdot d (s + 1)} {F : HdotMat d (s + 1)} :
    ⟪Hdot.embed (by linarith : s ≤ s + 1) u, matDivHdot F⟫_ℝ =
      -⟪vecGradHdot u, HdotMat.embed (by linarith : s ≤ s + 1) F⟫_ℝ := by
  rw [Hdot.inner_eq_tsum, HdotMat.inner_eq_tsum, ← tsum_neg]; congr 1; funext n
  have hmode : ⟪Hdot.fourierCoeff u n, Hdot.fourierCoeff (matDivHdot F) n⟫_ℂ =
      -⟪HdotMat.fourierCoeff (vecGradHdot u) n, HdotMat.fourierCoeff F n⟫_ℂ := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type]
    simp only [RCLike.inner_apply, fourierCoeff_matDivHdot_apply, fourierCoeff_vecGradHdot_apply,
      map_mul, conj_I, map_intCast, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp [hmode]

private theorem laplacianMode_energy_eq {d : ℕ} {s : ℝ} (u : Hdot d (s + 2)) (n : Fin d → ℤ) :
    (freqSq n : ℝ) ^ s * ‖-(freqSq n : ℂ) • Hdot.fourierCoeff u n‖ ^ 2 =
      (freqSq n : ℝ) ^ (s + 2) * ‖Hdot.fourierCoeff u n‖ ^ 2 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hpos : 0 < (freqSq n : ℝ) := Nat.cast_pos.mpr (freqSq_pos_iff.mpr hn)
    rw [norm_smul, norm_neg, Complex.norm_natCast, mul_pow, ← mul_assoc,
      ← Real.rpow_natCast (freqSq n : ℝ) 2, ← Real.rpow_add hpos]
    push_cast; rfl

/-- Bounded periodic vector Laplacian $\Delta : \dot{H}^{s+2}(\mathbb{T}^d) \to
\dot{H}^s(\mathbb{T}^d)$ with Fourier multiplier $-|n|^2$. -/
def torusLaplacian {d : ℕ} {s : ℝ} : Hdot d (s + 2) →L[ℝ] Hdot d s :=
  mkHdotCLM (fun n v ↦ -(freqSq n : ℂ) • v) (by simp) (fun _ _ _ ↦ smul_add _ _ _)
    (fun _ _ _ ↦ by ext i; simp [Complex.real_smul]; ring)
    (fun _ _ ↦ by simp) 1 zero_le_one fun u n ↦ by rw [one_pow, one_mul, laplacianMode_energy_eq]

@[simp] theorem fourierCoeff_torusLaplacian {d : ℕ} {s : ℝ} (u : Hdot d (s + 2)) (n : Fin d → ℤ) :
    Hdot.fourierCoeff (torusLaplacian u) n = -(freqSq n : ℂ) • Hdot.fourierCoeff u n :=
  fourierCoeff_mkHdotCLM _ _ _ _ _ _ _ _ u n

/-- Isometric identity $\|\Delta u\|_{\dot{H}^s} = \|u\|_{\dot{H}^{s+2}}$ on homogeneous Sobolev
spaces. -/
@[simp] theorem norm_torusLaplacian {d : ℕ} {s : ℝ} (u : Hdot d (s + 2)) :
    ‖torusLaplacian u‖ = ‖u‖ := by
  have hsq : ‖torusLaplacian u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [Hdot.norm_sq_eq_tsum, Hdot.norm_sq_eq_tsum u]
    congr 1; funext n; simpa using laplacianMode_energy_eq u n
  nlinarith [norm_nonneg (torusLaplacian u), norm_nonneg u]

@[simp] theorem torusLaplacian_embed {d : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : Hdot d (s₂ + 2)) :
    torusLaplacian (Hdot.embed (by linarith : s₁ + 2 ≤ s₂ + 2) u) =
      Hdot.embed h (torusLaplacian u) :=
  Hdot.ext_fourierCoeff fun n ↦ by simp

/-- Factorization $\nabla\cdot(\nabla u) = \Delta u$ on $\dot{H}^{s+2}(\mathbb{T}^d)$. -/
@[simp] theorem matDivHdot_vecGradHdot {d : ℕ} {s : ℝ} (u : Hdot d (s + 2)) :
    matDivHdot (vecGradHdot (Hdot.embed (by linarith : s + 1 + 1 ≤ s + 2) u)) =
      torusLaplacian u := by
  refine Hdot.ext_fourierCoeff fun n ↦ ?_; ext i
  rw [fourierCoeff_matDivHdot_apply, fourierCoeff_torusLaplacian]
  simp only [fourierCoeff_vecGradHdot_apply, Hdot.fourierCoeff_embed, PiLp.smul_apply, smul_eq_mul]
  have hterms : ∀ j : Fin d, I * (n j : ℂ) * (I * (n j : ℂ) * Hdot.fourierCoeff u n i) =
      -((n j : ℂ) ^ 2) * Hdot.fourierCoeff u n i := fun j ↦ by
    linear_combination (n j : ℂ) ^ 2 * Hdot.fourierCoeff u n i * Complex.I_sq
  simp only [hterms, ← Finset.sum_mul, Finset.sum_neg_distrib, ← cast_freqSq_complex]

/-- Mean-zero property of the classical vector Laplacian of any smooth periodic vector field. -/
theorem vecFourierCoeff_torusVecLaplacian_zero {d : ℕ} {u : Torus d → Vec d}
    (hu : IsSmoothVec u) : vecFourierCoeff (torusVecLaplacian u) 0 = 0 := by
  rw [vecFourierCoeff_torusVecLaplacian hu]; simp

/-- Compatibility of `torusLaplacian` with `torusVecLaplacian` on smooth mean-zero vector fields. -/
theorem torusLaplacian_ofSmooth {d : ℕ} {s : ℝ} (u : Torus d → Vec d) (hu : IsSmoothVec u)
    (hu0 : vecFourierCoeff u 0 = 0) :
    torusLaplacian (Hdot.ofSmooth (s + 2) u hu hu0) =
      Hdot.ofSmooth s (torusVecLaplacian u) hu.torusVecLaplacian
        (vecFourierCoeff_torusVecLaplacian_zero hu) :=
  Hdot.ext_fourierCoeff fun n ↦ by
    rw [fourierCoeff_torusLaplacian, Hdot.fourierCoeff_ofSmooth, Hdot.fourierCoeff_ofSmooth,
      vecFourierCoeff_torusVecLaplacian hu]

/-- Integration by parts $\langle u, \Delta v \rangle_{\dot{H}^s} =
-\langle \nabla u, \nabla v \rangle_{\dot{H}^s}$ on homogeneous Sobolev spaces. -/
theorem inner_torusLaplacian_right {d : ℕ} {s : ℝ} {u : Hdot d (s + 1)} {v : Hdot d (s + 2)} :
    ⟪Hdot.embed (by linarith : s ≤ s + 1) u, torusLaplacian v⟫_ℝ =
      -⟪vecGradHdot u, vecGradHdot (Hdot.embed (by linarith : s + 1 ≤ s + 2) v)⟫_ℝ := by
  rw [← matDivHdot_vecGradHdot v, inner_matDivHdot_right,
    ← vecGradHdot_embed (by linarith : s ≤ s + 1)]
  congr 2
  exact HdotMat.ext_fourierCoeff fun n ↦ by ext p; simp

end Papers.arxiv_2610_23591
