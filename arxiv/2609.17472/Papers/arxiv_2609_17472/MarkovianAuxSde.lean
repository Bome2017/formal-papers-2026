module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noé Corneille, Kristin Kirchner, and Pietro
   Pezzoli Frigerio, "Convergence in Hölder norms for Markovian approximations of stochastic
   Volterra equations", arXiv:2609.17472 (v1), https://arxiv.org/abs/2609.17472. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2609_17472.SveDefs
import PaperLib.Probability.SingularSPDE.WholeLineSHE.VolterraGronwall
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Process.ExitExhaustion
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StochasticInterval

/-!
# Coupled Markovian Ornstein–Uhlenbeck Auxiliary SDE System and Uniqueness

This module formalizes the coupled matrix-valued Ornstein–Uhlenbeck auxiliary stochastic
differential equation system associated with finite exponential-sum Markovian Volterra kernels,
its stochastic integration-by-parts identities, and pathwise uniqueness up to
`P`-indistinguishability under global Lipschitz coefficients:
1. Coupled matrix-valued Ornstein–Uhlenbeck auxiliary SDE predicate (`IsMarkovianAuxSDE`),
   almost-sure initial condition (`IsMarkovianAuxSDE.zero_ae_eq`), and adaptedness, pathwise
   continuity, and Lipschitz bounds for the reconstructed state coefficients
   `(A, B) ↦ b(X₀ + A w₁ + B w₂)` and `(A, B) ↦ σ(X₀ + A w₁ + B w₂)`.
2. Ornstein–Uhlenbeck stochastic integration-by-parts / variation-of-constants identities for
   1D and `d`-dimensional Brownian Itô integrals (`exp_neg_mul_itoIntegral_ae_eq`,
   `exp_neg_mul_indepMultiIto_ae_eq`).
3. Stopping-time localization and Volterra–Grönwall uniqueness up to `P`-indistinguishability
   on `[0, T]` (`IsMarkovianAuxSDE.indist_on_of_hasLipschitzSVECoeffs`).

## Main declarations

* `Papers.arxiv_2609_17472.IsMarkovianAuxSDE`
* `Papers.arxiv_2609_17472.IsMarkovianAuxSDE.zero_ae_eq`
* `Papers.arxiv_2609_17472.HasLipschitzSVECoeffs.norm_drift_markovReconstruct_sub_le`
* `Papers.arxiv_2609_17472.HasLipschitzSVECoeffs.norm_diffusion_markovReconstruct_sub_le`
* `Papers.arxiv_2609_17472.exp_neg_mul_itoIntegral_ae_eq`,
  `Papers.arxiv_2609_17472.exp_neg_mul_indepMultiIto_ae_eq`
* `Papers.arxiv_2609_17472.adapted_markovReconstruct`,
  `Papers.arxiv_2609_17472.continuous_markovReconstruct`
* `Papers.arxiv_2609_17472.IsMarkovianAuxSDE.indist_on_of_hasLipschitzSVECoeffs`

## Source correspondence

Formalizes material from Noé Corneille, Kristin Kirchner, and Pietro Pezzoli Frigerio,
*Convergence in Hölder norms for Markovian approximations of stochastic Volterra equations*
(`arXiv:2609.17472v1`), Subsection 5.1:

* Coupled OU SDE system — `IsMarkovianAuxSDE`, `IsMarkovianAuxSDE.zero_ae_eq`.
* Proposition 5.1 — `HasLipschitzSVECoeffs.norm_drift_markovReconstruct_sub_le`,
  `HasLipschitzSVECoeffs.norm_diffusion_markovReconstruct_sub_le`,
  `exp_neg_mul_itoIntegral_ae_eq`, `exp_neg_mul_indepMultiIto_ae_eq`,
  `IsMarkovianAuxSDE.indist_on_of_hasLipschitzSVECoeffs`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_17472

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix.Norms.Frobenius Real Topology

/-! ### Coupled Markovian Ornstein–Uhlenbeck auxiliary SDE system -/

/-- Coupled matrix-valued Ornstein–Uhlenbeck auxiliary SDE system on `[0, T]` with initial
condition `(Y_0, Z_0) = (0, 0)` (`P`-a.s.), drift nodes `(w₁, ρ₁)`, and diffusion nodes
`(w₂, ρ₂)`: `Y` and `Z` are `ℱ`-adapted with continuous sample paths, each column `Y_t^i`
satisfies `Y_t^i = ∫_0^t (-ρ_{1,i} Y_s^i + b(X₀ + Y_s w₁ + Z_s w₂)) ds` `P`-a.s. on `[0, T]`,
and each column `Z_t^n` satisfies
`Z_t^n = ∫_0^t (-ρ_{2,n} Z_s^n) ds + ∫_0^t σ(X₀ + Y_s w₁ + Z_s w₂) dW_s` `P`-a.s. on `[0, T]`. -/
def IsMarkovianAuxSDE {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d N₁ N₂ : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (X₀ : Ω → EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ)
    (w₁ ρ₁ : Fin N₁ → ℝ) (w₂ ρ₂ : Fin N₂ → ℝ) (T : ℝ≥0)
    (Y : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₁) ℝ)
    (Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₂) ℝ) : Prop :=
  Adapted ℱ Y ∧ Adapted ℱ Z ∧
    (∀ ω, Continuous (fun t ↦ Y t ω)) ∧ (∀ ω, Continuous (fun t ↦ Z t ω)) ∧
    ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
      (∀ (i : Fin N₁) (k : Fin m),
        (fun ω ↦ Y t ω k i) =ᵐ[P] fun ω ↦
          ∫ s in Set.Ioo 0 (t : ℝ),
            (-ρ₁ i * Y s.toNNReal ω k i +
              b (markovReconstruct X₀ w₁ w₂ Y Z s.toNNReal ω) k) ∂volume) ∧
      (∀ (n : Fin N₂) (k : Fin m),
        (fun ω ↦ Z t ω k n) =ᵐ[P] fun ω ↦
          (∫ s in Set.Ioo 0 (t : ℝ), (-ρ₂ n * Z s.toNNReal ω k n) ∂volume) +
            multiLocalItoIntegral hW
              (fun j ↦ predictableVersion ℱ P
                (fun s ω' ↦ σ (markovReconstruct X₀ w₁ w₂ Y Z s ω') k j))
              t ω)

theorem isMarkovianAuxSDE_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d N₁ N₂ : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (X₀ : Ω → EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ)
    (w₁ ρ₁ : Fin N₁ → ℝ) (w₂ ρ₂ : Fin N₂ → ℝ) (T : ℝ≥0)
    (Y : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₁) ℝ)
    (Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₂) ℝ) :
    IsMarkovianAuxSDE hW X₀ b σ w₁ ρ₁ w₂ ρ₂ T Y Z =
      (Adapted ℱ Y ∧ Adapted ℱ Z ∧
        (∀ ω, Continuous (fun t ↦ Y t ω)) ∧ (∀ ω, Continuous (fun t ↦ Z t ω)) ∧
        ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
          (∀ (i : Fin N₁) (k : Fin m),
            (fun ω ↦ Y t ω k i) =ᵐ[P] fun ω ↦
              ∫ s in Set.Ioo 0 (t : ℝ),
                (-ρ₁ i * Y s.toNNReal ω k i +
                  b (markovReconstruct X₀ w₁ w₂ Y Z s.toNNReal ω) k) ∂volume) ∧
          (∀ (n : Fin N₂) (k : Fin m),
            (fun ω ↦ Z t ω k n) =ᵐ[P] fun ω ↦
              (∫ s in Set.Ioo 0 (t : ℝ), (-ρ₂ n * Z s.toNNReal ω k n) ∂volume) +
                multiLocalItoIntegral hW
                  (fun j ↦ predictableVersion ℱ P
                    (fun s ω' ↦ σ (markovReconstruct X₀ w₁ w₂ Y Z s ω') k j))
                  t ω)) := by
  rfl

@[simp, grind =]
theorem isMarkovianAuxSDE_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d N₁ N₂ : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredIndepPreBrownian ℱ W P} {X₀ : Ω → EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ}
    {w₁ ρ₁ : Fin N₁ → ℝ} {w₂ ρ₂ : Fin N₂ → ℝ} {T : ℝ≥0}
    {Y : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₁) ℝ}
    {Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₂) ℝ} :
    IsMarkovianAuxSDE hW X₀ b σ w₁ ρ₁ w₂ ρ₂ T Y Z ↔
      Adapted ℱ Y ∧ Adapted ℱ Z ∧
        (∀ ω, Continuous (fun t ↦ Y t ω)) ∧ (∀ ω, Continuous (fun t ↦ Z t ω)) ∧
        ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
          (∀ (i : Fin N₁) (k : Fin m),
            (fun ω ↦ Y t ω k i) =ᵐ[P] fun ω ↦
              ∫ s in Set.Ioo 0 (t : ℝ),
                (-ρ₁ i * Y s.toNNReal ω k i +
                  b (markovReconstruct X₀ w₁ w₂ Y Z s.toNNReal ω) k) ∂volume) ∧
          (∀ (n : Fin N₂) (k : Fin m),
            (fun ω ↦ Z t ω k n) =ᵐ[P] fun ω ↦
              (∫ s in Set.Ioo 0 (t : ℝ), (-ρ₂ n * Z s.toNNReal ω k n) ∂volume) +
                multiLocalItoIntegral hW
                  (fun j ↦ predictableVersion ℱ P
                    (fun s ω' ↦ σ (markovReconstruct X₀ w₁ w₂ Y Z s ω') k j))
                  t ω) := by
  rfl

/-! ### Basic properties and Lipschitz bounds for Markovian reconstructions -/

private lemma frob_sq {m N : ℕ} (M : Matrix (Fin m) (Fin N) ℝ) :
    ‖M‖ ^ 2 = ∑ k : Fin m, ∑ i : Fin N, M k i ^ 2 := by
  have hnn : 0 ≤ ∑ k : Fin m, ∑ i : Fin N, ‖M k i‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]; norm_num

private lemma cont_entry {m N : ℕ} (k : Fin m) (i : Fin N) :
    Continuous fun M : Matrix (Fin m) (Fin N) ℝ ↦ M k i :=
  (continuous_apply i).comp (continuous_apply k)

private lemma intOn_Ioc {E : Type*} [NormedAddCommGroup E] {f : ℝ≥0 → E}
    (hf : Continuous f) (s : ℝ≥0) : IntegrableOn f (Set.Ioc (0 : ℝ≥0) s) nnvolume :=
  hf.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma ae_ne_const_Ioc (s r : ℝ≥0) :
    ∀ᵐ u ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) s)), u ≠ r := by
  rw [ae_iff, show {u : ℝ≥0 | ¬u ≠ r} = {r} by ext u; simp]
  exact le_antisymm ((Measure.restrict_le_self _).trans_eq (by simp)) zero_le

private lemma norm_reconstruct_sub_le {m N₁ N₂ : ℕ} (x₀ : EuclideanSpace ℝ (Fin m))
    (w₁ : Fin N₁ → ℝ) (w₂ : Fin N₂ → ℝ) (A A' : Matrix (Fin m) (Fin N₁) ℝ)
    (B B' : Matrix (Fin m) (Fin N₂) ℝ) :
    ‖(x₀ + WithLp.toLp 2 (A.mulVec w₁) + WithLp.toLp 2 (B.mulVec w₂)) -
        (x₀ + WithLp.toLp 2 (A'.mulVec w₁) + WithLp.toLp 2 (B'.mulVec w₂))‖ ≤
      Real.sqrt ((∑ i : Fin N₁, w₁ i ^ 2) + ∑ n : Fin N₂, w₂ n ^ 2) *
        Real.sqrt (‖A - A'‖ ^ 2 + ‖B - B'‖ ^ 2) := by
  have hmul {N : ℕ} (M : Matrix (Fin m) (Fin N) ℝ) (w : Fin N → ℝ) :
      ‖WithLp.toLp 2 (M.mulVec w)‖ ≤ Real.sqrt (∑ i : Fin N, w i ^ 2) * ‖M‖ := by
    have hS : 0 ≤ ∑ i : Fin N, w i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg M), ← Real.sqrt_mul hS]
    refine Real.sqrt_le_sqrt ?_
    rw [PiLp.norm_sq_eq_of_L2, mul_comm, frob_sq, Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ ↦ by
      simpa [Matrix.mulVec, dotProduct] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ M k i) w
  have hsub : (x₀ + WithLp.toLp 2 (A.mulVec w₁) + WithLp.toLp 2 (B.mulVec w₂)) -
      (x₀ + WithLp.toLp 2 (A'.mulVec w₁) + WithLp.toLp 2 (B'.mulVec w₂)) =
      WithLp.toLp 2 ((A - A').mulVec w₁) + WithLp.toLp 2 ((B - B').mulVec w₂) := by
    ext k; simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]; ring
  set S₁ := ∑ i : Fin N₁, w₁ i ^ 2; set S₂ := ∑ n : Fin N₂, w₂ n ^ 2
  have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS₂ : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnn : 0 ≤ Real.sqrt S₁ * ‖A - A'‖ + Real.sqrt S₂ * ‖B - B'‖ := by positivity
  rw [hsub]
  refine (norm_add_le _ _).trans ((add_le_add (hmul _ w₁) (hmul _ w₂)).trans ?_)
  rw [← Real.sqrt_sq hnn, ← Real.sqrt_mul (add_nonneg hS₁ hS₂)]
  refine Real.sqrt_le_sqrt ?_
  nlinarith [sq_nonneg (Real.sqrt S₁ * ‖B - B'‖ - Real.sqrt S₂ * ‖A - A'‖),
    Real.sq_sqrt hS₁, Real.sq_sqrt hS₂]

/-- Every solution `(Y, Z)` of `IsMarkovianAuxSDE` satisfies `Y 0 =ᵐ[P] 0` and `Z 0 =ᵐ[P] 0`. -/
theorem IsMarkovianAuxSDE.zero_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d N₁ N₂ : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredIndepPreBrownian ℱ W P} {X₀ : Ω → EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ}
    {w₁ ρ₁ : Fin N₁ → ℝ} {w₂ ρ₂ : Fin N₂ → ℝ} {T : ℝ≥0}
    {Y : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₁) ℝ} {Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₂) ℝ}
    (hSDE : IsMarkovianAuxSDE hW X₀ b σ w₁ ρ₁ w₂ ρ₂ T Y Z) :
    Y 0 =ᵐ[P] 0 ∧ Z 0 =ᵐ[P] 0 := by
  obtain ⟨hY0, hZ0⟩ := (isMarkovianAuxSDE_iff.mp hSDE).2.2.2.2 0 ⟨le_rfl, zero_le⟩
  have hloc0 (H : Fin d → ℝ≥0 → Ω → ℝ) : multiLocalItoIntegral hW H 0 =ᵐ[P] 0 := by
    have hcoord (j : Fin d) :
        (hW.coord_isFilteredPreBrownianReal j).localItoIntegral (H j) 0 =ᵐ[P] 0 := by
      classical
      by_cases hj : (∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) ∧
          LocallyBrownianIntegrable ℱ P (H j)
      · exact (hW.coord_isFilteredPreBrownianReal j).localItoIntegral_zero_time_ae_eq hj.1 hj.2
      · rw [(hW.coord_isFilteredPreBrownianReal j).localItoIntegral_def, dite_eq_right hj]; rfl
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω
    simp [multiLocalItoIntegral_apply, hω]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun i ↦ hY0 i k] with ω hω
    ext k i; simpa using hω k i
  · filter_upwards [ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun n ↦ hZ0 n k,
      ae_all_iff.mpr fun k ↦ hloc0 (fun j ↦ predictableVersion ℱ P
        (fun s ω' ↦ σ (markovReconstruct X₀ w₁ w₂ Y Z s ω') k j))] with ω hω hz
    ext k n
    have h1 : Z 0 ω k n = 0 + multiLocalItoIntegral hW (fun j ↦ predictableVersion ℱ P
        (fun s ω' ↦ σ (markovReconstruct X₀ w₁ w₂ Y Z s ω') k j)) 0 ω := by simpa using hω k n
    have h2 : multiLocalItoIntegral hW (fun j ↦ predictableVersion ℱ P
        (fun s ω' ↦ σ (markovReconstruct X₀ w₁ w₂ Y Z s ω') k j)) 0 ω = 0 := hz k
    rw [h1, h2, zero_add]; rfl

/-- Global Lipschitz bound in `(A, B)` for `(A, B) ↦ b(X₀(ω) + A w₁ + B w₂)`. -/
theorem HasLipschitzSVECoeffs.norm_drift_markovReconstruct_sub_le {Ω : Type*} {m d N₁ N₂ : ℕ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) (X₀ : Ω → EuclideanSpace ℝ (Fin m))
    (w₁ : Fin N₁ → ℝ) (w₂ : Fin N₂ → ℝ)
    (Y Y' : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₁) ℝ)
    (Z Z' : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₂) ℝ) (t : ℝ≥0) (ω : Ω) :
    ‖b (markovReconstruct X₀ w₁ w₂ Y Z t ω) - b (markovReconstruct X₀ w₁ w₂ Y' Z' t ω)‖ ≤
      L * Real.sqrt ((∑ i : Fin N₁, w₁ i ^ 2) + ∑ n : Fin N₂, w₂ n ^ 2) *
        Real.sqrt (‖Y t ω - Y' t ω‖ ^ 2 + ‖Z t ω - Z' t ω‖ ^ 2) := by
  rw [mul_assoc]
  refine ((hasLipschitzSVECoeffs_iff.mp hLip).2.1 _ _).trans (mul_le_mul_of_nonneg_left ?_
    hLip.pos.le)
  rw [markovReconstruct_def, markovReconstruct_def]
  exact norm_reconstruct_sub_le (X₀ ω) w₁ w₂ (Y t ω) (Y' t ω) (Z t ω) (Z' t ω)

/-- Global Lipschitz bound in `(A, B)` for `(A, B) ↦ σ(X₀(ω) + A w₁ + B w₂)`. -/
theorem HasLipschitzSVECoeffs.norm_diffusion_markovReconstruct_sub_le {Ω : Type*} {m d N₁ N₂ : ℕ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) (X₀ : Ω → EuclideanSpace ℝ (Fin m))
    (w₁ : Fin N₁ → ℝ) (w₂ : Fin N₂ → ℝ)
    (Y Y' : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₁) ℝ)
    (Z Z' : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₂) ℝ) (t : ℝ≥0) (ω : Ω) :
    ‖σ (markovReconstruct X₀ w₁ w₂ Y Z t ω) - σ (markovReconstruct X₀ w₁ w₂ Y' Z' t ω)‖ ≤
      L * Real.sqrt ((∑ i : Fin N₁, w₁ i ^ 2) + ∑ n : Fin N₂, w₂ n ^ 2) *
        Real.sqrt (‖Y t ω - Y' t ω‖ ^ 2 + ‖Z t ω - Z' t ω‖ ^ 2) := by
  rw [mul_assoc]
  refine ((hasLipschitzSVECoeffs_iff.mp hLip).2.2 _ _).trans (mul_le_mul_of_nonneg_left ?_
    hLip.pos.le)
  rw [markovReconstruct_def, markovReconstruct_def]
  exact norm_reconstruct_sub_le (X₀ ω) w₁ w₂ (Y t ω) (Y' t ω) (Z t ω) (Z' t ω)

/-! ### Stochastic integration by parts and pathwise uniqueness -/

private lemma integral_Ioo_toNNReal_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ≥0) (f : ℝ≥0 → E) :
    (∫ s in Set.Ioo 0 (t : ℝ), f s.toNNReal ∂volume) =
      ∫ s in Set.Ioc (0 : ℝ≥0) t, f s ∂nnvolume := by
  rw [← integral_Ioc_eq_integral_Ioo, ← map_coe_timeMeasure t,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  simp only [Real.toNNReal_coe, timeMeasure_def, ← nnvolume_def]

/-- An `ℱ`-adapted pathwise continuous real process `Φ` is `LocallyBrownianIntegrable`, as is
`predictableVersion ℱ P Φ`, and their localized Brownian stochastic integrals are
`P`-indistinguishable. -/
theorem locallyBrownianIntegrable_predictableVersion_of_continuous {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [SFinite P] {ℱ : Filtration ℝ≥0 mΩ}
    {W₀ Φ : ℝ≥0 → Ω → ℝ} (B : IsFilteredPreBrownianReal ℱ W₀ P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W₀ t ω)) (hΦ_ad : Adapted ℱ Φ)
    (hΦ_cont : ∀ ω, Continuous (fun t ↦ Φ t ω)) :
    LocallyBrownianIntegrable ℱ P Φ ∧ LocallyBrownianIntegrable ℱ P (predictableVersion ℱ P Φ) ∧
      (B.localItoIntegral (predictableVersion ℱ P Φ) ≡ᵐ[P] B.localItoIntegral Φ) := by
  have hΦ_pred := hΦ_ad.stronglyAdapted.isStronglyPredictable_of_continuous hΦ_cont
  have hΦ_loc : LocallyBrownianIntegrable ℱ P Φ := ⟨hΦ_pred, .of_forall fun ω S ↦ by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := S)).exists_bound_of_continuousOn
      (hΦ_cont ω).continuousOn
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 S)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    exact MemLp.of_bound (hΦ_cont ω).measurable.aestronglyMeasurable (max C 0)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
        (hC s (Ioc_subset_Icc_self hs)).trans (le_max_left C 0))⟩
  have hae (S : ℝ≥0) : Function.uncurry (predictableVersion ℱ P Φ) =ᵐ[(timeMeasure S).prod P]
      Function.uncurry Φ := predictableVersion_ae_prod hΦ_pred.isStronglyProgressive S
  have hp_loc : LocallyBrownianIntegrable ℱ P (predictableVersion ℱ P Φ) :=
    hΦ_loc.congr_prod (isStronglyPredictable_predictableVersion ℱ P Φ) fun S ↦ by
      rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]; exact (hae S).symm
  refine ⟨hΦ_loc, hp_loc, B.localItoIntegral_congr_indist hc hp_loc hΦ_pred fun S ↦ ?_⟩
  simpa [Function.uncurry, timeMeasure_def, ← nnvolume_def] using
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := P)
      (ν := timeMeasure S)).quasiMeasurePreserving.ae_eq_comp (hae S))

/-- Stochastic integration-by-parts / Ornstein–Uhlenbeck variation-of-constants identity for a
1D Brownian Itô integral: for `Ψ` Brownian-integrable, `u ↦ exp(ρ u) Ψ_u` is Brownian-integrable
and `exp(-ρ t) ∫_0^t exp(ρ u) Ψ_u dW_u = ∫_0^t (-ρ exp(-ρ s) ∫_0^s exp(ρ u) Ψ_u dW_u) ds +
∫_0^t Ψ_u dW_u` `P`-almost surely. -/
theorem exp_neg_mul_itoIntegral_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W₀ Ψ : ℝ≥0 → Ω → ℝ} (B : IsFilteredPreBrownianReal ℱ W₀ P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W₀ t ω)) (hΨ : BrownianIntegrable ℱ P Ψ)
    (ρ : ℝ) (t : ℝ≥0) :
    BrownianIntegrable ℱ P (fun u ω ↦ Real.exp (ρ * (u : ℝ)) * Ψ u ω) ∧
      (fun ω ↦ Real.exp (-ρ * (t : ℝ)) *
          B.itoIntegral (fun u ω' ↦ Real.exp (ρ * (u : ℝ)) * Ψ u ω') t ω) =ᵐ[P]
        fun ω ↦ (∫ s in Set.Ioc (0 : ℝ≥0) t, (-ρ * Real.exp (-ρ * (s : ℝ))) *
          B.itoIntegral (fun u ω' ↦ Real.exp (ρ * (u : ℝ)) * Ψ u ω') s ω ∂nnvolume) +
          B.itoIntegral Ψ t ω := by
  have := (B.hasLaw_eval 0).isProbabilityMeasure
  let H : ℝ≥0 → Ω → ℝ := fun u ω ↦ Real.exp (ρ * (u : ℝ)) * Ψ u ω
  have hH_pred : IsStronglyPredictable ℱ H :=
    (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).measurable.comp
      ℱ.measurable_fst_predictable).stronglyMeasurable).mul hΨ.isStronglyPredictable
  have hH : BrownianIntegrable ℱ P H := ⟨hH_pred, fun S ↦ by
    have hmem : ∀ᵐ p ∂(((volume.restrict (Ioc 0 (S : ℝ))).comap ((↑) : ℝ≥0 → ℝ)).prod P),
        (p.1 : ℝ) ≤ (S : ℝ) := by
      rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
      exact (Measure.quasiMeasurePreserving_fst (μ := timeMeasure S) (ν := P)).ae
        (p := fun u : ℝ≥0 ↦ (u : ℝ) ≤ (S : ℝ)) (by
          rw [timeMeasure_def]
          exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ NNReal.coe_le_coe.mpr hu.2)
    exact ((hΨ.memLp S).const_mul (Real.exp (|ρ| * (S : ℝ)))).mono
      (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable (hmem.mono fun p hp ↦ by
        change |Real.exp (ρ * (p.1 : ℝ)) * Ψ p.1 p.2| ≤ |Real.exp (|ρ| * (S : ℝ)) * Ψ p.1 p.2|
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
        calc ρ * (p.1 : ℝ) ≤ |ρ * (p.1 : ℝ)| := le_abs_self _
          _ = |ρ| * (p.1 : ℝ) := by rw [abs_mul, abs_of_nonneg p.1.coe_nonneg]
          _ ≤ |ρ| * (S : ℝ) := mul_le_mul_of_nonneg_left hp (abs_nonneg _))⟩
  refine ⟨hH, ?_⟩
  by_cases ht0 : t = 0
  · subst ht0
    filter_upwards [B.itoIntegral_zero_ae_eq hc hH, B.itoIntegral_zero_ae_eq hc hΨ] with ω h1 h2
    have h1' : B.itoIntegral H 0 ω = 0 := h1; have h2' : B.itoIntegral Ψ 0 ω = 0 := h2
    simp [H, h1', h2']
  let grid (n : ℕ) (k : Fin (2 ^ n + 1)) : ℝ≥0 := (k : ℝ≥0) * t / 2 ^ n
  have hgm (n : ℕ) : Monotone (grid n) := fun _ _ h ↦
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) zero_le) zero_le
  have hgl (n : ℕ) : grid n (Fin.last (2 ^ n)) = t := by
    simp only [grid, Fin.val_last, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_div_cancel_left₀ t (by positivity)
  have hgmem (n : ℕ) (k : Fin (2 ^ n + 1)) : grid n k ∈ Set.Icc (0 : ℝ≥0) t :=
    ⟨zero_le, (hgm n (Fin.le_last k)).trans_eq (hgl n)⟩
  have hgstep (n : ℕ) (k : Fin (2 ^ n)) :
      (grid n k.succ : ℝ) - (grid n k.castSucc : ℝ) = (t : ℝ) / (2 : ℝ) ^ n := by
    simp only [grid, Fin.val_succ, Fin.val_castSucc, NNReal.coe_div, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]; push_cast; field_simp; ring
  have hmesh : Tendsto (fun n : ℕ ↦ (t : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa [one_div_pow, div_eq_mul_inv] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (t : ℝ)
  have hcell (n : ℕ) {s : ℝ≥0} (hs : s ∈ Set.Ioc (0 : ℝ≥0) t) :
      ∃! k : Fin (2 ^ n), s ∈ Set.Ioc (grid n k.castSucc) (grid n k.succ) := by
    obtain ⟨k₀, hk₀⟩ : ∃ k : Fin (2 ^ n), s ∈ Set.Ioc (grid n k.castSucc) (grid n k.succ) := by
      by_contra h; push Not at h
      have hlt : ∀ m : Fin (2 ^ n + 1), grid n m < s := Fin.induction
        (by simpa [grid] using hs.1) (fun m ih ↦ lt_of_not_ge fun hge ↦ h m ⟨ih, hge⟩)
      exact hs.2.not_gt (by simpa [hgl] using hlt (Fin.last (2 ^ n)))
    refine ⟨k₀, hk₀, fun k hk ↦ by_contra fun hne ↦ ?_⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hk.2.trans (hgm n (Fin.succ_le_castSucc_iff.mpr h))).not_gt hk₀.1
    · exact (hk₀.2.trans (hgm n (Fin.succ_le_castSucc_iff.mpr h))).not_gt hk.1
  let g (s : ℝ≥0) : ℝ := Real.exp (-ρ * (s : ℝ))
  let w (s : ℝ≥0) : ℝ := -ρ * Real.exp (-ρ * (s : ℝ))
  have hg_c : Continuous g := Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)
  have hw_c : Continuous w := continuous_const.mul hg_c
  have hint_w {a b : ℝ≥0} (hab : a ≤ b) : ∫ s in Set.Ioc a b, w s ∂nnvolume = g b - g a := by
    have h0 (r : ℝ≥0) : ∫ s in Set.Ioc (0 : ℝ≥0) r, w s ∂nnvolume = g r - 1 := by
      rw [← integral_Ioo_toNNReal_eq r w, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le r.coe_nonneg]
      have hc : EqOn (fun x : ℝ ↦ w x.toNNReal) (fun x : ℝ ↦ -ρ * Real.exp (-ρ * x))
          (Set.uIcc 0 (r : ℝ)) := fun x hx ↦ by
        rw [Set.uIcc_of_le r.coe_nonneg] at hx; dsimp only [w]; rw [Real.coe_toNNReal x hx.1]
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ Real.exp (-ρ * x))
        (fun x _ ↦ by simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-ρ)).exp)
        ((by fun_prop : Continuous fun x : ℝ ↦ -ρ * Real.exp (-ρ * x)).intervalIntegrable 0 _)]
      simp [g]
    have hdisj : Disjoint (Set.Ioc (0 : ℝ≥0) a) (Set.Ioc a b) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
    have hs := setIntegral_union hdisj measurableSet_Ioc
      ((intOn_Ioc hw_c b).mono_set (Ioc_subset_Ioc_right hab))
      ((intOn_Ioc hw_c b).mono_set (Ioc_subset_Ioc_left zero_le))
    rw [Ioc_union_Ioc_eq_Ioc zero_le hab, h0 b, h0 a] at hs; linarith
  let I := B.itoIntegral H
  let R₁ (n : ℕ) (ω : Ω) : ℝ :=
    ∑ k : Fin (2 ^ n), (g (grid n k.succ) - g (grid n k.castSucc)) * I (grid n k.succ) ω
  let R₂ (n : ℕ) (ω : Ω) : ℝ :=
    ∑ k : Fin (2 ^ n), g (grid n k.castSucc) * (I (grid n k.succ) ω - I (grid n k.castSucc) ω)
  have hR₁_ae : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ R₁ n ω) atTop (𝓝 (∫ s in Set.Ioc (0 : ℝ≥0) t, w s * I s ω ∂nnvolume)) := by
    filter_upwards [B.ae_continuous_itoIntegral hc hH] with ω hcI
    have : IsFiniteMeasure (nnvolume.restrict (Ioc (0 : ℝ≥0) t)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    let stepI (n : ℕ) (s : ℝ≥0) : ℝ := ∑ k : Fin (2 ^ n),
      (Set.Ioc (grid n k.castSucc) (grid n k.succ)).indicator (fun _ ↦ I (grid n k.succ) ω) s
    have hR₁_eq (n : ℕ) : R₁ n ω = ∫ s in Set.Ioc (0 : ℝ≥0) t, w s * stepI n s ∂nnvolume := by
      rw [show (fun s ↦ w s * stepI n s) = fun s ↦ ∑ k : Fin (2 ^ n),
            (Set.Ioc (grid n k.castSucc) (grid n k.succ)).indicator
              (fun r ↦ w r * I (grid n k.succ) ω) s by
            ext s; dsimp only [stepI]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases hs : s ∈ Set.Ioc (grid n k.castSucc) (grid n k.succ) <;> simp [hs],
        integral_finsetSum Finset.univ fun k _ ↦ ((intOn_Ioc hw_c t).mul_const _).indicator
          measurableSet_Ioc]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr
          (Ioc_subset_Ioc (hgmem n k.castSucc).1 (hgmem n k.succ).2),
        integral_mul_const, hint_w (hgm n (Fin.castSucc_le_succ k))]
    simp_rw [hR₁_eq]
    obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
      hw_c.continuousOn
    obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
      hcI.continuousOn
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max C₁ 0 * max C₂ 0)
      (fun n ↦ hw_c.measurable.aestronglyMeasurable.mul (Finset.aestronglyMeasurable_fun_sum _
        fun _ _ ↦ aestronglyMeasurable_const.indicator measurableSet_Ioc))
      (integrable_const _) (fun n ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    · obtain ⟨k₀, hk₀, hu⟩ := hcell n hs
      dsimp only [stepI]
      rw [Finset.sum_eq_single k₀ (fun k _ h ↦ indicator_of_notMem (fun hk ↦ h (hu k hk)) _)
        (fun h ↦ absurd (Finset.mem_univ k₀) h), indicator_of_mem hk₀, norm_mul]
      exact mul_le_mul ((hC₁ s (Ioc_subset_Icc_self hs)).trans (le_max_left _ _))
        ((hC₂ _ (hgmem n k₀.succ)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
    · refine tendsto_const_nhds.mul (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
      obtain ⟨η, hη, hc_at⟩ := Metric.continuousAt_iff.mp (hcI.continuousAt (x := s)) ε hε
      filter_upwards [hmesh.eventually (Iio_mem_nhds hη)] with n hn
      obtain ⟨k₀, hk₀, hu⟩ := hcell n hs
      dsimp only [stepI]
      rw [Finset.sum_eq_single k₀ (fun k _ h ↦ indicator_of_notMem (fun hk ↦ h (hu k hk)) _)
        (fun h ↦ absurd (Finset.mem_univ k₀) h), indicator_of_mem hk₀]
      refine hc_at ?_
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hk₀.2))]
      exact ((sub_le_sub_left (NNReal.coe_le_coe.mpr hk₀.1.le) _).trans_eq
        (hgstep n k₀)).trans_lt hn
  have hR₂_prob : TendstoInMeasure P R₂ atTop (B.itoIntegral Ψ t) := by
    let stepG (n : ℕ) (u : ℝ≥0) : ℝ := ∑ k : Fin (2 ^ n),
      (Set.Ioc (grid n k.castSucc) (grid n k.succ)).indicator (fun _ ↦ g (grid n k.castSucc)) u
    let term (n : ℕ) (k : Fin (2 ^ n)) (u : ℝ≥0) (ω : Ω) : ℝ := g (grid n k.castSucc) *
      ((if u ≤ grid n k.succ then H u ω else 0) - (if u ≤ grid n k.castSucc then H u ω else 0))
    have htb (n : ℕ) (k : Fin (2 ^ n)) : BrownianIntegrable ℱ P (term n k) :=
      ((hH.ite_le_const _).sub (hH.ite_le_const _)).const_mul _
    have htae (n : ℕ) (k : Fin (2 ^ n)) : B.itoIntegral (term n k) t =ᵐ[P]
        fun ω ↦ g (grid n k.castSucc) * (I (grid n k.succ) ω - I (grid n k.castSucc) ω) := by
      filter_upwards [(B.itoIntegral_const_mul_indist hc ((hH.ite_le_const _).sub
          (hH.ite_le_const _)) (g (grid n k.castSucc))).ae_eq_eval t,
        (B.itoIntegral_sub_indist hc (hH.ite_le_const _) (hH.ite_le_const _)).ae_eq_eval t,
        (B.itoIntegral_indicator_Iic_indist hc hH (grid n k.succ)).ae_eq_eval t,
        (B.itoIntegral_indicator_Iic_indist hc hH (grid n k.castSucc)).ae_eq_eval t]
        with ω e1 e2 e3 e4
      have e3' : B.itoIntegral (fun u ω' ↦ if u ≤ grid n k.succ then H u ω' else 0) t ω =
          I (grid n k.succ) ω := by simpa only [I, min_eq_right (hgmem n k.succ).2] using e3
      have e4' : B.itoIntegral (fun u ω' ↦ if u ≤ grid n k.castSucc then H u ω' else 0) t ω =
          I (grid n k.castSucc) ω := by simpa only [I, min_eq_right (hgmem n k.castSucc).2] using e4
      dsimp only [term, Pi.sub_apply] at e1 e2 ⊢; rw [e1, e2, e3', e4']
    have hGn (n : ℕ) : BrownianIntegrable ℱ P (fun u ω ↦ ∑ k : Fin (2 ^ n), term n k u ω) ∧
        B.itoIntegral (fun u ω ↦ ∑ k : Fin (2 ^ n), term n k u ω) t =ᵐ[P] R₂ n := by
      have hfin (s : Finset (Fin (2 ^ n))) :
          BrownianIntegrable ℱ P (fun u ω ↦ ∑ k ∈ s, term n k u ω) ∧
            B.itoIntegral (fun u ω ↦ ∑ k ∈ s, term n k u ω) t =ᵐ[P]
              fun ω ↦ ∑ k ∈ s, B.itoIntegral (term n k) t ω := by
        induction s using Finset.induction_on with
        | empty =>
          simpa only [Finset.sum_empty] using
            ⟨(brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩,
              (B.itoIntegral_zero_indist hc).ae_eq_eval t⟩
        | insert x s hx ih =>
          rw [show (fun u ω ↦ ∑ k ∈ insert x s, term n k u ω) =
              term n x + fun u ω ↦ ∑ k ∈ s, term n k u ω by ext u ω; simp [Finset.sum_insert hx]]
          refine ⟨(htb n x).add ih.1, ?_⟩
          filter_upwards [(B.itoIntegral_add_indist hc (htb n x) ih.1).ae_eq_eval t, ih.2]
            with ω e1 e2
          dsimp only [Pi.add_apply] at e1; rw [e1, e2, Finset.sum_insert hx]
      refine ⟨(hfin Finset.univ).1, ?_⟩
      filter_upwards [(hfin Finset.univ).2, ae_all_iff.mpr (htae n)] with ω h1 h2
      rw [h1]; exact Finset.sum_congr rfl fun k _ ↦ h2 k
    have hmem : ∀ᵐ p ∂((timeMeasure t).prod P), p.1 ∈ Set.Ioc (0 : ℝ≥0) t :=
      Measure.quasiMeasurePreserving_fst.ae
        (by rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc)
    have hdiff_ae (n : ℕ) : Function.uncurry ((fun u ω ↦ ∑ k : Fin (2 ^ n), term n k u ω) - Ψ)
        =ᵐ[(timeMeasure t).prod P] fun p : ℝ≥0 × Ω ↦ (stepG n p.1 - g p.1) * H p.1 p.2 :=
      hmem.mono fun p _ ↦ by
        dsimp only [Function.uncurry, Pi.sub_apply, stepG, term]
        have hst : (∑ k : Fin (2 ^ n), g (grid n k.castSucc) *
            ((if p.1 ≤ grid n k.succ then H p.1 p.2 else 0) -
              (if p.1 ≤ grid n k.castSucc then H p.1 p.2 else 0))) =
            (∑ k : Fin (2 ^ n), (Set.Ioc (grid n k.castSucc) (grid n k.succ)).indicator
              (fun _ ↦ g (grid n k.castSucc)) p.1) * H p.1 p.2 := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hle := hgm n (Fin.castSucc_le_succ k)
          by_cases h1 : p.1 ≤ grid n k.castSucc
          · simp [h1, h1.trans hle, show p.1 ∉ Set.Ioc _ _ from fun hm ↦ hm.1.not_ge h1]
          · by_cases h2 : p.1 ≤ grid n k.succ
            · simp [h1, h2, show p.1 ∈ Set.Ioc _ _ from ⟨lt_of_not_ge h1, h2⟩]
            · simp [h1, h2, show p.1 ∉ Set.Ioc _ _ from fun hm ↦ h2 hm.2]
        have hgH : g p.1 * H p.1 p.2 = Ψ p.1 p.2 := by
          dsimp only [g, H]; rw [← mul_assoc, ← Real.exp_add]; simp
        rw [hst, ← hgH]; ring
    have hiso (n : ℕ) : eLpNorm (fun ω ↦ R₂ n ω - B.itoIntegral Ψ t ω) 2 P =
        eLpNorm (fun p : ℝ≥0 × Ω ↦ (stepG n p.1 - g p.1) * H p.1 p.2) 2
          ((timeMeasure t).prod P) := by
      have hae : (fun ω ↦ R₂ n ω - B.itoIntegral Ψ t ω) =ᵐ[P]
          B.itoIntegral ((fun u ω ↦ ∑ k : Fin (2 ^ n), term n k u ω) - Ψ) t := by
        filter_upwards [(hGn n).2, (B.itoIntegral_sub_indist hc (hGn n).1 hΨ).ae_eq_eval t]
          with ω e1 e2; dsimp only [Pi.sub_apply] at e2 ⊢; rw [← e1, e2]
      rw [eLpNorm_congr_ae hae, B.eLpNorm_itoIntegral_eq hc ((hGn n).1.sub hΨ) t]
      exact eLpNorm_congr_ae (hdiff_ae n)
    have hdlp (n : ℕ) := (((hGn n).1.sub hΨ).memLp_timeMeasure t).ae_eq (hdiff_ae n)
    obtain ⟨Cg, hCg⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
      hg_c.continuousOn
    refine tendstoInMeasure_of_tendsto_eLpNorm (two_ne_zero : (2 : ℝ≥0∞) ≠ 0)
      ((tendsto_eLpNorm_two_zero_of_tendsto_integral_sq hdlp ?_).congr fun n ↦ (hiso n).symm)
    rw [← integral_zero (μ := (timeMeasure t).prod P) (ℝ≥0 × Ω) ℝ]
    refine tendsto_integral_of_dominated_convergence
      (fun p : ℝ≥0 × Ω ↦ (2 * max Cg 0) ^ 2 * (H p.1 p.2) ^ 2)
      (fun n ↦ (hdlp n).aestronglyMeasurable.pow 2)
      ((hH.memLp_timeMeasure t).integrable_sq.const_mul _)
      (fun n ↦ hmem.mono fun p hp ↦ ?_) (hmem.mono fun p hp ↦ ?_)
    · obtain ⟨k₀, hk₀, hu⟩ := hcell n hp
      have hsg : |stepG n p.1| ≤ max Cg 0 := by
        dsimp only [stepG]
        rw [Finset.sum_eq_single k₀ (fun k _ h ↦ indicator_of_notMem (fun hk ↦ h (hu k hk)) _)
          (fun h ↦ absurd (Finset.mem_univ k₀) h), indicator_of_mem hk₀]
        exact (hCg _ (hgmem n k₀.castSucc)).trans (le_max_left _ _)
      have hgp : |g p.1| ≤ max Cg 0 := (hCg p.1 (Ioc_subset_Icc_self hp)).trans (le_max_left _ _)
      change ‖((stepG n p.1 - g p.1) * H p.1 p.2) ^ 2‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
      exact mul_le_mul_of_nonneg_right
        ((sq_abs (stepG n p.1 - g p.1)).symm ▸ pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (by linarith)) 2) (sq_nonneg _)
    · have hlg : Tendsto (fun n ↦ stepG n p.1) atTop (𝓝 (g p.1)) :=
        Metric.tendsto_nhds.mpr fun ε hε ↦ by
          obtain ⟨η, hη, hga⟩ := Metric.continuousAt_iff.mp (hg_c.continuousAt (x := p.1)) ε hε
          filter_upwards [hmesh.eventually (Iio_mem_nhds hη)] with n hn
          obtain ⟨k₀, hk₀, hu⟩ := hcell n hp
          dsimp only [stepG]
          rw [Finset.sum_eq_single k₀ (fun k _ h ↦ indicator_of_notMem (fun hk ↦ h (hu k hk)) _)
            (fun h ↦ absurd (Finset.mem_univ k₀) h), indicator_of_mem hk₀]
          refine hga ?_
          rw [NNReal.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hk₀.1))]
          exact ((sub_le_sub_right (NNReal.coe_le_coe.mpr hk₀.2) _).trans_eq
            (hgstep n k₀)).trans_lt hn
      simpa only [sub_self, zero_mul, zero_pow two_ne_zero] using
        ((hlg.sub (tendsto_const_nhds (x := g p.1))).mul_const (H p.1 p.2)).pow 2
  have htel {N : ℕ} (u v : Fin (N + 1) → ℝ) :
      ∑ k : Fin N, ((u k.succ - u k.castSucc) * v k.succ +
          u k.castSucc * (v k.succ - v k.castSucc)) =
        u (Fin.last N) * v (Fin.last N) - u 0 * v 0 := by
    induction N with
    | zero => simp
    | succ N ih =>
      have h := ih (fun k ↦ u k.castSucc) (fun k ↦ v k.castSucc)
      simp only [Fin.castSucc_succ, Fin.castSucc_zero] at h
      rw [Fin.sum_univ_castSucc, h, Fin.succ_last]; ring
  obtain ⟨φ, hφ, hR₂_ae⟩ := hR₂_prob.exists_seq_tendsto_ae
  filter_upwards [B.itoIntegral_zero_ae_eq hc hH, hR₁_ae, hR₂_ae] with ω hI0 h1 h2
  have hI0' : I 0 ω = 0 := hI0
  have hconst (k : ℕ) : R₁ (φ k) ω + R₂ (φ k) ω = g t * I t ω := by
    dsimp only [R₁, R₂]; rw [← Finset.sum_add_distrib]
    have h := htel (fun m ↦ g (grid (φ k) m)) (fun m ↦ I (grid (φ k) m) ω)
    rw [hgl (φ k), show grid (φ k) 0 = 0 by simp [grid], hI0', mul_zero, sub_zero] at h; exact h
  have hlim_const : Tendsto (fun k ↦ R₁ (φ k) ω + R₂ (φ k) ω) atTop (𝓝 (g t * I t ω)) := by
    simp_rw [hconst]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim_const ((h1.comp hφ.tendsto_atTop).add h2)

/-- Coordinatewise `d`-dimensional Brownian Ornstein–Uhlenbeck stochastic integration-by-parts
identity for `indepMultiIto`. -/
theorem exp_neg_mul_indepMultiIto_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {Ψ : Fin d → ℝ≥0 → Ω → ℝ} (hΨ : ∀ j, BrownianIntegrable ℱ P (Ψ j)) (ρ : ℝ) (t : ℝ≥0) :
    (∀ j, BrownianIntegrable ℱ P (fun u ω ↦ Real.exp (ρ * (u : ℝ)) * Ψ j u ω)) ∧
      (fun ω ↦ Real.exp (-ρ * (t : ℝ)) *
          indepMultiIto hW (fun j u ω' ↦ Real.exp (ρ * (u : ℝ)) * Ψ j u ω') t ω) =ᵐ[P]
        fun ω ↦ (∫ s in Set.Ioc (0 : ℝ≥0) t, (-ρ * Real.exp (-ρ * (s : ℝ))) *
          indepMultiIto hW (fun j u ω' ↦ Real.exp (ρ * (u : ℝ)) * Ψ j u ω') s ω ∂nnvolume) +
          indepMultiIto hW Ψ t ω := by
  have hc := fun j ↦ exp_neg_mul_itoIntegral_ae_eq (hW.coord_isFilteredPreBrownianReal j) (hWc j)
    (hΨ j) ρ t
  refine ⟨fun j ↦ (hc j).1, ?_⟩
  filter_upwards [ae_all_iff.mpr fun j ↦ (hc j).2, ae_all_iff.mpr fun j ↦
    (hW.coord_isFilteredPreBrownianReal j).ae_continuous_itoIntegral (hWc j) (hc j).1]
    with ω hω hcI
  have hint (j : Fin d) : IntegrableOn (fun s : ℝ≥0 ↦ (-ρ * Real.exp (-ρ * (s : ℝ))) *
      (hW.coord_isFilteredPreBrownianReal j).itoIntegral
        (fun u ω' ↦ Real.exp (ρ * (u : ℝ)) * Ψ j u ω') s ω) (Set.Ioc (0 : ℝ≥0) t) nnvolume :=
    intOn_Ioc ((continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))).mul (hcI j)) t
  simp only [indepMultiIto_apply, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun j _ ↦ hω j, Finset.sum_add_distrib,
    ← integral_finsetSum Finset.univ fun j _ ↦ hint j]

/-- `markovReconstruct X₀ w₁ w₂ Y Z` is `ℱ`-adapted whenever `X₀` is `ℱ 0`-measurable and
`Y`, `Z` are `ℱ`-adapted. -/
theorem adapted_markovReconstruct {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {m N₁ N₂ : ℕ} {X₀ : Ω → EuclideanSpace ℝ (Fin m)} (hX₀ : Measurable[ℱ 0] X₀)
    (w₁ : Fin N₁ → ℝ) (w₂ : Fin N₂ → ℝ) {Y : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₁) ℝ}
    {Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₂) ℝ} (hY : Adapted ℱ Y) (hZ : Adapted ℱ Z) :
    Adapted ℱ (markovReconstruct X₀ w₁ w₂ Y Z) := fun t ↦ by
  rw [show markovReconstruct X₀ w₁ w₂ Y Z t = fun ω ↦
      X₀ ω + WithLp.toLp 2 ((Y t ω).mulVec w₁) + WithLp.toLp 2 ((Z t ω).mulVec w₂) by
    ext ω k; simp [markovReconstruct_apply, Matrix.mulVec, dotProduct]]
  let _ : MeasurableSpace Ω := ℱ t
  have h1 : Continuous fun A : Matrix (Fin m) (Fin N₁) ℝ ↦ WithLp.toLp 2 (A.mulVec w₁) := by
    fun_prop
  have h2 : Continuous fun B : Matrix (Fin m) (Fin N₂) ℝ ↦ WithLp.toLp 2 (B.mulVec w₂) := by
    fun_prop
  exact ((hX₀.mono (ℱ.mono zero_le) le_rfl).add (h1.measurable.comp (hY t))).add
    (h2.measurable.comp (hZ t))

/-- Pathwise continuity of `t ↦ markovReconstruct X₀ w₁ w₂ Y Z t ω` from pathwise continuity of
`Y · ω` and `Z · ω`. -/
theorem continuous_markovReconstruct {Ω : Type*} {m N₁ N₂ : ℕ}
    (X₀ : Ω → EuclideanSpace ℝ (Fin m)) (w₁ : Fin N₁ → ℝ) (w₂ : Fin N₂ → ℝ)
    {Y : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₁) ℝ} {Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₂) ℝ} {ω : Ω}
    (hY : Continuous (fun t ↦ Y t ω)) (hZ : Continuous (fun t ↦ Z t ω)) :
    Continuous (fun t ↦ markovReconstruct X₀ w₁ w₂ Y Z t ω) := by
  rw [show (fun t ↦ markovReconstruct X₀ w₁ w₂ Y Z t ω) = fun t ↦
      X₀ ω + WithLp.toLp 2 ((Y t ω).mulVec w₁) + WithLp.toLp 2 ((Z t ω).mulVec w₂) by
    ext t k; simp [markovReconstruct_apply, Matrix.mulVec, dotProduct]]
  fun_prop

private lemma le_hittingAfter_Ici {Ω : Type*} {f : ℝ≥0 → Ω → ℝ} {c : ℝ} {u : ℝ≥0} {ω : Ω}
    (hc : Continuous (fun s ↦ f s ω)) (hu : 0 < u)
    (hle : (u : WithTop ℝ≥0) ≤ hittingAfter f (Set.Ici c) 0 ω) : f u ω ≤ c := by
  let seq (n : ℕ) : ℝ≥0 := ((n + 1 : ℝ≥0) / (n + 2 : ℝ≥0)) * u
  have hlt (n : ℕ) : seq n < u := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right (show (n + 1 : ℝ≥0) / (n + 2 : ℝ≥0) < 1 by
      rw [div_lt_one (by positivity)]; exact_mod_cast Nat.lt_succ_self (n + 1)) hu
  have htend : Tendsto seq atTop (𝓝 u) := by
    rw [← NNReal.tendsto_coe]
    have h1 : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * (u : ℝ)) atTop
        (𝓝 ((1 - 0) * (u : ℝ))) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).mul_const (u : ℝ)
    simpa only [sub_zero, one_mul] using h1.congr fun n ↦ by
      simp only [seq, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast,
        NNReal.coe_one, NNReal.coe_ofNat]; field_simp; ring
  exact le_of_tendsto (hc.continuousAt.tendsto.comp htend) (.of_forall fun n ↦
    le_of_lt (not_le.mp (notMem_of_lt_hittingAfter ((WithTop.coe_lt_coe.mpr (hlt n)).trans_le hle)
      zero_le)))

private lemma sq_integral_Ioc_le {t : ℝ≥0} {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    (∫ s in Set.Ioc (0 : ℝ≥0) t, f s ∂nnvolume) ^ 2 ≤
      (t : ℝ) * ∫ s in Set.Ioc (0 : ℝ≥0) t, f s ^ 2 ∂nnvolume := by
  have hi1 : IntegrableOn f (Set.Ioc (0 : ℝ≥0) t) nnvolume := intOn_Ioc hf t
  have hi2 : IntegrableOn (fun s ↦ f s ^ 2) (Set.Ioc (0 : ℝ≥0) t) nnvolume :=
    intOn_Ioc (hf.pow 2) t
  have h1 : IntegrableOn (fun _ : ℝ≥0 ↦ (1 : ℝ)) (Set.Ioc (0 : ℝ≥0) t) nnvolume :=
    intOn_Ioc continuous_const t
  have hm : ∫ s in Set.Ioc (0 : ℝ≥0) t, (1 : ℝ) ∂nnvolume = (t : ℝ) := by
    simp [Measure.real, nnvolume_Ioc]
  set I₁ := ∫ s in Set.Ioc (0 : ℝ≥0) t, f s ∂nnvolume
  set I₂ := ∫ s in Set.Ioc (0 : ℝ≥0) t, f s ^ 2 ∂nnvolume
  have hq (c : ℝ) : 0 ≤ I₂ - 2 * c * I₁ + c ^ 2 * (t : ℝ) := by
    have hnn : 0 ≤ ∫ s in Set.Ioc (0 : ℝ≥0) t, (f s - c) ^ 2 ∂nnvolume :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
    have heq : (fun s ↦ (f s - c) ^ 2) = fun s ↦ f s ^ 2 + (-(2 * c) * f s + c ^ 2 * 1) := by
      ext s; ring
    have ha := integral_add hi2 ((hi1.const_mul (-(2 * c))).add (h1.const_mul (c ^ 2)))
    have hb := integral_add (hi1.const_mul (-(2 * c))) (h1.const_mul (c ^ 2))
    dsimp only [Pi.add_apply] at ha hb
    rw [heq, ha, hb, integral_const_mul, integral_const_mul, hm] at hnn
    linarith
  by_cases ht0 : t = 0
  · subst ht0; simp [I₁, I₂]
  · have htp : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
    have h := hq (I₁ / (t : ℝ))
    have hmul : (t : ℝ) * (I₂ - 2 * (I₁ / (t : ℝ)) * I₁ + (I₁ / (t : ℝ)) ^ 2 * (t : ℝ)) =
        (t : ℝ) * I₂ - I₁ ^ 2 := by field_simp [htp.ne']; ring
    nlinarith [mul_nonneg htp.le h]

private lemma sm_matrix_diff_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {m N : ℕ} {A A' : ℝ≥0 → Ω → Matrix (Fin m) (Fin N) ℝ}
    (hA : Adapted ℱ A) (hA' : Adapted ℱ A') (hAc : ∀ ω, Continuous (fun t ↦ A t ω))
    (hA'c : ∀ ω, Continuous (fun t ↦ A' t ω)) :
    StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ ‖A p.1 p.2 - A' p.1 p.2‖ ^ 2) := by
  simp_rw [frob_sq]
  refine Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
    Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ ?_
  have had : Adapted ℱ (fun t ω ↦ A t ω k i - A' t ω k i) := fun t ↦ by
    let _ : MeasurableSpace Ω := ℱ t
    exact ((cont_entry k i).measurable.comp (hA t)).sub ((cont_entry k i).measurable.comp (hA' t))
  have hct : ∀ ω, Continuous (fun t ↦ A t ω k i - A' t ω k i) := fun ω ↦
    ((cont_entry k i).comp (hAc ω)).sub ((cont_entry k i).comp (hA'c ω))
  exact ((had.stronglyAdapted.isStronglyPredictable_of_continuous hct).mono
    ℱ.predictable_le_prod).pow 2

/-- Uniqueness up to `P`-indistinguishability on `[0, T]` for continuous solutions of the coupled
Markovian Ornstein–Uhlenbeck auxiliary SDE system `IsMarkovianAuxSDE` under global Lipschitz
coefficients. -/
theorem IsMarkovianAuxSDE.indist_on_of_hasLipschitzSVECoeffs {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {m d N₁ N₂ : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredIndepPreBrownian ℱ W P} (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {X₀ : Ω → EuclideanSpace ℝ (Fin m)} (hX₀ : Measurable[ℱ 0] X₀)
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {w₁ ρ₁ : Fin N₁ → ℝ} {w₂ ρ₂ : Fin N₂ → ℝ} {T : ℝ≥0}
    {Y Y' : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₁) ℝ} {Z Z' : ℝ≥0 → Ω → Matrix (Fin m) (Fin N₂) ℝ}
    (hSDE : IsMarkovianAuxSDE hW X₀ b σ w₁ ρ₁ w₂ ρ₂ T Y Z)
    (hSDE' : IsMarkovianAuxSDE hW X₀ b σ w₁ ρ₁ w₂ ρ₂ T Y' Z') :
    ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ≥0) T, Y t ω = Y' t ω ∧ Z t ω = Z' t ω := by
  have := hW.isProbabilityMeasure
  obtain ⟨hY_ad, hZ_ad, hY_cont, hZ_cont, hEq⟩ := isMarkovianAuxSDE_iff.mp hSDE
  obtain ⟨hY'_ad, hZ'_ad, hY'_cont, hZ'_cont, hEq'⟩ := isMarkovianAuxSDE_iff.mp hSDE'
  let R : ℝ≥0 → Ω → ℝ := fun t ω ↦ ‖X₀ ω‖ + ‖Y t ω‖ + ‖Z t ω‖ + ‖Y' t ω‖ + ‖Z' t ω‖
  have hR_ad : Adapted ℱ R := fun t ↦ by
    let _ : MeasurableSpace Ω := ℱ t
    have hm_norm {N : ℕ} {A : ℝ≥0 → Ω → Matrix (Fin m) (Fin N) ℝ} (hA : Adapted ℱ A) :
        Measurable[ℱ t] (fun ω ↦ ‖A t ω‖) := by
      rw [show (fun ω ↦ ‖A t ω‖) = fun ω ↦ Real.sqrt (∑ k : Fin m, ∑ i : Fin N, A t ω k i ^ 2) by
        ext ω; rw [← Real.sqrt_sq (norm_nonneg _), frob_sq]]
      exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun k _ ↦
        Finset.measurable_sum _ fun i _ ↦ ((cont_entry k i).measurable.comp (hA t)).pow_const 2)
    exact ((((continuous_norm.measurable.comp (hX₀.mono (ℱ.mono zero_le) le_rfl)).add
      (hm_norm hY_ad)).add (hm_norm hZ_ad)).add (hm_norm hY'_ad)).add (hm_norm hZ'_ad)
  have hR_cont : ∀ ω, Continuous (fun t ↦ R t ω) := fun ω ↦ by dsimp only [R]; fun_prop
  let X := markovReconstruct X₀ w₁ w₂ Y Z; let X' := markovReconstruct X₀ w₁ w₂ Y' Z'
  have hX_ad := adapted_markovReconstruct hX₀ w₁ w₂ hY_ad hZ_ad
  have hX'_ad := adapted_markovReconstruct hX₀ w₁ w₂ hY'_ad hZ'_ad
  have hX_cont (ω : Ω) := continuous_markovReconstruct X₀ w₁ w₂ (hY_cont ω) (hZ_cont ω)
  have hX'_cont (ω : Ω) := continuous_markovReconstruct X₀ w₁ w₂ (hY'_cont ω) (hZ'_cont ω)
  have hpt_ae (t : ℝ≥0) (ht : t ∈ Set.Icc (0 : ℝ≥0) T) :
      (fun ω ↦ (Y t ω, Z t ω)) =ᵐ[P] fun ω ↦ (Y' t ω, Z' t ω) := by
    by_cases ht0 : t = 0
    · subst ht0
      filter_upwards [hSDE.zero_ae_eq.1, hSDE.zero_ae_eq.2, hSDE'.zero_ae_eq.1, hSDE'.zero_ae_eq.2]
        with ω h1 h2 h3 h4
      have e1 : Y 0 ω = 0 := h1; have e2 : Z 0 ω = 0 := h2
      have e3 : Y' 0 ω = 0 := h3; have e4 : Z' 0 ω = 0 := h4
      exact Prod.ext (e1.trans e3.symm) (e2.trans e4.symm)
    have hK_zero (K : ℕ) : ∀ᵐ ω ∂P,
        (t : WithTop ℝ≥0) < hittingAfter R (Set.Ici ((K : ℝ) + 1)) 0 ω →
          Y t ω = Y' t ω ∧ Z t ω = Z' t ω := by
      let τ : Ω → WithTop ℝ≥0 := hittingAfter R (Set.Ici ((K : ℝ) + 1)) 0
      have hτ : IsStoppingTime ℱ τ :=
        hR_ad.isStoppingTime_hittingAfter_of_isClosed hR_cont isClosed_Ici 0
      set C_K : ℝ := (K : ℝ) + 1
      have hbd {u : ℝ≥0} {ω : Ω} (hu : 0 < u) (hle : (u : WithTop ℝ≥0) ≤ τ ω) :
          ‖Y u ω - Y' u ω‖ ^ 2 + ‖Z u ω - Z' u ω‖ ^ 2 ≤ 8 * C_K ^ 2 := by
        have hR := le_hittingAfter_Ici (hR_cont ω) hu hle
        dsimp only [R] at hR
        have h1 : ‖Y u ω - Y' u ω‖ ≤ 2 * C_K := (norm_sub_le _ _).trans
          (by linarith [norm_nonneg (X₀ ω), norm_nonneg (Z u ω), norm_nonneg (Z' u ω)])
        have h2 : ‖Z u ω - Z' u ω‖ ≤ 2 * C_K := (norm_sub_le _ _).trans
          (by linarith [norm_nonneg (X₀ ω), norm_nonneg (Y u ω), norm_nonneg (Y' u ω)])
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ (norm_nonneg _) h2 2]
      set S_w : ℝ := (∑ i : Fin N₁, w₁ i ^ 2) + ∑ n : Fin N₂, w₂ n ^ 2
      have hSw : 0 ≤ S_w := add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      set ρ_max : ℝ := max (∑ i : Fin N₁, ρ₁ i ^ 2) (∑ n : Fin N₂, ρ₂ n ^ 2)
      have hρm : 0 ≤ ρ_max := le_max_of_le_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      set C_G : ℝ := 2 * (T : ℝ) * (ρ_max + (N₁ : ℝ) * L ^ 2 * S_w) +
        2 * (T : ℝ) * ρ_max + 2 * (N₂ : ℝ) * L ^ 2 * S_w
      let ind (s : ℝ≥0) (ω : Ω) : ℝ :=
        if (s : WithTop ℝ≥0) < τ ω then ‖Y s ω - Y' s ω‖ ^ 2 + ‖Z s ω - Z' s ω‖ ^ 2 else 0
      let hfun (r : ℝ) : ℝ := ∫ ω, ind r.toNNReal ω ∂P
      have hind_sm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ ind p.1 p.2) :=
        StronglyMeasurable.ite (measurableSet_lt
          (WithTop.continuous_coe.measurable.comp measurable_fst)
          (hτ.measurable'.comp measurable_snd))
          ((sm_matrix_diff_sq hY_ad hY'_ad hY_cont hY'_cont).add
            (sm_matrix_diff_sq hZ_ad hZ'_ad hZ_cont hZ'_cont)) stronglyMeasurable_const
      have hind_nn (s : ℝ≥0) (ω : Ω) : 0 ≤ ind s ω := by
        dsimp only [ind]
        by_cases hlt : (s : WithTop ℝ≥0) < τ ω
        · rw [ite_eq_left hlt]; exact add_nonneg (sq_nonneg _) (sq_nonneg _)
        · rw [ite_eq_right hlt]
      have hind_le {s : ℝ≥0} (hs : 0 < s) (ω : Ω) : ind s ω ≤ 8 * C_K ^ 2 := by
        dsimp only [ind]
        by_cases hlt : (s : WithTop ℝ≥0) < τ ω
        · rw [ite_eq_left hlt]; exact hbd hs hlt.le
        · rw [ite_eq_right hlt]; exact mul_nonneg (by norm_num) (sq_nonneg C_K)
      have hind_int_ω {s : ℝ≥0} (hs : 0 < s) : Integrable (fun ω ↦ ind s ω) P :=
        (integrable_const (8 * C_K ^ 2)).mono'
          (hind_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hind_nn _ ω)]; exact hind_le hs ω)
      have hprod_int (s : ℝ≥0) : Integrable (fun p : ℝ≥0 × Ω ↦ ind p.1 p.2)
          ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) s)).prod P) := by
        have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) s)) :=
          ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
        exact (integrable_const (8 * C_K ^ 2)).mono' hind_sm.aestronglyMeasurable
          ((Measure.quasiMeasurePreserving_fst.ae
            ((ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ hu.1)).mono fun p hp ↦ by
            rw [Real.norm_of_nonneg (hind_nn p.1 p.2)]; exact hind_le hp p.2)
      have hineq : ∀ r ∈ Set.Ioc 0 (T : ℝ),
          hfun r ≤ 0 + C_G * ∫ u in Set.Ioo 0 r, hfun u ∂volume := by
        intro r hr; set s : ℝ≥0 := r.toNNReal
        have hs_coe : (s : ℝ) = r := Real.coe_toNNReal r hr.1.le
        have hs_mem : s ∈ Set.Icc (0 : ℝ≥0) T :=
          ⟨zero_le, by rw [← NNReal.coe_le_coe, hs_coe]; exact hr.2⟩
        have hton : (∫ u in Set.Ioo 0 r, hfun u ∂volume) =
            ∫ ω, ∫ u in Set.Ioc (0 : ℝ≥0) s, ind u ω ∂nnvolume ∂P := by
          rw [← hs_coe, integral_Ioo_toNNReal_eq s (fun u ↦ ∫ ω, ind u ω ∂P)]
          exact integral_integral_swap (hprod_int s)
        let Δσ (k : Fin m) (j : Fin d) (u : ℝ≥0) (ω : Ω) : ℝ :=
          if (u : WithTop ℝ≥0) ≤ τ ω then σ (X u ω) k j - σ (X' u ω) k j else 0
        have hΔσ_bi (k : Fin m) (j : Fin d) : BrownianIntegrable ℱ P (Δσ k j) := by
          have had : Adapted ℱ (fun u ω ↦ σ (X u ω) k j - σ (X' u ω) k j) := fun u ↦ by
            let _ : MeasurableSpace Ω := ℱ u
            exact (((cont_entry k j).comp hLip.continuous_diffusion).measurable.comp (hX_ad u)).sub
              (((cont_entry k j).comp hLip.continuous_diffusion).measurable.comp (hX'_ad u))
          have hct (ω : Ω) : Continuous (fun u ↦ σ (X u ω) k j - σ (X' u ω) k j) :=
            (((cont_entry k j).comp hLip.continuous_diffusion).comp (hX_cont ω)).sub
              (((cont_entry k j).comp hLip.continuous_diffusion).comp (hX'_cont ω))
          have hpred := IsStronglyPredictable.ite_le
            (had.stronglyAdapted.isStronglyPredictable_of_continuous hct) hτ
          refine ⟨hpred, fun S ↦ ?_⟩
          rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
          have hfst : ∀ᵐ p ∂((timeMeasure S).prod P), 0 < p.1 :=
            Measure.quasiMeasurePreserving_fst.ae (by
              rw [timeMeasure_def]
              exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ hu.1)
          refine MemLp.of_bound (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
            (L * Real.sqrt S_w * Real.sqrt (8 * C_K ^ 2)) (hfst.mono fun p hp ↦ ?_)
          dsimp only [Function.uncurry, Δσ]; split_ifs with hle
          · calc ‖σ (X p.1 p.2) k j - σ (X' p.1 p.2) k j‖
                ≤ ‖σ (X p.1 p.2) - σ (X' p.1 p.2)‖ :=
                  Matrix.norm_apply_le_frobenius_norm (σ (X p.1 p.2) - σ (X' p.1 p.2)) k j
              _ ≤ L * Real.sqrt S_w * Real.sqrt (‖Y p.1 p.2 - Y' p.1 p.2‖ ^ 2 +
                    ‖Z p.1 p.2 - Z' p.1 p.2‖ ^ 2) :=
                  hLip.norm_diffusion_markovReconstruct_sub_le X₀ w₁ w₂ Y Y' Z Z' p.1 p.2
              _ ≤ L * Real.sqrt S_w * Real.sqrt (8 * C_K ^ 2) :=
                  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hbd hp hle))
                    (mul_nonneg hLip.pos.le (Real.sqrt_nonneg S_w))
          · rw [norm_zero]
            exact mul_nonneg (mul_nonneg hLip.pos.le (Real.sqrt_nonneg S_w)) (Real.sqrt_nonneg _)
        have hloc_diff (k : Fin m) : ∀ᵐ ω ∂P, (s : WithTop ℝ≥0) < τ ω →
            multiLocalItoIntegral hW
              (fun j ↦ predictableVersion ℱ P (fun u ω' ↦ σ (X u ω') k j)) s ω -
            multiLocalItoIntegral hW
              (fun j ↦ predictableVersion ℱ P (fun u ω' ↦ σ (X' u ω') k j)) s ω =
              indepMultiIto hW (Δσ k) s ω := by
          have hc (j : Fin d) : ∀ᵐ ω ∂P, (s : WithTop ℝ≥0) < τ ω →
              (hW.coord_isFilteredPreBrownianReal j).localItoIntegral
                  (predictableVersion ℱ P (fun u ω' ↦ σ (X u ω') k j)) s ω -
              (hW.coord_isFilteredPreBrownianReal j).localItoIntegral
                  (predictableVersion ℱ P (fun u ω' ↦ σ (X' u ω') k j)) s ω =
                (hW.coord_isFilteredPreBrownianReal j).itoIntegral (Δσ k j) s ω := by
            let B := hW.coord_isFilteredPreBrownianReal j
            have h1 := locallyBrownianIntegrable_predictableVersion_of_continuous B (hWc j)
              (Φ := fun u ω' ↦ σ (X u ω') k j)
              (fun u ↦ ((cont_entry k j).comp hLip.continuous_diffusion).measurable.comp (hX_ad u))
              (fun ω ↦ ((cont_entry k j).comp hLip.continuous_diffusion).comp (hX_cont ω))
            have h2 := locallyBrownianIntegrable_predictableVersion_of_continuous B (hWc j)
              (Φ := fun u ω' ↦ σ (X' u ω') k j)
              (fun u ↦
                ((cont_entry k j).comp hLip.continuous_diffusion).measurable.comp (hX'_ad u))
              (fun ω ↦ ((cont_entry k j).comp hLip.continuous_diffusion).comp (hX'_cont ω))
            filter_upwards [h1.2.2.ae_eq_eval s, h2.2.2.ae_eq_eval s,
              (B.localItoIntegral_sub_indist (hWc j) h1.1 h2.1).ae_eq_eval s,
              B.localItoIntegral_eq_itoIntegral_on_event_ae (hWc j) (h1.1.sub h2.1) (hΔσ_bi k j) s]
              with ω e1 e2 esub heq hlt
            exact (congrArg₂ (· - ·) e1 e2).trans (esub.symm.trans (heq fun u hu ↦
              (ite_eq_left ((WithTop.coe_le_coe.mpr hu.2).trans hlt.le)).symm))
          filter_upwards [ae_all_iff.mpr hc] with ω hω hlt
          simp only [multiLocalItoIntegral_apply, indepMultiIto_apply, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ hω j hlt
        have hind_int_lt {ω : Ω} (hlt : (s : WithTop ℝ≥0) < τ ω) :
            IntegrableOn (fun u : ℝ≥0 ↦ ind u ω) (Set.Ioc (0 : ℝ≥0) s) nnvolume :=
          (intOn_Ioc (show Continuous fun u : ℝ≥0 ↦ ‖Y u ω - Y' u ω‖ ^ 2 + ‖Z u ω - Z' u ω‖ ^ 2 from
            (((hY_cont ω).sub (hY'_cont ω)).norm.pow 2).add
              (((hZ_cont ω).sub (hZ'_cont ω)).norm.pow 2)) s).congr_fun
            (fun u hu ↦ (ite_eq_left ((WithTop.coe_le_coe.mpr hu.2).trans_lt hlt)).symm)
            measurableSet_Ioc
        have hY_pt : ∀ᵐ ω ∂P, (s : WithTop ℝ≥0) < τ ω → ‖Y s ω - Y' s ω‖ ^ 2 ≤
            2 * (T : ℝ) * (ρ_max + (N₁ : ℝ) * L ^ 2 * S_w) *
              ∫ u in Set.Ioc (0 : ℝ≥0) s, ind u ω ∂nnvolume := by
          obtain ⟨hYs, _⟩ := hEq s hs_mem; obtain ⟨hY's, _⟩ := hEq' s hs_mem
          filter_upwards [ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun i ↦ hYs i k,
            ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun i ↦ hY's i k] with ω h1 h2 hlt
          have hcv (k : Fin m) : Continuous fun v : EuclideanSpace ℝ (Fin m) ↦ v k :=
            (EuclideanSpace.proj k).continuous
          have hki (k : Fin m) (i : Fin N₁) : (Y s ω k i - Y' s ω k i) ^ 2 ≤ 2 * (T : ℝ) *
              (ρ₁ i ^ 2 * ∫ u in Set.Ioc (0 : ℝ≥0) s, (Y u ω k i - Y' u ω k i) ^ 2 ∂nnvolume +
                ∫ u in Set.Ioc (0 : ℝ≥0) s, (b (X u ω) k - b (X' u ω) k) ^ 2 ∂nnvolume) := by
            have hsub : Y s ω k i - Y' s ω k i = ∫ u in Set.Ioc (0 : ℝ≥0) s,
                (-ρ₁ i * (Y u ω k i - Y' u ω k i) + (b (X u ω) k - b (X' u ω) k)) ∂nnvolume := by
              have e1 := h1 k i; have e2 := h2 k i
              rw [integral_Ioo_toNNReal_eq s (fun u ↦ -ρ₁ i * Y u ω k i + b (X u ω) k)] at e1
              rw [integral_Ioo_toNNReal_eq s (fun u ↦ -ρ₁ i * Y' u ω k i + b (X' u ω) k)] at e2
              have hi1 : IntegrableOn (fun u : ℝ≥0 ↦ -ρ₁ i * Y u ω k i + b (X u ω) k)
                  (Set.Ioc (0 : ℝ≥0) s) nnvolume :=
                intOn_Ioc ((continuous_const.mul ((cont_entry k i).comp (hY_cont ω))).add
                  (((hcv k).comp hLip.continuous_drift).comp (hX_cont ω))) s
              have hi2 : IntegrableOn (fun u : ℝ≥0 ↦ -ρ₁ i * Y' u ω k i + b (X' u ω) k)
                  (Set.Ioc (0 : ℝ≥0) s) nnvolume :=
                intOn_Ioc ((continuous_const.mul ((cont_entry k i).comp (hY'_cont ω))).add
                  (((hcv k).comp hLip.continuous_drift).comp (hX'_cont ω))) s
              rw [e1, e2, ← integral_sub hi1 hi2]
              exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
            have hcd : Continuous fun u : ℝ≥0 ↦ -ρ₁ i * (Y u ω k i - Y' u ω k i) +
                (b (X u ω) k - b (X' u ω) k) :=
              (continuous_const.mul (((cont_entry k i).comp (hY_cont ω)).sub
                ((cont_entry k i).comp (hY'_cont ω)))).add
                ((((hcv k).comp hLip.continuous_drift).comp (hX_cont ω)).sub
                  (((hcv k).comp hLip.continuous_drift).comp (hX'_cont ω)))
            have hi_a : IntegrableOn (fun u : ℝ≥0 ↦ (Y u ω k i - Y' u ω k i) ^ 2)
                (Set.Ioc (0 : ℝ≥0) s) nnvolume :=
              intOn_Ioc ((((cont_entry k i).comp (hY_cont ω)).sub
                ((cont_entry k i).comp (hY'_cont ω))).pow 2) s
            have hi_b : IntegrableOn (fun u : ℝ≥0 ↦ (b (X u ω) k - b (X' u ω) k) ^ 2)
                (Set.Ioc (0 : ℝ≥0) s) nnvolume :=
              intOn_Ioc (((((hcv k).comp hLip.continuous_drift).comp (hX_cont ω)).sub
                (((hcv k).comp hLip.continuous_drift).comp (hX'_cont ω))).pow 2) s
            have hi_cd2 : IntegrableOn (fun u : ℝ≥0 ↦ (-ρ₁ i * (Y u ω k i - Y' u ω k i) +
                (b (X u ω) k - b (X' u ω) k)) ^ 2) (Set.Ioc (0 : ℝ≥0) s) nnvolume :=
              intOn_Ioc (hcd.pow 2) s
            have hsq := setIntegral_mono_on hi_cd2
              (((hi_a.const_mul (ρ₁ i ^ 2)).add hi_b).const_mul 2) measurableSet_Ioc fun u _ ↦ by
                dsimp only [Pi.add_apply]
                nlinarith [sq_nonneg
                  (-ρ₁ i * (Y u ω k i - Y' u ω k i) - (b (X u ω) k - b (X' u ω) k))]
            dsimp only [Pi.add_apply] at hsq
            rw [integral_const_mul, integral_add (hi_a.const_mul _) hi_b, integral_const_mul] at hsq
            have hnn : 0 ≤
                ρ₁ i ^ 2 * ∫ u in Set.Ioc (0 : ℝ≥0) s, (Y u ω k i - Y' u ω k i) ^ 2 ∂nnvolume +
                ∫ u in Set.Ioc (0 : ℝ≥0) s, (b (X u ω) k - b (X' u ω) k) ^ 2 ∂nnvolume :=
              add_nonneg (mul_nonneg (sq_nonneg _)
                (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _))
                (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)
            rw [hsub]
            nlinarith [sq_integral_Ioc_le hcd (t := s), s.coe_nonneg,
              show (s : ℝ) ≤ (T : ℝ) from hs_coe ▸ hr.2]
          have hi_Y (k : Fin m) (i : Fin N₁) : IntegrableOn
              (fun u : ℝ≥0 ↦ ρ₁ i ^ 2 * (Y u ω k i - Y' u ω k i) ^ 2)
              (Set.Ioc (0 : ℝ≥0) s) nnvolume :=
            intOn_Ioc (continuous_const.mul
              ((((cont_entry k i).comp (hY_cont ω)).sub
                ((cont_entry k i).comp (hY'_cont ω))).pow 2)) s
          have hi_b (k : Fin m) : IntegrableOn (fun u : ℝ≥0 ↦ (b (X u ω) k - b (X' u ω) k) ^ 2)
              (Set.Ioc (0 : ℝ≥0) s) nnvolume :=
            intOn_Ioc (((((hcv k).comp hLip.continuous_drift).comp (hX_cont ω)).sub
              (((hcv k).comp hLip.continuous_drift).comp (hX'_cont ω))).pow 2) s
          have hi_Yb (k : Fin m) (i : Fin N₁) : IntegrableOn
              (fun u : ℝ≥0 ↦ ρ₁ i ^ 2 * (Y u ω k i - Y' u ω k i) ^ 2 +
                (b (X u ω) k - b (X' u ω) k) ^ 2)
              (Set.Ioc (0 : ℝ≥0) s) nnvolume := (hi_Y k i).add (hi_b k)
          have hsum_int : (∑ k : Fin m, ∑ i : Fin N₁,
              (ρ₁ i ^ 2 * ∫ u in Set.Ioc (0 : ℝ≥0) s, (Y u ω k i - Y' u ω k i) ^ 2 ∂nnvolume +
                ∫ u in Set.Ioc (0 : ℝ≥0) s, (b (X u ω) k - b (X' u ω) k) ^ 2 ∂nnvolume)) =
              ∫ u in Set.Ioc (0 : ℝ≥0) s, ∑ k : Fin m, ∑ i : Fin N₁,
                (ρ₁ i ^ 2 * (Y u ω k i - Y' u ω k i) ^ 2 +
                  (b (X u ω) k - b (X' u ω) k) ^ 2) ∂nnvolume := by
            rw [integral_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun i _ ↦
              hi_Yb k i]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [integral_finsetSum Finset.univ fun i _ ↦ hi_Yb k i]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [integral_add (hi_Y k i) (hi_b k), integral_const_mul]
          rw [frob_sq]
          calc ∑ k : Fin m, ∑ i : Fin N₁, (Y s ω k i - Y' s ω k i) ^ 2
              ≤ 2 * (T : ℝ) * ∑ k : Fin m, ∑ i : Fin N₁,
                  (ρ₁ i ^ 2 * ∫ u in Set.Ioc (0 : ℝ≥0) s, (Y u ω k i - Y' u ω k i) ^ 2 ∂nnvolume +
                    ∫ u in Set.Ioc (0 : ℝ≥0) s, (b (X u ω) k - b (X' u ω) k) ^ 2 ∂nnvolume) := by
                simp_rw [Finset.mul_sum]
                exact Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ hki k i
            _ ≤ 2 * (T : ℝ) * ((ρ_max + (N₁ : ℝ) * L ^ 2 * S_w) *
                  ∫ u in Set.Ioc (0 : ℝ≥0) s, ind u ω ∂nnvolume) := by
                rw [hsum_int]
                refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two T.coe_nonneg)
                rw [← integral_const_mul]
                refine setIntegral_mono_on
                  (integrable_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ
                    fun i _ ↦ hi_Yb k i)
                  ((hind_int_lt hlt).const_mul _) measurableSet_Ioc fun u hu ↦ ?_
                have hind_eq : ind u ω = ‖Y u ω - Y' u ω‖ ^ 2 + ‖Z u ω - Z' u ω‖ ^ 2 :=
                  ite_eq_left ((WithTop.coe_le_coe.mpr hu.2).trans_lt hlt)
                rw [hind_eq]
                have h1 : ∑ k : Fin m, ∑ i : Fin N₁, ρ₁ i ^ 2 * (Y u ω k i - Y' u ω k i) ^ 2 ≤
                    ρ_max * ‖Y u ω - Y' u ω‖ ^ 2 := by
                  rw [frob_sq, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
                  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
                    ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (ρ₁ j)) (Finset.mem_univ i)).trans
                      (le_max_left _ _)) (sq_nonneg _)
                have h2 : ∑ k : Fin m, ∑ _ : Fin N₁, (b (X u ω) k - b (X' u ω) k) ^ 2 =
                    (N₁ : ℝ) * ‖b (X u ω) - b (X' u ω)‖ ^ 2 := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                    ← Finset.mul_sum, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]; rfl
                have hb_sq := pow_le_pow_left₀ (norm_nonneg _)
                  (hLip.norm_drift_markovReconstruct_sub_le X₀ w₁ w₂ Y Y' Z Z' u ω) 2
                rw [mul_pow, mul_pow, Real.sq_sqrt hSw,
                  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hb_sq
                simp_rw [Finset.sum_add_distrib]
                nlinarith [sq_nonneg ‖Y u ω - Y' u ω‖, sq_nonneg ‖Z u ω - Z' u ω‖,
                  (Nat.cast_nonneg N₁ : (0 : ℝ) ≤ (N₁ : ℝ))]
            _ = _ := by ring
        have hZ_pt : ∀ᵐ ω ∂P, (s : WithTop ℝ≥0) < τ ω → ‖Z s ω - Z' s ω‖ ^ 2 ≤
            2 * (T : ℝ) * ρ_max * (∫ u in Set.Ioc (0 : ℝ≥0) s, ind u ω ∂nnvolume) +
              2 * (N₂ : ℝ) * ∑ k : Fin m, (indepMultiIto hW (Δσ k) s ω) ^ 2 := by
          obtain ⟨_, hZs⟩ := hEq s hs_mem; obtain ⟨_, hZ's⟩ := hEq' s hs_mem
          filter_upwards [ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun n ↦ hZs n k,
            ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun n ↦ hZ's n k,
            ae_all_iff.mpr hloc_diff] with ω h1 h2 hd hlt
          have hkn (k : Fin m) (n : Fin N₂) : (Z s ω k n - Z' s ω k n) ^ 2 ≤
              2 * (T : ℝ) * ρ₂ n ^ 2 *
                (∫ u in Set.Ioc (0 : ℝ≥0) s, (Z u ω k n - Z' u ω k n) ^ 2 ∂nnvolume) +
                2 * (indepMultiIto hW (Δσ k) s ω) ^ 2 := by
            have hsub : Z s ω k n - Z' s ω k n =
                (∫ u in Set.Ioc (0 : ℝ≥0) s, -ρ₂ n * (Z u ω k n - Z' u ω k n) ∂nnvolume) +
                  indepMultiIto hW (Δσ k) s ω := by
              have e1 := h1 k n; have e2 := h2 k n
              rw [integral_Ioo_toNNReal_eq s (fun u ↦ -ρ₂ n * Z u ω k n)] at e1
              rw [integral_Ioo_toNNReal_eq s (fun u ↦ -ρ₂ n * Z' u ω k n)] at e2
              have hi := integral_sub
                (intOn_Ioc (f := fun u : ℝ≥0 ↦ -ρ₂ n * Z u ω k n)
                  (continuous_const.mul ((cont_entry k n).comp (hZ_cont ω))) s)
                (intOn_Ioc (f := fun u : ℝ≥0 ↦ -ρ₂ n * Z' u ω k n)
                  (continuous_const.mul ((cont_entry k n).comp (hZ'_cont ω))) s)
              rw [e1, e2, ← hd k hlt]
              have hc : ∫ u in Set.Ioc (0 : ℝ≥0) s,
                  (-ρ₂ n * Z u ω k n - -ρ₂ n * Z' u ω k n) ∂nnvolume =
                  ∫ u in Set.Ioc (0 : ℝ≥0) s, -ρ₂ n * (Z u ω k n - Z' u ω k n) ∂nnvolume :=
                setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
              linarith
            have hcd : Continuous fun u : ℝ≥0 ↦ -ρ₂ n * (Z u ω k n - Z' u ω k n) :=
              continuous_const.mul (((cont_entry k n).comp (hZ_cont ω)).sub
                ((cont_entry k n).comp (hZ'_cont ω)))
            have hcs := sq_integral_Ioc_le hcd (t := s)
            have heq :
                (∫ u in Set.Ioc (0 : ℝ≥0) s, (-ρ₂ n * (Z u ω k n - Z' u ω k n)) ^ 2 ∂nnvolume) =
                ρ₂ n ^ 2 * ∫ u in Set.Ioc (0 : ℝ≥0) s, (Z u ω k n - Z' u ω k n) ^ 2 ∂nnvolume := by
              rw [← integral_const_mul]
              exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
            rw [heq] at hcs; rw [hsub]
            nlinarith [sq_nonneg ((∫ u in Set.Ioc (0 : ℝ≥0) s,
                -ρ₂ n * (Z u ω k n - Z' u ω k n) ∂nnvolume) - indepMultiIto hW (Δσ k) s ω),
              show (s : ℝ) ≤ (T : ℝ) from hs_coe ▸ hr.2,
              mul_nonneg (sq_nonneg (ρ₂ n))
                (setIntegral_nonneg (μ := nnvolume) (s := Set.Ioc (0 : ℝ≥0) s) measurableSet_Ioc
                  fun u _ ↦ sq_nonneg (Z u ω k n - Z' u ω k n))]
          have hi_Z (k : Fin m) (n : Fin N₂) : IntegrableOn
              (fun u : ℝ≥0 ↦ ρ₂ n ^ 2 * (Z u ω k n - Z' u ω k n) ^ 2)
              (Set.Ioc (0 : ℝ≥0) s) nnvolume :=
            intOn_Ioc (continuous_const.mul
              ((((cont_entry k n).comp (hZ_cont ω)).sub
                ((cont_entry k n).comp (hZ'_cont ω))).pow 2)) s
          have hsum_int : (∑ k : Fin m, ∑ n : Fin N₂, ρ₂ n ^ 2 *
              ∫ u in Set.Ioc (0 : ℝ≥0) s, (Z u ω k n - Z' u ω k n) ^ 2 ∂nnvolume) =
              ∫ u in Set.Ioc (0 : ℝ≥0) s, ∑ k : Fin m, ∑ n : Fin N₂,
                ρ₂ n ^ 2 * (Z u ω k n - Z' u ω k n) ^ 2 ∂nnvolume := by
            rw [integral_finsetSum Finset.univ fun k _ ↦
              integrable_finsetSum Finset.univ fun n _ ↦ hi_Z k n]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [integral_finsetSum Finset.univ fun n _ ↦ hi_Z k n]
            exact Finset.sum_congr rfl fun n _ ↦ (integral_const_mul _ _).symm
          rw [frob_sq]
          calc ∑ k : Fin m, ∑ n : Fin N₂, (Z s ω k n - Z' s ω k n) ^ 2
              ≤ (2 * (T : ℝ) * ∑ k : Fin m, ∑ n : Fin N₂, ρ₂ n ^ 2 *
                  ∫ u in Set.Ioc (0 : ℝ≥0) s, (Z u ω k n - Z' u ω k n) ^ 2 ∂nnvolume) +
                  2 * (N₂ : ℝ) * ∑ k : Fin m, (indepMultiIto hW (Δσ k) s ω) ^ 2 := by
                refine (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun n _ ↦ hkn k n).trans_eq ?_
                simp_rw [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, Finset.sum_const,
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
            _ ≤ 2 * (T : ℝ) * ρ_max * (∫ u in Set.Ioc (0 : ℝ≥0) s, ind u ω ∂nnvolume) +
                  2 * (N₂ : ℝ) * ∑ k : Fin m, (indepMultiIto hW (Δσ k) s ω) ^ 2 := by
                refine add_le_add ?_ le_rfl
                rw [hsum_int, mul_assoc (2 * (T : ℝ)) ρ_max]
                refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two T.coe_nonneg)
                rw [← integral_const_mul]
                refine setIntegral_mono_on
                  (integrable_finsetSum Finset.univ fun k _ ↦
                    integrable_finsetSum Finset.univ fun n _ ↦ hi_Z k n)
                  ((hind_int_lt hlt).const_mul _) measurableSet_Ioc fun u hu ↦ ?_
                have hind_eq : ind u ω = ‖Y u ω - Y' u ω‖ ^ 2 + ‖Z u ω - Z' u ω‖ ^ 2 :=
                  ite_eq_left ((WithTop.coe_le_coe.mpr hu.2).trans_lt hlt)
                rw [hind_eq]
                have hle_Z : ∑ k : Fin m, ∑ n : Fin N₂, ρ₂ n ^ 2 * (Z u ω k n - Z' u ω k n) ^ 2 ≤
                    ρ_max * ‖Z u ω - Z' u ω‖ ^ 2 := by
                  rw [frob_sq, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
                  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right
                    ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (ρ₂ j)) (Finset.mem_univ n)).trans
                      (le_max_right _ _)) (sq_nonneg _)
                nlinarith [sq_nonneg ‖Y u ω - Y' u ω‖]
        have hiso_sum : (∑ k : Fin m, ∫ ω, (indepMultiIto hW (Δσ k) s ω) ^ 2 ∂P) ≤
            L ^ 2 * S_w * ∫ ω, ∫ u in Set.Ioc (0 : ℝ≥0) s, ind u ω ∂nnvolume ∂P := by
          have hk_eq (k : Fin m) : ∫ ω, (indepMultiIto hW (Δσ k) s ω) ^ 2 ∂P =
              ∫ ω, ∫ u in Set.Ioc (0 : ℝ≥0) s, ∑ j : Fin d, (Δσ k j u ω) ^ 2 ∂nnvolume ∂P := by
            rw [hW.integral_sq_indepMultiIto hWc (hΔσ_bi k) s]
            refine integral_congr_ae ((ae_all_iff.mpr fun j ↦
              (hΔσ_bi k j).locallyBrownianIntegrable.ae_integrableOn_sq).mono fun ω hω ↦ by
                simp only [multiItoQuadVar_apply, itoQuadVar_apply,
                  ← integral_finsetSum Finset.univ fun j _ ↦ hω j s])
          have hint_k (k : Fin m) : Integrable (fun ω ↦ ∫ u in Set.Ioc (0 : ℝ≥0) s,
              ∑ j : Fin d, (Δσ k j u ω) ^ 2 ∂nnvolume) P :=
            (hW.integrable_multiItoQuadVar hWc (hΔσ_bi k) s).congr ((ae_all_iff.mpr fun j ↦
              (hΔσ_bi k j).locallyBrownianIntegrable.ae_integrableOn_sq).mono fun ω hω ↦ by
                simp only [multiItoQuadVar_apply, itoQuadVar_apply,
                  ← integral_finsetSum Finset.univ fun j _ ↦ hω j s])
          simp_rw [hk_eq]
          rw [← integral_finsetSum Finset.univ fun k _ ↦ hint_k k, ← integral_const_mul]
          refine integral_mono_ae (integrable_finsetSum Finset.univ fun k _ ↦ hint_k k)
            ((hprod_int s).integral_prod_right.const_mul _) ?_
          filter_upwards [ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦
              (hΔσ_bi k j).locallyBrownianIntegrable.ae_integrableOn_sq] with ω hω
          rw [← integral_finsetSum Finset.univ fun k _ ↦
              integrable_finsetSum Finset.univ fun j _ ↦ hω k j s,
            ← integral_const_mul]
          have hne_tau : ∀ᵐ (u : ℝ≥0) ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) s)),
              (u : WithTop ℝ≥0) ≠ τ ω := by
            match hτ_eq : τ ω with
            | ⊤ => exact .of_forall fun _ ↦ WithTop.coe_ne_top
            | (r₀ : ℝ≥0) => exact (ae_ne_const_Ioc s r₀).mono fun _ hu ↦ WithTop.coe_injective.ne hu
          have hind_int_u :
              IntegrableOn (fun u : ℝ≥0 ↦ ind u ω) (Set.Ioc (0 : ℝ≥0) s) nnvolume := by
            have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) s)) :=
              ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
            exact (integrable_const (8 * C_K ^ 2)).mono'
              (hind_sm.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
              ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ by
                rw [Real.norm_of_nonneg (hind_nn u ω)]; exact hind_le hu.1 ω)
          refine integral_mono_ae
            (integrable_finsetSum Finset.univ fun k _ ↦
              integrable_finsetSum Finset.univ fun j _ ↦ hω k j s)
            (hind_int_u.const_mul _) (hne_tau.mono fun u hu ↦ ?_)
          dsimp only
          by_cases hlt_u : (u : WithTop ℝ≥0) < τ ω
          · have hΔ (k : Fin m) (j : Fin d) : Δσ k j u ω = (σ (X u ω) - σ (X' u ω)) k j :=
              ite_eq_left hlt_u.le
            have hind_eq : ind u ω = ‖Y u ω - Y' u ω‖ ^ 2 + ‖Z u ω - Z' u ω‖ ^ 2 :=
              ite_eq_left hlt_u
            have hlhs : (∑ k : Fin m, ∑ j : Fin d, Δσ k j u ω ^ 2) =
                ‖σ (X u ω) - σ (X' u ω)‖ ^ 2 := by
              rw [frob_sq]
              exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hΔ k j]
            have hsq := pow_le_pow_left₀ (norm_nonneg _)
              (hLip.norm_diffusion_markovReconstruct_sub_le X₀ w₁ w₂ Y Y' Z Z' u ω) 2
            rw [mul_pow, mul_pow, Real.sq_sqrt hSw,
              Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hsq
            rw [hlhs, hind_eq]; exact hsq
          · have h0 (k : Fin m) (j : Fin d) : Δσ k j u ω = 0 :=
              ite_eq_right fun hle ↦ hlt_u (lt_of_le_of_ne hle hu)
            have hlhs : (∑ k : Fin m, ∑ j : Fin d, Δσ k j u ω ^ 2) = 0 :=
              Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ by
                rw [h0 k j, zero_pow two_ne_zero]
            rw [hlhs]; exact mul_nonneg (mul_nonneg (sq_nonneg L) hSw) (hind_nn u ω)
        have hcomb : ∀ᵐ ω ∂P, ind s ω ≤
            (2 * (T : ℝ) * (ρ_max + (N₁ : ℝ) * L ^ 2 * S_w) + 2 * (T : ℝ) * ρ_max) *
              (∫ u in Set.Ioc (0 : ℝ≥0) s, ind u ω ∂nnvolume) +
              2 * (N₂ : ℝ) * ∑ k : Fin m, (indepMultiIto hW (Δσ k) s ω) ^ 2 := by
          filter_upwards [hY_pt, hZ_pt] with ω hYω hZω
          dsimp only [ind]
          by_cases hlt : (s : WithTop ℝ≥0) < τ ω
          · rw [ite_eq_left hlt]; linarith [hYω hlt, hZω hlt]
          · rw [ite_eq_right hlt]
            exact add_nonneg (mul_nonneg (by positivity)
              (setIntegral_nonneg measurableSet_Ioc fun u _ ↦ hind_nn u ω))
              (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        have hint_ito := integrable_finsetSum Finset.univ fun k : Fin m ↦ fun _ ↦
          (hW.memLp_indepMultiIto hWc (hΔσ_bi k) s).integrable_sq
        have hint_le := integral_mono_ae (hind_int_ω (Real.toNNReal_pos.mpr hr.1))
          (((hprod_int s).integral_prod_right.const_mul _).add (hint_ito.const_mul _)) hcomb
        dsimp only [Pi.add_apply] at hint_le
        rw [integral_add ((hprod_int s).integral_prod_right.const_mul _) (hint_ito.const_mul _),
          integral_const_mul, integral_const_mul,
          integral_finsetSum Finset.univ fun k _ ↦
            (hW.memLp_indepMultiIto hWc (hΔσ_bi k) s).integrable_sq] at hint_le
        rw [hton, zero_add]; dsimp only [hfun, C_G]
        nlinarith [hiso_sum, (Nat.cast_nonneg N₂ : (0 : ℝ) ≤ (N₂ : ℝ))]
      have hgron := ProbabilityTheory.gronwall_linear_Ioc (C₀ := 0) (M := 8 * C_K ^ 2) le_rfl
        (by positivity : 0 ≤ C_G)
        ((hind_sm.integral_prod_right').comp_measurable
          measurable_real_toNNReal).aestronglyMeasurable
        (fun r _ ↦ integral_nonneg fun ω ↦ hind_nn r.toNNReal ω)
        (fun r hr ↦ (integral_mono (hind_int_ω (Real.toNNReal_pos.mpr hr.1)) (integrable_const _)
          fun ω ↦ hind_le (Real.toNNReal_pos.mpr hr.1) ω).trans_eq (by simp))
        hineq (t : ℝ) ⟨NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0), NNReal.coe_le_coe.mpr ht.2⟩
      rw [zero_mul] at hgron
      have hzero : ∫ ω, ind t ω ∂P = 0 := by
        dsimp only [Function.comp_apply, hfun] at hgron
        rw [Real.toNNReal_coe] at hgron
        exact le_antisymm hgron (integral_nonneg fun ω ↦ hind_nn t ω)
      refine ((integral_eq_zero_iff_of_nonneg (fun ω ↦ hind_nn t ω)
        (hind_int_ω (pos_iff_ne_zero.mpr ht0))).mp hzero).mono fun ω hω hlt ↦ ?_
      change ind t ω = 0 at hω
      have hind_eq : ind t ω = ‖Y t ω - Y' t ω‖ ^ 2 + ‖Z t ω - Z' t ω‖ ^ 2 := ite_eq_left hlt
      rw [hind_eq] at hω
      have hY0 : ‖Y t ω - Y' t ω‖ = 0 := by
        nlinarith [sq_nonneg ‖Y t ω - Y' t ω‖, sq_nonneg ‖Z t ω - Z' t ω‖,
          norm_nonneg (Y t ω - Y' t ω)]
      have hZ0 : ‖Z t ω - Z' t ω‖ = 0 := by
        nlinarith [sq_nonneg ‖Y t ω - Y' t ω‖, sq_nonneg ‖Z t ω - Z' t ω‖,
          norm_nonneg (Z t ω - Z' t ω)]
      exact ⟨sub_eq_zero.mp (norm_eq_zero.mp hY0), sub_eq_zero.mp (norm_eq_zero.mp hZ0)⟩
    filter_upwards [ae_all_iff.mpr hK_zero] with ω hω
    obtain ⟨K, hK⟩ := (Continuous.eventually_lt_hittingAfter_compl (X := R) (ω := ω) (hR_cont ω)
      (U := fun K : ℕ ↦ Set.Iio ((K : ℝ) + 1)) (fun _ ↦ isOpen_Iio)
      (fun _ _ hmn _ hx ↦ lt_of_lt_of_le hx (by gcongr))
      (fun s ↦ by
        obtain ⟨K, hK⟩ := exists_nat_gt (R s ω)
        exact ⟨K, by change R s ω < (K : ℝ) + 1; linarith⟩)
      t).exists
    rw [Set.compl_Iio] at hK; exact Prod.ext (hω K hK).1 (hω K hK).2
  have hind := (indist_iff_forall_ae_eq
    (X := fun s ω ↦ (Y (min s T) ω, Z (min s T) ω))
    (Y := fun s ω ↦ (Y' (min s T) ω, Z' (min s T) ω))
    (.of_forall fun ω ↦ ((hY_cont ω).comp (continuous_id.min continuous_const)).prodMk
      ((hZ_cont ω).comp (continuous_id.min continuous_const)))
    (.of_forall fun ω ↦ ((hY'_cont ω).comp (continuous_id.min continuous_const)).prodMk
      ((hZ'_cont ω).comp (continuous_id.min continuous_const)))).mpr
    (fun s ↦ hpt_ae (min s T) ⟨zero_le, min_le_right s T⟩)
  exact hind.mono fun ω hω t ht ↦ by
    have h := hω t; dsimp only at h; rw [min_eq_left ht.2] at h; exact Prod.mk.inj h

end Papers.arxiv_2609_17472

end
