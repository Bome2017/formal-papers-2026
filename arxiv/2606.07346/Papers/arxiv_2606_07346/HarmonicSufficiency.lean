module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kennon Stewart, "Geometric Factorization of
   Sufficient Harmonic Representations", arXiv:2606.07346, https://arxiv.org/abs/2606.07346v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sufficiency.HalmosSavage
public import Papers.arxiv_2606_07346.HarmonicDefs
public import TauCeti.RepresentationTheory.Compact.FourierPeterWeyl
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Minimal Sufficiency of Finite-Band Harmonic Statistics

This module formalizes the minimal sufficiency of finite-band harmonic statistics for the
finite-band harmonic exponential family on a compact group `G`, following Kennon Stewart,
*Geometric Factorization of Sufficient Harmonic Representations* (`arXiv:2606.07346`), under
standard Lean axioms.

## Main definitions

* `Papers.arxiv_2606_07346.harmonicPairing`: weighted real Frobenius pairing
  `⟨θ, T⟩_S = ∑_{μ ∈ S} d_μ Re Tr(θ_μ T_μ)` on `HarmonicParam S`.
* `Papers.arxiv_2606_07346.circleFourierIrrepClass`, `Papers.arxiv_2606_07346.circleBandTwo`:
  concrete Fourier representation classes on the circle group
  `Multiplicative (AddCircle (1 : ℝ))` for non-vacuity verification.

## Main statements

* `Papers.arxiv_2606_07346.harmonicJointDensity_eq_exp_factor`: exact Fisher–Neyman
  factorization of the `n`-sample joint likelihood through `harmonicSufficientStat S n`.
* `Papers.arxiv_2606_07346.sufficiency_harmonicStat`: sufficiency of `harmonicSufficientStat S n`
  for any parameter subset `Θ : Set (HarmonicParam S)`.
* `Papers.arxiv_2606_07346.harmonicJointDensity_div_eq_exp`,
  `Papers.arxiv_2606_07346.eq_zero_of_harmonicPairing_const_on_open`,
  `Papers.arxiv_2606_07346.harmonicSufficientStat_eq_iff_likelihoodRatio_const`,
  `Papers.arxiv_2606_07346.harmonicSufficientStat_eq_iff_likelihoodProportional`: exact
  likelihood-ratio identity, non-degeneracy on open parameter sets, and likelihood-ratio
  equivalence.
* `Papers.arxiv_2606_07346.minimalSufficiency_harmonicStat_measurable_factor`,
  `Papers.arxiv_2606_07346.minimalSufficiency_harmonicStat`,
  `Papers.arxiv_2606_07346.minimalSufficiencySigma_harmonicStat`: explicit measurable
  reconstruction, minimal sufficiency of `harmonicSufficientStat S n`, and minimal sufficiency of
  its generated `σ`-algebra whenever `interior Θ` is nonempty.
* `Papers.arxiv_2606_07346.sufficiency_empiricalFourierStat`,
  `Papers.arxiv_2606_07346.minimalSufficiency_empiricalFourierStat`,
  `Papers.arxiv_2606_07346.minimalSufficiencySigma_empiricalFourierStat`: sufficiency and minimal
  sufficiency of the empirical generalized Fourier statistics for `0 < n`.
* `Papers.arxiv_2606_07346.minimalSufficiency_harmonicStat_circle`,
  `Papers.arxiv_2606_07346.minimalSufficiencySigma_harmonicStat_circle`,
  `Papers.arxiv_2606_07346.minimalSufficiency_empiricalFourierStat_circle`: concrete non-vacuous
  instantiations on the circle group `Multiplicative (AddCircle (1 : ℝ))` with two nontrivial
  Fourier modes and `n = 2`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace Papers.arxiv_2606_07346

/-! ### Weighted real Frobenius pairing and joint likelihood factorization -/

section HarmonicPairing

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Weighted real Frobenius pairing `∑_{μ ∈ S} d_μ Re Tr(θ_μ T_μ)` on `HarmonicParam S`. -/
noncomputable def harmonicPairing (S : Finset (TauCeti.IrrepClass ℂ G))
    (θ T : HarmonicParam S) : ℝ :=
  ∑ μ ∈ S.attach, (μ.1.model.dim : ℝ) * (Matrix.trace (θ μ * T μ)).re

/-- Definitional expansion of `harmonicPairing`. -/
theorem harmonicPairing_def (S : Finset (TauCeti.IrrepClass ℂ G))
    (θ T : HarmonicParam S) :
    harmonicPairing S θ T =
      ∑ μ ∈ S.attach, (μ.1.model.dim : ℝ) * (Matrix.trace (θ μ * T μ)).re := by rfl

/-- Symmetry of `harmonicPairing`. -/
theorem harmonicPairing_comm (S : Finset (TauCeti.IrrepClass ℂ G))
    (θ T : HarmonicParam S) : harmonicPairing S θ T = harmonicPairing S T θ := by
  simp only [harmonicPairing_def]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Matrix.trace_mul_comm]

/-- Left zero law for `harmonicPairing`. -/
@[simp]
theorem harmonicPairing_zero_left (S : Finset (TauCeti.IrrepClass ℂ G))
    (T : HarmonicParam S) : harmonicPairing S 0 T = 0 := by
  simp [harmonicPairing_def]

/-- Right zero law for `harmonicPairing`. -/
@[simp]
theorem harmonicPairing_zero_right (S : Finset (TauCeti.IrrepClass ℂ G))
    (θ : HarmonicParam S) : harmonicPairing S θ 0 = 0 := by
  simp [harmonicPairing_def]

/-- Left additivity of `harmonicPairing`. -/
theorem harmonicPairing_add_left (S : Finset (TauCeti.IrrepClass ℂ G))
    (θ₁ θ₂ T : HarmonicParam S) :
    harmonicPairing S (θ₁ + θ₂) T = harmonicPairing S θ₁ T + harmonicPairing S θ₂ T := by
  simp only [harmonicPairing_def, Pi.add_apply, add_mul, Matrix.trace_add, Complex.add_re,
    mul_add, Finset.sum_add_distrib]

/-- Right additivity of `harmonicPairing`. -/
theorem harmonicPairing_add_right (S : Finset (TauCeti.IrrepClass ℂ G))
    (θ T₁ T₂ : HarmonicParam S) :
    harmonicPairing S θ (T₁ + T₂) = harmonicPairing S θ T₁ + harmonicPairing S θ T₂ := by
  rw [harmonicPairing_comm, harmonicPairing_add_left, harmonicPairing_comm S T₁ θ,
    harmonicPairing_comm S T₂ θ]

/-- Left subtraction law for `harmonicPairing`. -/
theorem harmonicPairing_sub_left (S : Finset (TauCeti.IrrepClass ℂ G))
    (θ₁ θ₂ T : HarmonicParam S) :
    harmonicPairing S (θ₁ - θ₂) T = harmonicPairing S θ₁ T - harmonicPairing S θ₂ T := by
  simp only [harmonicPairing_def, Pi.sub_apply, sub_mul, Matrix.trace_sub, Complex.sub_re,
    mul_sub, Finset.sum_sub_distrib]

/-- Right subtraction law for `harmonicPairing`. -/
theorem harmonicPairing_sub_right (S : Finset (TauCeti.IrrepClass ℂ G))
    (θ T₁ T₂ : HarmonicParam S) :
    harmonicPairing S θ (T₁ - T₂) = harmonicPairing S θ T₁ - harmonicPairing S θ T₂ := by
  rw [harmonicPairing_comm, harmonicPairing_sub_left, harmonicPairing_comm S T₁ θ,
    harmonicPairing_comm S T₂ θ]

/-- Left real-scalar homogeneity of `harmonicPairing`. -/
theorem harmonicPairing_smul_left (S : Finset (TauCeti.IrrepClass ℂ G))
    (c : ℝ) (θ T : HarmonicParam S) :
    harmonicPairing S (c • θ) T = c * harmonicPairing S θ T := by
  simp only [harmonicPairing_def, Pi.smul_apply, Matrix.smul_mul, Matrix.trace_smul,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ by ring

/-- Right real-scalar homogeneity of `harmonicPairing`. -/
theorem harmonicPairing_smul_right (S : Finset (TauCeti.IrrepClass ℂ G))
    (c : ℝ) (θ T : HarmonicParam S) :
    harmonicPairing S θ (c • T) = c * harmonicPairing S θ T := by
  rw [harmonicPairing_comm, harmonicPairing_smul_left, harmonicPairing_comm]

/-- `harmonicPairing S θ` is continuous in its second argument. -/
theorem continuous_harmonicPairing_right (S : Finset (TauCeti.IrrepClass ℂ G))
    (θ : HarmonicParam S) : Continuous (harmonicPairing S θ) := by
  simp only [funext (harmonicPairing_def S θ), Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  fun_prop

/-- `harmonicPairing S · T` is continuous in its first argument. -/
theorem continuous_harmonicPairing_left (S : Finset (TauCeti.IrrepClass ℂ G))
    (T : HarmonicParam S) : Continuous (fun θ ↦ harmonicPairing S θ T) := by
  simpa only [funext fun θ ↦ harmonicPairing_comm S θ T] using
    continuous_harmonicPairing_right S T

/-- `harmonicPairing S θ` is measurable in its second argument. -/
theorem measurable_harmonicPairing_right (S : Finset (TauCeti.IrrepClass ℂ G))
    (θ : HarmonicParam S) : Measurable (harmonicPairing S θ) := by
  rw [funext (harmonicPairing_def S θ)]
  refine Finset.measurable_sum S.attach fun μ _ ↦ measurable_const.mul ?_
  refine Complex.continuous_re.measurable.comp ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.measurable_sum Finset.univ fun a _ ↦
    Finset.measurable_sum Finset.univ fun b _ ↦ measurable_const.mul ?_
  exact (measurable_pi_apply a).comp ((measurable_pi_apply b).comp (measurable_pi_apply μ))

private lemma trace_conjTranspose_mul_conjTranspose_re {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.trace (Aᴴ * Bᴴ)).re = (Matrix.trace (A * B)).re := by
  rw [← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose, Matrix.trace_mul_comm]
  exact Complex.conj_re _

/-- Sample sum of the finite-band harmonic energy expressed via `harmonicPairing` and
`harmonicSufficientStat`. -/
theorem sum_harmonicEnergy_eq_harmonicPairing (S : Finset (TauCeti.IrrepClass ℂ G)) (n : ℕ)
    (θ : HarmonicParam S) (x : Fin n → G) :
    ∑ i : Fin n, harmonicEnergy S θ (x i) =
      harmonicPairing S θ (harmonicSufficientStat S n x) := by
  rw [sum_harmonicEnergy_eq, harmonicPairing_def]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [trace_conjTranspose_mul_conjTranspose_re]

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **Joint likelihood factorization**: the `n`-sample i.i.d. harmonic density depends on the
sample strictly through `harmonicSufficientStat S n x`. -/
theorem harmonicJointDensity_eq_exp_factor (S : Finset (TauCeti.IrrepClass ℂ G)) (n : ℕ)
    (θ : HarmonicParam S) (x : Fin n → G) :
    harmonicJointDensity S n θ x =
      Real.exp (harmonicPairing S θ (harmonicSufficientStat S n x) -
        (n : ℝ) * logPartition S θ) := by
  rw [harmonicJointDensity_def]
  simp_rw [harmonicDensity_def]
  rw [← Real.exp_sum, Finset.sum_sub_distrib, sum_harmonicEnergy_eq_harmonicPairing,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Sufficiency of finite-band harmonic statistics**: for any parameter subset
`Θ : Set (HarmonicParam S)`, `harmonicSufficientStat S n` is a sufficient statistic for the
`n`-sample i.i.d. finite-band harmonic exponential family. -/
theorem sufficiency_harmonicStat (S : Finset (TauCeti.IrrepClass ℂ G)) (n : ℕ)
    (Θ : Set (HarmonicParam S)) :
    IsCondExpSufficient (fun θ : Θ ↦ harmonicJointMeasure S n θ.1)
      (harmonicSufficientStat S n) := by
  refine isCondExpSufficient_of_factorization
    (μ := Measure.pi fun _ : Fin n ↦ TauCeti.haarProb G)
    (p := fun θ : Θ ↦ harmonicJointDensity S n θ.1)
    (fun θ ↦ harmonicJointMeasure_eq_withDensity S n θ.1)
    (measurable_harmonicSufficientStat S n)
    (h := fun _ ↦ (1 : ℝ)) measurable_const
    (g := fun θ T ↦ Real.exp (harmonicPairing S θ.1 T - (n : ℝ) * logPartition S θ.1))
    (fun θ ↦ Real.continuous_exp.measurable.comp
      ((measurable_harmonicPairing_right S θ.1).sub measurable_const))
    (fun _ _ ↦ (Real.exp_pos _).le)
    fun θ ↦ Filter.Eventually.of_forall fun x ↦ by
      dsimp only
      rw [mul_one, harmonicJointDensity_eq_exp_factor]

/-- **Exact likelihood-ratio identity**: the normalization terms `n * logPartition S θ` cancel,
leaving the exponential of the pairing with the statistic difference. -/
theorem harmonicJointDensity_div_eq_exp (S : Finset (TauCeti.IrrepClass ℂ G)) (n : ℕ)
    (θ : HarmonicParam S) (x y : Fin n → G) :
    harmonicJointDensity S n θ x / harmonicJointDensity S n θ y =
      Real.exp (harmonicPairing S θ
        (harmonicSufficientStat S n x - harmonicSufficientStat S n y)) := by
  rw [harmonicJointDensity_eq_exp_factor, harmonicJointDensity_eq_exp_factor, ← Real.exp_sub,
    harmonicPairing_sub_right]
  congr 1
  ring

end HarmonicPairing

/-! ### Non-degeneracy of the real Frobenius pairing and likelihood-ratio equivalence -/

section NonDegeneracy

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Pairing `(Δ μ)ᴴ` with `Δ μ` yields the dimension-weighted squared Frobenius norm of `Δ`. -/
theorem harmonicPairing_conjTranspose_self_eq (S : Finset (TauCeti.IrrepClass ℂ G))
    (Δ : HarmonicParam S) :
    harmonicPairing S (fun μ ↦ (Δ μ)ᴴ) Δ =
      ∑ μ ∈ S.attach, (μ.1.model.dim : ℝ) * ∑ a, ∑ b, Complex.normSq (Δ μ a b) := by
  rw [harmonicPairing_def]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]

/-- The dimension-weighted squared Frobenius pairing is nonnegative. -/
theorem harmonicPairing_conjTranspose_self_nonneg (S : Finset (TauCeti.IrrepClass ℂ G))
    (Δ : HarmonicParam S) : 0 ≤ harmonicPairing S (fun μ ↦ (Δ μ)ᴴ) Δ := by
  rw [harmonicPairing_conjTranspose_self_eq]
  refine Finset.sum_nonneg fun μ _ ↦ mul_nonneg (Nat.cast_nonneg _) ?_
  exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ Complex.normSq_nonneg _

/-- Positive-definiteness of the weighted real Frobenius pairing. -/
theorem harmonicPairing_conjTranspose_self_eq_zero_iff (S : Finset (TauCeti.IrrepClass ℂ G))
    (Δ : HarmonicParam S) : harmonicPairing S (fun μ ↦ (Δ μ)ᴴ) Δ = 0 ↔ Δ = 0 := by
  constructor
  · intro h0
    rw [harmonicPairing_conjTranspose_self_eq] at h0
    have hμ : ∀ μ ∈ S.attach,
        (μ.1.model.dim : ℝ) * ∑ a, ∑ b, Complex.normSq (Δ μ a b) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun μ _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ Complex.normSq_nonneg _)).mp h0
    funext μ
    ext a b
    have hdim : (μ.1.model.dim : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr μ.1.model.dim_pos.ne'
    have hsum : ∑ i, ∑ j, Complex.normSq (Δ μ i j) = 0 :=
      (mul_eq_zero.mp (hμ μ (Finset.mem_attach S μ))).resolve_left hdim
    have ha : ∑ j, Complex.normSq (Δ μ a j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _).mp hsum a (Finset.mem_univ a)
    have hab : Complex.normSq (Δ μ a b) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Complex.normSq_nonneg _).mp
        ha b (Finset.mem_univ b)
    exact Complex.normSq_eq_zero.mp hab
  · rintro rfl
    exact harmonicPairing_zero_right S _

private lemma exists_pos_add_smul_mem {S : Finset (TauCeti.IrrepClass ℂ G)}
    {Θ : Set (HarmonicParam S)} {θ₀ : HarmonicParam S} (hθ₀ : θ₀ ∈ interior Θ)
    (v : HarmonicParam S) : ∃ ε : ℝ, 0 < ε ∧ θ₀ + ε • v ∈ Θ := by
  have hcont : Continuous (fun t : ℝ ↦ θ₀ + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hopen : IsOpen ((fun t : ℝ ↦ θ₀ + t • v) ⁻¹' interior Θ) :=
    isOpen_interior.preimage hcont
  have hmem0 : (0 : ℝ) ∈ (fun t : ℝ ↦ θ₀ + t • v) ⁻¹' interior Θ := by
    simpa [Set.mem_preimage] using hθ₀
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0 hmem0
  refine ⟨δ / 2, half_pos hδ_pos, interior_subset (hball ?_)⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
  exact half_lt_self hδ_pos

/-- **Non-degeneracy on parameter sets with nonempty interior**: if `θ ↦ harmonicPairing S θ Δ`
is constant on `Θ` and `interior Θ` is nonempty, then `Δ = 0`. -/
theorem eq_zero_of_harmonicPairing_const_on_open (S : Finset (TauCeti.IrrepClass ℂ G))
    {Θ : Set (HarmonicParam S)} (hΘ : (interior Θ).Nonempty) {Δ : HarmonicParam S}
    {c : ℝ} (hconst : ∀ θ ∈ Θ, harmonicPairing S θ Δ = c) : Δ = 0 := by
  obtain ⟨θ₀, hθ₀⟩ := hΘ
  have hzero : ∀ v : HarmonicParam S, harmonicPairing S v Δ = 0 := fun v ↦ by
    obtain ⟨ε, hε_pos, hmem⟩ := exists_pos_add_smul_mem hθ₀ v
    have h1 := hconst (θ₀ + ε • v) hmem
    have h0 := hconst θ₀ (interior_subset hθ₀)
    rw [harmonicPairing_add_left, harmonicPairing_smul_left, h0] at h1
    have hmul : ε * harmonicPairing S v Δ = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hε_pos.ne'
  exact (harmonicPairing_conjTranspose_self_eq_zero_iff S Δ).mp (hzero fun μ ↦ (Δ μ)ᴴ)

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **Likelihood-ratio constancy characterization**: whenever `interior Θ` is nonempty, two
sample tuples produce the same harmonic sufficient statistic if and only if their joint likelihood
ratio is constant across `Θ`. -/
theorem harmonicSufficientStat_eq_iff_likelihoodRatio_const
    (S : Finset (TauCeti.IrrepClass ℂ G)) (n : ℕ)
    {Θ : Set (HarmonicParam S)} (hΘ : (interior Θ).Nonempty) (x y : Fin n → G) :
    harmonicSufficientStat S n x = harmonicSufficientStat S n y ↔
      ∃ c : ℝ, ∀ θ : Θ,
        harmonicJointDensity S n θ.1 x / harmonicJointDensity S n θ.1 y = c := by
  constructor
  · intro hxy
    refine ⟨1, fun θ ↦ ?_⟩
    rw [harmonicJointDensity_div_eq_exp, hxy, sub_self, harmonicPairing_zero_right, Real.exp_zero]
  · rintro ⟨c, hc⟩
    obtain ⟨θ₀, hθ₀⟩ := hΘ
    have hc_pos : 0 < c := by
      rw [← hc ⟨θ₀, interior_subset hθ₀⟩]
      exact div_pos (harmonicJointDensity_pos S n θ₀ x) (harmonicJointDensity_pos S n θ₀ y)
    have hpair : ∀ θ ∈ Θ,
        harmonicPairing S θ (harmonicSufficientStat S n x - harmonicSufficientStat S n y) =
          Real.log c := fun θ hθ ↦ by
      have hexp := hc ⟨θ, hθ⟩
      rw [harmonicJointDensity_div_eq_exp, ← Real.exp_log hc_pos] at hexp
      exact Real.exp_injective hexp
    exact sub_eq_zero.mp
      (eq_zero_of_harmonicPairing_const_on_open S ⟨θ₀, hθ₀⟩ hpair)

/-- **Likelihood-proportionality characterization**: whenever `interior Θ` is nonempty, equality
of `harmonicSufficientStat S n` is equivalent to `LikelihoodProportional`. -/
theorem harmonicSufficientStat_eq_iff_likelihoodProportional
    (S : Finset (TauCeti.IrrepClass ℂ G)) (n : ℕ)
    {Θ : Set (HarmonicParam S)} (hΘ : (interior Θ).Nonempty) (x y : Fin n → G) :
    harmonicSufficientStat S n x = harmonicSufficientStat S n y ↔
      LikelihoodProportional (fun θ : Θ ↦ harmonicJointDensity S n θ.1) x y := by
  rw [likelihoodProportional_iff_div (p := fun θ : Θ ↦ harmonicJointDensity S n θ.1)
      fun θ ↦ harmonicJointDensity_pos S n θ.1 y,
    harmonicSufficientStat_eq_iff_likelihoodRatio_const S n hΘ x y]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨θ₀, hθ₀⟩ := hΘ
    refine ⟨c, ?_, hc⟩
    rw [← hc ⟨θ₀, interior_subset hθ₀⟩]
    exact div_pos (harmonicJointDensity_pos S n θ₀ x) (harmonicJointDensity_pos S n θ₀ y)
  · rintro ⟨c, _, hc⟩
    exact ⟨c, hc⟩

end NonDegeneracy

/-! ### Explicit measurable reconstruction and minimal sufficiency -/

section MinimalSufficiency

variable {G : Type*} [Group G] [TopologicalSpace G]

private noncomputable def singleParam (S : Finset (TauCeti.IrrepClass ℂ G))
    (μ : S) (b a : Fin μ.1.model.dim) (c : ℂ) : HarmonicParam S := by
  classical
  exact Function.update (0 : HarmonicParam S) μ
    (Matrix.of fun i j ↦ if i = b ∧ j = a then c else 0)

private lemma harmonicPairing_singleParam (S : Finset (TauCeti.IrrepClass ℂ G))
    (μ : S) (b a : Fin μ.1.model.dim) (c : ℂ) (T : HarmonicParam S) :
    harmonicPairing S (singleParam S μ b a c) T = (μ.1.model.dim : ℝ) * (c * T μ a b).re := by
  classical
  rw [harmonicPairing_def, Finset.sum_eq_single μ]
  · congr 2
    simp only [singleParam, Function.update_self, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro j _ hja; simp [hja]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro i _ hib
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hib]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro ν _ hνμ
    simp [singleParam, Function.update_of_ne hνμ]
  · intro hμ; exact absurd (Finset.mem_attach S μ) hμ

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma exists_measurable_factor_of_factorization
    (S : Finset (TauCeti.IrrepClass ℂ G)) (n : ℕ)
    {Θ : Set (HarmonicParam S)} (hΘ : (interior Θ).Nonempty)
    {Z : Type*} {mZ : MeasurableSpace Z} {F : (Fin n → G) → Z}
    {h : (Fin n → G) → ℝ} {g : Θ → Z → ℝ}
    (hh_pos : ∀ θ : Θ, harmonicJointMeasure S n θ.1 {x | h x = 0} = 0)
    (hg_meas : ∀ θ : Θ, Measurable[mZ] (g θ))
    (hfac : ∀ θ : Θ, harmonicJointDensity S n θ.1 =ᵐ[Measure.pi fun _ : Fin n ↦ TauCeti.haarProb G]
      fun x ↦ g θ (F x) * h x) :
    ∃ (N : Set (Fin n → G)),
      (∀ θ : Θ, harmonicJointMeasure S n θ.1 N = 0) ∧
      ∃ φ : Z → HarmonicParam S, @Measurable Z (HarmonicParam S) mZ _ φ ∧
        ∀ x, x ∉ N → harmonicSufficientStat S n x = φ (F x) := by
  let _ : MeasurableSpace Z := mZ
  obtain ⟨θ₀, hθ₀⟩ := hΘ
  let θ₀' : Θ := ⟨θ₀, interior_subset hθ₀⟩
  have hRe_ex : ∀ (μ : S) (a b : Fin μ.1.model.dim),
      ∃ ε : ℝ, 0 < ε ∧ θ₀ + ε • singleParam S μ b a 1 ∈ Θ := fun μ a b ↦
    exists_pos_add_smul_mem hθ₀ (singleParam S μ b a 1)
  have hIm_ex : ∀ (μ : S) (a b : Fin μ.1.model.dim),
      ∃ ε : ℝ, 0 < ε ∧ θ₀ + ε • singleParam S μ b a (-Complex.I) ∈ Θ := fun μ a b ↦
    exists_pos_add_smul_mem hθ₀ (singleParam S μ b a (-Complex.I))
  choose εRe hεRe_pos hεRe_mem using hRe_ex
  choose εIm hεIm_pos hεIm_mem using hIm_ex
  let θRe : ∀ (μ : S), Fin μ.1.model.dim → Fin μ.1.model.dim → Θ :=
    fun μ a b ↦ ⟨θ₀ + εRe μ a b • singleParam S μ b a 1, hεRe_mem μ a b⟩
  let θIm : ∀ (μ : S), Fin μ.1.model.dim → Fin μ.1.model.dim → Θ :=
    fun μ a b ↦ ⟨θ₀ + εIm μ a b • singleParam S μ b a (-Complex.I), hεIm_mem μ a b⟩
  let E : Θ → Set (Fin n → G) :=
    fun θ ↦ {x | harmonicJointDensity S n θ.1 x ≠ g θ (F x) * h x}
  have hE_null : ∀ θ' θ : Θ, harmonicJointMeasure S n θ'.1 (E θ) = 0 := fun θ' θ ↦ by
    rw [harmonicJointMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _ (ae_iff.mp (hfac θ))
  let N : Set (Fin n → G) :=
    {x | h x = 0} ∪ E θ₀' ∪
      ⋃ μ : S, ⋃ a : Fin μ.1.model.dim, ⋃ b : Fin μ.1.model.dim,
        E (θRe μ a b) ∪ E (θIm μ a b)
  have hN_null : ∀ θ : Θ, harmonicJointMeasure S n θ.1 N = 0 := fun θ ↦
    measure_union_null (measure_union_null (hh_pos θ) (hE_null θ θ₀'))
      (measure_iUnion_null fun μ ↦ measure_iUnion_null fun a ↦ measure_iUnion_null fun b ↦
        measure_union_null (hE_null θ (θRe μ a b)) (hE_null θ (θIm μ a b)))
  let φRe (μ : S) (a b : Fin μ.1.model.dim) (z : Z) : ℝ :=
    (Real.log (g (θRe μ a b) z / g θ₀' z) +
      (n : ℝ) * (logPartition S (θRe μ a b).1 - logPartition S θ₀)) /
      (εRe μ a b * (μ.1.model.dim : ℝ))
  let φIm (μ : S) (a b : Fin μ.1.model.dim) (z : Z) : ℝ :=
    (Real.log (g (θIm μ a b) z / g θ₀' z) +
      (n : ℝ) * (logPartition S (θIm μ a b).1 - logPartition S θ₀)) /
      (εIm μ a b * (μ.1.model.dim : ℝ))
  let φ : Z → HarmonicParam S :=
    fun z μ ↦ Matrix.of fun a b ↦ (φRe μ a b z : ℂ) + (φIm μ a b z : ℂ) * Complex.I
  have hφRe_meas : ∀ μ a b, Measurable[mZ] (φRe μ a b) := fun μ a b ↦
    ((Real.measurable_log.comp ((hg_meas (θRe μ a b)).div (hg_meas θ₀'))).add
      measurable_const).div measurable_const
  have hφIm_meas : ∀ μ a b, Measurable[mZ] (φIm μ a b) := fun μ a b ↦
    ((Real.measurable_log.comp ((hg_meas (θIm μ a b)).div (hg_meas θ₀'))).add
      measurable_const).div measurable_const
  have hφ_meas : @Measurable Z (HarmonicParam S) mZ _ φ :=
    Measurable.of_eval fun μ ↦ Measurable.of_eval_matrix _ fun a b ↦
      (Complex.continuous_ofReal.measurable.comp (hφRe_meas μ a b)).add
        ((Complex.continuous_ofReal.measurable.comp (hφIm_meas μ a b)).mul measurable_const)
  have hlog_ratio : ∀ (θ : Θ) (x : Fin n → G),
      h x ≠ 0 → x ∉ E θ → x ∉ E θ₀' →
      harmonicPairing S (θ.1 - θ₀) (harmonicSufficientStat S n x) =
        Real.log (g θ (F x) / g θ₀' (F x)) +
          (n : ℝ) * (logPartition S θ.1 - logPartition S θ₀) := by
    intro θ x hhx hxθ hx0
    have heqθ : harmonicJointDensity S n θ.1 x = g θ (F x) * h x := not_not.mp hxθ
    have heq0 : harmonicJointDensity S n θ₀ x = g θ₀' (F x) * h x := not_not.mp hx0
    have hdiv : g θ (F x) / g θ₀' (F x) =
        Real.exp (harmonicPairing S (θ.1 - θ₀) (harmonicSufficientStat S n x) -
          (n : ℝ) * (logPartition S θ.1 - logPartition S θ₀)) := by
      calc g θ (F x) / g θ₀' (F x)
          = (g θ (F x) * h x) / (g θ₀' (F x) * h x) := (mul_div_mul_right _ _ hhx).symm
        _ = harmonicJointDensity S n θ.1 x / harmonicJointDensity S n θ₀ x := by rw [heqθ, heq0]
        _ = Real.exp (harmonicPairing S θ.1 (harmonicSufficientStat S n x) -
              (n : ℝ) * logPartition S θ.1) /
            Real.exp (harmonicPairing S θ₀ (harmonicSufficientStat S n x) -
              (n : ℝ) * logPartition S θ₀) := by
              rw [harmonicJointDensity_eq_exp_factor, harmonicJointDensity_eq_exp_factor]
        _ = Real.exp (harmonicPairing S (θ.1 - θ₀) (harmonicSufficientStat S n x) -
              (n : ℝ) * (logPartition S θ.1 - logPartition S θ₀)) := by
              rw [← Real.exp_sub, harmonicPairing_sub_left]; congr 1; ring
    rw [hdiv, Real.log_exp]
    ring
  refine ⟨N, hN_null, φ, hφ_meas, fun x hx ↦ ?_⟩
  have hhx : h x ≠ 0 := fun h0 ↦ hx (Or.inl (Or.inl h0))
  have hx0 : x ∉ E θ₀' := fun h0 ↦ hx (Or.inl (Or.inr h0))
  funext μ
  ext a b
  have hxRe : x ∉ E (θRe μ a b) := fun h1 ↦
    hx (Or.inr (Set.mem_iUnion.mpr ⟨μ, Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr
      ⟨b, Or.inl h1⟩⟩⟩))
  have hxIm : x ∉ E (θIm μ a b) := fun h1 ↦
    hx (Or.inr (Set.mem_iUnion.mpr ⟨μ, Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr
      ⟨b, Or.inr h1⟩⟩⟩))
  have hdim_pos : (0 : ℝ) < (μ.1.model.dim : ℝ) := Nat.cast_pos.mpr μ.1.model.dim_pos
  have hre : (harmonicSufficientStat S n x μ a b).re = φRe μ a b (F x) := by
    have hr := hlog_ratio (θRe μ a b) x hhx hxRe hx0
    have hsub : (θRe μ a b).1 - θ₀ = εRe μ a b • singleParam S μ b a 1 := by
      change (θ₀ + εRe μ a b • singleParam S μ b a 1) - θ₀ = _; exact add_sub_cancel_left _ _
    rw [hsub, harmonicPairing_smul_left, harmonicPairing_singleParam, one_mul] at hr
    have hdenom : εRe μ a b * (μ.1.model.dim : ℝ) ≠ 0 :=
      mul_ne_zero (hεRe_pos μ a b).ne' hdim_pos.ne'
    dsimp only [φRe]
    rw [eq_div_iff hdenom]
    linarith
  have him : (harmonicSufficientStat S n x μ a b).im = φIm μ a b (F x) := by
    have hi := hlog_ratio (θIm μ a b) x hhx hxIm hx0
    have hsub : (θIm μ a b).1 - θ₀ = εIm μ a b • singleParam S μ b a (-Complex.I) := by
      change (θ₀ + εIm μ a b • singleParam S μ b a (-Complex.I)) - θ₀ = _
      exact add_sub_cancel_left _ _
    have hnegI : (-Complex.I * harmonicSufficientStat S n x μ a b).re =
        (harmonicSufficientStat S n x μ a b).im := by simp
    rw [hsub, harmonicPairing_smul_left, harmonicPairing_singleParam, hnegI] at hi
    have hdenom : εIm μ a b * (μ.1.model.dim : ℝ) ≠ 0 :=
      mul_ne_zero (hεIm_pos μ a b).ne' hdim_pos.ne'
    dsimp only [φIm]
    rw [eq_div_iff hdenom]
    linarith
  change harmonicSufficientStat S n x μ a b =
    (φRe μ a b (F x) : ℂ) + (φIm μ a b (F x) : ℂ) * Complex.I
  apply Complex.ext
  · rw [hre]; simp
  · rw [him]; simp

/-- **Explicit measurable reconstruction from any sufficient statistic**: whenever `interior Θ` is
nonempty, `harmonicSufficientStat S n` factors measurably through every sufficient statistic `U`
outside a common null set. -/
theorem minimalSufficiency_harmonicStat_measurable_factor
    (S : Finset (TauCeti.IrrepClass ℂ G)) (n : ℕ)
    (Θ : Set (HarmonicParam S)) (hΘ : (interior Θ).Nonempty)
    {Y : Type*} [MeasurableSpace Y] {U : (Fin n → G) → Y}
    (hU : IsCondExpSufficient (fun θ : Θ ↦ harmonicJointMeasure S n θ.1) U) :
    ∃ (N : Set (Fin n → G)),
      (∀ θ : Θ, harmonicJointMeasure S n θ.1 N = 0) ∧
      ∃ φ : Y → HarmonicParam S, Measurable φ ∧
        ∀ x, x ∉ N → harmonicSufficientStat S n x = φ (U x) := by
  obtain ⟨h, g, _, _, hh_pos, hg_meas, _, hfac⟩ :=
    exists_factorization_of_isCondExpSufficient
      (μ := Measure.pi fun _ : Fin n ↦ TauCeti.haarProb G)
      (p := fun θ : Θ ↦ harmonicJointDensity S n θ.1)
      (fun θ ↦ measurable_harmonicJointDensity S n θ.1)
      (fun θ x ↦ harmonicJointDensity_nonneg S n θ.1 x)
      (fun θ ↦ harmonicJointMeasure_eq_withDensity S n θ.1) hU
  exact exists_measurable_factor_of_factorization S n hΘ hh_pos hg_meas hfac

/-- **Minimal Sufficiency of Harmonic Statistics**: for i.i.d. observations `X₁, …, Xₙ ∈ G` from
the finite-band harmonic exponential family on `S` with parameter set `Θ` containing an open set,
the finite-band harmonic statistic `harmonicSufficientStat S n` is minimal sufficient. -/
theorem minimalSufficiency_harmonicStat
    (S : Finset (TauCeti.IrrepClass ℂ G)) (n : ℕ)
    (Θ : Set (HarmonicParam S)) (hΘ : (interior Θ).Nonempty) :
    IsMinimalCondExpSufficient
      (fun θ : Θ ↦ harmonicJointMeasure S n θ.1) (harmonicSufficientStat S n) := by
  refine isMinimalCondExpSufficient_iff.mpr ⟨sufficiency_harmonicStat S n Θ, fun Y _ U hU ↦ ?_⟩
  obtain ⟨N, hN, φ, _, hφ⟩ :=
    minimalSufficiency_harmonicStat_measurable_factor S n Θ hΘ hU
  exact ⟨N, hN, φ, hφ⟩

/-- **Minimal sufficiency of the generated `σ`-algebra**: whenever `interior Θ` is nonempty, the
`σ`-algebra generated by `harmonicSufficientStat S n` is minimal sufficient for the finite-band
harmonic exponential family. -/
theorem minimalSufficiencySigma_harmonicStat
    (S : Finset (TauCeti.IrrepClass ℂ G)) (n : ℕ)
    (Θ : Set (HarmonicParam S)) (hΘ : (interior Θ).Nonempty) :
    IsMinimalSufficientSigma
      (fun θ : Θ ↦ harmonicJointMeasure S n θ.1)
      (MeasurableSpace.comap (harmonicSufficientStat S n) inferInstance) := by
  refine isMinimalSufficientSigma_of_exists_measurable_factor (sufficiency_harmonicStat S n Θ)
    fun m' hm' ↦ ?_
  obtain ⟨h, g, _, _, hh_pos, hg_meas, _, hfac⟩ :=
    exists_factorization_of_isSufficientSigma (m := m') (m₀ := MeasurableSpace.pi)
      (μ := Measure.pi fun _ : Fin n ↦ TauCeti.haarProb G)
      (p := fun θ : Θ ↦ harmonicJointDensity S n θ.1)
      (fun θ ↦ measurable_harmonicJointDensity S n θ.1)
      (fun θ x ↦ harmonicJointDensity_nonneg S n θ.1 x)
      (fun θ ↦ harmonicJointMeasure_eq_withDensity S n θ.1) hm'
  obtain ⟨N, hN, T', hT'_meas, hEq⟩ :=
    exists_measurable_factor_of_factorization (Z := Fin n → G) (mZ := m') (F := id)
      S n hΘ hh_pos hg_meas hfac
  exact ⟨N, T', hN, hT'_meas, hEq⟩

/-! ### Empirical generalized Fourier statistics -/

private noncomputable def empiricalScaleEquiv (S : Finset (TauCeti.IrrepClass ℂ G))
    {n : ℕ} (hn : 0 < n) : HarmonicParam S ≃ᵐ HarmonicParam S where
  toFun T μ := (n : ℂ)⁻¹ • T μ
  invFun T μ := (n : ℂ) • T μ
  left_inv T := by
    funext μ
    dsimp only
    rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]
  right_inv T := by
    funext μ
    dsimp only
    rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]
  measurable_toFun := Measurable.of_eval fun μ ↦ Measurable.of_eval_matrix _ fun a b ↦ by
    change Measurable fun T : HarmonicParam S ↦ (n : ℂ)⁻¹ * T μ a b
    exact measurable_const.mul
      ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp (measurable_pi_apply μ)))
  measurable_invFun := Measurable.of_eval fun μ ↦ Measurable.of_eval_matrix _ fun a b ↦ by
    change Measurable fun T : HarmonicParam S ↦ (n : ℂ) * T μ a b
    exact measurable_const.mul
      ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp (measurable_pi_apply μ)))

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private lemma empiricalScaleEquiv_comp_harmonicSufficientStat
    (S : Finset (TauCeti.IrrepClass ℂ G)) {n : ℕ} (hn : 0 < n) :
    ⇑(empiricalScaleEquiv S hn) ∘ harmonicSufficientStat S n =
      fun (x : Fin n → G) (μ : S) ↦ empiricalFourierCoeff x μ.1 := by
  funext x μ
  change (n : ℂ)⁻¹ • harmonicSufficientStat S n x μ = empiricalFourierCoeff x μ.1
  rw [harmonicSufficientStat_eq_smul_empirical S hn.ne' x μ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]

/-- **Sufficiency of empirical generalized Fourier statistics**: for `0 < n`, the band-limited
empirical Fourier coefficients form a sufficient statistic. -/
theorem sufficiency_empiricalFourierStat
    (S : Finset (TauCeti.IrrepClass ℂ G)) {n : ℕ} (hn : 0 < n)
    (Θ : Set (HarmonicParam S)) :
    IsCondExpSufficient (fun θ : Θ ↦ harmonicJointMeasure S n θ.1)
      (fun (x : Fin n → G) (μ : S) ↦ empiricalFourierCoeff x μ.1) := by
  rw [← empiricalScaleEquiv_comp_harmonicSufficientStat S hn]
  exact (sufficiency_harmonicStat S n Θ).comp_measurableEquiv (empiricalScaleEquiv S hn)

/-- **Minimal sufficiency of empirical generalized Fourier statistics**: for `0 < n` and any
parameter subset `Θ` with nonempty interior, the band-limited empirical generalized Fourier
statistic `x ↦ (μ ↦ empiricalFourierCoeff x μ.1)` is minimal sufficient. -/
theorem minimalSufficiency_empiricalFourierStat
    (S : Finset (TauCeti.IrrepClass ℂ G)) {n : ℕ} (hn : 0 < n)
    (Θ : Set (HarmonicParam S)) (hΘ : (interior Θ).Nonempty) :
    IsMinimalCondExpSufficient (fun θ : Θ ↦ harmonicJointMeasure S n θ.1)
      (fun (x : Fin n → G) (μ : S) ↦ empiricalFourierCoeff x μ.1) := by
  refine isMinimalCondExpSufficient_iff.mpr
    ⟨sufficiency_empiricalFourierStat S hn Θ, fun Y _ U hU ↦ ?_⟩
  obtain ⟨N, hN, φ, _, hφ⟩ :=
    minimalSufficiency_harmonicStat_measurable_factor S n Θ hΘ hU
  refine ⟨N, hN, fun y ↦ empiricalScaleEquiv S hn (φ y), fun x hx ↦ ?_⟩
  have hcomp := congrFun (empiricalScaleEquiv_comp_harmonicSufficientStat S hn) x
  simpa only [Function.comp_apply, hφ x hx] using hcomp.symm

/-- **Minimal sufficiency of the `σ`-algebra generated by empirical Fourier statistics**: for
`0 < n` and `interior Θ` nonempty, the empirical generalized Fourier coefficients generate a
minimal sufficient `σ`-algebra. -/
theorem minimalSufficiencySigma_empiricalFourierStat
    (S : Finset (TauCeti.IrrepClass ℂ G)) {n : ℕ} (hn : 0 < n)
    (Θ : Set (HarmonicParam S)) (hΘ : (interior Θ).Nonempty) :
    IsMinimalSufficientSigma (fun θ : Θ ↦ harmonicJointMeasure S n θ.1)
      (MeasurableSpace.comap
        (fun (x : Fin n → G) (μ : S) ↦ empiricalFourierCoeff x μ.1) inferInstance) := by
  let e := empiricalScaleEquiv S hn
  have hcomap : MeasurableSpace.comap
      (fun (x : Fin n → G) (μ : S) ↦ empiricalFourierCoeff x μ.1) inferInstance =
      MeasurableSpace.comap (harmonicSufficientStat S n) inferInstance := by
    rw [← empiricalScaleEquiv_comp_harmonicSufficientStat S hn, ← MeasurableSpace.comap_comp]
    congr 1
    exact le_antisymm e.measurable.comap_le fun s hs ↦
      ⟨e.symm ⁻¹' s, e.symm.measurable hs, by ext x; simp [e]⟩
  exact hcomap ▸ minimalSufficiencySigma_harmonicStat S n Θ hΘ

end MinimalSufficiency

/-! ### Concrete non-vacuous witness on the circle group `S¹` -/

section CircleWitness

/-- Positivity witness `(0 : ℝ) < 1` for the unit-period circle group `AddCircle (1 : ℝ)`. -/
local instance instFactZeroLtOneHarmonicSufficiency : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- The irreducible representation class in `TauCeti.IrrepClass ℂ (Multiplicative (AddCircle 1))`
corresponding to the `k`-th Fourier character `TauCeti.fourierIrrepModel 1 k`. -/
noncomputable def circleFourierIrrepClass (k : ℤ) :
    TauCeti.IrrepClass ℂ (Multiplicative (AddCircle (1 : ℝ))) :=
  ((TauCeti.isIrrepSkeleton_model ℂ (Multiplicative (AddCircle (1 : ℝ)))).exists_congr_eq
    (TauCeti.fourierIrrepModel (1 : ℝ) k).dim
    (TauCeti.fourierIrrepModel (1 : ℝ) k).rep
    (TauCeti.fourierIrrepModel (1 : ℝ) k).continuous_rep
    (TauCeti.fourierIrrepModel (1 : ℝ) k).isUnitary
    (TauCeti.fourierIrrepModel (1 : ℝ) k).isIrreducible).choose

private lemma exists_congr_circleFourierIrrepClass (k : ℤ) :
    ∃ e : EuclideanSpace ℂ (Fin (TauCeti.fourierIrrepModel (1 : ℝ) k).dim) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin (circleFourierIrrepClass k).model.dim),
      ContinuousLinearEquiv.congr e.toContinuousLinearEquiv
          (TauCeti.fourierIrrepModel (1 : ℝ) k).rep =
        (circleFourierIrrepClass k).model.rep :=
  ((TauCeti.isIrrepSkeleton_model ℂ (Multiplicative (AddCircle (1 : ℝ)))).exists_congr_eq
    (TauCeti.fourierIrrepModel (1 : ℝ) k).dim
    (TauCeti.fourierIrrepModel (1 : ℝ) k).rep
    (TauCeti.fourierIrrepModel (1 : ℝ) k).continuous_rep
    (TauCeti.fourierIrrepModel (1 : ℝ) k).isUnitary
    (TauCeti.fourierIrrepModel (1 : ℝ) k).isIrreducible).choose_spec

private lemma fourierIrrepModel_eq_of_equiv_same_model {j k : ℤ}
    {m : TauCeti.IrrepModel ℂ (Multiplicative (AddCircle (1 : ℝ)))}
    (ej : EuclideanSpace ℂ (Fin (TauCeti.fourierIrrepModel (1 : ℝ) j).dim) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin m.dim))
    (hej : ContinuousLinearEquiv.congr ej.toContinuousLinearEquiv
        (TauCeti.fourierIrrepModel (1 : ℝ) j).rep = m.rep)
    (ek : EuclideanSpace ℂ (Fin (TauCeti.fourierIrrepModel (1 : ℝ) k).dim) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin m.dim))
    (hek : ContinuousLinearEquiv.congr ek.toContinuousLinearEquiv
        (TauCeti.fourierIrrepModel (1 : ℝ) k).rep = m.rep) : j = k := by
  by_contra hne
  let e := ej.trans ek.symm
  have hcongr : ContinuousLinearEquiv.congr e.toContinuousLinearEquiv
      (TauCeti.fourierIrrepModel (1 : ℝ) j).rep =
      (TauCeti.fourierIrrepModel (1 : ℝ) k).rep := by
    rw [LinearIsometryEquiv.toContinuousLinearEquiv_trans,
      ← ContinuousLinearEquiv.congr_congr, hej, ← hek,
      LinearIsometryEquiv.toContinuousLinearEquiv_symm]
    simp
  have hψ : ∀ g, e.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (TauCeti.fourierIrrepModel (1 : ℝ) j).rep g =
      (TauCeti.fourierIrrepModel (1 : ℝ) k).rep g ∘L
        e.toContinuousLinearEquiv.toContinuousLinearMap := by
    intro g
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h1 := congrArg (fun ρ ↦ ρ g (e v)) hcongr
    simpa [ContinuousLinearEquiv.congr_apply] using h1
  exact ((TauCeti.isIrrepSkeleton_fourierIrrepModel (1 : ℝ)).pairwise_isEmpty_equiv hne).false
    (ContRepresentation.Equiv.mk e.toContinuousLinearEquiv hψ)

/-- Distinct Fourier frequencies yield distinct irreducible representation classes on `S¹`. -/
theorem circleFourierIrrepClass_injective : Function.Injective circleFourierIrrepClass := by
  intro j k hjk
  obtain ⟨ej, hej⟩ := exists_congr_circleFourierIrrepClass j
  obtain ⟨ek, hek⟩ := exists_congr_circleFourierIrrepClass k
  have hmod : (circleFourierIrrepClass j).model = (circleFourierIrrepClass k).model :=
    congrArg TauCeti.IrrepClass.model hjk
  revert ej hej
  rw [hmod]
  intro ej hej
  exact fourierIrrepModel_eq_of_equiv_same_model ej hej ek hek

/-- The two-mode frequency band `{-1, 1}` on the circle group `S¹`. -/
noncomputable def circleBandTwo :
    Finset (TauCeti.IrrepClass ℂ (Multiplicative (AddCircle (1 : ℝ)))) := by
  classical
  exact {circleFourierIrrepClass (-1), circleFourierIrrepClass 1}

/-- The two-mode frequency band on `S¹` has cardinality `2`. -/
theorem circleBandTwo_card : circleBandTwo.card = 2 := by
  classical
  change ({circleFourierIrrepClass (-1), circleFourierIrrepClass 1} : Finset _).card = 2
  have hne : circleFourierIrrepClass (-1) ≠ circleFourierIrrepClass 1 :=
    fun h ↦ by have := circleFourierIrrepClass_injective h; omega
  exact Finset.card_pair hne

/-- Concrete intended-domain witness: for `n = 2` i.i.d. observations on the circle group
`Multiplicative (AddCircle (1 : ℝ))` and the two-mode band `{-1, 1}` with full natural parameter
space `Set.univ`, `harmonicSufficientStat circleBandTwo 2` is minimal sufficient. -/
theorem minimalSufficiency_harmonicStat_circle :
    IsMinimalCondExpSufficient
      (fun θ : (Set.univ : Set (HarmonicParam circleBandTwo)) ↦
        harmonicJointMeasure circleBandTwo 2 θ.1)
      (harmonicSufficientStat circleBandTwo 2) :=
  minimalSufficiency_harmonicStat circleBandTwo 2 Set.univ
    (by rw [interior_univ]; exact Set.univ_nonempty)

/-- Concrete intended-domain witness: the `σ`-algebra generated by
`harmonicSufficientStat circleBandTwo 2` on `S¹` is minimal sufficient. -/
theorem minimalSufficiencySigma_harmonicStat_circle :
    IsMinimalSufficientSigma
      (fun θ : (Set.univ : Set (HarmonicParam circleBandTwo)) ↦
        harmonicJointMeasure circleBandTwo 2 θ.1)
      (MeasurableSpace.comap (harmonicSufficientStat circleBandTwo 2) inferInstance) :=
  minimalSufficiencySigma_harmonicStat circleBandTwo 2 Set.univ
    (by rw [interior_univ]; exact Set.univ_nonempty)

/-- Concrete intended-domain witness: for `n = 2` i.i.d. observations on the circle group
`Multiplicative (AddCircle (1 : ℝ))` and the two-mode band `{-1, 1}`, the empirical generalized
Fourier statistic is minimal sufficient. -/
theorem minimalSufficiency_empiricalFourierStat_circle :
    IsMinimalCondExpSufficient
      (fun θ : (Set.univ : Set (HarmonicParam circleBandTwo)) ↦
        harmonicJointMeasure circleBandTwo 2 θ.1)
      (fun (x : Fin 2 → Multiplicative (AddCircle (1 : ℝ))) (μ : circleBandTwo) ↦
        empiricalFourierCoeff x μ.1) :=
  minimalSufficiency_empiricalFourierStat circleBandTwo (by norm_num) Set.univ
    (by rw [interior_univ]; exact Set.univ_nonempty)

end CircleWitness

end Papers.arxiv_2606_07346
