module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann McLatchie, Louis Sharrock, David T.
   Frazier, Jeremias Knoblauch, "Markov chain Monte Carlo for predictively oriented posteriors",
   arXiv:2610.01818 (v1), https://arxiv.org/abs/2610.01818v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_01818.FiniteParticleBias
public import PaperLib.Probability.Exchangeability.Randomization

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Exchangeability, Joint Particle Free-Energy Decomposition, and $k$-Marginal Bounds

Exchangeability and common one-particle marginals of the finite-particle Gibbs posterior, joint
$m$-particle free-energy decomposition and joint
Kullback--Leibler control, and $k$-particle
block-marginal Kullback--Leibler and total-variation propagation-of-chaos bounds.

## Main declarations

* `coordPermEquiv`, `empiricalMeasure_comp_perm`, `finiteParticleLoss_comp_perm`,
  `productPrior_map_perm`, `particleProGibbs_map_perm`, `isExchangeable_particleProGibbs`:
  coordinate permutation action on `Fin m → Θ`, permutation invariance of $\widehat{Q}_m$,
  $\mathsf{L}_{n,m}$, $\Pi^{\otimes m}$, and $Q_{n,m}$, and bridge to
  `ProbabilityTheory.IsExchangeable`.
* `symmetrizeParticles`, `integral_finiteParticleLoss_symmetrizeParticles`,
  `klDiv_symmetrizeParticles_le`, `particleObjective_symmetrizeParticles_le`,
  `existsUnique_particleObjective_minimizer`, `particleProMinimizer_exchangeable`,
  `particleMarginal_particleProGibbs_eq`, `particleProPosterior_eq_particleMarginal`:
  permutation symmetrization $Q_m^{\mathrm{sym}}$, variational uniqueness proof of exchangeability,
  and equality of all coordinate marginals $Q_{n,m}^{(i)} = Q_{n,m}^{(j)} = \overline{Q}_{n,m}$.
* `particleObjective_sub_eq_klDiv_add_bregman`,
  `integral_bregmanScoreDiv_productPrior_eq_finiteParticleBias`, `particleFreeEnergy_le_bias`,
  `klDiv_particleProGibbs_productPrior_le_bias`: joint $m$-particle free-energy identity,
  free-energy bias bound, and joint KL bound.
* `blockMarginal_productPrior`, `mul_klDiv_blockMarginal_le_of_isExchangeable`,
  `klDiv_blockMarginal_particleProGibbs_le`, `tvDist_blockMarginal_particleProGibbs_le`,
  `klDiv_blockMarginal_particleProGibbs_le_of_two_mul_le`,
  `tvDist_blockMarginal_particleProGibbs_le_of_two_mul_le`,
  `klDiv_blockMarginal_particleProGibbs_le_of_bias_le`,
  `tvDist_blockMarginal_particleProGibbs_le_of_bias_le`,
  `klDiv_blockMarginal_particleProGibbs_le_rate`,
  `tvDist_blockMarginal_particleProGibbs_le_rate`: $k$-particle block-marginal KL and Pinsker TV
  bounds.

## Implementation notes

`MeasureTheory.tvDist` is the $[0, 2]$-normalized total variation norm
$2 \sup_A |\mu(A) - \nu(A)|$, so the $[0, 1]$-normalized probability total variation distance
$d_{\mathrm{TV}}(\mu, \nu) = \sup_A |\mu(A) - \nu(A)|$ in the source equals `tvDist μ ν / 2`.

## Source correspondence

* `mcmc-pro-v3.tex` (`arXiv:2610.01818v1`):
  Appendix B.1 and Appendix B.4.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2610_01818

section ExchangeableMarginals

variable {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]

private lemma measure_finset_sum_apply' {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (μ : ι → Measure Ω) (A : Set Ω) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma integrable_and_integral_finset_sum_measure {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) {μ : ι → Measure Ω} {f : Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) ∧
      (∫ ω, f ω ∂(∑ i ∈ s, μ i)) = ∑ i ∈ s, ∫ ω, f ω ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨hfa.add_measure hs_int, by rw [integral_add_measure hfa hs_int, hs_eq]⟩

private lemma measurable_comp_perm {α : Type*} [MeasurableSpace α] {m : ℕ}
    (σ : Equiv.Perm (Fin m)) :
    Measurable (fun (θ : Fin m → α) (j : Fin m) ↦ θ (σ j)) :=
  Measurable.of_eval fun j ↦ measurable_pi_apply (σ j)

/-- Coordinate permutation measurable equivalence $T_\sigma(\theta_{1:m})_j = \theta_{\sigma(j)}$
on `Fin m → Θ` for $\sigma \in \mathfrak{S}_m$. -/
def coordPermEquiv {m : ℕ} (σ : Equiv.Perm (Fin m)) : (Fin m → Θ) ≃ᵐ (Fin m → Θ) where
  toFun θ j := θ (σ j)
  invFun θ j := θ (σ.symm j)
  left_inv θ := funext fun j ↦ by simp
  right_inv θ := funext fun j ↦ by simp
  measurable_toFun := measurable_comp_perm σ
  measurable_invFun := measurable_comp_perm σ.symm

@[simp]
theorem coordPermEquiv_apply {m : ℕ} (σ : Equiv.Perm (Fin m)) (θ : Fin m → Θ) (j : Fin m) :
    coordPermEquiv σ θ j = θ (σ j) := by
  unfold coordPermEquiv; rfl

@[simp]
theorem coordPermEquiv_symm {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (coordPermEquiv (Θ := Θ) σ).symm = coordPermEquiv σ.symm := by
  unfold coordPermEquiv; rfl

/-- Permutation invariance of the $m$-particle empirical measure $\widehat{Q}_m(\theta_{1:m})$. -/
@[simp]
theorem empiricalMeasure_comp_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) (θ : Fin m → Θ) :
    empiricalMeasure (fun j ↦ θ (σ j)) = empiricalMeasure θ := by
  rw [empiricalMeasure_def, empiricalMeasure_def]
  congr 1
  exact Equiv.sum_comp σ (fun j ↦ Measure.dirac (θ j))

/-- Permutation invariance of the $m$-particle empirical predictive loss $\mathsf{L}_{n,m}$. -/
@[simp]
theorem finiteParticleLoss_comp_perm (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {n m : ℕ} (x : Fin n → 𝓧) (σ : Equiv.Perm (Fin m)) (θ : Fin m → Θ) :
    finiteParticleLoss P S x (fun j ↦ θ (σ j)) = finiteParticleLoss P S x θ := by
  rw [finiteParticleLoss_def, finiteParticleLoss_def, empiricalMeasure_comp_perm]

/-- Permutation invariance of the $m$-fold product measure $\pi_0^{\otimes m}$. -/
theorem productPrior_map_perm {m : ℕ} (π₀ : Measure Θ) [SigmaFinite π₀]
    (σ : Equiv.Perm (Fin m)) :
    (productPrior m π₀).map (fun θ j ↦ θ (σ j)) = productPrior m π₀ := by
  rw [productPrior_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hm : Measurable (fun (θ : Fin m → Θ) (j : Fin m) ↦ θ (σ j)) :=
    measurable_comp_perm σ
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun (θ : Fin m → Θ) (j : Fin m) ↦ θ (σ j)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun j ↦ s (σ.symm j)) := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h j ↦ by simpa using h (σ.symm j), fun h j ↦ by simpa using h (σ j)⟩
  rw [hpre, Measure.pi_pi]
  exact σ.symm.prod_comp (fun j ↦ π₀ (s j))

/-- **Permutation invariance of the finite-particle Gibbs measure**: pushing $Q_{n,m}$ forward
along any coordinate
permutation $\sigma \in \mathfrak{S}_m$ leaves $Q_{n,m}$ unchanged. -/
theorem particleProGibbs_map_perm (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    (π₀ : Measure Θ) [SigmaFinite π₀] (lam : ℝ) {n m : ℕ} (x : Fin n → 𝓧)
    (σ : Equiv.Perm (Fin m)) :
    (particleProGibbs (m := m) P S π₀ lam x).map (fun θ j ↦ θ (σ j)) =
      particleProGibbs (m := m) P S π₀ lam x := by
  let eσ := coordPermEquiv (Θ := Θ) σ
  let c : (Fin m → Θ) → ℝ := fun θ ↦ (m : ℝ) * lam * finiteParticleLoss P S x θ
  have hmap_eq : (particleProGibbs (m := m) P S π₀ lam x).map (fun θ j ↦ θ (σ j)) =
      (particleProGibbs (m := m) P S π₀ lam x).map eσ := rfl
  rw [hmap_eq, particleProGibbs_def, gibbsPosterior_def, weightedGibbsPosterior_def,
    MeasurableEquiv.map_withDensity]
  have hprior : (productPrior m π₀).map eσ = productPrior m π₀ :=
    productPrior_map_perm π₀ σ
  rw [hprior]
  congr 1
  ext θ
  simp only [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, one_mul]
  have heσ_symm : eσ.symm θ = fun j ↦ θ (σ.symm j) := by
    ext j
    dsimp [eσ]
    rw [coordPermEquiv_symm, coordPermEquiv_apply]
  rw [heσ_symm, finiteParticleLoss_comp_perm]

/-- **Exchangeability of $Q_{n,m}$**: the coordinate
process `id : (Fin m → Θ) → Fin m → Θ` is exchangeable under `particleProGibbs` in the sense of
`ProbabilityTheory.IsExchangeable`. -/
theorem isExchangeable_particleProGibbs (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    (π₀ : Measure Θ) [SigmaFinite π₀] (lam : ℝ) {n m : ℕ} (x : Fin n → 𝓧) :
    ProbabilityTheory.IsExchangeable (id : (Fin m → Θ) → Fin m → Θ)
      (particleProGibbs (m := m) P S π₀ lam x) := by
  intro σ
  simpa [Measure.map_id] using particleProGibbs_map_perm P S π₀ lam x σ

/-- Permutation symmetrization $Q_m^{\mathrm{sym}} = \frac{1}{m!}\sum_{\sigma \in \mathfrak{S}_m}
(T_\sigma)_\# Q_m$ of a joint measure $Q_m$ on `Fin m → Θ` (`mcmc-pro-v3.tex:1124`). -/
noncomputable def symmetrizeParticles {m : ℕ} (Qm : Measure (Fin m → Θ)) :
    Measure (Fin m → Θ) :=
  ((Fintype.card (Equiv.Perm (Fin m)) : ℝ≥0∞)⁻¹) •
    ∑ σ : Equiv.Perm (Fin m), Qm.map (fun θ j ↦ θ (σ j))

/-- Unfolding definition of `symmetrizeParticles`. -/
theorem symmetrizeParticles_def {m : ℕ} (Qm : Measure (Fin m → Θ)) :
    symmetrizeParticles Qm =
      ((Fintype.card (Equiv.Perm (Fin m)) : ℝ≥0∞)⁻¹) •
        ∑ σ : Equiv.Perm (Fin m), Qm.map (fun θ j ↦ θ (σ j)) := by
  unfold symmetrizeParticles; rfl

/-- Symmetrizing a probability measure yields a probability measure. -/
instance instIsProbabilityMeasureSymmetrizeParticles {m : ℕ}
    (Qm : Measure (Fin m → Θ)) [IsProbabilityMeasure Qm] :
    IsProbabilityMeasure (symmetrizeParticles Qm) where
  measure_univ := by
    have hcard_pos : 0 < Fintype.card (Equiv.Perm (Fin m)) := Fintype.card_pos
    have hcard0 : (Fintype.card (Equiv.Perm (Fin m)) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr hcard_pos.ne'
    have hcard_top : (Fintype.card (Equiv.Perm (Fin m)) : ℝ≥0∞) ≠ ∞ :=
      ENNReal.natCast_ne_top _
    rw [symmetrizeParticles_def, smul_apply, measure_finset_sum_apply']
    have hmap_univ : ∀ σ : Equiv.Perm (Fin m),
        (Qm.map (fun θ j ↦ θ (σ j))) Set.univ = 1 := fun σ ↦ by
      rw [Measure.map_apply (measurable_comp_perm (α := Θ) σ) MeasurableSet.univ]
      simp
    simp only [hmap_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul,
      ENNReal.inv_mul_cancel hcard0 hcard_top]

/-- The symmetrized measure $Q_m^{\mathrm{sym}}$ is invariant under every coordinate permutation. -/
theorem symmetrizeParticles_map_perm {m : ℕ} (Qm : Measure (Fin m → Θ))
    (τ : Equiv.Perm (Fin m)) :
    (symmetrizeParticles Qm).map (fun θ j ↦ θ (τ j)) = symmetrizeParticles Qm := by
  have hτ : Measurable (fun (θ : Fin m → Θ) (j : Fin m) ↦ θ (τ j)) :=
    measurable_comp_perm (α := Θ) τ
  ext s hs
  rw [Measure.map_apply hτ hs, symmetrizeParticles_def, smul_apply, measure_finset_sum_apply',
    smul_apply, measure_finset_sum_apply']
  congr 1
  have hcomp : ∀ σ : Equiv.Perm (Fin m),
      (Qm.map (fun θ j ↦ θ (σ j))) ((fun θ j ↦ θ (τ j)) ⁻¹' s) =
        (Qm.map (fun θ j ↦ θ ((σ * τ) j))) s := fun σ ↦ by
    have hσ : Measurable (fun (θ : Fin m → Θ) (j : Fin m) ↦ θ (σ j)) :=
      measurable_comp_perm (α := Θ) σ
    rw [← Measure.map_apply hτ hs, Measure.map_map hτ hσ]
    rfl
  simp_rw [hcomp]
  exact Equiv.sum_comp (Equiv.mulRight τ) (fun σ : Equiv.Perm (Fin m) ↦
    (Qm.map (fun θ j ↦ θ (σ j))) s)

/-- The coordinate process `id` is exchangeable under `symmetrizeParticles Qm`. -/
theorem isExchangeable_symmetrizeParticles {m : ℕ} (Qm : Measure (Fin m → Θ)) :
    ProbabilityTheory.IsExchangeable (id : (Fin m → Θ) → Fin m → Θ)
      (symmetrizeParticles Qm) := by
  intro σ
  simpa [Measure.map_id] using symmetrizeParticles_map_perm Qm σ

/-- Symmetrization preserves integrability and expectation of `finiteParticleLoss`
(`mcmc-pro-v3.tex:1130-1132`). -/
theorem integral_finiteParticleLoss_symmetrizeParticles (P : Kernel Θ 𝓧)
    (S : Measure 𝓧 → 𝓧 → ℝ) {n m : ℕ} (x : Fin n → 𝓧)
    {Qm : Measure (Fin m → Θ)} (hL_int : Integrable (finiteParticleLoss P S x) Qm) :
    Integrable (finiteParticleLoss P S x) (symmetrizeParticles Qm) ∧
      (∫ θ, finiteParticleLoss P S x θ ∂symmetrizeParticles Qm) =
        ∫ θ, finiteParticleLoss P S x θ ∂Qm := by
  have hcard_pos : 0 < Fintype.card (Equiv.Perm (Fin m)) := Fintype.card_pos
  have hinv_ne_zero : ((Fintype.card (Equiv.Perm (Fin m)) : ℝ≥0∞)⁻¹) ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hinv_ne_top : ((Fintype.card (Equiv.Perm (Fin m)) : ℝ≥0∞)⁻¹) ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hcard_pos.ne')
  have hmap_int : ∀ σ : Equiv.Perm (Fin m),
      Integrable (finiteParticleLoss P S x) (Qm.map (fun θ j ↦ θ (σ j))) := fun σ ↦ by
    change Integrable (finiteParticleLoss P S x) (Qm.map (coordPermEquiv σ))
    rw [integrable_map_equiv]
    simpa [Function.comp_def, coordPermEquiv] using hL_int
  have hmap_eq : ∀ σ : Equiv.Perm (Fin m),
      (∫ θ, finiteParticleLoss P S x θ ∂Qm.map (fun θ j ↦ θ (σ j))) =
        ∫ θ, finiteParticleLoss P S x θ ∂Qm := fun σ ↦ by
    change (∫ θ, finiteParticleLoss P S x θ ∂Qm.map (coordPermEquiv σ)) = _
    rw [integral_map_equiv]
    simp [coordPermEquiv]
  obtain ⟨hsum_int, hsum_val⟩ := integrable_and_integral_finset_sum_measure
    (Finset.univ : Finset (Equiv.Perm (Fin m))) (fun σ _ ↦ hmap_int σ)
  rw [symmetrizeParticles_def]
  refine ⟨(integrable_smul_measure hinv_ne_zero hinv_ne_top).mpr hsum_int, ?_⟩
  have hcard_real : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hcard_pos.ne'
  rw [integral_smul_measure, hsum_val, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp only [hmap_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul,
    inv_mul_cancel_left₀ hcard_real]

private lemma klDiv_map_perm_productPrior {m : ℕ}
    (Qm : Measure (Fin m → Θ)) [IsProbabilityMeasure Qm]
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀] (σ : Equiv.Perm (Fin m)) :
    klDiv (Qm.map (fun θ j ↦ θ (σ j))) (productPrior m π₀) =
      klDiv Qm (productPrior m π₀) := by
  have hle : ∀ (μ : Measure (Fin m → Θ)) [IsProbabilityMeasure μ] (τ : Equiv.Perm (Fin m)),
      klDiv (μ.map (fun θ j ↦ θ (τ j))) (productPrior m π₀) ≤
        klDiv μ (productPrior m π₀) := fun μ _ τ ↦ by
    nth_rw 1 [← productPrior_map_perm π₀ τ]
    exact klDiv_map_le μ (productPrior m π₀) (measurable_comp_perm (α := Θ) τ)
  let Qm' := Qm.map (fun θ j ↦ θ (σ j))
  have hQm'_prob : IsProbabilityMeasure Qm' :=
    (Measure.isProbabilityMeasure_map_iff (measurable_comp_perm (α := Θ) σ).aemeasurable).mpr
      inferInstance
  refine le_antisymm (hle Qm σ) ?_
  have hback := hle Qm' σ.symm
  have hmap_back : Qm'.map (fun θ j ↦ θ (σ.symm j)) = Qm := by
    dsimp [Qm']
    rw [Measure.map_map (measurable_comp_perm (α := Θ) σ.symm) (measurable_comp_perm (α := Θ) σ)]
    have hid : ((fun (θ : Fin m → Θ) j ↦ θ (σ.symm j)) ∘ fun θ j ↦ θ (σ j)) = id := by
      ext θ j; simp
    rw [hid, Measure.map_id]
  rwa [hmap_back] at hback

/-- Symmetrization does not increase relative entropy against $\pi_0^{\otimes m}$
(`mcmc-pro-v3.tex:1136-1140`). -/
theorem klDiv_symmetrizeParticles_le {m : ℕ}
    (Qm : Measure (Fin m → Θ)) [IsProbabilityMeasure Qm]
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀] :
    klDiv (symmetrizeParticles Qm) (productPrior m π₀) ≤
      klDiv Qm (productPrior m π₀) := by
  let N := Fintype.card (Equiv.Perm (Fin m))
  have hN_pos : 0 < N := Fintype.card_pos
  have hN_nn0 : (N : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hNtop : (N : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top N
  have hw_sum : ∑ _ : Equiv.Perm (Fin m), (N : ℝ≥0)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hN_nn0]
  have hmap_prob : ∀ σ : Equiv.Perm (Fin m),
      IsProbabilityMeasure (Qm.map (fun θ j ↦ θ (σ j))) :=
    fun σ ↦ (Measure.isProbabilityMeasure_map_iff
      (measurable_comp_perm (α := Θ) σ).aemeasurable).mpr inferInstance
  have hsym_eq : symmetrizeParticles Qm =
      ∑ σ : Equiv.Perm (Fin m), ((N : ℝ≥0)⁻¹ : ℝ≥0) • Qm.map (fun θ j ↦ θ (σ j)) := by
    ext s hs
    simp [symmetrizeParticles_def, N, ENNReal.smul_def, ENNReal.coe_inv hN_nn0, Finset.mul_sum]
  have hprior_eq : productPrior m π₀ =
      ∑ _ : Equiv.Perm (Fin m), ((N : ℝ≥0)⁻¹ : ℝ≥0) • productPrior m π₀ := by
    ext s hs
    simp [ENNReal.smul_def, ENNReal.coe_inv hN_nn0, ← mul_assoc,
      ENNReal.mul_inv_cancel hN0 hNtop, N]
  have hconv := klDiv_finset_sum_le (s := (Finset.univ : Finset (Equiv.Perm (Fin m)))) hw_sum
    (μ := fun σ ↦ Qm.map (fun θ j ↦ θ (σ j))) (ν := fun _ ↦ productPrior m π₀)
  rw [← hsym_eq, ← hprior_eq] at hconv
  refine hconv.trans_eq ?_
  simp only [klDiv_map_perm_productPrior Qm π₀, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ENNReal.coe_inv hN_nn0, ENNReal.coe_natCast]
  change (N : ℝ≥0∞) * ((N : ℝ≥0∞)⁻¹ * klDiv Qm (productPrior m π₀)) = _
  rw [← mul_assoc, ENNReal.mul_inv_cancel hN0 hNtop, one_mul]

/-- Symmetrization does not increase `particleObjective` (`mcmc-pro-v3.tex:1142`). -/
theorem particleObjective_symmetrizeParticles_le (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀] {lam_n : ℝ} (hlam : 0 < lam_n)
    {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧)
    (Qm : Measure (Fin m → Θ)) [IsProbabilityMeasure Qm]
    (hkl : klDiv Qm (productPrior m π₀) ≠ ∞)
    (hL_int : Integrable (finiteParticleLoss P S x) Qm) :
    klDiv (symmetrizeParticles Qm) (productPrior m π₀) ≠ ∞ ∧
      particleObjective P S π₀ lam_n x (symmetrizeParticles Qm) ≤
        particleObjective P S π₀ lam_n x Qm := by
  have hmlam : 0 < (m : ℝ) * lam_n := mul_pos (Nat.cast_pos.mpr hm) hlam
  have hkl_le := klDiv_symmetrizeParticles_le Qm π₀
  have hkl_ne : klDiv (symmetrizeParticles Qm) (productPrior m π₀) ≠ ∞ :=
    ne_top_of_le_ne_top hkl hkl_le
  refine ⟨hkl_ne, ?_⟩
  rw [particleObjective_def, particleObjective_def,
    (integral_finiteParticleLoss_symmetrizeParticles P S x hL_int).2]
  exact add_le_add_right
    (div_le_div_of_nonneg_right (ENNReal.toReal_mono hkl hkl_le) hmlam.le) _

/-- Any exchangeable measure on `Fin m → Θ` has identical one-particle marginals across all
coordinates $i, j \in \{1, \ldots, m\}$. -/
theorem particleMarginal_eq_of_isExchangeable {m : ℕ} {Qm : Measure (Fin m → Θ)}
    (hexch : ProbabilityTheory.IsExchangeable (id : (Fin m → Θ) → Fin m → Θ) Qm)
    (i j : Fin m) :
    particleMarginal Qm i = particleMarginal Qm j := by
  have hswap : Qm.map (fun θ k ↦ θ (Equiv.swap i j k)) = Qm := by
    simpa [Measure.map_id] using hexch (Equiv.swap i j)
  rw [particleMarginal_def, particleMarginal_def]
  nth_rw 1 [← hswap]
  rw [Measure.map_map (measurable_pi_apply i) (measurable_comp_perm (α := Θ) (Equiv.swap i j))]
  have hcomp : ((fun θ : Fin m → Θ ↦ θ i) ∘ fun θ k ↦ θ (Equiv.swap i j k)) =
      fun θ : Fin m → Θ ↦ θ j := by
    ext θ; simp [Equiv.swap_apply_left]
  rw [hcomp]

/-- **Variational symmetrization proof of Lemma B.1** (`\label{lemma:exchangeable-marginals}`,
`mcmc-pro-v3.tex:1143-1146`): any unique minimizer $Q_m$ of `particleObjective` over
competitor probability measures with finite KL to $\pi_0^{\otimes m}$ and integrable loss
coincides with its symmetrization $Q_m^{\mathrm{sym}}$, is exchangeable, and has identical
coordinate marginals $Q_m^{(i)} = Q_m^{(j)}$. -/
theorem particleProMinimizer_exchangeable (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀] {lam_n : ℝ} (hlam : 0 < lam_n)
    {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧)
    {Qm : Measure (Fin m → Θ)} [IsProbabilityMeasure Qm]
    (hkl : klDiv Qm (productPrior m π₀) ≠ ∞)
    (hL_int : Integrable (finiteParticleLoss P S x) Qm)
    (huniq : ∀ Q' : Measure (Fin m → Θ), IsProbabilityMeasure Q' →
      klDiv Q' (productPrior m π₀) ≠ ∞ →
      Integrable (finiteParticleLoss P S x) Q' →
      particleObjective P S π₀ lam_n x Q' ≤ particleObjective P S π₀ lam_n x Qm →
      Q' = Qm) :
    Qm = symmetrizeParticles Qm ∧
      ProbabilityTheory.IsExchangeable (id : (Fin m → Θ) → Fin m → Θ) Qm ∧
      ∀ i j : Fin m, particleMarginal Qm i = particleMarginal Qm j := by
  obtain ⟨hkl_sym, hobj_sym⟩ :=
    particleObjective_symmetrizeParticles_le P S π₀ hlam hm x Qm hkl hL_int
  have hint_sym := (integral_finiteParticleLoss_symmetrizeParticles P S x hL_int).1
  have heq : symmetrizeParticles Qm = Qm :=
    huniq (symmetrizeParticles Qm) inferInstance hkl_sym hint_sym hobj_sym
  have hexch : ProbabilityTheory.IsExchangeable (id : (Fin m → Θ) → Fin m → Θ) Qm :=
    heq ▸ isExchangeable_symmetrizeParticles Qm
  exact ⟨heq.symm, hexch, particleMarginal_eq_of_isExchangeable hexch⟩

/-- Existence and uniqueness of `particleProGibbs` as the variational minimizer of
`particleObjective` over $\{Q' \in \mathcal{P}(\Theta^m) : d_{\mathrm{KL}}(Q'; \pi_0^{\otimes m})
< \infty \wedge \mathsf{L}_{n,m} \in L^1(Q')\}$. -/
theorem existsUnique_particleObjective_minimizer (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀] {lam_n : ℝ} (hlam : 0 < lam_n)
    {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧)
    (hL_meas : AEMeasurable (finiteParticleLoss (m := m) P S x) (productPrior m π₀))
    (hL_bdd : ∃ M : ℝ, ∀ᵐ θ ∂productPrior m π₀, M ≤ finiteParticleLoss P S x θ) :
    ∃! Qm : Measure (Fin m → Θ), IsProbabilityMeasure Qm ∧
      klDiv Qm (productPrior m π₀) ≠ ∞ ∧
      Integrable (finiteParticleLoss P S x) Qm ∧
      ∀ Q' : Measure (Fin m → Θ), IsProbabilityMeasure Q' →
        klDiv Q' (productPrior m π₀) ≠ ∞ →
        Integrable (finiteParticleLoss P S x) Q' →
        particleObjective P S π₀ lam_n x Qm ≤ particleObjective P S π₀ lam_n x Q' := by
  have hmlam : 0 < (m : ℝ) * lam_n := mul_pos (Nat.cast_pos.mpr hm) hlam
  let c : (Fin m → Θ) → ℝ := fun θ ↦ (m : ℝ) * lam_n * finiteParticleLoss P S x θ
  have hc : AEMeasurable c (productPrior m π₀) := hL_meas.const_mul ((m : ℝ) * lam_n)
  have hbdd : ∃ M' : ℝ, ∀ᵐ θ ∂productPrior m π₀, M' ≤ c θ := by
    obtain ⟨M, hM⟩ := hL_bdd
    exact ⟨(m : ℝ) * lam_n * M, hM.mono fun _ h ↦ mul_le_mul_of_nonneg_left h hmlam.le⟩
  let Qnm := particleProGibbs (m := m) P S π₀ lam_n x
  have hQnm_prob : IsProbabilityMeasure Qnm :=
    isProbabilityMeasure_particleProGibbs P S hlam hm x hL_meas hL_bdd
  have hQnm_kl : klDiv Qnm (productPrior m π₀) ≠ ∞ :=
    klDiv_particleProGibbs_ne_top P S hlam hm x hL_meas hL_bdd
  have hQnm_int : Integrable (finiteParticleLoss P S x) Qnm := by
    have hc_self : Integrable c Qnm := by
      rw [show Qnm = gibbsPosterior (productPrior m π₀) c from particleProGibbs_def _ _ _ _ _]
      exact integrable_self_gibbsPosterior_of_bddBelow hc hbdd
    exact (hc_self.const_mul ((m : ℝ) * lam_n)⁻¹).congr
      (ae_of_all _ fun θ ↦ by dsimp [c]; field_simp [hmlam.ne'])
  refine ⟨Qnm, ⟨hQnm_prob, hQnm_kl, hQnm_int, fun Q' hQ' hkl' hint' ↦ ?_⟩, ?_⟩
  · let _ := hQ'
    exact particleObjective_particleProGibbs_le P S hlam hm x hL_meas hL_bdd Q' hkl' hint'
  · rintro Qm ⟨hQm_prob, hQm_kl, hQm_int, hQm_min⟩
    let _ := hQm_prob
    have hle1 := hQm_min Qnm hQnm_prob hQnm_kl hQnm_int
    have hle2 :=
      particleObjective_particleProGibbs_le P S hlam hm x hL_meas hL_bdd Qm hQm_kl hQm_int
    have hobj_eq : particleObjective P S π₀ lam_n x Qm =
        particleObjective P S π₀ lam_n x Qnm := le_antisymm hle1 hle2
    rw [particleObjective_def, particleObjective_def] at hobj_eq
    have hatt := toReal_klDiv_gibbsPosterior_add_integral hc hbdd
    rw [← particleProGibbs_def P S π₀ lam_n x] at hatt
    have hint_c_Qm : ∫ θ, c θ ∂Qm =
        ((m : ℝ) * lam_n) * ∫ θ, finiteParticleLoss P S x θ ∂Qm :=
      integral_const_mul ((m : ℝ) * lam_n) _
    have hint_c_Qnm : ∫ θ, c θ ∂Qnm =
        ((m : ℝ) * lam_n) * ∫ θ, finiteParticleLoss P S x θ ∂Qnm :=
      integral_const_mul ((m : ℝ) * lam_n) _
    have hmul_eq : (klDiv Qm (productPrior m π₀)).toReal + ∫ θ, c θ ∂Qm =
        -Real.log (gibbsPartition (productPrior m π₀) c) := by
      have hscale := congrArg (((m : ℝ) * lam_n) * ·) hobj_eq
      simp only [mul_add, mul_div_cancel₀ _ hmlam.ne'] at hscale
      linarith
    rw [show Qnm = gibbsPosterior (productPrior m π₀) c from particleProGibbs_def _ _ _ _ _]
    exact (toReal_klDiv_add_integral_eq_neg_log_gibbsPartition_iff hc hbdd
      (hQm_int.const_mul ((m : ℝ) * lam_n)) hQm_kl).mp hmul_eq

/-- **Equality of coordinate marginals of $Q_{n,m}$**:
for all $i, j \in \{1, \ldots, m\}$, $Q_{n,m}^{(i)} = Q_{n,m}^{(j)}$. -/
theorem particleMarginal_particleProGibbs_eq (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    (π₀ : Measure Θ) [SigmaFinite π₀] (lam : ℝ) {n m : ℕ} (x : Fin n → 𝓧)
    (i j : Fin m) :
    particleMarginal (particleProGibbs (m := m) P S π₀ lam x) i =
      particleMarginal (particleProGibbs (m := m) P S π₀ lam x) j :=
  particleMarginal_eq_of_isExchangeable (isExchangeable_particleProGibbs P S π₀ lam x) i j

/-- **Identification of the particle PrO posterior with every coordinate marginal**:
for every $j : \mathrm{Fin}\ m$, $\overline{Q}_{n,m} = Q_{n,m}^{(j)}$. -/
theorem particleProPosterior_eq_particleMarginal (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    (π₀ : Measure Θ) [SigmaFinite π₀] (lam : ℝ) {n m : ℕ} (x : Fin n → 𝓧)
    (j : Fin m) :
    particleProPosterior P S π₀ lam m x =
      particleMarginal (particleProGibbs (m := m) P S π₀ lam x) j := by
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr j.pos.ne'
  have hmtop : (m : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top m
  ext s hs
  rw [particleProPosterior_def, meanParticleMarginal_def, smul_apply, measure_finset_sum_apply']
  have heq : ∀ i : Fin m,
      particleMarginal (particleProGibbs (m := m) P S π₀ lam x) i s =
        particleMarginal (particleProGibbs (m := m) P S π₀ lam x) j s :=
    fun i ↦ by rw [particleMarginal_particleProGibbs_eq P S π₀ lam x i j]
  simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel hm0 hmtop, one_mul]

end ExchangeableMarginals

section ParticleFreeEnergyDecomposition

variable {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]

private lemma integrable_and_integral_empiricalMeasure_of_measurable {α : Type*}
    [MeasurableSpace α] {m : ℕ} (hm : 0 < m) (θ : Fin m → α) {f : α → ℝ} (hf : Measurable f) :
    Integrable f (empiricalMeasure θ) ∧
      (∫ w, f w ∂empiricalMeasure θ) = (m : ℝ)⁻¹ * ∑ j : Fin m, f (θ j) := by
  have hsum : ∀ s : Finset (Fin m), Integrable f (∑ j ∈ s, Measure.dirac (θ j)) ∧
      (∫ w, f w ∂(∑ j ∈ s, Measure.dirac (θ j))) = ∑ j ∈ s, f (θ j) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [integrable_zero_measure]
    | @insert k t hk ih =>
      have hk_int : Integrable f (Measure.dirac (θ k)) :=
        ⟨hf.aestronglyMeasurable, by simp [hasFiniteIntegral_def, lintegral_dirac' _ hf.eNorm]⟩
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      exact ⟨hk_int.add_measure ih.1, by
        rw [integral_add_measure hk_int ih.1, integral_dirac' f (θ k) hf.stronglyMeasurable, ih.2]⟩
  obtain ⟨hint, heq⟩ := hsum Finset.univ
  rw [empiricalMeasure_def]
  refine ⟨hint.smul_measure (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hm.ne')), ?_⟩
  rw [integral_smul_measure, heq, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

private lemma ae_productPrior_not_mem_of_measure_zero {α : Type*} [MeasurableSpace α]
    {π₀ : Measure α} [IsProbabilityMeasure π₀] {m : ℕ} {N : Set α}
    (hN_meas : MeasurableSet N) (hN_zero : π₀ N = 0) :
    ∀ᵐ θ ∂productPrior m π₀, ∀ j : Fin m, θ j ∉ N := by
  rw [eventually_all]
  intro j
  rw [ae_iff]
  have hpre : {θ : Fin m → α | ¬ θ j ∉ N} = (fun θ : Fin m → α ↦ θ j) ⁻¹' N := by
    ext θ; simp
  rw [hpre, productPrior_def,
    (measurePreserving_eval (fun _ : Fin m ↦ π₀) j).measure_preimage hN_meas.nullMeasurableSet]
  exact hN_zero

private lemma ae_integral_empiricalMeasure_eq {α : Type*} [MeasurableSpace α]
    {π₀ : Measure α} [IsProbabilityMeasure π₀] {m : ℕ} (hm : 0 < m)
    {g : α → ℝ} (hg : AEMeasurable g π₀) :
    ∀ᵐ θ ∂productPrior m π₀,
      (∫ w, g w ∂empiricalMeasure θ) = (m : ℝ)⁻¹ * ∑ j : Fin m, g (θ j) := by
  let g' : α → ℝ := hg.mk g
  have hg'_meas : Measurable g' := hg.measurable_mk
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hg.ae_eq_mk)
  filter_upwards [ae_productPrior_not_mem_of_measure_zero (m := m) hN_meas hN_zero] with θ hθ
  have hemp_N : empiricalMeasure θ N = 0 := by
    rw [empiricalMeasure_apply θ hN_meas]
    have hsum0 : ∑ j : Fin m, N.indicator (1 : α → ℝ≥0∞) (θ j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (hθ j) _
    rw [hsum0, mul_zero]
  have hae_emp : g =ᵐ[empiricalMeasure θ] g' :=
    ae_iff.mpr (measure_mono_null hN_sub hemp_N)
  rw [integral_congr_ae hae_emp,
    (integrable_and_integral_empiricalMeasure_of_measurable hm θ hg'_meas).2]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_contra hne
  exact hθ j (hN_sub fun h ↦ hne h.symm)

private lemma productPrior_gibbsPosterior_eq_of_measurable {α : Type*} [MeasurableSpace α]
    (π₀ : Measure α) [IsProbabilityMeasure π₀] {c : α → ℝ} (hc : Measurable c)
    (hbdd : ∃ M : ℝ, ∀ x, M ≤ c x) (m : ℕ) :
    productPrior m (gibbsPosterior π₀ c) =
      gibbsPosterior (productPrior m π₀) (fun θ : Fin m → α ↦ ∑ j : Fin m, c (θ j)) := by
  obtain ⟨M, hM⟩ := hbdd
  have hZ_pos : 0 < gibbsPartition π₀ c :=
    gibbsPartition_pos_of_bddBelow hc.aemeasurable ⟨M, ae_of_all _ hM⟩
  let _ : IsProbabilityMeasure (gibbsPosterior π₀ c) :=
    isProbabilityMeasure_gibbsPosterior_of_bddBelow hc.aemeasurable ⟨M, ae_of_all _ hM⟩
  let C₁ : (Fin m → α) → ℝ := fun θ ↦ ∑ j : Fin m, c (θ j)
  have hpart : gibbsPartition (productPrior m π₀) C₁ = (gibbsPartition π₀ c) ^ m := by
    rw [gibbsPartition_eq_integral, productPrior_def]
    have hexp : (fun θ : Fin m → α ↦ Real.exp (-C₁ θ)) =
        fun θ ↦ ∏ j : Fin m, Real.exp (-c (θ j)) := by
      ext θ; simp [C₁, ← Finset.sum_neg_distrib, Real.exp_sum]
    rw [hexp, integral_fintype_prod_eq_prod (f := fun (_ : Fin m) (x : α) ↦ Real.exp (-c x))]
    simp [gibbsPartition_eq_integral, Finset.prod_const]
  rw [productPrior_def]
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [gibbsPosterior_apply _ _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  let g : Fin m → α → ℝ≥0∞ := fun j x ↦
    (s j).indicator (fun y ↦ ENNReal.ofReal (gibbsDensity π₀ c y)) x
  have hind : (univ.pi s).indicator
      (fun θ : Fin m → α ↦ ENNReal.ofReal (gibbsDensity (productPrior m π₀) C₁ θ)) =
      fun θ ↦ ∏ j : Fin m, g j (θ j) := by
    classical
    ext θ
    by_cases hmem : θ ∈ univ.pi s
    · rw [indicator_of_mem hmem, gibbsDensity_apply, hpart]
      have hprod_real : ((gibbsPartition π₀ c) ^ m)⁻¹ * Real.exp (-C₁ θ) =
          ∏ j : Fin m, gibbsDensity π₀ c (θ j) := by
        simp only [C₁, gibbsDensity_apply, ← Finset.sum_neg_distrib, Real.exp_sum,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
      have hd_nn : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ gibbsDensity π₀ c (θ j) :=
        fun j _ ↦ by rw [gibbsDensity_apply]; positivity
      rw [hprod_real, ENNReal.ofReal_prod_of_nonneg hd_nn]
      exact Finset.prod_congr rfl fun j _ ↦
        (indicator_of_mem (hmem j (mem_univ j))
          (fun y ↦ ENNReal.ofReal (gibbsDensity π₀ c y))).symm
    · rw [indicator_of_notMem hmem]
      simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hmem
      obtain ⟨j₀, hj₀⟩ := hmem
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (indicator_of_notMem hj₀ _)).symm
  rw [hind, productPrior_def, TauCeti.lintegral_fintype_prod_eq_prod (f := g) _ fun j ↦
    (ENNReal.measurable_ofReal.comp (measurable_gibbsDensity π₀ hc)).indicator (hs j)]
  exact Finset.prod_congr rfl fun j _ ↦ by
    dsimp [g]; rw [lintegral_indicator (hs j), ← gibbsPosterior_apply π₀ c (hs j)]

private lemma productPrior_gibbsPosterior_eq {α : Type*} [MeasurableSpace α]
    (π₀ : Measure α) [IsProbabilityMeasure π₀] {c : α → ℝ}
    (hc : AEMeasurable c π₀) (hbdd : ∃ M : ℝ, ∀ᵐ x ∂π₀, M ≤ c x) (m : ℕ) :
    (AEMeasurable (fun θ : Fin m → α ↦ ∑ j : Fin m, c (θ j)) (productPrior m π₀) ∧
      ∃ M' : ℝ, ∀ᵐ θ ∂productPrior m π₀, M' ≤ ∑ j : Fin m, c (θ j)) ∧
      productPrior m (gibbsPosterior π₀ c) =
        gibbsPosterior (productPrior m π₀) (fun θ : Fin m → α ↦ ∑ j : Fin m, c (θ j)) := by
  obtain ⟨M, hM⟩ := hbdd
  let c' : α → ℝ := fun x ↦ max M (hc.mk c x)
  have hc'_meas : Measurable c' := measurable_const.max hc.measurable_mk
  have hc'_bdd : ∀ x : α, M ≤ c' x := fun x ↦ le_max_left M _
  have hc_ae : c =ᵐ[π₀] c' := by
    filter_upwards [hc.ae_eq_mk, hM] with x hx_mk hx_M
    have hM_mk : M ≤ hc.mk c x := hx_mk ▸ hx_M
    simp only [c', max_eq_right hM_mk, hx_mk]
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hc_ae)
  have hprod_ae : ∀ᵐ θ ∂productPrior m π₀, ∀ j : Fin m, c (θ j) = c' (θ j) := by
    filter_upwards [ae_productPrior_not_mem_of_measure_zero (m := m) hN_meas hN_zero] with θ hθ j
    by_contra hne
    exact hθ j (hN_sub hne)
  let C₁ : (Fin m → α) → ℝ := fun θ ↦ ∑ j : Fin m, c (θ j)
  let C₁' : (Fin m → α) → ℝ := fun θ ↦ ∑ j : Fin m, c' (θ j)
  have hC₁'_meas : Measurable C₁' :=
    Finset.measurable_sum Finset.univ fun j _ ↦ hc'_meas.comp (measurable_pi_apply j)
  have hC₁_ae : C₁ =ᵐ[productPrior m π₀] C₁' :=
    hprod_ae.mono fun θ hθ ↦ Finset.sum_congr rfl fun j _ ↦ hθ j
  have hC₁_meas : AEMeasurable C₁ (productPrior m π₀) := hC₁'_meas.aemeasurable.congr hC₁_ae.symm
  have hC₁_bdd : ∃ M' : ℝ, ∀ᵐ θ ∂productPrior m π₀, M' ≤ C₁ θ := by
    refine ⟨(m : ℝ) * M, hC₁_ae.mono fun θ hθ ↦ ?_⟩
    rw [hθ]
    calc (m : ℝ) * M = ∑ _ : Fin m, M := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j : Fin m, c' (θ j) := Finset.sum_le_sum fun j _ ↦ hc'_bdd (θ j)
  refine ⟨⟨hC₁_meas, hC₁_bdd⟩, ?_⟩
  have hpart1 : gibbsPartition π₀ c = gibbsPartition π₀ c' := by
    rw [gibbsPartition_eq_integral, gibbsPartition_eq_integral]
    exact integral_congr_ae (hc_ae.mono fun _ hx ↦ by dsimp only; rw [hx])
  have hgibbs1 : gibbsPosterior π₀ c = gibbsPosterior π₀ c' := by
    rw [gibbsPosterior_def, gibbsPosterior_def, weightedGibbsPosterior_def,
      weightedGibbsPosterior_def]
    refine withDensity_congr_ae (hc_ae.mono fun x hx ↦ ?_)
    simp only [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, one_mul,
      ← gibbsPartition_def, hpart1, hx]
  have hpartm : gibbsPartition (productPrior m π₀) C₁ =
      gibbsPartition (productPrior m π₀) C₁' := by
    rw [gibbsPartition_eq_integral, gibbsPartition_eq_integral]
    exact integral_congr_ae (hC₁_ae.mono fun _ hθ ↦ by dsimp only; rw [hθ])
  have hgibbsm : gibbsPosterior (productPrior m π₀) C₁ =
      gibbsPosterior (productPrior m π₀) C₁' := by
    rw [gibbsPosterior_def, gibbsPosterior_def, weightedGibbsPosterior_def,
      weightedGibbsPosterior_def]
    refine withDensity_congr_ae (hC₁_ae.mono fun θ hθ ↦ ?_)
    simp only [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, one_mul,
      ← gibbsPartition_def, hpartm, hθ]
  rw [hgibbs1, hgibbsm]
  exact productPrior_gibbsPosterior_eq_of_measurable π₀ hc'_meas ⟨M, hc'_bdd⟩ m

private lemma idealGibbs_props {π₀ Qₙ : Measure Θ} [IsProbabilityMeasure π₀]
    {lam_n : ℝ} (hlam : 0 < lam_n) {gₙ : Θ → ℝ}
    (hg_meas : AEMeasurable gₙ π₀) (hg_bdd : ∃ M : ℝ, ∀ᵐ θ ∂π₀, M ≤ gₙ θ)
    (hQₙ : Qₙ = gibbsPosterior π₀ (fun θ ↦ lam_n * gₙ θ)) :
    IsProbabilityMeasure Qₙ ∧ klDiv Qₙ π₀ ≠ ∞ ∧ Integrable gₙ Qₙ := by
  let c : Θ → ℝ := fun θ ↦ lam_n * gₙ θ
  have hc : AEMeasurable c π₀ := hg_meas.const_mul lam_n
  have hbdd : ∃ M' : ℝ, ∀ᵐ θ ∂π₀, M' ≤ c θ := by
    obtain ⟨M, hM⟩ := hg_bdd
    exact ⟨lam_n * M, hM.mono fun _ h ↦ mul_le_mul_of_nonneg_left h hlam.le⟩
  rw [hQₙ]
  refine ⟨isProbabilityMeasure_gibbsPosterior_of_bddBelow hc hbdd,
    klDiv_gibbsPosterior_self_ne_top hc hbdd, ?_⟩
  exact ((integrable_self_gibbsPosterior_of_bddBelow hc hbdd).const_mul lam_n⁻¹).congr
    (ae_of_all _ fun θ ↦ by dsimp [c]; field_simp [hlam.ne'])

private lemma integrable_and_integral_sum_productPrior {α : Type*} [MeasurableSpace α]
    (Q : Measure α) [IsProbabilityMeasure Q] {m : ℕ} {f : α → ℝ} (hf : Integrable f Q) :
    Integrable (fun θ : Fin m → α ↦ ∑ j : Fin m, f (θ j)) (productPrior m Q) ∧
      (∫ θ : Fin m → α, (∑ j : Fin m, f (θ j)) ∂productPrior m Q) =
        (m : ℝ) * ∫ w, f w ∂Q := by
  have hcoord : ∀ j : Fin m, Integrable (fun θ : Fin m → α ↦ f (θ j)) (productPrior m Q) := by
    intro j
    rw [productPrior_def]
    exact integrable_comp_eval (μ := fun _ : Fin m ↦ Q) (i := j) hf
  have hsum : ∀ s : Finset (Fin m),
      Integrable (fun θ : Fin m → α ↦ ∑ j ∈ s, f (θ j)) (productPrior m Q) ∧
        (∫ θ : Fin m → α, (∑ j ∈ s, f (θ j)) ∂productPrior m Q) =
          ∑ j ∈ s, ∫ θ : Fin m → α, f (θ j) ∂productPrior m Q := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      obtain ⟨hs_int, hs_eq⟩ := ih
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hcoord a).add hs_int, by rw [integral_add (hcoord a) hs_int, hs_eq]⟩
  obtain ⟨hint, heq⟩ := hsum Finset.univ
  refine ⟨hint, ?_⟩
  rw [heq]
  have heval : ∀ j : Fin m, (∫ θ : Fin m → α, f (θ j) ∂productPrior m Q) = ∫ w, f w ∂Q := by
    intro j
    have hmap : (productPrior m Q).map (fun θ : Fin m → α ↦ θ j) = Q :=
      particleMarginal_def (productPrior m Q) j ▸ particleMarginal_productPrior Q j
    have hcomp : ∫ w : α, f w ∂((productPrior m Q).map fun θ ↦ θ j) =
        ∫ θ : Fin m → α, f (θ j) ∂productPrior m Q := by
      refine integral_map (measurable_pi_apply j).aemeasurable ?_
      rw [hmap]
      exact hf.aestronglyMeasurable
    rw [← hcomp, hmap]
  simp [heval, Finset.sum_const, nsmul_eq_mul]

/-- **Joint $m$-particle free-energy decomposition**: under the conditions of
`proObjective_sub_eq_bregman_add_klDiv`, every joint probability measure $Q_m$ on `Fin m → Θ`
with $d_{\mathrm{KL}}(Q_m; \pi_0^{\otimes m}) < \infty$, $\mathsf{L}_{n,m} \in L^1(Q_m)$, and
$\sum_{j=1}^m g_n(\theta_j) \in L^1(Q_m)$ satisfies $d_{\mathrm{KL}}(Q_m; Q_n^{\otimes m}) < \infty$
and
$\mathrm{particleObjective}(Q_m) - \mathrm{proObjective}(Q_n) =
(m \lambda_n)^{-1} d_{\mathrm{KL}}(Q_m; Q_n^{\otimes m}) +
\int \mathcal{B}_n(\widehat{Q}_m(\theta_{1:m}), Q_n)\,\mathrm{d}Q_m(\theta_{1:m})$. -/
theorem particleObjective_sub_eq_klDiv_add_bregman (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {π₀ Qₙ : Measure Θ} [IsProbabilityMeasure π₀]
    {lam_n : ℝ} (hlam : 0 < lam_n) {gₙ : Θ → ℝ} {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧)
    (hg_meas : AEMeasurable gₙ π₀) (hg_bdd : ∃ M : ℝ, ∀ᵐ θ ∂π₀, M ≤ gₙ θ)
    (hQₙ : Qₙ = gibbsPosterior π₀ (fun θ ↦ lam_n * gₙ θ))
    {Qm : Measure (Fin m → Θ)} [IsProbabilityMeasure Qm]
    (hkl : klDiv Qm (productPrior m π₀) ≠ ∞)
    (hL_int : Integrable (finiteParticleLoss P S x) Qm)
    (hg_int : Integrable (fun θ : Fin m → Θ ↦ ∑ j : Fin m, gₙ (θ j)) Qm) :
    klDiv Qm (productPrior m Qₙ) ≠ ∞ ∧
      particleObjective P S π₀ lam_n x Qm - proObjective P S π₀ lam_n x Qₙ =
        (klDiv Qm (productPrior m Qₙ)).toReal / ((m : ℝ) * lam_n) +
          ∫ θ, bregmanScoreDiv P S gₙ x (empiricalMeasure θ) Qₙ ∂Qm := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmlam : 0 < (m : ℝ) * lam_n := mul_pos hm_pos hlam
  obtain ⟨hQn_prob, _, hg_Qn⟩ := idealGibbs_props hlam hg_meas hg_bdd hQₙ
  let _ := hQn_prob
  let c : Θ → ℝ := fun θ ↦ lam_n * gₙ θ
  have hc_meas : AEMeasurable c π₀ := hg_meas.const_mul lam_n
  have hc_bdd : ∃ M' : ℝ, ∀ᵐ θ ∂π₀, M' ≤ c θ := by
    obtain ⟨M, hM⟩ := hg_bdd
    exact ⟨lam_n * M, hM.mono fun _ h ↦ mul_le_mul_of_nonneg_left h hlam.le⟩
  obtain ⟨⟨hC₁_meas, hC₁_bdd⟩, hprod_eq⟩ := productPrior_gibbsPosterior_eq π₀ hc_meas hc_bdd m
  rw [← hQₙ] at hprod_eq
  let C₁ : (Fin m → Θ) → ℝ := fun θ ↦ ∑ j : Fin m, c (θ j)
  have hC₁_eq : C₁ = fun θ : Fin m → Θ ↦ lam_n * ∑ j : Fin m, gₙ (θ j) := by
    ext θ; simp [C₁, c, Finset.mul_sum]
  have hC₁_int_Qm : Integrable C₁ Qm := hC₁_eq ▸ hg_int.const_mul lam_n
  have hne : klDiv Qm (productPrior m Qₙ) ≠ ∞ := by
    rw [hprod_eq]
    exact klDiv_gibbsPosterior_ne_top_of_integrable hC₁_meas hC₁_bdd hC₁_int_Qm hkl
  refine ⟨hne, ?_⟩
  have hid_Qm := toReal_klDiv_add_integral_eq_klDiv_gibbsPosterior_sub_log
    (γ := productPrior m π₀) (μ := Qm) hC₁_meas hC₁_bdd hC₁_int_Qm hkl
  have hid_prod := toReal_klDiv_gibbsPosterior_add_integral
    (γ := productPrior m π₀) hC₁_meas hC₁_bdd
  rw [← hprod_eq] at hid_Qm hid_prod
  have hint_C₁_Qm : ∫ θ, C₁ θ ∂Qm = lam_n * ∫ θ, (∑ j : Fin m, gₙ (θ j)) ∂Qm := by
    rw [hC₁_eq, integral_const_mul]
  have hint_C₁_prod : ∫ θ, C₁ θ ∂productPrior m Qₙ = (m : ℝ) * lam_n * ∫ w, gₙ w ∂Qₙ := by
    rw [hC₁_eq, integral_const_mul, (integrable_and_integral_sum_productPrior Qₙ hg_Qn).2]
    ring
  have hkl_prod : (klDiv (productPrior m Qₙ) (productPrior m π₀)).toReal =
      (m : ℝ) * (klDiv Qₙ π₀).toReal := by
    rw [productPrior_def, productPrior_def, klDiv_pi_const, Fintype.card_fin, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]
  have hkl_diff : (klDiv Qm (productPrior m π₀)).toReal / ((m : ℝ) * lam_n) -
      (klDiv Qₙ π₀).toReal / lam_n =
      (klDiv Qm (productPrior m Qₙ)).toReal / ((m : ℝ) * lam_n) -
        ((m : ℝ)⁻¹ * (∫ θ, (∑ j : Fin m, gₙ (θ j)) ∂Qm) - ∫ w, gₙ w ∂Qₙ) := by
    have hraw : (klDiv Qm (productPrior m π₀)).toReal - (m : ℝ) * (klDiv Qₙ π₀).toReal =
        (klDiv Qm (productPrior m Qₙ)).toReal -
          (lam_n * (∫ θ, (∑ j : Fin m, gₙ (θ j)) ∂Qm) -
            (m : ℝ) * lam_n * ∫ w, gₙ w ∂Qₙ) := by linarith
    have hdiv := congrArg (· / ((m : ℝ) * lam_n)) hraw
    field_simp [hm_pos.ne', hlam.ne'] at hdiv ⊢
    linarith
  have hae_Qm : ∀ᵐ θ ∂Qm, bregmanScoreDiv P S gₙ x (empiricalMeasure θ) Qₙ =
      (finiteParticleLoss P S x θ - empiricalScore S x (inducedPredictive P Qₙ)) -
        ((m : ℝ)⁻¹ * (∑ j : Fin m, gₙ (θ j)) - ∫ w, gₙ w ∂Qₙ) := by
    have hQm_ac : Qm ≪ productPrior m π₀ := (klDiv_ne_top_iff.mp hkl).1
    filter_upwards [hQm_ac.ae_le (ae_integral_empiricalMeasure_eq hm hg_meas)] with θ hθ
    rw [bregmanScoreDiv_def, ← finiteParticleLoss_def, hθ]
  have hbreg_eval : (∫ θ, bregmanScoreDiv P S gₙ x (empiricalMeasure θ) Qₙ ∂Qm) =
      ((∫ θ, finiteParticleLoss P S x θ ∂Qm) - empiricalScore S x (inducedPredictive P Qₙ)) -
        ((m : ℝ)⁻¹ * (∫ θ, (∑ j : Fin m, gₙ (θ j)) ∂Qm) - ∫ w, gₙ w ∂Qₙ) := by
    have h1 : Integrable (fun θ : Fin m → Θ ↦
        finiteParticleLoss P S x θ - empiricalScore S x (inducedPredictive P Qₙ)) Qm :=
      hL_int.sub (integrable_const _)
    have h2 : Integrable (fun θ : Fin m → Θ ↦
        (m : ℝ)⁻¹ * ∑ j : Fin m, gₙ (θ j) - ∫ w, gₙ w ∂Qₙ) Qm :=
      (hg_int.const_mul (m : ℝ)⁻¹).sub (integrable_const _)
    have h3 : Integrable (fun θ : Fin m → Θ ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, gₙ (θ j)) Qm :=
      hg_int.const_mul (m : ℝ)⁻¹
    rw [integral_congr_ae hae_Qm, integral_sub h1 h2,
      integral_sub hL_int (integrable_const _),
      integral_sub h3 (integrable_const _),
      integral_const_mul, integral_const, integral_const, probReal_univ, one_smul, one_smul]
  rw [particleObjective_def, proObjective_def, hbreg_eval]
  linarith

/-- Expectation of the empirical Bregman divergence under $Q_n^{\otimes m}$ equals the
finite-particle bias $\beta_{n,m}(Q_n)$ (`mcmc-pro-v3.tex:1381-1385`). -/
theorem integral_bregmanScoreDiv_productPrior_eq_finiteParticleBias
    (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {π₀ Qₙ : Measure Θ} [IsProbabilityMeasure π₀]
    {lam_n : ℝ} (hlam : 0 < lam_n) {gₙ : Θ → ℝ} {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧)
    (hg_meas : AEMeasurable gₙ π₀) (hg_bdd : ∃ M : ℝ, ∀ᵐ θ ∂π₀, M ≤ gₙ θ)
    (hQₙ : Qₙ = gibbsPosterior π₀ (fun θ ↦ lam_n * gₙ θ))
    (hL_int_Qn : Integrable (finiteParticleLoss P S x) (productPrior m Qₙ)) :
    (∫ θ, bregmanScoreDiv P S gₙ x (empiricalMeasure θ) Qₙ ∂productPrior m Qₙ) =
      finiteParticleBias P S m x Qₙ := by
  obtain ⟨hQn_prob, hQn_kl, hg_Qn⟩ := idealGibbs_props hlam hg_meas hg_bdd hQₙ
  let _ := hQn_prob
  have hkl_prod : klDiv (productPrior m Qₙ) (productPrior m π₀) ≠ ∞ := by
    rw [productPrior_def, productPrior_def, klDiv_pi_const, Fintype.card_fin]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) hQn_kl
  have hg_prod := (integrable_and_integral_sum_productPrior (m := m) Qₙ hg_Qn).1
  have hdecomp := (particleObjective_sub_eq_klDiv_add_bregman P S hlam hm x hg_meas hg_bdd hQₙ
    hkl_prod hL_int_Qn hg_prod).2
  rw [particleObjective_productPrior P S π₀ lam_n hm x Qₙ, klDiv_self, ENNReal.toReal_zero,
    zero_div, zero_add] at hdecomp
  linarith

private lemma integrable_finiteParticleLoss_particleProGibbs
    (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀] {lam_n : ℝ} (hlam : 0 < lam_n)
    {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧)
    (hL_meas : AEMeasurable (finiteParticleLoss (m := m) P S x) (productPrior m π₀))
    (hL_bdd : ∃ M : ℝ, ∀ᵐ θ ∂productPrior m π₀, M ≤ finiteParticleLoss P S x θ) :
    Integrable (finiteParticleLoss P S x) (particleProGibbs (m := m) P S π₀ lam_n x) := by
  have hmlam : 0 < (m : ℝ) * lam_n := mul_pos (Nat.cast_pos.mpr hm) hlam
  let c : (Fin m → Θ) → ℝ := fun θ ↦ (m : ℝ) * lam_n * finiteParticleLoss P S x θ
  have hc : AEMeasurable c (productPrior m π₀) := hL_meas.const_mul ((m : ℝ) * lam_n)
  have hbdd : ∃ M' : ℝ, ∀ᵐ θ ∂productPrior m π₀, M' ≤ c θ := by
    obtain ⟨M, hM⟩ := hL_bdd
    exact ⟨(m : ℝ) * lam_n * M, hM.mono fun _ h ↦ mul_le_mul_of_nonneg_left h hmlam.le⟩
  have hc_self : Integrable c (particleProGibbs (m := m) P S π₀ lam_n x) := by
    rw [particleProGibbs_def]
    exact integrable_self_gibbsPosterior_of_bddBelow hc hbdd
  exact (hc_self.const_mul ((m : ℝ) * lam_n)⁻¹).congr
    (ae_of_all _ fun θ ↦ by dsimp [c]; field_simp [hmlam.ne'])

private lemma particleProGibbs_props (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀] {lam_n : ℝ} (hlam : 0 < lam_n)
    {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧)
    (hL_meas : AEMeasurable (finiteParticleLoss (m := m) P S x) (productPrior m π₀))
    (hL_bdd : ∃ M : ℝ, ∀ᵐ θ ∂productPrior m π₀, M ≤ finiteParticleLoss P S x θ) :
    IsProbabilityMeasure (particleProGibbs (m := m) P S π₀ lam_n x) ∧
      klDiv (particleProGibbs (m := m) P S π₀ lam_n x) (productPrior m π₀) ≠ ∞ ∧
      Integrable (finiteParticleLoss P S x) (particleProGibbs (m := m) P S π₀ lam_n x) :=
  ⟨isProbabilityMeasure_particleProGibbs P S hlam hm x hL_meas hL_bdd,
    klDiv_particleProGibbs_ne_top P S hlam hm x hL_meas hL_bdd,
    integrable_finiteParticleLoss_particleProGibbs P S hlam hm x hL_meas hL_bdd⟩

/-- **Joint particle free-energy bias bound**:
$(m\lambda_n)^{-1} d_{\mathrm{KL}}(Q_{n,m}; Q_n^{\otimes m}) +
\int \mathcal{B}_n(\widehat{Q}_m(\theta_{1:m}), Q_n)\,\mathrm{d}Q_{n,m}(\theta_{1:m}) \le
\beta_{n,m}(Q_n)$. -/
theorem particleFreeEnergy_le_bias (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {π₀ Qₙ : Measure Θ} [IsProbabilityMeasure π₀]
    {lam_n : ℝ} (hlam : 0 < lam_n) {gₙ : Θ → ℝ} {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧)
    (hg_meas : AEMeasurable gₙ π₀) (hg_bdd : ∃ M : ℝ, ∀ᵐ θ ∂π₀, M ≤ gₙ θ)
    (hQₙ : Qₙ = gibbsPosterior π₀ (fun θ ↦ lam_n * gₙ θ))
    (hL_meas : AEMeasurable (finiteParticleLoss (m := m) P S x) (productPrior m π₀))
    (hL_bdd : ∃ M : ℝ, ∀ᵐ θ ∂productPrior m π₀, M ≤ finiteParticleLoss P S x θ)
    (hg_int_Qnm : Integrable (fun θ : Fin m → Θ ↦ ∑ j : Fin m, gₙ (θ j))
      (particleProGibbs (m := m) P S π₀ lam_n x))
    (hL_int_Qn : Integrable (finiteParticleLoss P S x) (productPrior m Qₙ)) :
    (klDiv (particleProGibbs (m := m) P S π₀ lam_n x) (productPrior m Qₙ)).toReal /
        ((m : ℝ) * lam_n) +
      (∫ θ, bregmanScoreDiv P S gₙ x (empiricalMeasure θ) Qₙ
        ∂particleProGibbs (m := m) P S π₀ lam_n x) ≤
      finiteParticleBias P S m x Qₙ := by
  obtain ⟨hQn_prob, hQn_kl, _⟩ := idealGibbs_props hlam hg_meas hg_bdd hQₙ
  let _ := hQn_prob
  obtain ⟨hQnm_prob, hQnm_kl, hQnm_L_int⟩ :=
    particleProGibbs_props P S hlam hm x hL_meas hL_bdd
  let _ := hQnm_prob
  have hkl_prod : klDiv (productPrior m Qₙ) (productPrior m π₀) ≠ ∞ := by
    rw [productPrior_def, productPrior_def, klDiv_pi_const, Fintype.card_fin]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) hQn_kl
  have hopt := particleObjective_particleProGibbs_le P S hlam hm x hL_meas hL_bdd
    (productPrior m Qₙ) hkl_prod hL_int_Qn
  rw [particleObjective_productPrior P S π₀ lam_n hm x Qₙ] at hopt
  have hdecomp := (particleObjective_sub_eq_klDiv_add_bregman P S hlam hm x hg_meas hg_bdd hQₙ
    hQnm_kl hQnm_L_int hg_int_Qnm).2
  linarith

private lemma integrable_sum_and_bregman_particleProGibbs
    (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {π₀ Qₙ : Measure Θ} [IsProbabilityMeasure π₀]
    {lam_n : ℝ} (hlam : 0 < lam_n) {gₙ : Θ → ℝ} {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧)
    (hg_meas : AEMeasurable gₙ π₀) (hg_bdd : ∃ M : ℝ, ∀ᵐ θ ∂π₀, M ≤ gₙ θ)
    (hL_meas : AEMeasurable (finiteParticleLoss (m := m) P S x) (productPrior m π₀))
    (hL_bdd : ∃ M : ℝ, ∀ᵐ θ ∂productPrior m π₀, M ≤ finiteParticleLoss P S x θ)
    (hbreg_nn : ∀ᵐ θ ∂productPrior m π₀,
      0 ≤ bregmanScoreDiv P S gₙ x (empiricalMeasure θ) Qₙ) :
    Integrable (fun θ : Fin m → Θ ↦ ∑ j : Fin m, gₙ (θ j))
        (particleProGibbs (m := m) P S π₀ lam_n x) ∧
      0 ≤ ∫ θ, bregmanScoreDiv P S gₙ x (empiricalMeasure θ) Qₙ
        ∂particleProGibbs (m := m) P S π₀ lam_n x := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let Qnm := particleProGibbs (m := m) P S π₀ lam_n x
  obtain ⟨hQnm_prob, hQnm_kl, hQnm_L_int⟩ :=
    particleProGibbs_props P S hlam hm x hL_meas hL_bdd
  let _ := hQnm_prob
  have hQnm_ac : Qnm ≪ productPrior m π₀ := (klDiv_ne_top_iff.mp hQnm_kl).1
  obtain ⟨⟨hsum_meas, ⟨M_lo, hM_lo⟩⟩, _⟩ :=
    productPrior_gibbsPosterior_eq π₀ hg_meas hg_bdd m
  have hsum_ae_Qnm : AEStronglyMeasurable (fun θ : Fin m → Θ ↦ ∑ j : Fin m, gₙ (θ j)) Qnm :=
    (hsum_meas.mono_ac hQnm_ac).aestronglyMeasurable
  let U : (Fin m → Θ) → ℝ := fun θ ↦
    (m : ℝ) * (finiteParticleLoss P S x θ - empiricalScore S x (inducedPredictive P Qₙ) +
      ∫ w, gₙ w ∂Qₙ)
  have hU_int : Integrable U Qnm :=
    ((hQnm_L_int.sub (integrable_const _)).add (integrable_const _)).const_mul (m : ℝ)
  have hbound_ae : ∀ᵐ θ ∂productPrior m π₀,
      M_lo ≤ ∑ j : Fin m, gₙ (θ j) ∧ ∑ j : Fin m, gₙ (θ j) ≤ U θ := by
    filter_upwards [hM_lo, hbreg_nn, ae_integral_empiricalMeasure_eq hm hg_meas] with
      θ hlo hbreg h_emp
    refine ⟨hlo, ?_⟩
    rw [bregmanScoreDiv_def, ← finiteParticleLoss_def, h_emp] at hbreg
    have hmul := mul_le_mul_of_nonneg_left hbreg hm_pos.le
    dsimp [U]
    rw [mul_zero, mul_sub, mul_sub, mul_sub, mul_inv_cancel_left₀ hm_pos.ne'] at hmul
    linarith
  have hg_int : Integrable (fun θ : Fin m → Θ ↦ ∑ j : Fin m, gₙ (θ j)) Qnm := by
    refine ((hU_int.norm).add (integrable_const |M_lo|)).mono' hsum_ae_Qnm ?_
    filter_upwards [hQnm_ac.ae_le hbound_ae] with θ ⟨hlo, hhi⟩
    rw [Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le M_lo, abs_nonneg (U θ)],
      by linarith [le_abs_self (U θ), abs_nonneg M_lo]⟩
  exact ⟨hg_int, integral_nonneg_of_ae (hQnm_ac.ae_le hbreg_nn)⟩

/-- **Joint $m$-particle KL bound**: when the empirical
Bregman score divergence $\mathcal{B}_n(\widehat{Q}_m(\theta_{1:m}), Q_n)$ is
$\pi_0^{\otimes m}$-a.e. nonnegative, $d_{\mathrm{KL}}(Q_{n,m}; Q_n^{\otimes m}) < \infty$ and
$d_{\mathrm{KL}}(Q_{n,m}; Q_n^{\otimes m}) \le m \lambda_n \beta_{n,m}(Q_n)$. -/
theorem klDiv_particleProGibbs_productPrior_le_bias (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {π₀ Qₙ : Measure Θ} [IsProbabilityMeasure π₀]
    {lam_n : ℝ} (hlam : 0 < lam_n) {gₙ : Θ → ℝ} {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧)
    (hg_meas : AEMeasurable gₙ π₀) (hg_bdd : ∃ M : ℝ, ∀ᵐ θ ∂π₀, M ≤ gₙ θ)
    (hQₙ : Qₙ = gibbsPosterior π₀ (fun θ ↦ lam_n * gₙ θ))
    (hL_meas : AEMeasurable (finiteParticleLoss (m := m) P S x) (productPrior m π₀))
    (hL_bdd : ∃ M : ℝ, ∀ᵐ θ ∂productPrior m π₀, M ≤ finiteParticleLoss P S x θ)
    (hbreg_nn : ∀ᵐ θ ∂productPrior m π₀,
      0 ≤ bregmanScoreDiv P S gₙ x (empiricalMeasure θ) Qₙ)
    (hL_int_Qn : Integrable (finiteParticleLoss P S x) (productPrior m Qₙ)) :
    klDiv (particleProGibbs (m := m) P S π₀ lam_n x) (productPrior m Qₙ) ≠ ∞ ∧
      (klDiv (particleProGibbs (m := m) P S π₀ lam_n x) (productPrior m Qₙ)).toReal ≤
        (m : ℝ) * lam_n * finiteParticleBias P S m x Qₙ := by
  have hmlam : 0 < (m : ℝ) * lam_n := mul_pos (Nat.cast_pos.mpr hm) hlam
  obtain ⟨hg_int_Qnm, _⟩ :=
    integrable_sum_and_bregman_particleProGibbs P S hlam hm x hg_meas hg_bdd hL_meas hL_bdd
      hbreg_nn
  obtain ⟨hQnm_prob, hQnm_kl, hQnm_L_int⟩ :=
    particleProGibbs_props P S hlam hm x hL_meas hL_bdd
  let _ := hQnm_prob
  have hne := (particleObjective_sub_eq_klDiv_add_bregman P S hlam hm x hg_meas hg_bdd hQₙ
    hQnm_kl hQnm_L_int hg_int_Qnm).1
  have hfe := particleFreeEnergy_le_bias P S hlam hm x hg_meas hg_bdd hQₙ hL_meas hL_bdd
    hg_int_Qnm hL_int_Qn
  have hdiv : (klDiv (particleProGibbs (m := m) P S π₀ lam_n x) (productPrior m Qₙ)).toReal /
      ((m : ℝ) * lam_n) ≤ finiteParticleBias P S m x Qₙ := by linarith
  exact ⟨hne, ((div_le_iff₀ hmlam).mp hdiv).trans_eq (by ring)⟩

end ParticleFreeEnergyDecomposition

section BlockMarginalBounds

variable {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]

/-- Projecting a product measure $Q^{\otimes m}$ onto its first $k \le m$ coordinates recovers
$Q^{\otimes k}$. -/
@[simp]
theorem blockMarginal_productPrior {m k : ℕ} (hk : k ≤ m) (Q : Measure Θ)
    [IsProbabilityMeasure Q] :
    blockMarginal hk (productPrior m Q) = productPrior k Q := by
  rw [blockMarginal_def, productPrior_def, productPrior_def]
  exact (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin m ↦ Q) (Fin.castLEEmb hk)).map_eq

private def blockPartitionProj {m k : ℕ} (θ : Fin m → Θ) :
    Fin (m / k) → (Fin k → Θ) :=
  fun r i ↦ θ ⟨r.1 * k + i.1, by nlinarith [Nat.div_mul_le_self m k, r.isLt, i.isLt]⟩

private lemma measurable_blockPartitionProj {m k : ℕ} :
    Measurable (blockPartitionProj (Θ := Θ) (m := m) (k := k)) :=
  Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ measurable_pi_apply _

private lemma productPrior_map_blockPartitionProj {m k : ℕ} (Q : Measure Θ)
    [IsProbabilityMeasure Q] :
    (productPrior m Q).map (blockPartitionProj (m := m) (k := k)) =
      Measure.pi fun _ : Fin (m / k) ↦ productPrior k Q := by
  let e : (Σ _ : Fin (m / k), Fin k) ↪ Fin m :=
    { toFun := fun p ↦ ⟨p.1.1 * k + p.2.1,
        by nlinarith [Nat.div_mul_le_self m k, p.1.isLt, p.2.isLt]⟩
      inj' := by
        rintro ⟨⟨r₁, hr₁⟩, ⟨i₁, hi₁⟩⟩ ⟨⟨r₂, hr₂⟩, ⟨i₂, hi₂⟩⟩ h
        simp only [Fin.mk.injEq] at h
        have h1 : (r₁ * k + i₁) / k = r₁ := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hi₁),
            Nat.div_eq_of_lt hi₁, Nat.zero_add]
        have h2 : (r₂ * k + i₂) / k = r₂ := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hi₂),
            Nat.div_eq_of_lt hi₂, Nat.zero_add]
        have hr : r₁ = r₂ := by rw [← h1, ← h2, h]
        have hi : i₁ = i₂ := by subst hr; omega
        subst hr hi; rfl }
  have hmp₁ := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin m ↦ Q) e
  have hmp₂ := TauCeti.measurePreserving_piCurry (fun (_ : Fin (m / k)) (_ : Fin k) ↦ Q)
  have hcomp :
      ((MeasurableEquiv.piCurry (fun (_ : Fin (m / k)) (_ : Fin k) ↦ Θ)) ∘
        fun (θ : Fin m → Θ) p ↦ θ (e p)) =
      blockPartitionProj (m := m) (k := k) := by
    ext θ r i; rfl
  simpa [productPrior_def, hcomp] using (hmp₂.comp hmp₁).map_eq

private def blockSwapFun {m k : ℕ} (hk : k ≤ m) (r : Fin (m / k)) (j : Fin m) : Fin m :=
  if hr : r.1 = 0 then j
  else if hj : j.1 < k then
    ⟨r.1 * k + j.1, by nlinarith [Nat.div_mul_le_self m k, r.isLt, hj]⟩
  else if hjr : r.1 * k ≤ j.1 ∧ j.1 < r.1 * k + k then
    ⟨j.1 - r.1 * k, by omega⟩
  else j

private lemma blockSwapFun_involutive {m k : ℕ} (hk : k ≤ m) (r : Fin (m / k)) :
    Function.Involutive (blockSwapFun hk r) := by
  intro j
  by_cases hr : r.1 = 0
  · simp [blockSwapFun, hr]
  · have hr_ge : 1 ≤ r.1 := Nat.pos_of_ne_zero hr
    have hkr : k ≤ r.1 * k := by nlinarith
    by_cases hj : j.1 < k
    · have h1 : ¬ (r.1 * k + j.1 < k) := by omega
      have h2 : r.1 * k ≤ r.1 * k + j.1 ∧ r.1 * k + j.1 < r.1 * k + k := by omega
      simp only [blockSwapFun, hr, ↓reduceDIte, hj, h1, h2, and_self]
      ext; dsimp only; omega
    · by_cases hjr : r.1 * k ≤ j.1 ∧ j.1 < r.1 * k + k
      · have h1 : j.1 - r.1 * k < k := by omega
        simp only [blockSwapFun, hr, ↓reduceDIte, hj, hjr, and_self, h1]
        ext; dsimp only; omega
      · simp [blockSwapFun, hr, hj, hjr]

private def blockSwapPerm {m k : ℕ} (hk : k ≤ m) (r : Fin (m / k)) : Equiv.Perm (Fin m) :=
  (blockSwapFun_involutive hk r).toPerm

private lemma blockSwapPerm_castLE {m k : ℕ} (hk : k ≤ m) (r : Fin (m / k)) (i : Fin k) :
    blockSwapPerm hk r (Fin.castLE hk i) =
      ⟨r.1 * k + i.1, by nlinarith [Nat.div_mul_le_self m k, r.isLt, i.isLt]⟩ := by
  change blockSwapFun hk r (Fin.castLE hk i) = _
  by_cases hr : r.1 = 0
  · ext; simp [blockSwapFun, hr]
  · simp [blockSwapFun, hr, i.isLt]

/-- Disjoint-block KL subadditivity (`mcmc-pro-v3.tex:1440-1460`): for any exchangeable
probability measure $Q_m$ on `Fin m → Θ`, any probability measure $Q$ on $\Theta$, and any
$k \le m$, $\lfloor m / k \rfloor \cdot d_{\mathrm{KL}}(Q_m^{(1:k)}; Q^{\otimes k}) \le
d_{\mathrm{KL}}(Q_m; Q^{\otimes m})$. -/
theorem mul_klDiv_blockMarginal_le_of_isExchangeable {m k : ℕ} (hk : k ≤ m)
    {Qm : Measure (Fin m → Θ)} [IsProbabilityMeasure Qm]
    (hexch : ProbabilityTheory.IsExchangeable (id : (Fin m → Θ) → Fin m → Θ) Qm)
    (Q : Measure Θ) [IsProbabilityMeasure Q] :
    ((m / k : ℕ) : ℝ≥0∞) * klDiv (blockMarginal hk Qm) (productPrior k Q) ≤
      klDiv Qm (productPrior m Q) := by
  let proj := blockPartitionProj (Θ := Θ) (m := m) (k := k)
  have hproj_meas : Measurable proj := measurable_blockPartitionProj
  let R : Measure (Fin (m / k) → (Fin k → Θ)) := Qm.map proj
  have hR_prob : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff hproj_meas.aemeasurable).mpr inferInstance
  have hblock_eq : ∀ r : Fin (m / k), R.map (Function.eval r) = blockMarginal hk Qm := fun r ↦ by
    have hperm : Qm.map (fun θ j ↦ θ (blockSwapPerm hk r j)) = Qm := by
      simpa [Measure.map_id] using hexch (blockSwapPerm hk r)
    dsimp [R]
    rw [Measure.map_map (measurable_pi_apply r) hproj_meas, blockMarginal_def]
    nth_rw 2 [← hperm]
    rw [Measure.map_map (Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castLE hk i))
      (measurable_comp_perm (α := Θ) (blockSwapPerm hk r))]
    congr 1
    ext θ i
    simp [proj, blockPartitionProj, blockSwapPerm_castLE]
  calc ((m / k : ℕ) : ℝ≥0∞) * klDiv (blockMarginal hk Qm) (productPrior k Q)
      = ∑ r : Fin (m / k), klDiv (R.map (Function.eval r)) (productPrior k Q) := by
          simp [hblock_eq, Finset.sum_const, nsmul_eq_mul]
    _ ≤ klDiv R (Measure.pi fun _ : Fin (m / k) ↦ productPrior k Q) :=
          sum_klDiv_eval_le_klDiv_pi R (fun _ : Fin (m / k) ↦ productPrior k Q)
    _ = klDiv (Qm.map proj) ((productPrior m Q).map proj) := by
          rw [productPrior_map_blockPartitionProj]
    _ ≤ klDiv Qm (productPrior m Q) := klDiv_map_le Qm (productPrior m Q) hproj_meas

/-- **$k$-particle block-marginal KL bound**: for every
$1 \le k \le m$, $d_{\mathrm{KL}}(Q_{n,m}^{(1:k)}; Q_n^{\otimes k}) < \infty$ and
$d_{\mathrm{KL}}(Q_{n,m}^{(1:k)}; Q_n^{\otimes k}) \le
(m / \lfloor m / k \rfloor) \lambda_n \beta_{n,m}(Q_n)$. -/
theorem klDiv_blockMarginal_particleProGibbs_le (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {π₀ Qₙ : Measure Θ} [IsProbabilityMeasure π₀]
    {lam_n : ℝ} (hlam : 0 < lam_n) {gₙ : Θ → ℝ} {n m k : ℕ}
    (hk_pos : 0 < k) (hk : k ≤ m) (x : Fin n → 𝓧)
    (hg_meas : AEMeasurable gₙ π₀) (hg_bdd : ∃ M : ℝ, ∀ᵐ θ ∂π₀, M ≤ gₙ θ)
    (hQₙ : Qₙ = gibbsPosterior π₀ (fun θ ↦ lam_n * gₙ θ))
    (hL_meas : AEMeasurable (finiteParticleLoss (m := m) P S x) (productPrior m π₀))
    (hL_bdd : ∃ M : ℝ, ∀ᵐ θ ∂productPrior m π₀, M ≤ finiteParticleLoss P S x θ)
    (hbreg_nn : ∀ᵐ θ ∂productPrior m π₀,
      0 ≤ bregmanScoreDiv P S gₙ x (empiricalMeasure θ) Qₙ)
    (hL_int_Qn : Integrable (finiteParticleLoss P S x) (productPrior m Qₙ)) :
    klDiv (blockMarginal hk (particleProGibbs (m := m) P S π₀ lam_n x))
        (productPrior k Qₙ) ≠ ∞ ∧
      (klDiv (blockMarginal hk (particleProGibbs (m := m) P S π₀ lam_n x))
        (productPrior k Qₙ)).toReal ≤
        ((m : ℝ) / ((m / k : ℕ) : ℝ)) * lam_n * finiteParticleBias P S m x Qₙ := by
  have hm : 0 < m := hk_pos.trans_le hk
  have hb : 0 < m / k := Nat.div_pos hk hk_pos
  have hb_enn0 : ((m / k : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hb_real : (0 : ℝ) < ((m / k : ℕ) : ℝ) := Nat.cast_pos.mpr hb
  obtain ⟨hQn_prob, _, _⟩ := idealGibbs_props hlam hg_meas hg_bdd hQₙ
  let _ := hQn_prob
  let Qnm := particleProGibbs (m := m) P S π₀ lam_n x
  let _ : IsProbabilityMeasure Qnm :=
    isProbabilityMeasure_particleProGibbs P S hlam hm x hL_meas hL_bdd
  obtain ⟨hjoint_ne, hjoint_le⟩ := klDiv_particleProGibbs_productPrior_le_bias P S hlam hm x
    hg_meas hg_bdd hQₙ hL_meas hL_bdd hbreg_nn hL_int_Qn
  have hmul_le := mul_klDiv_blockMarginal_le_of_isExchangeable hk
    (isExchangeable_particleProGibbs P S π₀ lam_n x) Qₙ
  have hmul_ne : ((m / k : ℕ) : ℝ≥0∞) * klDiv (blockMarginal hk Qnm) (productPrior k Qₙ) ≠ ∞ :=
    ne_top_of_le_ne_top hjoint_ne hmul_le
  have hblock_ne : klDiv (blockMarginal hk Qnm) (productPrior k Qₙ) ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.mul_top hb_enn0] at hmul_ne
    exact hmul_ne rfl
  refine ⟨hblock_ne, ?_⟩
  have htr := ENNReal.toReal_mono hjoint_ne hmul_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at htr
  have hdiv := (le_div_iff₀' hb_real).mpr (htr.trans hjoint_le)
  exact hdiv.trans_eq (by ring)

/-- **$k$-particle block-marginal Pinsker TV bound**: for
every $1 \le k \le m$,
$\mathrm{tvDist}(Q_{n,m}^{(1:k)}, Q_n^{\otimes k}) / 2 \le
\sqrt{m \lambda_n \beta_{n,m}(Q_n) / (2 \lfloor m / k \rfloor)}$. -/
theorem tvDist_blockMarginal_particleProGibbs_le (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {π₀ Qₙ : Measure Θ} [IsProbabilityMeasure π₀]
    {lam_n : ℝ} (hlam : 0 < lam_n) {gₙ : Θ → ℝ} {n m k : ℕ}
    (hk_pos : 0 < k) (hk : k ≤ m) (x : Fin n → 𝓧)
    (hg_meas : AEMeasurable gₙ π₀) (hg_bdd : ∃ M : ℝ, ∀ᵐ θ ∂π₀, M ≤ gₙ θ)
    (hQₙ : Qₙ = gibbsPosterior π₀ (fun θ ↦ lam_n * gₙ θ))
    (hL_meas : AEMeasurable (finiteParticleLoss (m := m) P S x) (productPrior m π₀))
    (hL_bdd : ∃ M : ℝ, ∀ᵐ θ ∂productPrior m π₀, M ≤ finiteParticleLoss P S x θ)
    (hbreg_nn : ∀ᵐ θ ∂productPrior m π₀,
      0 ≤ bregmanScoreDiv P S gₙ x (empiricalMeasure θ) Qₙ)
    (hL_int_Qn : Integrable (finiteParticleLoss P S x) (productPrior m Qₙ)) :
    tvDist (blockMarginal hk (particleProGibbs (m := m) P S π₀ lam_n x))
        (productPrior k Qₙ) / 2 ≤
      Real.sqrt ((m : ℝ) * lam_n * finiteParticleBias P S m x Qₙ /
        (2 * ((m / k : ℕ) : ℝ))) := by
  have hm : 0 < m := hk_pos.trans_le hk
  obtain ⟨hQn_prob, _, _⟩ := idealGibbs_props hlam hg_meas hg_bdd hQₙ
  let _ := hQn_prob
  let _ : IsProbabilityMeasure (particleProGibbs (m := m) P S π₀ lam_n x) :=
    isProbabilityMeasure_particleProGibbs P S hlam hm x hL_meas hL_bdd
  obtain ⟨hne, hkl⟩ := klDiv_blockMarginal_particleProGibbs_le P S hlam hk_pos hk x
    hg_meas hg_bdd hQₙ hL_meas hL_bdd hbreg_nn hL_int_Qn
  refine (tvDist_div_two_le_sqrt_klDiv _ _ hne).trans (Real.sqrt_le_sqrt ?_)
  exact (div_le_div_of_nonneg_right hkl zero_le_two).trans_eq (by ring)

private lemma nat_div_ratio_le_two_mul {m k : ℕ} (hk_pos : 0 < k) (h2k : 2 * k ≤ m) :
    (m : ℝ) / ((m / k : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
  have hk : k ≤ m := by omega
  have hb_ge : 1 ≤ m / k := Nat.div_pos hk hk_pos
  have hb_real : (0 : ℝ) < ((m / k : ℕ) : ℝ) := Nat.cast_pos.mpr hb_ge
  have hdiv_mod := Nat.div_add_mod m k
  have hmod_lt : m % k < k := Nat.mod_lt m hk_pos
  have hm_nat : m ≤ 2 * k * (m / k) := by nlinarith
  have hm_real : (m : ℝ) ≤ 2 * (k : ℝ) * ((m / k : ℕ) : ℝ) := by exact_mod_cast hm_nat
  exact (div_le_iff₀ hb_real).mpr hm_real

/-- **Simplified $k$-marginal KL bound for $m \ge 2k$** (`\label{eq:particle-k-marginal-simple}`,
first display): $d_{\mathrm{KL}}(Q_{n,m}^{(1:k)}; Q_n^{\otimes k}) \le
2 k \lambda_n \beta_{n,m}(Q_n)$. -/
theorem klDiv_blockMarginal_particleProGibbs_le_of_two_mul_le
    (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {π₀ Qₙ : Measure Θ} [IsProbabilityMeasure π₀]
    {lam_n : ℝ} (hlam : 0 < lam_n) {gₙ : Θ → ℝ} {n m k : ℕ}
    (hk_pos : 0 < k) (hk : k ≤ m) (h2k : 2 * k ≤ m) (x : Fin n → 𝓧)
    (hg_meas : AEMeasurable gₙ π₀) (hg_bdd : ∃ M : ℝ, ∀ᵐ θ ∂π₀, M ≤ gₙ θ)
    (hQₙ : Qₙ = gibbsPosterior π₀ (fun θ ↦ lam_n * gₙ θ))
    (hL_meas : AEMeasurable (finiteParticleLoss (m := m) P S x) (productPrior m π₀))
    (hL_bdd : ∃ M : ℝ, ∀ᵐ θ ∂productPrior m π₀, M ≤ finiteParticleLoss P S x θ)
    (hbreg_nn : ∀ᵐ θ ∂productPrior m π₀,
      0 ≤ bregmanScoreDiv P S gₙ x (empiricalMeasure θ) Qₙ)
    (hL_int_Qn : Integrable (finiteParticleLoss P S x) (productPrior m Qₙ)) :
    (klDiv (blockMarginal hk (particleProGibbs (m := m) P S π₀ lam_n x))
        (productPrior k Qₙ)).toReal ≤
      2 * (k : ℝ) * lam_n * finiteParticleBias P S m x Qₙ := by
  have hm : 0 < m := hk_pos.trans_le hk
  have hmlam : 0 < (m : ℝ) * lam_n := mul_pos (Nat.cast_pos.mpr hm) hlam
  have hjoint := (klDiv_particleProGibbs_productPrior_le_bias P S hlam hm x hg_meas hg_bdd hQₙ
    hL_meas hL_bdd hbreg_nn hL_int_Qn).2
  have hbias_nn : 0 ≤ finiteParticleBias P S m x Qₙ := by
    have h0 : 0 ≤ (m : ℝ) * lam_n * finiteParticleBias P S m x Qₙ :=
      ENNReal.toReal_nonneg.trans hjoint
    exact nonneg_of_mul_nonneg_right h0 hmlam
  have hkl := (klDiv_blockMarginal_particleProGibbs_le P S hlam hk_pos hk x hg_meas hg_bdd hQₙ
    hL_meas hL_bdd hbreg_nn hL_int_Qn).2
  refine hkl.trans ?_
  have hrat := nat_div_ratio_le_two_mul hk_pos h2k
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrat hlam.le) hbias_nn

/-- **Simplified $k$-marginal TV bound for $m \ge 2k$** (`\label{eq:particle-k-marginal-simple}`,
second display): $\mathrm{tvDist}(Q_{n,m}^{(1:k)}, Q_n^{\otimes k}) / 2 \le
\sqrt{k \lambda_n \beta_{n,m}(Q_n)}$. -/
theorem tvDist_blockMarginal_particleProGibbs_le_of_two_mul_le
    (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {π₀ Qₙ : Measure Θ} [IsProbabilityMeasure π₀]
    {lam_n : ℝ} (hlam : 0 < lam_n) {gₙ : Θ → ℝ} {n m k : ℕ}
    (hk_pos : 0 < k) (hk : k ≤ m) (h2k : 2 * k ≤ m) (x : Fin n → 𝓧)
    (hg_meas : AEMeasurable gₙ π₀) (hg_bdd : ∃ M : ℝ, ∀ᵐ θ ∂π₀, M ≤ gₙ θ)
    (hQₙ : Qₙ = gibbsPosterior π₀ (fun θ ↦ lam_n * gₙ θ))
    (hL_meas : AEMeasurable (finiteParticleLoss (m := m) P S x) (productPrior m π₀))
    (hL_bdd : ∃ M : ℝ, ∀ᵐ θ ∂productPrior m π₀, M ≤ finiteParticleLoss P S x θ)
    (hbreg_nn : ∀ᵐ θ ∂productPrior m π₀,
      0 ≤ bregmanScoreDiv P S gₙ x (empiricalMeasure θ) Qₙ)
    (hL_int_Qn : Integrable (finiteParticleLoss P S x) (productPrior m Qₙ)) :
    tvDist (blockMarginal hk (particleProGibbs (m := m) P S π₀ lam_n x))
        (productPrior k Qₙ) / 2 ≤
      Real.sqrt ((k : ℝ) * lam_n * finiteParticleBias P S m x Qₙ) := by
  have hm : 0 < m := hk_pos.trans_le hk
  obtain ⟨hQn_prob, _, _⟩ := idealGibbs_props hlam hg_meas hg_bdd hQₙ
  let _ := hQn_prob
  let _ : IsProbabilityMeasure (particleProGibbs (m := m) P S π₀ lam_n x) :=
    isProbabilityMeasure_particleProGibbs P S hlam hm x hL_meas hL_bdd
  have hne := (klDiv_blockMarginal_particleProGibbs_le P S hlam hk_pos hk x hg_meas hg_bdd hQₙ
    hL_meas hL_bdd hbreg_nn hL_int_Qn).1
  have hkl := klDiv_blockMarginal_particleProGibbs_le_of_two_mul_le P S hlam hk_pos hk h2k x
    hg_meas hg_bdd hQₙ hL_meas hL_bdd hbreg_nn hL_int_Qn
  refine (tvDist_div_two_le_sqrt_klDiv _ _ hne).trans (Real.sqrt_le_sqrt ?_)
  exact (div_le_div_of_nonneg_right hkl zero_le_two).trans_eq (by ring)

/-- **$O(k \lambda_n C_n / m)$ $k$-marginal KL bound**
(`\label{eq:particle-k-marginal-simple-version-2}`, first display): for $m \ge 2k$ and
$\beta_{n,m}(Q_n) \le C_n / m$,
$d_{\mathrm{KL}}(Q_{n,m}^{(1:k)}; Q_n^{\otimes k}) \le 2 k \lambda_n C_n / m$. -/
theorem klDiv_blockMarginal_particleProGibbs_le_of_bias_le
    (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {π₀ Qₙ : Measure Θ} [IsProbabilityMeasure π₀]
    {lam_n C_n : ℝ} (hlam : 0 < lam_n) {gₙ : Θ → ℝ} {n m k : ℕ}
    (hk_pos : 0 < k) (hk : k ≤ m) (h2k : 2 * k ≤ m) (x : Fin n → 𝓧)
    (hg_meas : AEMeasurable gₙ π₀) (hg_bdd : ∃ M : ℝ, ∀ᵐ θ ∂π₀, M ≤ gₙ θ)
    (hQₙ : Qₙ = gibbsPosterior π₀ (fun θ ↦ lam_n * gₙ θ))
    (hL_meas : AEMeasurable (finiteParticleLoss (m := m) P S x) (productPrior m π₀))
    (hL_bdd : ∃ M : ℝ, ∀ᵐ θ ∂productPrior m π₀, M ≤ finiteParticleLoss P S x θ)
    (hbreg_nn : ∀ᵐ θ ∂productPrior m π₀,
      0 ≤ bregmanScoreDiv P S gₙ x (empiricalMeasure θ) Qₙ)
    (hL_int_Qn : Integrable (finiteParticleLoss P S x) (productPrior m Qₙ))
    (hbias_le : finiteParticleBias P S m x Qₙ ≤ C_n / (m : ℝ)) :
    (klDiv (blockMarginal hk (particleProGibbs (m := m) P S π₀ lam_n x))
        (productPrior k Qₙ)).toReal ≤
      2 * (k : ℝ) * lam_n * C_n / (m : ℝ) := by
  have hkl := klDiv_blockMarginal_particleProGibbs_le_of_two_mul_le P S hlam hk_pos hk h2k x
    hg_meas hg_bdd hQₙ hL_meas hL_bdd hbreg_nn hL_int_Qn
  have hcoef_nn : 0 ≤ 2 * (k : ℝ) * lam_n := by positivity
  exact hkl.trans ((mul_le_mul_of_nonneg_left hbias_le hcoef_nn).trans_eq (by ring))

/-- **$O(\sqrt{k \lambda_n C_n / m})$ $k$-marginal TV bound**
(`\label{eq:particle-k-marginal-simple-version-2}`, second display): for $m \ge 2k$ and
$\beta_{n,m}(Q_n) \le C_n / m$,
$\mathrm{tvDist}(Q_{n,m}^{(1:k)}, Q_n^{\otimes k}) / 2 \le \sqrt{k \lambda_n C_n / m}$. -/
theorem tvDist_blockMarginal_particleProGibbs_le_of_bias_le
    (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {π₀ Qₙ : Measure Θ} [IsProbabilityMeasure π₀]
    {lam_n C_n : ℝ} (hlam : 0 < lam_n) {gₙ : Θ → ℝ} {n m k : ℕ}
    (hk_pos : 0 < k) (hk : k ≤ m) (h2k : 2 * k ≤ m) (x : Fin n → 𝓧)
    (hg_meas : AEMeasurable gₙ π₀) (hg_bdd : ∃ M : ℝ, ∀ᵐ θ ∂π₀, M ≤ gₙ θ)
    (hQₙ : Qₙ = gibbsPosterior π₀ (fun θ ↦ lam_n * gₙ θ))
    (hL_meas : AEMeasurable (finiteParticleLoss (m := m) P S x) (productPrior m π₀))
    (hL_bdd : ∃ M : ℝ, ∀ᵐ θ ∂productPrior m π₀, M ≤ finiteParticleLoss P S x θ)
    (hbreg_nn : ∀ᵐ θ ∂productPrior m π₀,
      0 ≤ bregmanScoreDiv P S gₙ x (empiricalMeasure θ) Qₙ)
    (hL_int_Qn : Integrable (finiteParticleLoss P S x) (productPrior m Qₙ))
    (hbias_le : finiteParticleBias P S m x Qₙ ≤ C_n / (m : ℝ)) :
    tvDist (blockMarginal hk (particleProGibbs (m := m) P S π₀ lam_n x))
        (productPrior k Qₙ) / 2 ≤
      Real.sqrt ((k : ℝ) * lam_n * C_n / (m : ℝ)) := by
  have htv := tvDist_blockMarginal_particleProGibbs_le_of_two_mul_le P S hlam hk_pos hk h2k x
    hg_meas hg_bdd hQₙ hL_meas hL_bdd hbreg_nn hL_int_Qn
  have hcoef_nn : 0 ≤ (k : ℝ) * lam_n := by positivity
  refine htv.trans (Real.sqrt_le_sqrt ?_)
  exact (mul_le_mul_of_nonneg_left hbias_le hcoef_nn).trans_eq (by ring)

/-- **$k$-marginal $O(k \lambda_n / m)$ KL rate under `HasVanishingParticleBias`**: for $m \ge 2k$,
$d_{\mathrm{KL}}(Q_{n,m}^{(1:k)}; Q_n^{\otimes k}) \le
2 k \lambda_n (C M_n(Q_n)) / m$. -/
theorem klDiv_blockMarginal_particleProGibbs_le_rate
    (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {M : ∀ n : ℕ, (Fin n → 𝓧) → Measure Θ → ℝ} {C : ℝ}
    (h_bias : HasVanishingParticleBias P S M C)
    {π₀ Qₙ : Measure Θ} [IsProbabilityMeasure π₀]
    {lam_n : ℝ} (hlam : 0 < lam_n) {gₙ : Θ → ℝ} {n m k : ℕ}
    (hk_pos : 0 < k) (hk : k ≤ m) (h2k : 2 * k ≤ m) (x : Fin n → 𝓧)
    (hg_meas : AEMeasurable gₙ π₀) (hg_bdd : ∃ M₀ : ℝ, ∀ᵐ θ ∂π₀, M₀ ≤ gₙ θ)
    (hQₙ : Qₙ = gibbsPosterior π₀ (fun θ ↦ lam_n * gₙ θ))
    (hL_meas : AEMeasurable (finiteParticleLoss (m := m) P S x) (productPrior m π₀))
    (hL_bdd : ∃ M₀ : ℝ, ∀ᵐ θ ∂productPrior m π₀, M₀ ≤ finiteParticleLoss P S x θ)
    (hbreg_nn : ∀ᵐ θ ∂productPrior m π₀,
      0 ≤ bregmanScoreDiv P S gₙ x (empiricalMeasure θ) Qₙ)
    (hL_int_Qn : Integrable (finiteParticleLoss P S x) (productPrior m Qₙ)) :
    (klDiv (blockMarginal hk (particleProGibbs (m := m) P S π₀ lam_n x))
        (productPrior k Qₙ)).toReal ≤
      2 * (k : ℝ) * lam_n * (C * M n x Qₙ) / (m : ℝ) := by
  have hm : 0 < m := hk_pos.trans_le hk
  obtain ⟨hQn_prob, _, _⟩ := idealGibbs_props hlam hg_meas hg_bdd hQₙ
  let _ := hQn_prob
  have hrate := (((hasVanishingParticleBias_def P S M C).mp h_bias).2 n m hm x Qₙ).2
  exact klDiv_blockMarginal_particleProGibbs_le_of_bias_le P S hlam hk_pos hk h2k x
    hg_meas hg_bdd hQₙ hL_meas hL_bdd hbreg_nn hL_int_Qn hrate

/-- **$k$-marginal $O(\sqrt{k \lambda_n / m})$ TV rate under `HasVanishingParticleBias`**: for
$m \ge 2k$,
$\mathrm{tvDist}(Q_{n,m}^{(1:k)}, Q_n^{\otimes k}) / 2 \le
\sqrt{k \lambda_n (C M_n(Q_n)) / m}$. -/
theorem tvDist_blockMarginal_particleProGibbs_le_rate
    (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ)
    {M : ∀ n : ℕ, (Fin n → 𝓧) → Measure Θ → ℝ} {C : ℝ}
    (h_bias : HasVanishingParticleBias P S M C)
    {π₀ Qₙ : Measure Θ} [IsProbabilityMeasure π₀]
    {lam_n : ℝ} (hlam : 0 < lam_n) {gₙ : Θ → ℝ} {n m k : ℕ}
    (hk_pos : 0 < k) (hk : k ≤ m) (h2k : 2 * k ≤ m) (x : Fin n → 𝓧)
    (hg_meas : AEMeasurable gₙ π₀) (hg_bdd : ∃ M₀ : ℝ, ∀ᵐ θ ∂π₀, M₀ ≤ gₙ θ)
    (hQₙ : Qₙ = gibbsPosterior π₀ (fun θ ↦ lam_n * gₙ θ))
    (hL_meas : AEMeasurable (finiteParticleLoss (m := m) P S x) (productPrior m π₀))
    (hL_bdd : ∃ M₀ : ℝ, ∀ᵐ θ ∂productPrior m π₀, M₀ ≤ finiteParticleLoss P S x θ)
    (hbreg_nn : ∀ᵐ θ ∂productPrior m π₀,
      0 ≤ bregmanScoreDiv P S gₙ x (empiricalMeasure θ) Qₙ)
    (hL_int_Qn : Integrable (finiteParticleLoss P S x) (productPrior m Qₙ)) :
    tvDist (blockMarginal hk (particleProGibbs (m := m) P S π₀ lam_n x))
        (productPrior k Qₙ) / 2 ≤
      Real.sqrt ((k : ℝ) * lam_n * (C * M n x Qₙ) / (m : ℝ)) := by
  have hm : 0 < m := hk_pos.trans_le hk
  obtain ⟨hQn_prob, _, _⟩ := idealGibbs_props hlam hg_meas hg_bdd hQₙ
  let _ := hQn_prob
  have hrate := (((hasVanishingParticleBias_def P S M C).mp h_bias).2 n m hm x Qₙ).2
  exact tvDist_blockMarginal_particleProGibbs_le_of_bias_le P S hlam hk_pos hk h2k x
    hg_meas hg_bdd hQₙ hL_meas hL_bdd hbreg_nn hL_int_Qn hrate

end BlockMarginalBounds

end Papers.arxiv_2610_01818
