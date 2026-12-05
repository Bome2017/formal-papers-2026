module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Gruber, Lukas Neumann, Ander Biguri,
   Gyeongha Hwang, Markus Haltmeier, Johannes Schwab, "Design Choices in Splitting-Based
   Self-Supervised Sparse-View CT Reconstruction", arXiv:2607.10898 (v1),
   https://arxiv.org/abs/2607.10898v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2607_10898.Partitions

/-!
# Expected Minimization Error Under Angular Splitting and Correlated Detector Noise

This module formalizes Theorem II.2 (`\label{expected_error}`, `manuscript.tex:404-441`, proof in
`supplement.tex:25-166`) from Gruber et al., *Design Choices in Splitting-Based Self-Supervised
Sparse-View CT Reconstruction* (`arXiv:2607.10898v1`), together with the detector-correlated
scintillator Gaussian noise model (`manuscript.tex:402,461`) and a concrete non-vacuity
instantiation with positive-definite intra-angle correlation. All results in this module are proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_10898.sinogramForwardModel`: noisy tomographic forward model
  $y(\omega) = A x + \eta(\omega)$ (`manuscript.tex:406-408`).
* `Papers.arxiv_2607_10898.IsAngleSaturated`: geometric condition that a coordinate subset
  $\Omega \subseteq [m] \times [n]$ masks entire projection angles, satisfied by every regular
  angular split (`angularPart`, `angularSplitPartition`, `angularPartition`) and irregular angular
  split (`IsIrregularAngularPartition`).
* `Papers.arxiv_2607_10898.expected_frobeniusNormSq_sub_eq_of_isAngleSaturated`: per-split
  orthogonality and second-moment decomposition (`supplement.tex:26-163`), proving that the
  expected squared data-domain error decomposes into clean reconstruction error plus noise energy
  because the cross-term
  $\mathbb{E}\langle y_{\Omega_{\mathrm{ang}}} - \mathbf{M}_{\Omega_{\mathrm{ang}}} A x,
  \mathbf{M}_{\Omega_{\mathrm{ang}}} \eta \rangle$ vanishes.
* `Papers.arxiv_2607_10898.expected_error_angularPartition` and
  `Papers.arxiv_2607_10898.expected_error_of_angleSaturatedPartition`: **Expected minimization
  error under angular splitting** (`manuscript.tex:404-441`) for zero-mean Gaussian noise $\eta$
  that is independent across projection angles (`iIndepFun` across `Fin m`) while allowing
  arbitrary intra-angle detector correlations (`HasGaussianLaw` on each row).
* `Papers.arxiv_2607_10898.correlatedScintillatorCovariance`,
  `Papers.arxiv_2607_10898.correlatedScintillatorMeasure`, and
  `Papers.arxiv_2607_10898.exists_correlated_scintillator_expected_error_witness`: concrete
  non-degenerate Gaussian probability space exhibiting strictly non-zero intra-angle detector
  covariance while simultaneously satisfying every hypothesis of the expected-error theorem.

## Source correspondence

* `manuscript.tex:402-446` and
  `supplement.tex:25-166`: forward model $y = A x + \eta$ with intra-angle correlated, inter-angle
  independent zero-mean Gaussian noise, squared-norm expansion, independence of
  $\mathbf{M}_{\Omega_{\mathrm{ang}}}(\eta)$ and $\mathbf{M}_{\Omega_{\mathrm{ang}}^c}(\eta)$,
  vanishing of the expected inner-product cross-term, and summation over
  $\mathcal{P}_{\mathrm{ang}}$.

## Formalization Notes

* Standard measure-theoretic regularity hypotheses required for Lebesgue/Bochner expectation to be
  well-defined on general nonlinear neural networks $f_\theta$ — namely Borel measurability and
  square-integrability of the predictor branch $A \circ f_\theta \circ B \circ g^{\Omega^c}$ on
  masked sinograms (automatic e.g. for continuous networks with at most linear growth under
  Gaussian laws via Fernique's theorem `HasGaussianLaw.memLp_two`) — are stated explicitly in the
  Lean theorem signature. No mathematical errors were found in Theorem II.2; see
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2607_10898

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

section ForwardModelAndAngleSaturation

/-- Additive noisy sinogram forward model $y(\omega) = A x + \eta(\omega)$
(`manuscript.tex:406-408`). -/
def sinogramForwardModel {X ι κ Ω₀ : Type*} (A : X → Matrix ι κ ℝ) (x : X)
    (η : Ω₀ → Matrix ι κ ℝ) (ω : Ω₀) : Matrix ι κ ℝ :=
  A x + η ω

theorem sinogramForwardModel_def {X ι κ Ω₀ : Type*} (A : X → Matrix ι κ ℝ) (x : X)
    (η : Ω₀ → Matrix ι κ ℝ) :
    sinogramForwardModel A x η = fun ω ↦ A x + η ω := rfl

@[simp, grind =]
theorem sinogramForwardModel_apply {X ι κ Ω₀ : Type*} (A : X → Matrix ι κ ℝ) (x : X)
    (η : Ω₀ → Matrix ι κ ℝ) (ω : Ω₀) :
    sinogramForwardModel A x η ω = A x + η ω := rfl

/-- Geometric predicate stating that a coordinate subset $\Omega \subseteq \iota \times \kappa$
masks entire projection angles (`supplement.tex:123`): for every angle $i$ and detector elements
$j, j'$, $(i, j) \in \Omega \iff (i, j') \in \Omega$. -/
def IsAngleSaturated {ι κ : Type*} (Ω : Finset (ι × κ)) : Prop :=
  ∀ i : ι, ∀ j j' : κ, (i, j) ∈ Ω ↔ (i, j') ∈ Ω

@[simp]
theorem isAngleSaturated_iff {ι κ : Type*} (Ω : Finset (ι × κ)) :
    IsAngleSaturated Ω ↔ ∀ i : ι, ∀ j j' : κ, (i, j) ∈ Ω ↔ (i, j') ∈ Ω := Iff.rfl

/-- Every angular residue part $\Omega_{\mathrm{ang}}^a$ is angle-saturated. -/
theorem isAngleSaturated_angularPart (m n s : ℕ) (a : Fin s) :
    IsAngleSaturated (angularPart m n s a) :=
  fun _ _ _ ↦ mem_angularPart_iff_same_angle

/-- Every part of `angularSplitPartition` is angle-saturated. -/
theorem isAngleSaturated_of_mem_angularSplitPartition {m n s : ℕ} {hs : 0 < s}
    {Ω : Finset (Fin m × Fin n)} (hΩ : Ω ∈ (angularSplitPartition m n s hs).parts) :
    IsAngleSaturated Ω :=
  angularSplitPartition_mem_iff_same_angle hΩ

/-- Every part of `angularPartition` ($\mathcal{P}_{\mathrm{ang}}^d$) is angle-saturated. -/
theorem isAngleSaturated_of_mem_angularPartition {m n d : ℕ} {hd : 0 < d}
    {Ω : Finset (Fin m × Fin n)} (hΩ : Ω ∈ (angularPartition m n d hd).parts) :
    IsAngleSaturated Ω :=
  angularSplitPartition_mem_iff_same_angle hΩ

/-- Every part of an irregular angular partition is angle-saturated. -/
theorem IsIrregularAngularPartition.isAngleSaturated {M n s : ℕ} {hs : 0 < s}
    {P : Finpartition (Finset.univ : Finset (Fin (s * M) × Fin n))}
    (hP : IsIrregularAngularPartition hs P) {Ω : Finset (Fin (s * M) × Fin n)}
    (hΩ : Ω ∈ P.parts) :
    IsAngleSaturated Ω :=
  hP.mem_iff_same_angle hΩ

/-- Projection-angle slice set $\{i \in \iota \mid \exists j \in \kappa,\; (i, j) \in \Omega\}$
underlying an angle-saturated sinogram mask. -/
def activeAngles {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Ω : Finset (ι × κ)) : Finset ι :=
  Finset.univ.filter fun i : ι ↦ ∃ j : κ, (i, j) ∈ Ω

@[simp]
theorem mem_activeAngles_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Ω : Finset (ι × κ)} {i : ι} :
    i ∈ activeAngles Ω ↔ ∃ j : κ, (i, j) ∈ Ω := by
  simp [activeAngles]

theorem mem_of_mem_activeAngles_of_isAngleSaturated {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {Ω : Finset (ι × κ)} (hΩ : IsAngleSaturated Ω)
    {i : ι} (j : κ) :
    (i, j) ∈ Ω ↔ i ∈ activeAngles Ω := by
  rw [mem_activeAngles_iff]
  exact ⟨fun hij ↦ ⟨j, hij⟩, fun ⟨j', hij'⟩ ↦ (hΩ i j j').mpr hij'⟩

end ForwardModelAndAngleSaturation

section RowGaussianIndependence

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}

private lemma integrable_finsetSum_fun {α : Type*} (s : Finset α)
    {f : α → Ω₀ → ℝ} (hf : ∀ a ∈ s, Integrable (f a) μ) :
    Integrable (fun ω ↦ ∑ a ∈ s, f a ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ b ∈ insert a s, f b ω) = fun ω ↦ f a ω + ∑ b ∈ s, f b ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma memLp_finsetSum_fun {α : Type*} (s : Finset α)
    {f : α → Ω₀ → ℝ} {p : ENNReal} (hf : ∀ a ∈ s, MemLp (f a) p μ) :
    MemLp (fun ω ↦ ∑ a ∈ s, f a ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MemLp.zero']
  | insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ b ∈ insert a s, f b ω) = fun ω ↦ f a ω + ∑ b ∈ s, f b ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_finsetSum_fun {X α : Type*} [TopologicalSpace X]
    (s : Finset α) {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Measurability of `maskSinogram Ω` as a map on sinogram matrices. -/
theorem measurable_maskSinogram {ι κ : Type*} (Ω : Finset (ι × κ)) :
    Measurable (maskSinogram Ω : Matrix ι κ ℝ → Matrix ι κ ℝ) := by
  classical
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  by_cases hij : (i, j) ∈ Ω
  · have hfun : (fun M : Matrix ι κ ℝ ↦ maskSinogram Ω M i j) = fun M ↦ M i j := by
      ext M
      exact maskSinogram_apply_of_mem M hij
    rw [hfun]
    exact Matrix.measurable_apply
  · have hfun : (fun M : Matrix ι κ ℝ ↦ maskSinogram Ω M i j) = fun _ ↦ 0 := by
      ext M
      exact maskSinogram_apply_of_notMem M hij
    rw [hfun]
    exact measurable_const

private noncomputable def reconstructMaskedFromActiveAngles {ι κ : Type*} [DecidableEq ι]
    (S : Finset ι) (rows : S → κ → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ if hi : i ∈ S then rows ⟨i, hi⟩ j else 0

private lemma measurable_reconstructMaskedFromActiveAngles {ι κ : Type*} [DecidableEq ι]
    (S : Finset ι) :
    Measurable (reconstructMaskedFromActiveAngles S : (S → κ → ℝ) → Matrix ι κ ℝ) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  by_cases hi : i ∈ S
  · have hfun : (fun rows : S → κ → ℝ ↦ reconstructMaskedFromActiveAngles S rows i j) =
        fun rows ↦ rows ⟨i, hi⟩ j := by
      ext rows
      simp [reconstructMaskedFromActiveAngles, hi]
    rw [hfun]
    exact (measurable_pi_apply j).comp (measurable_pi_apply (⟨i, hi⟩ : S))
  · have hfun : (fun rows : S → κ → ℝ ↦ reconstructMaskedFromActiveAngles S rows i j) =
        fun _ ↦ 0 := by
      ext rows
      simp [reconstructMaskedFromActiveAngles, hi]
    rw [hfun]
    exact measurable_const

/-- **Angle-Splitting Independence Lemma** (`supplement.tex:123-128`):
If a random sinogram noise field $\eta : \Omega_0 \to \mathbb{R}^{m \times n}$ has independent
projection-angle rows (`iIndepFun (fun i ω j ↦ η ω i j) μ`) and $\Omega \subseteq [m] \times [n]$
is angle-saturated (masks entire projection angles), then the masked noise $\mathbf{M}_\Omega(\eta)$
is statistically independent of the complementary masked noise $\mathbf{M}_{\Omega^c}(\eta)$. -/
theorem indepFun_maskSinogram_compl_of_isAngleSaturated {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {η : Ω₀ → Matrix ι κ ℝ}
    (hη_meas : ∀ i : ι, Measurable (fun ω (j : κ) ↦ η ω i j))
    (hη_indep : iIndepFun (fun (i : ι) ω (j : κ) ↦ η ω i j) μ)
    {Ω : Finset (ι × κ)} (hΩ : IsAngleSaturated Ω) :
    IndepFun (fun ω ↦ maskSinogram Ω (η ω)) (fun ω ↦ maskSinogram Ωᶜ (η ω)) μ := by
  let S : Finset ι := activeAngles Ω
  have hdisj : Disjoint S Sᶜ := disjoint_compl_right
  have hfin_indep :
      IndepFun (fun ω (i : S) (j : κ) ↦ η ω i.1 j)
        (fun ω (i : ↥(Sᶜ)) (j : κ) ↦ η ω i.1 j) μ :=
    hη_indep.indepFun_finset S Sᶜ hdisj hη_meas
  have hcomp := hfin_indep.comp
    (measurable_reconstructMaskedFromActiveAngles S)
    (measurable_reconstructMaskedFromActiveAngles Sᶜ)
  have hleft :
      ((reconstructMaskedFromActiveAngles S) ∘ (fun ω (i : S) (j : κ) ↦ η ω i.1 j)) =
        fun ω ↦ maskSinogram Ω (η ω) := by
    ext ω i j
    simp only [Function.comp_apply, reconstructMaskedFromActiveAngles, of_apply]
    split_ifs with hi
    · have hij : (i, j) ∈ Ω := (mem_of_mem_activeAngles_of_isAngleSaturated hΩ j).mpr hi
      exact (maskSinogram_apply_of_mem _ hij).symm
    · have hij : (i, j) ∉ Ω := fun h ↦ hi ((mem_of_mem_activeAngles_of_isAngleSaturated hΩ j).mp h)
      exact (maskSinogram_apply_of_notMem _ hij).symm
  have hright :
      ((reconstructMaskedFromActiveAngles Sᶜ) ∘ (fun ω (i : ↥(Sᶜ)) (j : κ) ↦ η ω i.1 j)) =
        fun ω ↦ maskSinogram Ωᶜ (η ω) := by
    ext ω i j
    simp only [Function.comp_apply, reconstructMaskedFromActiveAngles, of_apply]
    split_ifs with hi
    · have his : i ∉ S := Finset.mem_compl.mp hi
      have hij : (i, j) ∉ Ω := fun h ↦ his ((mem_of_mem_activeAngles_of_isAngleSaturated hΩ j).mp h)
      have hijc : (i, j) ∈ Ωᶜ := Finset.mem_compl.mpr hij
      exact (maskSinogram_apply_of_mem _ hijc).symm
    · have his : i ∈ S := by simpa using hi
      have hij : (i, j) ∈ Ω := (mem_of_mem_activeAngles_of_isAngleSaturated hΩ j).mpr his
      have hijc : (i, j) ∉ Ωᶜ := by simp [hij]
      exact (maskSinogram_apply_of_notMem _ hijc).symm
  rwa [hleft, hright] at hcomp

/-- Under a row-wise Gaussian law (`HasGaussianLaw (fun ω (j : κ) ↦ η ω i j) μ`), every entry
$\eta_{i, j}$ has finite second moment (`MemLp (fun ω ↦ η ω i j) 2 μ`), hence both $\eta_{i, j}$
and $\eta_{i, j}^2$ are integrable. -/
theorem memLp_two_entry_of_row_hasGaussianLaw {ι κ : Type*}
    {η : Ω₀ → Matrix ι κ ℝ}
    (hη_gauss : ∀ i : ι, HasGaussianLaw (fun ω (j : κ) ↦ η ω i j) μ)
    (i : ι) (j : κ) :
    MemLp (fun ω ↦ η ω i j) 2 μ := by
  have hcoord : HasGaussianLaw (fun ω ↦ η ω i j) μ := (hη_gauss i).eval j
  exact hcoord.memLp_two

/-- Every masked noise energy $\|\mathbf{M}_\Omega(\eta)\|_2^2$ is integrable whenever each row of
$\eta$ has a Gaussian law. -/
theorem integrable_frobeniusNormSq_maskSinogram_of_row_hasGaussianLaw {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    {η : Ω₀ → Matrix ι κ ℝ}
    (hη_gauss : ∀ i : ι, HasGaussianLaw (fun ω (j : κ) ↦ η ω i j) μ)
    (Ω : Finset (ι × κ)) :
    Integrable (fun ω ↦ frobeniusNormSq (maskSinogram Ω (η ω))) μ := by
  have heq : (fun ω ↦ frobeniusNormSq (maskSinogram Ω (η ω))) =
      fun ω ↦ ∑ p ∈ Ω, (η ω p.1 p.2) ^ 2 := by
    ext ω
    exact frobeniusNormSq_maskSinogram Ω (η ω)
  rw [heq]
  refine integrable_finsetSum_fun Ω fun p _ ↦ ?_
  exact (memLp_two_entry_of_row_hasGaussianLaw hη_gauss p.1 p.2).integrable_sq

/-- Per-split expected squared-error decomposition (`supplement.tex:26-163`):
for any angle-saturated subset $\Omega \subseteq \iota \times \kappa$, if $\eta$ has zero-mean
Gaussian rows that are independent across angles $\iota$, and $F_\Omega : \mathbb{R}^{\iota \times
\kappa} \to \mathbb{R}^{\iota \times \kappa}$ is a measurable sinogram predictor applied to the
complementary noisy data $\mathbf{M}_{\Omega^c}(A x + \eta)$ with square-integrable entries on
$\Omega$, then:
$$\mathbb{E}\|\mathbf{M}_\Omega F_\Omega(\mathbf{M}_{\Omega^c} y) - \mathbf{M}_\Omega y\|_2^2
  = \mathbb{E}\|\mathbf{M}_\Omega F_\Omega(\mathbf{M}_{\Omega^c} y) - \mathbf{M}_\Omega A x\|_2^2
  + \mathbb{E}\|\mathbf{M}_\Omega \eta\|_2^2.$$ -/
theorem expected_frobeniusNormSq_sub_eq_of_isAngleSaturated
    {X ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι]
    (A : X → Matrix ι κ ℝ) (x : X)
    {η : Ω₀ → Matrix ι κ ℝ}
    (hη_meas : ∀ i : ι, Measurable (fun ω (j : κ) ↦ η ω i j))
    (hη_gauss : ∀ i : ι, HasGaussianLaw (fun ω (j : κ) ↦ η ω i j) μ)
    (hη_zero : ∀ (i : ι) (j : κ), ∫ ω, η ω i j ∂μ = 0)
    (hη_indep : iIndepFun (fun (i : ι) ω (j : κ) ↦ η ω i j) μ)
    {Ω : Finset (ι × κ)} (hΩ : IsAngleSaturated Ω)
    (FΩ : Matrix ι κ ℝ → Matrix ι κ ℝ) (hFΩ_meas : Measurable FΩ)
    (hFΩ_memLp : ∀ p ∈ Ω,
      MemLp (fun ω ↦ FΩ (maskSinogram Ωᶜ (sinogramForwardModel A x η ω)) p.1 p.2) 2 μ) :
    let y := sinogramForwardModel A x η
    (∫ ω, frobeniusNormSq (maskSinogram Ω (FΩ (maskSinogram Ωᶜ (y ω))) - maskSinogram Ω (y ω)) ∂μ) =
      (∫ ω, frobeniusNormSq (maskSinogram Ω (FΩ (maskSinogram Ωᶜ (y ω))) - maskSinogram Ω (A x)) ∂μ)
        + ∫ ω, frobeniusNormSq (maskSinogram Ω (η ω)) ∂μ := by
  intro y
  have : IsProbabilityMeasure μ := (hη_gauss (Classical.arbitrary ι)).isProbabilityMeasure
  let u : Ω₀ → Matrix ι κ ℝ := fun ω ↦
    maskSinogram Ω (FΩ (maskSinogram Ωᶜ (y ω))) - maskSinogram Ω (A x)
  let v : Ω₀ → Matrix ι κ ℝ := fun ω ↦ maskSinogram Ω (η ω)
  -- Step 1 (`supplement.tex:34-53`): M_Ω y = M_Ω A x + M_Ω η, so y_Ω - M_Ω y = u - v
  have hdiff : ∀ ω,
      maskSinogram Ω (FΩ (maskSinogram Ωᶜ (y ω))) - maskSinogram Ω (y ω) = u ω - v ω := by
    intro ω
    ext i j
    simp only [u, v, y, sinogramForwardModel, Matrix.sub_apply, maskSinogram_add, Matrix.add_apply]
    ring
  -- Step 2 (`supplement.tex:55-83`): Pointwise polarization identity
  have hexpand : ∀ ω,
      frobeniusNormSq (maskSinogram Ω (FΩ (maskSinogram Ωᶜ (y ω))) - maskSinogram Ω (y ω)) =
        frobeniusNormSq (u ω) + frobeniusNormSq (v ω) - 2 * frobeniusInner (u ω) (v ω) := by
    intro ω
    rw [hdiff ω, frobeniusNormSq_sub]
  -- Step 3 (`supplement.tex:120-131`): u ω is a measurable function of M_{Ωᶜ}(η ω), hence
  -- independent of v ω = M_Ω(η ω)
  have hindep_masks :
      IndepFun (fun ω ↦ maskSinogram Ωᶜ (η ω)) (fun ω ↦ maskSinogram Ω (η ω)) μ :=
    (indepFun_maskSinogram_compl_of_isAngleSaturated hη_meas hη_indep hΩ).symm
  let φ : Matrix ι κ ℝ → Matrix ι κ ℝ := fun z ↦
    maskSinogram Ω (FΩ (maskSinogram Ωᶜ (A x) + z)) - maskSinogram Ω (A x)
  have hφ_meas : Measurable φ := by
    have hshift : Measurable fun z : Matrix ι κ ℝ ↦ maskSinogram Ωᶜ (A x) + z :=
      Measurable.of_eval_matrix _ fun i j ↦ measurable_const.add Matrix.measurable_apply
    have hinner_meas : Measurable fun z : Matrix ι κ ℝ ↦
        maskSinogram Ω (FΩ (maskSinogram Ωᶜ (A x) + z)) :=
      (measurable_maskSinogram Ω).comp (hFΩ_meas.comp hshift)
    exact Measurable.of_eval_matrix _ fun i j ↦
      (Matrix.measurable_apply.comp hinner_meas).sub measurable_const
  have hu_eq : u = φ ∘ (fun ω ↦ maskSinogram Ωᶜ (η ω)) := by
    ext ω i j
    simp only [u, φ, Function.comp_apply, y, sinogramForwardModel, maskSinogram_add]
  have hindep_uv : IndepFun u v μ := by
    rw [hu_eq]
    exact hindep_masks.comp hφ_meas measurable_id
  -- Step 4: Integrability of ‖u‖², ‖v‖², and each cross-product u_{i,j} v_{i,j}, plus vanishing of
  -- E[u_{i,j} v_{i,j}] = E[u_{i,j}] * E[v_{i,j}] = E[u_{i,j}] * 0 = 0 (`supplement.tex:132-142`)
  have hu_memLp : ∀ p ∈ Ω, MemLp (fun ω ↦ u ω p.1 p.2) 2 μ := by
    intro p hp
    have heq_p : (fun ω ↦ u ω p.1 p.2) =
        fun ω ↦ FΩ (maskSinogram Ωᶜ (y ω)) p.1 p.2 - A x p.1 p.2 := by
      ext ω
      dsimp only [u]
      rw [Matrix.sub_apply, maskSinogram_apply_of_mem _ hp, maskSinogram_apply_of_mem _ hp]
    rw [heq_p]
    exact (hFΩ_memLp p hp).sub (memLp_const (A x p.1 p.2))
  have hv_memLp : ∀ p ∈ Ω, MemLp (fun ω ↦ v ω p.1 p.2) 2 μ := by
    intro p hp
    have heq_p : (fun ω ↦ v ω p.1 p.2) = fun ω ↦ η ω p.1 p.2 := by
      ext ω
      exact maskSinogram_apply_of_mem (η ω) hp
    rw [heq_p]
    exact memLp_two_entry_of_row_hasGaussianLaw hη_gauss p.1 p.2
  have hint_u : Integrable (fun ω ↦ frobeniusNormSq (u ω)) μ := by
    have hu_mask : ∀ ω, u ω = maskSinogram Ω (u ω) := by
      intro ω
      dsimp only [u]
      rw [maskSinogram_sub, maskSinogram_idem, maskSinogram_idem]
    have heq_u : (fun ω ↦ frobeniusNormSq (u ω)) = fun ω ↦ ∑ p ∈ Ω, (u ω p.1 p.2) ^ 2 := by
      ext ω
      conv_lhs => rw [hu_mask ω]
      exact frobeniusNormSq_maskSinogram Ω (u ω)
    rw [heq_u]
    exact integrable_finsetSum_fun Ω fun p hp ↦ (hu_memLp p hp).integrable_sq
  have hint_v : Integrable (fun ω ↦ frobeniusNormSq (v ω)) μ :=
    integrable_frobeniusNormSq_maskSinogram_of_row_hasGaussianLaw hη_gauss Ω
  have hinner_eq : ∀ ω, frobeniusInner (u ω) (v ω) = ∑ p ∈ Ω, u ω p.1 p.2 * v ω p.1 p.2 := by
    intro ω
    have hu_mask : u ω = maskSinogram Ω (u ω) := by
      dsimp only [u]
      rw [maskSinogram_sub, maskSinogram_idem, maskSinogram_idem]
    have hv_mask : v ω = maskSinogram Ω (v ω) := by
      dsimp only [v]
      rw [maskSinogram_idem]
    conv_lhs => rw [hu_mask, hv_mask]
    exact frobeniusInner_maskSinogram Ω (u ω) (v ω)
  have hint_prod : ∀ p ∈ Ω, Integrable (fun ω ↦ u ω p.1 p.2 * v ω p.1 p.2) μ := by
    intro p hp
    have hind_p : IndepFun (fun ω ↦ u ω p.1 p.2) (fun ω ↦ v ω p.1 p.2) μ :=
      hindep_uv.comp Matrix.measurable_apply Matrix.measurable_apply
    exact hind_p.integrable_mul ((hu_memLp p hp).integrable one_le_two)
      ((hv_memLp p hp).integrable one_le_two)
  have hint_inner : Integrable (fun ω ↦ frobeniusInner (u ω) (v ω)) μ := by
    simp_rw [hinner_eq]
    exact integrable_finsetSum_fun Ω hint_prod
  have hcross_zero : ∫ ω, frobeniusInner (u ω) (v ω) ∂μ = 0 := by
    simp_rw [hinner_eq]
    rw [integral_finsetSum Ω hint_prod]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hind_p : IndepFun (fun ω ↦ u ω p.1 p.2) (fun ω ↦ v ω p.1 p.2) μ :=
      hindep_uv.comp Matrix.measurable_apply Matrix.measurable_apply
    rw [hind_p.integral_fun_mul_eq_mul_integral
      (hu_memLp p hp).aestronglyMeasurable (hv_memLp p hp).aestronglyMeasurable]
    have hv_zero : ∫ ω, v ω p.1 p.2 ∂μ = 0 := by
      have hv_p : (fun ω ↦ v ω p.1 p.2) = fun ω ↦ η ω p.1 p.2 := by
        ext ω
        exact maskSinogram_apply_of_mem (η ω) hp
      rw [hv_p]
      exact hη_zero p.1 p.2
    change (∫ ω, u ω p.1 p.2 ∂μ) * (∫ ω, v ω p.1 p.2 ∂μ) = 0
    rw [hv_zero, mul_zero]
  -- Step 5 (`supplement.tex:85-117,144-163`): Combine expectations
  simp_rw [hexpand]
  have hint_uv : Integrable (fun ω ↦ frobeniusNormSq (u ω) + frobeniusNormSq (v ω)) μ :=
    hint_u.add hint_v
  have hint_2inner : Integrable (fun ω ↦ 2 * frobeniusInner (u ω) (v ω)) μ :=
    hint_inner.const_mul 2
  rw [integral_sub hint_uv hint_2inner, integral_add hint_u hint_v, integral_const_mul,
    hcross_zero, mul_zero, sub_zero]

/-- **Expected minimization error under angular splitting (general angle-saturated partition)**
(`manuscript.tex:404-441`, proof in `supplement.tex:25-166`):
Let $y(\omega) = A x + \eta(\omega)$ where $\eta$ is zero-mean Gaussian noise that is independent
across projection angles `Fin m` (`iIndepFun (fun i ω j ↦ η ω i j) μ`) and may have arbitrary
intra-angle detector correlations (`HasGaussianLaw (fun ω j ↦ η ω i j) μ`). Then for any
angle-saturated partition $\mathcal{P}_{\mathrm{ang}}$ (including regular
$\mathcal{P}_{\mathrm{ang}}^d$ and irregular angular partitions), the expected data-domain
objective decomposes into clean reconstruction error plus parameter-independent noise energy:
$$\sum_{\Omega \in \mathcal{P}_{\mathrm{ang}}} \mathbb{E}\|\mathbf{M}_\Omega A(f_\theta((B \circ
  g^{\Omega^c})(\mathbf{M}_{\Omega^c} y))) - \mathbf{M}_\Omega y\|_2^2
  = \sum_{\Omega \in \mathcal{P}_{\mathrm{ang}}} \mathbb{E}\|\mathbf{M}_\Omega A(f_\theta((B \circ
    g^{\Omega^c})(\mathbf{M}_{\Omega^c} y))) - \mathbf{M}_\Omega A x\|_2^2
  + \sum_{\Omega \in \mathcal{P}_{\mathrm{ang}}} \mathbb{E}\|\mathbf{M}_\Omega \eta\|_2^2.$$ -/
theorem expected_error_of_angleSaturatedPartition
    {X : Type*} {m n : ℕ} [NeZero m]
    (P : Finpartition (Finset.univ : Finset (Fin m × Fin n)))
    (hP : ∀ Ω ∈ P.parts, IsAngleSaturated Ω)
    (A : X → Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ → X)
    (g : Finset (Fin m × Fin n) → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (fθ : X → X) (x : X)
    {η : Ω₀ → Matrix (Fin m) (Fin n) ℝ}
    (hη_meas : ∀ i : Fin m, Measurable (fun ω (j : Fin n) ↦ η ω i j))
    (hη_gauss : ∀ i : Fin m, HasGaussianLaw (fun ω (j : Fin n) ↦ η ω i j) μ)
    (hη_zero : ∀ (i : Fin m) (j : Fin n), ∫ ω, η ω i j ∂μ = 0)
    (hη_indep : iIndepFun (fun (i : Fin m) ω (j : Fin n) ↦ η ω i j) μ)
    (hpred_meas : ∀ Ω ∈ P.parts, Measurable fun z : Matrix (Fin m) (Fin n) ℝ ↦
      A (fθ (B (g Ω z))))
    (hpred_memLp : ∀ Ω ∈ P.parts, ∀ p ∈ Ω,
      MemLp (fun ω ↦ A (fθ (B (g Ω (maskSinogram Ωᶜ (sinogramForwardModel A x η ω)))))
        p.1 p.2) 2 μ) :
    let y := sinogramForwardModel A x η
    (∑ Ω ∈ P.parts,
      ∫ ω, frobeniusNormSq
        (maskSinogram Ω (A (fθ (B (g Ω (maskSinogram Ωᶜ (y ω)))))) -
          maskSinogram Ω (y ω)) ∂μ) =
      (∑ Ω ∈ P.parts,
        ∫ ω, frobeniusNormSq
          (maskSinogram Ω (A (fθ (B (g Ω (maskSinogram Ωᶜ (y ω)))))) -
            maskSinogram Ω (A x)) ∂μ) +
        ∑ Ω ∈ P.parts, ∫ ω, frobeniusNormSq (maskSinogram Ω (η ω)) ∂μ := by
  intro y
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Ω hΩ ↦ ?_
  exact expected_frobeniusNormSq_sub_eq_of_isAngleSaturated A x hη_meas hη_gauss hη_zero hη_indep
    (hP Ω hΩ) (fun z ↦ A (fθ (B (g Ω z)))) (hpred_meas Ω hΩ) (hpred_memLp Ω hΩ)

/-- **Expected minimization error under regular angular splitting $\mathcal{P}_{\mathrm{ang}}^d$**
(`manuscript.tex:404-441`, specialized directly to
`angularPartition m n d hd`). -/
theorem expected_error_angularPartition
    {X : Type*} {m n d : ℕ} [NeZero m] (hd : 0 < d)
    (A : X → Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ → X)
    (g : Finset (Fin m × Fin n) → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (fθ : X → X) (x : X)
    {η : Ω₀ → Matrix (Fin m) (Fin n) ℝ}
    (hη_meas : ∀ i : Fin m, Measurable (fun ω (j : Fin n) ↦ η ω i j))
    (hη_gauss : ∀ i : Fin m, HasGaussianLaw (fun ω (j : Fin n) ↦ η ω i j) μ)
    (hη_zero : ∀ (i : Fin m) (j : Fin n), ∫ ω, η ω i j ∂μ = 0)
    (hη_indep : iIndepFun (fun (i : Fin m) ω (j : Fin n) ↦ η ω i j) μ)
    (hpred_meas : ∀ Ω ∈ (angularPartition m n d hd).parts,
      Measurable fun z : Matrix (Fin m) (Fin n) ℝ ↦ A (fθ (B (g Ω z))))
    (hpred_memLp : ∀ Ω ∈ (angularPartition m n d hd).parts, ∀ p ∈ Ω,
      MemLp (fun ω ↦ A (fθ (B (g Ω (maskSinogram Ωᶜ (sinogramForwardModel A x η ω)))))
        p.1 p.2) 2 μ) :
    let P := angularPartition m n d hd
    let y := sinogramForwardModel A x η
    (∑ Ω ∈ P.parts,
      ∫ ω, frobeniusNormSq
        (maskSinogram Ω (A (fθ (B (g Ω (maskSinogram Ωᶜ (y ω)))))) -
          maskSinogram Ω (y ω)) ∂μ) =
      (∑ Ω ∈ P.parts,
        ∫ ω, frobeniusNormSq
          (maskSinogram Ω (A (fθ (B (g Ω (maskSinogram Ωᶜ (y ω)))))) -
            maskSinogram Ω (A x)) ∂μ) +
        ∑ Ω ∈ P.parts, ∫ ω, frobeniusNormSq (maskSinogram Ω (η ω)) ∂μ :=
  expected_error_of_angleSaturatedPartition (angularPartition m n d hd)
    (fun _ hΩ ↦ isAngleSaturated_of_mem_angularPartition hΩ)
    A B g fθ x hη_meas hη_gauss hη_zero hη_indep hpred_meas hpred_memLp

/-- The parameter-independent noise-energy sum in `expected_error_angularPartition` collects into
the total expected sinogram noise energy $\mathbb{E}\|\eta\|_2^2$ (`manuscript.tex:445-446`),
confirming that intra-angle detector correlations shift the expected angular-splitting objective
only by the constant $\mathbb{E}\|\eta\|_2^2$ independent of $\theta$. -/
theorem sum_parts_expected_noise_energy_eq
    {m n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin m × Fin n)))
    {η : Ω₀ → Matrix (Fin m) (Fin n) ℝ}
    (hη_gauss : ∀ i : Fin m, HasGaussianLaw (fun ω (j : Fin n) ↦ η ω i j) μ) :
    (∑ Ω ∈ P.parts, ∫ ω, frobeniusNormSq (maskSinogram Ω (η ω)) ∂μ) =
      ∫ ω, frobeniusNormSq (η ω) ∂μ := by
  rw [← integral_finsetSum P.parts
    (fun Ω _ ↦ integrable_frobeniusNormSq_maskSinogram_of_row_hasGaussianLaw hη_gauss Ω)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact sum_parts_frobeniusNormSq_maskSinogram P (η ω)

end RowGaussianIndependence

section IntendedDomainNonVacuity

/-- Concrete non-diagonal $2 \times 2$ intra-angle covariance matrix $\Sigma = K K^T$ with
$K = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$, i.e. $\Sigma = \begin{pmatrix} 2 & 1 \\ 1 & 1
\end{pmatrix}$, modeling genuine scintillator-blur correlation between adjacent detector elements
within each projection angle (`manuscript.tex:402,461`). -/
def correlatedScintillatorKernel : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 ∨ j = 1 then 1 else 0

/-- Positive-semidefinite non-diagonal detector covariance $\Sigma = K K^T$. -/
def correlatedScintillatorCovariance : Matrix (Fin 2) (Fin 2) ℝ :=
  correlatedScintillatorKernel * correlatedScintillatorKernelᵀ

theorem posSemidef_correlatedScintillatorCovariance :
    correlatedScintillatorCovariance.PosSemidef := by
  rw [correlatedScintillatorCovariance, ← conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose correlatedScintillatorKernel

/-- Off-diagonal detector covariance is strictly nonzero ($\Sigma_{0, 1} = 1 \neq 0$), confirming
that adjacent detector elements within the same projection angle are genuinely correlated. -/
theorem correlatedScintillatorCovariance_offDiag_ne_zero :
    correlatedScintillatorCovariance 0 1 = 1 := by
  simp [correlatedScintillatorCovariance, correlatedScintillatorKernel, Matrix.mul_apply]

/-- Concrete probability measure on `Fin m → EuclideanSpace ℝ (Fin 2)` whose rows are independent
draws from `multivariateGaussian 0 correlatedScintillatorCovariance` (`manuscript.tex:409`). -/
noncomputable def correlatedScintillatorMeasure (m : ℕ) :
    Measure (Fin m → EuclideanSpace ℝ (Fin 2)) :=
  Measure.pi fun _ : Fin m ↦ multivariateGaussian 0 correlatedScintillatorCovariance

/-- Canonical random noise sinogram $\eta(\omega)_{i, j} = \omega_i(j)$ on the product Gaussian
space `Fin m → EuclideanSpace ℝ (Fin 2)`. -/
def correlatedScintillatorNoise (m : ℕ) (ω : Fin m → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin m) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ ω i j

/-- **Intended-domain joint non-vacuity witness for `expected_error_angularPartition`**:
On a sparse-view sinogram with $m = 4$ projection angles, $n = 2$ detector bins, base factor
$d = 2$ ($s = 4$ angular splits), nontrivial forward/FBP operators $A, B$, linear-interpolation
preprocessing $g = \mathrm{interpPreproc}\;\kappa_{\mathrm{ang}}$, and nontrivial linear
reconstruction network $f_\theta$, the correlated scintillator Gaussian measure satisfies **all**
hypotheses of `expected_error_angularPartition` simultaneously while having strictly nonzero
intra-angle detector covariance $\mathrm{Cov}(\eta_{i, 0}, \eta_{i, 1}) = 1 \neq 0$ on every
projection angle $i$. -/
theorem exists_correlated_scintillator_expected_error_witness :
    let μ := correlatedScintillatorMeasure 4
    let η := correlatedScintillatorNoise 4
    let P := angularPartition 4 2 2 (by decide)
    let A : Matrix (Fin 4) (Fin 2) ℝ → Matrix (Fin 4) (Fin 2) ℝ := fun x ↦ (2 : ℝ) • x
    let B : Matrix (Fin 4) (Fin 2) ℝ → Matrix (Fin 4) (Fin 2) ℝ := fun y ↦ (1 / 2 : ℝ) • y
    let g := interpPreproc angularKernel
    let fθ : Matrix (Fin 4) (Fin 2) ℝ → Matrix (Fin 4) (Fin 2) ℝ := fun x ↦ (1 / 2 : ℝ) • x
    let x₀ : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of 1
    let y := sinogramForwardModel A x₀ η
    (∀ i : Fin 4, Measurable (fun ω (j : Fin 2) ↦ η ω i j)) ∧
    (∀ i : Fin 4, HasGaussianLaw (fun ω (j : Fin 2) ↦ η ω i j) μ) ∧
    (∀ (i : Fin 4) (j : Fin 2), ∫ ω, η ω i j ∂μ = 0) ∧
    iIndepFun (fun (i : Fin 4) ω (j : Fin 2) ↦ η ω i j) μ ∧
    (∀ i : Fin 4, cov[fun ω ↦ η ω i 0, fun ω ↦ η ω i 1; μ] = 1) ∧
    (∑ Ω ∈ P.parts, ∫ ω,
        frobeniusNormSq (maskSinogram Ω (A (fθ (B (g Ω (maskSinogram Ωᶜ (y ω)))))) -
          maskSinogram Ω (y ω)) ∂μ) =
      (∑ Ω ∈ P.parts, ∫ ω,
          frobeniusNormSq (maskSinogram Ω (A (fθ (B (g Ω (maskSinogram Ωᶜ (y ω)))))) -
            maskSinogram Ω (A x₀)) ∂μ) +
        ∑ Ω ∈ P.parts, ∫ ω, frobeniusNormSq (maskSinogram Ω (η ω)) ∂μ := by
  intro μ η P A B g fθ x₀ y
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) :=
    multivariateGaussian 0 correlatedScintillatorCovariance
  have hPSD : correlatedScintillatorCovariance.PosSemidef :=
    posSemidef_correlatedScintillatorCovariance
  have hrow_mp : ∀ i : Fin 4, MeasurePreserving (Function.eval i) μ ν :=
    fun i ↦ MeasureTheory.measurePreserving_eval (fun _ : Fin 4 ↦ ν) i
  have hmeas_row : ∀ i : Fin 4, Measurable (fun ω (j : Fin 2) ↦ η ω i j) := by
    intro i
    refine Measurable.of_eval fun j ↦ ?_
    exact (EuclideanSpace.proj j).continuous.measurable.comp (measurable_pi_apply i)
  have hgauss_row : ∀ i : Fin 4, HasGaussianLaw (fun ω (j : Fin 2) ↦ η ω i j) μ := by
    intro i
    have hlaw_eucl : HasLaw (Function.eval i) ν μ := (hrow_mp i).hasLaw
    have hgauss_eucl : HasGaussianLaw (Function.eval i) μ := hlaw_eucl.hasGaussianLaw
    exact hgauss_eucl.map_fun (EuclideanSpace.equiv (ι := Fin 2) (𝕜 := ℝ)).toContinuousLinearMap
  have : IsProbabilityMeasure μ := (hgauss_row 0).isProbabilityMeasure
  have hzero_row : ∀ (i : Fin 4) (j : Fin 2), ∫ ω, η ω i j ∂μ = 0 := by
    intro i j
    have hproj_mp : MeasurePreserving (fun v : EuclideanSpace ℝ (Fin 2) ↦ v j) ν
        (gaussianReal ((0 : EuclideanSpace ℝ (Fin 2)) j)
          (correlatedScintillatorCovariance j j).toNNReal) :=
      measurePreserving_eval_multivariateGaussian hPSD (μ := 0) (i := j)
    have hcomp_mp := hproj_mp.comp (hrow_mp i)
    have h0 : ((0 : EuclideanSpace ℝ (Fin 2)) j) = 0 := rfl
    rw [h0] at hcomp_mp
    have hlaw_ij : HasLaw (fun ω ↦ η ω i j)
        (gaussianReal 0 (correlatedScintillatorCovariance j j).toNNReal) μ := by
      simpa [η, correlatedScintillatorNoise, Function.comp_def] using hcomp_mp.hasLaw
    have heq_int := hlaw_ij.integral_comp (f := id) measurable_id.aestronglyMeasurable
    simpa using heq_int.trans integral_id_gaussianReal
  have hindep_row : iIndepFun (fun (i : Fin 4) ω (j : Fin 2) ↦ η ω i j) μ := by
    let projFun : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ) :=
      fun v j ↦ v j
    have hproj_meas : Measurable projFun :=
      Measurable.of_eval fun j ↦ (EuclideanSpace.proj j).continuous.measurable
    simpa [μ, η, correlatedScintillatorMeasure, correlatedScintillatorNoise, projFun] using
      iIndepFun_pi (μ := fun _ : Fin 4 ↦ ν) (X := fun _ ↦ projFun)
        (fun _ ↦ hproj_meas.aemeasurable)
  have hcov_row : ∀ i : Fin 4, cov[fun ω ↦ η ω i 0, fun ω ↦ η ω i 1; μ] = 1 := by
    intro i
    have hcov_nu : cov[fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0, fun v ↦ v 1; ν] =
        correlatedScintillatorCovariance 0 1 :=
      covariance_eval_multivariateGaussian hPSD 0 1
    have hcov_pull : cov[fun ω ↦ η ω i 0, fun ω ↦ η ω i 1; μ] =
        cov[fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0, fun v ↦ v 1; ν] := by
      have hm0 :
          AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
            (μ.map (Function.eval i)) := by
        rw [(hrow_mp i).map_eq]
        exact (EuclideanSpace.proj 0).continuous.measurable.aestronglyMeasurable
      have hm1 :
          AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1)
            (μ.map (Function.eval i)) := by
        rw [(hrow_mp i).map_eq]
        exact (EuclideanSpace.proj 1).continuous.measurable.aestronglyMeasurable
      have hmap := covariance_map_fun hm0 hm1 (measurable_pi_apply i).aemeasurable
      rw [(hrow_mp i).map_eq] at hmap
      simpa [η, correlatedScintillatorNoise] using hmap.symm
    rw [hcov_pull, hcov_nu, correlatedScintillatorCovariance_offDiag_ne_zero]
  -- Continuity & linear combination structure give Measurable + MemLp 2 for A ∘ fθ ∘ B ∘ g Ω
  have hcont_conv : Continuous fun z : Matrix (Fin 4) (Fin 2) ℝ ↦
      sinogramConv3x3 z angularKernel := by
    refine continuous_matrix fun r c ↦ ?_
    simp_rw [sinogramConv3x3_apply]
    refine continuous_finsetSum_fun Finset.univ fun a _ ↦
      continuous_finsetSum_fun Finset.univ fun b _ ↦ ?_
    split_ifs with hr hc
    · have hentry_cont : Continuous fun z : Matrix (Fin 4) (Fin 2) ℝ ↦
          z ⟨((r.1 : ℤ) + (a.1 : ℤ) - 1).toNat, by omega⟩
            ⟨((c.1 : ℤ) + (b.1 : ℤ) - 1).toNat, by omega⟩ :=
        (continuous_apply _).comp (continuous_apply _)
      exact hentry_cont.mul continuous_const
    · exact continuous_const
    · exact continuous_const
  have hcont_mask : ∀ Ω : Finset (Fin 4 × Fin 2),
      Continuous (maskSinogram Ω : Matrix (Fin 4) (Fin 2) ℝ → Matrix (Fin 4) (Fin 2) ℝ) := by
    intro Ω
    refine continuous_matrix fun r c ↦ ?_
    by_cases hrc : (r, c) ∈ Ω
    · have hfun : (fun z : Matrix (Fin 4) (Fin 2) ℝ ↦ maskSinogram Ω z r c) = fun z ↦ z r c := by
        ext z; exact maskSinogram_apply_of_mem z hrc
      rw [hfun]
      exact (continuous_apply c).comp (continuous_apply r)
    · have hfun : (fun z : Matrix (Fin 4) (Fin 2) ℝ ↦ maskSinogram Ω z r c) = fun _ ↦ 0 := by
        ext z; exact maskSinogram_apply_of_notMem z hrc
      rw [hfun]
      exact continuous_const
  have hpred_meas : ∀ Ω ∈ P.parts,
      Measurable fun z : Matrix (Fin 4) (Fin 2) ℝ ↦ A (fθ (B (g Ω z))) := by
    intro Ω _
    have hcont : Continuous fun z : Matrix (Fin 4) (Fin 2) ℝ ↦ A (fθ (B (g Ω z))) := by
      have hg : (fun z : Matrix (Fin 4) (Fin 2) ℝ ↦ A (fθ (B (g Ω z)))) =
          fun z ↦ (2 : ℝ) • ((1 / 2 : ℝ) • ((1 / 2 : ℝ) •
            (maskSinogram Ω (sinogramConv3x3 z angularKernel) + maskSinogram Ωᶜ z))) := by
        ext z i j
        dsimp only [A, fθ, B, g]
        rw [interpPreproc_def]
      rw [hg]
      exact (((((hcont_mask Ω).comp hcont_conv).add (hcont_mask Ωᶜ)).const_smul
        (1 / 2 : ℝ)).const_smul (1 / 2 : ℝ)).const_smul (2 : ℝ)
    exact hcont.measurable
  have hentry_memLp : ∀ (r : Fin 4) (c : Fin 2),
      MemLp (fun ω ↦ y ω r c) 2 μ := by
    intro r c
    have heq_y : (fun ω ↦ y ω r c) = fun ω ↦ A x₀ r c + η ω r c := by
      ext ω
      rfl
    rw [heq_y]
    exact (memLp_const (A x₀ r c)).add (memLp_two_entry_of_row_hasGaussianLaw hgauss_row r c)
  have hmask_memLp : ∀ (Ω' : Finset (Fin 4 × Fin 2)) (r : Fin 4) (c : Fin 2),
      MemLp (fun ω ↦ maskSinogram Ω' (y ω) r c) 2 μ := by
    intro Ω' r c
    by_cases hrc : (r, c) ∈ Ω'
    · have heq : (fun ω ↦ maskSinogram Ω' (y ω) r c) = fun ω ↦ y ω r c := by
        ext ω; exact maskSinogram_apply_of_mem _ hrc
      rw [heq]
      exact hentry_memLp r c
    · have heq : (fun ω ↦ maskSinogram Ω' (y ω) r c) = fun _ ↦ 0 := by
        ext ω; exact maskSinogram_apply_of_notMem _ hrc
      rw [heq]
      exact memLp_const 0
  have hconv_memLp : ∀ (Ω' : Finset (Fin 4 × Fin 2)) (r : Fin 4) (c : Fin 2),
      MemLp (fun ω ↦ sinogramConv3x3 (maskSinogram Ω' (y ω)) angularKernel r c) 2 μ := by
    intro Ω' r c
    simp_rw [sinogramConv3x3_apply]
    refine memLp_finsetSum_fun Finset.univ fun a _ ↦
      memLp_finsetSum_fun Finset.univ fun b _ ↦ ?_
    split_ifs with hr hc
    · exact (hmask_memLp Ω' ⟨_, by omega⟩ ⟨_, by omega⟩).mul_const _
    · exact memLp_const 0
    · exact memLp_const 0
  have hpred_memLp : ∀ Ω ∈ P.parts, ∀ p ∈ Ω,
      MemLp (fun ω ↦ A (fθ (B (g Ω (maskSinogram Ωᶜ (y ω))))) p.1 p.2) 2 μ := by
    intro Ω _ p _
    have heq_p : (fun ω ↦ A (fθ (B (g Ω (maskSinogram Ωᶜ (y ω))))) p.1 p.2) =
        fun ω ↦ (1 / 2 : ℝ) *
          (maskSinogram Ω (sinogramConv3x3 (maskSinogram Ωᶜ (y ω)) angularKernel) p.1 p.2 +
            maskSinogram Ωᶜ (maskSinogram Ωᶜ (y ω)) p.1 p.2) := by
      ext ω
      dsimp only [A, fθ, B, g]
      rw [interpPreproc_def]
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring
    rw [heq_p]
    refine MemLp.const_mul ?_ (1 / 2 : ℝ)
    refine MemLp.add ?_ ?_
    · by_cases hp : p ∈ Ω
      · have h1 : (fun ω ↦
            maskSinogram Ω (sinogramConv3x3 (maskSinogram Ωᶜ (y ω)) angularKernel) p.1 p.2) =
            fun ω ↦ sinogramConv3x3 (maskSinogram Ωᶜ (y ω)) angularKernel p.1 p.2 := by
          ext ω; exact maskSinogram_apply_of_mem _ hp
        rw [h1]
        exact hconv_memLp Ωᶜ p.1 p.2
      · have h1 : (fun ω ↦
            maskSinogram Ω (sinogramConv3x3 (maskSinogram Ωᶜ (y ω)) angularKernel) p.1 p.2) =
            fun _ ↦ 0 := by
          ext ω; exact maskSinogram_apply_of_notMem _ hp
        rw [h1]
        exact memLp_const 0
    · simp only [maskSinogram_idem]
      exact hmask_memLp Ωᶜ p.1 p.2
  refine ⟨hmeas_row, hgauss_row, hzero_row, hindep_row, hcov_row, ?_⟩
  exact expected_error_angularPartition (by decide) A B g fθ x₀
    hmeas_row hgauss_row hzero_row hindep_row hpred_meas hpred_memLp

end IntendedDomainNonVacuity

end Papers.arxiv_2607_10898
