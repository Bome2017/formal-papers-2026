module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Disorder transfer for the
   critical SK overlap law", arXiv:2609.14273, https://arxiv.org/abs/2609.14273. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SpinGlassConformalKPZ.MixedPSpin
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FiniteSupport
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.ConditionalProbability

/-!
# Critical Zero-Field Sherrington--Kirkpatrick Model, Disorder Laws, and Overlap Measures

Formalizes the finite-volume zero-field Sherrington--Kirkpatrick (SK) model at inverse temperature
$\beta = 1$ with unordered couplings, bounded symmetric variance-one disorder laws, quenched
empirical overlap measures in `TauCeti.WassersteinSpace 2 ℝ`, iterated random overlap laws in
`TauCeti.WassersteinSpace 2 (TauCeti.WassersteinSpace 2 ℝ)`, and the sample spin-glass
susceptibility.

## Main declarations

* `Papers.arxiv_2609_14273.Edge`, `Papers.arxiv_2609_14273.SpinConfig`,
  `Papers.arxiv_2609_14273.Coupling`: unordered edge type $\{1 \le i < j \le N\}$, Boolean spin
  configurations $\Sigma_N$, and disorder coupling configurations.
* `Papers.arxiv_2609_14273.skHamiltonian`, `Papers.arxiv_2609_14273.skPartition`,
  `Papers.arxiv_2609_14273.skGibbsWeight`, `Papers.arxiv_2609_14273.replicaExpect`: SK
  Hamiltonian, partition function, Gibbs weights, and $r$-replica Gibbs expectation.
* `Papers.arxiv_2609_14273.IsBoundedSymmetricUnitVar`,
  `Papers.arxiv_2609_14273.gaussianDisorder`, `Papers.arxiv_2609_14273.iidDisorder`,
  `Papers.arxiv_2609_14273.rademacherLaw`, `Papers.arxiv_2609_14273.uniformSqrtThreeLaw`,
  `Papers.arxiv_2609_14273.thinnedSignLaw`: bounded symmetric variance-one coupling class,
  product disorder laws, and concrete examples.
* `Papers.arxiv_2609_14273.quenchedOverlapMeasure`,
  `Papers.arxiv_2609_14273.quenchedOverlapLaw`,
  `Papers.arxiv_2609_14273.outerOverlapLawGaussian`,
  `Papers.arxiv_2609_14273.outerOverlapLawNu`: quenched law of $N^{1/3} R_{12}$ in
  $\mathcal{P}_2(\mathbb{R})$ and outer laws in $\mathcal{P}_2(\mathcal{P}_2(\mathbb{R}))$.
* `Papers.arxiv_2609_14273.spinGlassSusceptibility`,
  `Papers.arxiv_2609_14273.rescaledSusceptibility`: sample spin-glass susceptibility
  $\chi_{\mathrm{SG},N}^J$ and critical rescaled susceptibility $S_N^J$.

## Source correspondence

* `sk-note.tex`:
  - `\label{eq:model}` (lines 79--94): `Edge`, `SpinConfig`, `Coupling`, `skHamiltonian`,
    `skPartition`, `skGibbsWeight`, `replicaExpect`, `IsBoundedSymmetricUnitVar`,
    `gaussianDisorder`, `iidDisorder`, plus examples on lines 112--116 (`rademacherLaw`,
    `uniformSqrtThreeLaw`, `thinnedSignLaw`).
  - `\label{eq:mu}` (lines 127--143): `quenchedOverlapMeasure`, `quenchedOverlapLaw`,
    `outerOverlapLawGaussian`, `outerOverlapLawNu`.
  - `\label{eq:susceptibility}` (lines 463--475): `spinGlassSusceptibility`,
    `rescaledSusceptibility`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_14273

/-! ### Unordered Edges, Configurations, and SK Gibbs Measure -/

/-- Unordered edges $\{i, j\}$ with $1 \le i < j \le N$ on $N$ sites. -/
abbrev Edge (N : ℕ) : Type := {p : Fin N × Fin N // p.1 < p.2}

/-- Spin configuration space $\Sigma_N = \{-1, 1\}^N$ represented via `Fin N → Bool` and
`ProbabilityTheory.isingSpin`. -/
abbrev SpinConfig (N : ℕ) : Type := Fin N → Bool

/-- Coupling configuration $J = (J_{ij})_{1 \le i < j \le N}$ on unordered edges. -/
abbrev Coupling (N : ℕ) : Type := Edge N → ℝ

/-- Twice the number of unordered edges equals $N(N - 1)$. -/
theorem two_mul_card_edge (N : ℕ) : 2 * Fintype.card (Edge N) = N * (N - 1) := by
  have hcard : Fintype.card (Edge N) = Nat.choose N 2 := by
    rw [Fintype.card_subtype]
    have hbij : (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2).card =
        (Finset.powersetCard 2 (Finset.univ : Finset (Fin N))).card := by
      refine Finset.card_bij (fun p _ ↦ {p.1, p.2}) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair hp.2.ne⟩
      · intro p₁ hp₁ p₂ hp₂ h
        rw [Finset.mem_filter] at hp₁ hp₂
        have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin N)) := h ▸ Finset.mem_insert_self _ _
        have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin N)) :=
          h ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exfalso
          have := hp₁.2
          rw [h1, h2] at this
          exact lt_irrefl _ this
        · exact Prod.ext h1 h2
        · exfalso
          have hlt₁ := hp₁.2
          have hlt₂ := hp₂.2
          rw [h1, h2] at hlt₁
          exact lt_asymm hlt₁ hlt₂
        · exfalso
          have := hp₁.2
          rw [h1, h2] at this
          exact lt_irrefl _ this
      · intro s hs
        rw [Finset.mem_powersetCard, Finset.card_eq_two] at hs
        rcases hs with ⟨_, a, b, hab, rfl⟩
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact (hab rfl).elim
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_fin]
  rw [hcard, Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd]

/-- For every $N$, the number of unordered edges satisfies $2 |E_N| \le N^2$. -/
theorem two_mul_card_edge_le_sq (N : ℕ) :
    2 * Fintype.card (Edge N) ≤ N ^ 2 := by
  rw [two_mul_card_edge, sq]
  exact Nat.mul_le_mul_left N (Nat.sub_le N 1)

/-- Zero-field Sherrington--Kirkpatrick Hamiltonian at inverse temperature $1$:
$H_N^J(\sigma) = \frac{1}{\sqrt{N}} \sum_{1 \le i < j \le N} J_{ij} \sigma_i \sigma_j$. -/
noncomputable def skHamiltonian (N : ℕ) (J : Coupling N) (σ : SpinConfig N) : ℝ :=
  (Real.sqrt N)⁻¹ * ∑ e : Edge N, J e * isingSpin (σ e.1.1) * isingSpin (σ e.1.2)

lemma skHamiltonian_def (N : ℕ) (J : Coupling N) (σ : SpinConfig N) :
    skHamiltonian N J σ =
      (Real.sqrt N)⁻¹ * ∑ e : Edge N, J e * isingSpin (σ e.1.1) * isingSpin (σ e.1.2) := rfl

@[fun_prop]
theorem continuous_skHamiltonian (N : ℕ) (σ : SpinConfig N) :
    Continuous (fun J : Coupling N ↦ skHamiltonian N J σ) := by
  unfold skHamiltonian
  fun_prop

/-- Partition function $Z_N(J) = \sum_{\tau \in \Sigma_N} e^{H_N^J(\tau)}$. -/
noncomputable def skPartition (N : ℕ) (J : Coupling N) : ℝ :=
  ∑ τ : SpinConfig N, Real.exp (skHamiltonian N J τ)

lemma skPartition_def (N : ℕ) (J : Coupling N) :
    skPartition N J = ∑ τ : SpinConfig N, Real.exp (skHamiltonian N J τ) := rfl

/-- The partition function $Z_N(J)$ is strictly positive for all $N$ and $J$. -/
theorem skPartition_pos (N : ℕ) (J : Coupling N) : 0 < skPartition N J := by
  rw [skPartition_def]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

@[fun_prop]
theorem continuous_skPartition (N : ℕ) : Continuous (skPartition N) := by
  unfold skPartition
  fun_prop

/-- Gibbs probability weight $G_N^J(\sigma) = e^{H_N^J(\sigma)} / Z_N(J)$. -/
noncomputable def skGibbsWeight (N : ℕ) (J : Coupling N) (σ : SpinConfig N) : ℝ :=
  Real.exp (skHamiltonian N J σ) / skPartition N J

lemma skGibbsWeight_def (N : ℕ) (J : Coupling N) (σ : SpinConfig N) :
    skGibbsWeight N J σ = Real.exp (skHamiltonian N J σ) / skPartition N J := rfl

/-- Gibbs weights are strictly positive. -/
theorem skGibbsWeight_pos (N : ℕ) (J : Coupling N) (σ : SpinConfig N) :
    0 < skGibbsWeight N J σ :=
  div_pos (Real.exp_pos _) (skPartition_pos N J)

/-- Gibbs weights sum to $1$ over $\Sigma_N$. -/
@[simp]
theorem sum_skGibbsWeight (N : ℕ) (J : Coupling N) :
    ∑ σ : SpinConfig N, skGibbsWeight N J σ = 1 := by
  simp only [skGibbsWeight_def, ← Finset.sum_div, ← skPartition_def]
  exact div_self (skPartition_pos N J).ne'

theorem skGibbsWeight_le_one (N : ℕ) (J : Coupling N) (σ : SpinConfig N) :
    skGibbsWeight N J σ ≤ 1 := by
  rw [← sum_skGibbsWeight N J]
  exact Finset.single_le_sum (fun τ _ ↦ (skGibbsWeight_pos N J τ).le) (Finset.mem_univ σ)

@[fun_prop]
theorem continuous_skGibbsWeight (N : ℕ) (σ : SpinConfig N) :
    Continuous (fun J : Coupling N ↦ skGibbsWeight N J σ) := by
  unfold skGibbsWeight
  exact (Real.continuous_exp.comp (continuous_skHamiltonian N σ)).div
    (continuous_skPartition N) fun J ↦ (skPartition_pos N J).ne'

/-- Quenched $r$-replica Gibbs expectation
$\langle A \rangle_J = \sum_{\sigma \in \Sigma_N^r} A(\sigma) \prod_{\ell=1}^r G_N^J(\sigma^\ell)$.
-/
noncomputable def replicaExpect (N r : ℕ) (J : Coupling N)
    (A : (Fin r → SpinConfig N) → ℝ) : ℝ :=
  ∑ σ : Fin r → SpinConfig N, A σ * ∏ ℓ : Fin r, skGibbsWeight N J (σ ℓ)

lemma replicaExpect_def (N r : ℕ) (J : Coupling N) (A : (Fin r → SpinConfig N) → ℝ) :
    replicaExpect N r J A =
      ∑ σ : Fin r → SpinConfig N, A σ * ∏ ℓ : Fin r, skGibbsWeight N J (σ ℓ) := rfl

@[fun_prop]
theorem continuous_replicaExpect (N r : ℕ) (A : (Fin r → SpinConfig N) → ℝ) :
    Continuous (fun J : Coupling N ↦ replicaExpect N r J A) := by
  unfold replicaExpect
  fun_prop

@[simp]
theorem replicaExpect_zero (N r : ℕ) (J : Coupling N) :
    replicaExpect N r J 0 = 0 := by
  simp [replicaExpect_def]

@[simp]
theorem replicaExpect_const (N r : ℕ) (J : Coupling N) (c : ℝ) :
    replicaExpect N r J (fun _ ↦ c) = c := by
  rw [replicaExpect_def, ← Finset.mul_sum, ← Fintype.prod_sum, sum_skGibbsWeight]
  simp

theorem replicaExpect_add (N r : ℕ) (J : Coupling N)
    (A B : (Fin r → SpinConfig N) → ℝ) :
    replicaExpect N r J (fun σ ↦ A σ + B σ) =
      replicaExpect N r J A + replicaExpect N r J B := by
  simp only [replicaExpect_def, add_mul, Finset.sum_add_distrib]

theorem replicaExpect_sub (N r : ℕ) (J : Coupling N)
    (A B : (Fin r → SpinConfig N) → ℝ) :
    replicaExpect N r J (fun σ ↦ A σ - B σ) =
      replicaExpect N r J A - replicaExpect N r J B := by
  simp only [replicaExpect_def, sub_mul, Finset.sum_sub_distrib]

theorem replicaExpect_smul (N r : ℕ) (J : Coupling N) (c : ℝ)
    (A : (Fin r → SpinConfig N) → ℝ) :
    replicaExpect N r J (fun σ ↦ c * A σ) = c * replicaExpect N r J A := by
  simp only [replicaExpect_def, mul_assoc, ← Finset.mul_sum]

theorem replicaExpect_nonneg {N r : ℕ} {J : Coupling N}
    {A : (Fin r → SpinConfig N) → ℝ} (hA : ∀ σ, 0 ≤ A σ) :
    0 ≤ replicaExpect N r J A := by
  rw [replicaExpect_def]
  exact Finset.sum_nonneg fun σ _ ↦ mul_nonneg (hA σ)
    (Finset.prod_nonneg fun ℓ _ ↦ (skGibbsWeight_pos N J (σ ℓ)).le)

theorem replicaExpect_mono {N r : ℕ} {J : Coupling N}
    {A B : (Fin r → SpinConfig N) → ℝ} (hAB : ∀ σ, A σ ≤ B σ) :
    replicaExpect N r J A ≤ replicaExpect N r J B := by
  rw [replicaExpect_def, replicaExpect_def]
  refine Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_right (hAB σ) ?_
  exact Finset.prod_nonneg fun ℓ _ ↦ (skGibbsWeight_pos N J (σ ℓ)).le

/-- Supremum norm $\|A\|_\infty = \sup_{\sigma \in \Sigma_N^r} |A(\sigma)|$. -/
noncomputable def obsSupNorm {N r : ℕ} (A : (Fin r → SpinConfig N) → ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun σ ↦ |A σ|

lemma obsSupNorm_def {N r : ℕ} (A : (Fin r → SpinConfig N) → ℝ) :
    obsSupNorm A = Finset.sup' Finset.univ Finset.univ_nonempty fun σ ↦ |A σ| := rfl

theorem obsSupNorm_nonneg {N r : ℕ} (A : (Fin r → SpinConfig N) → ℝ) :
    0 ≤ obsSupNorm A :=
  le_trans (abs_nonneg _) (Finset.le_sup' (fun σ ↦ |A σ|) (Finset.mem_univ default))

theorem abs_apply_le_obsSupNorm {N r : ℕ} (A : (Fin r → SpinConfig N) → ℝ)
    (σ : Fin r → SpinConfig N) : |A σ| ≤ obsSupNorm A :=
  Finset.le_sup' (fun τ ↦ |A τ|) (Finset.mem_univ σ)

theorem abs_replicaExpect_le_obsSupNorm (N r : ℕ) (J : Coupling N)
    (A : (Fin r → SpinConfig N) → ℝ) :
    |replicaExpect N r J A| ≤ obsSupNorm A := by
  calc |replicaExpect N r J A|
      ≤ replicaExpect N r J (fun σ ↦ |A σ|) := by
        rw [replicaExpect_def, replicaExpect_def]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
        rw [abs_mul,
          abs_of_nonneg (Finset.prod_nonneg fun ℓ _ ↦ (skGibbsWeight_pos N J (σ ℓ)).le)]
    _ ≤ replicaExpect N r J (fun _ ↦ obsSupNorm A) :=
        replicaExpect_mono (abs_apply_le_obsSupNorm A)
    _ = obsSupNorm A := replicaExpect_const N r J (obsSupNorm A)

/-- Two-replica overlap squared expectation $\langle R_{12}^2 \rangle_J$. -/
noncomputable def twoReplicaOverlapSqExpect (N : ℕ) (J : Coupling N) : ℝ :=
  replicaExpect N 2 J fun σ ↦ pSpinOverlap (σ 0) (σ 1) ^ 2

lemma twoReplicaOverlapSqExpect_def (N : ℕ) (J : Coupling N) :
    twoReplicaOverlapSqExpect N J =
      replicaExpect N 2 J fun σ ↦ pSpinOverlap (σ 0) (σ 1) ^ 2 := rfl

theorem twoReplicaOverlapSqExpect_nonneg (N : ℕ) (J : Coupling N) :
    0 ≤ twoReplicaOverlapSqExpect N J :=
  replicaExpect_nonneg fun _ ↦ sq_nonneg _

theorem twoReplicaOverlapSqExpect_le_one (N : ℕ) (J : Coupling N) :
    twoReplicaOverlapSqExpect N J ≤ 1 := by
  calc twoReplicaOverlapSqExpect N J
      ≤ replicaExpect N 2 J (fun _ ↦ 1) :=
        replicaExpect_mono fun σ ↦ by
          have h := abs_pSpinOverlap_le_one (σ 0) (σ 1)
          nlinarith [abs_nonneg (pSpinOverlap (σ 0) (σ 1)), sq_abs (pSpinOverlap (σ 0) (σ 1))]
    _ = 1 := replicaExpect_const N 2 J 1

/-! ### Bounded Symmetric Unit-Variance Coupling Laws and Examples -/

/-- A probability law $\nu$ on $\mathbb{R}$ is symmetric, supported on $[-b, b]$ with $b \ge 1$,
and has variance $1$. -/
def IsBoundedSymmetricUnitVar (b : ℝ) (ν : ProbabilityMeasure ℝ) : Prop :=
  1 ≤ b ∧
    (ν : Measure ℝ).map Neg.neg = (ν : Measure ℝ) ∧
    (∀ᵐ x ∂(ν : Measure ℝ), x ∈ Set.Icc (-b) b) ∧
    ∫ x : ℝ, x ^ 2 ∂(ν : Measure ℝ) = 1

lemma isBoundedSymmetricUnitVar_def (b : ℝ) (ν : ProbabilityMeasure ℝ) :
    IsBoundedSymmetricUnitVar b ν =
      (1 ≤ b ∧
        (ν : Measure ℝ).map Neg.neg = (ν : Measure ℝ) ∧
        (∀ᵐ x ∂(ν : Measure ℝ), x ∈ Set.Icc (-b) b) ∧
        ∫ x : ℝ, x ^ 2 ∂(ν : Measure ℝ) = 1) := rfl

@[simp]
theorem isBoundedSymmetricUnitVar_iff {b : ℝ} {ν : ProbabilityMeasure ℝ} :
    IsBoundedSymmetricUnitVar b ν ↔
      1 ≤ b ∧
        (ν : Measure ℝ).map Neg.neg = (ν : Measure ℝ) ∧
        (∀ᵐ x ∂(ν : Measure ℝ), x ∈ Set.Icc (-b) b) ∧
        ∫ x : ℝ, x ^ 2 ∂(ν : Measure ℝ) = 1 := Iff.rfl

/-- Odd powers are integrable against any bounded symmetric unit-variance law and integrate to
$0$. -/
theorem IsBoundedSymmetricUnitVar.integral_pow_odd_eq_zero {b : ℝ} {ν : ProbabilityMeasure ℝ}
    (hν : IsBoundedSymmetricUnitVar b ν) {k : ℕ} (hk : Odd k) :
    ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ) = 0 := by
  have hint : Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) := by
    refine Integrable.of_bound (continuous_pow k).aestronglyMeasurable (b ^ k) ?_
    filter_upwards [hν.2.2.1] with x hx
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) k
  have hneg : ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ) = -(∫ x : ℝ, x ^ k ∂(ν : Measure ℝ)) := by
    conv_lhs => rw [← hν.2.1]
    rw [integral_map measurable_neg.aemeasurable (continuous_pow k).aestronglyMeasurable]
    simp_rw [hk.neg_pow]
    exact integral_neg (fun x : ℝ ↦ x ^ k)
  linarith

/-- Even powers are integrable against any bounded symmetric unit-variance law and are bounded by
$b^{2m}$. -/
theorem IsBoundedSymmetricUnitVar.integral_pow_le {b : ℝ} {ν : ProbabilityMeasure ℝ}
    (hν : IsBoundedSymmetricUnitVar b ν) (m : ℕ) :
    ∫ x : ℝ, x ^ (2 * m) ∂(ν : Measure ℝ) ≤ b ^ (2 * m) := by
  calc ∫ x : ℝ, x ^ (2 * m) ∂(ν : Measure ℝ)
      ≤ ∫ _ : ℝ, b ^ (2 * m) ∂(ν : Measure ℝ) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ Even.pow_nonneg (even_two_mul m) x)
          (integrable_const _) ?_
        filter_upwards [hν.2.2.1] with x hx
        calc x ^ (2 * m) = |x| ^ (2 * m) := ((even_two_mul m).pow_abs x).symm
          _ ≤ b ^ (2 * m) := pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) (2 * m)
    _ = b ^ (2 * m) := by simp

/-- Fourth cumulant $\kappa_4(\nu) = \mathbb{E}_\nu[X^4] - 3$. -/
noncomputable def fourthCumulant (ν : ProbabilityMeasure ℝ) : ℝ :=
  (∫ x : ℝ, x ^ 4 ∂(ν : Measure ℝ)) - 3

lemma fourthCumulant_def (ν : ProbabilityMeasure ℝ) :
    fourthCumulant ν = (∫ x : ℝ, x ^ 4 ∂(ν : Measure ℝ)) - 3 := rfl

theorem IsBoundedSymmetricUnitVar.abs_fourthCumulant_le {b : ℝ} {ν : ProbabilityMeasure ℝ}
    (hν : IsBoundedSymmetricUnitVar b ν) :
    |fourthCumulant ν| ≤ b ^ 4 + 3 := by
  rw [fourthCumulant_def, abs_le]
  have hnonneg : 0 ≤ ∫ x : ℝ, x ^ 4 ∂(ν : Measure ℝ) :=
    integral_nonneg fun x ↦ by positivity
  have hle : ∫ x : ℝ, x ^ 4 ∂(ν : Measure ℝ) ≤ b ^ 4 := by
    simpa using hν.integral_pow_le 2
  have hb4 : 0 ≤ b ^ 4 := by positivity
  constructor <;> linarith

/-- Rademacher fair-sign law $\frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_1$. -/
noncomputable def rademacherLaw : ProbabilityMeasure ℝ :=
  ⟨(1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ),
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩⟩

/-- Rademacher fair signs satisfy `IsBoundedSymmetricUnitVar 1`. -/
theorem isBoundedSymmetricUnitVar_rademacherLaw :
    IsBoundedSymmetricUnitVar 1 rademacherLaw := by
  have hneg : Measurable (Neg.neg : ℝ → ℝ) := measurable_neg
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · simp only [rademacherLaw, ProbabilityMeasure.coe_mk]
    rw [Measure.map_add _ _ hneg, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac (-1 : ℝ), Measure.map_dirac (1 : ℝ), neg_neg, add_comm]
    all_goals exact hneg.aemeasurable
  · rw [ae_iff]
    simp [rademacherLaw]
  · simp only [rademacherLaw, ProbabilityMeasure.coe_mk]
    rw [integral_add_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    · norm_num
    · exact Integrable.smul_measure (integrable_dirac (by norm_num)) (by norm_num)
    · exact Integrable.smul_measure (integrable_dirac (by norm_num)) (by norm_num)

/-- Uniform distribution on $[-\sqrt{3}, \sqrt{3}]$. -/
noncomputable def uniformSqrtThreeLaw : ProbabilityMeasure ℝ :=
  ⟨volume[|Set.Icc (-Real.sqrt 3) (Real.sqrt 3)], by
    refine cond_isProbabilityMeasure_of_finite ?_ ?_
    · rw [Real.volume_Icc]
      have hpos : 0 < Real.sqrt 3 - -Real.sqrt 3 := by
        have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        linarith
      exact (ENNReal.ofReal_pos.mpr hpos).ne'
    · rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top⟩

/-- Uniform disorder on $[-\sqrt{3}, \sqrt{3}]$ satisfies `IsBoundedSymmetricUnitVar (√3)`. -/
theorem isBoundedSymmetricUnitVar_uniformSqrtThreeLaw :
    IsBoundedSymmetricUnitVar (Real.sqrt 3) uniformSqrtThreeLaw := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_ge_one : 1 ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hvol : volume (Set.Icc (-Real.sqrt 3) (Real.sqrt 3)) = ENNReal.ofReal (2 * Real.sqrt 3) := by
    rw [Real.volume_Icc]
    ring_nf
  refine ⟨hs3_ge_one, ?_, ?_, ?_⟩
  · ext s hs
    simp only [uniformSqrtThreeLaw, ProbabilityMeasure.coe_mk, Measure.map_apply measurable_neg hs,
      cond_apply measurableSet_Icc]
    congr 1
    have hpre : Neg.neg ⁻¹' (Set.Icc (-Real.sqrt 3) (Real.sqrt 3) ∩ Neg.neg ⁻¹' s) =
        Set.Icc (-Real.sqrt 3) (Real.sqrt 3) ∩ s := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, neg_le_neg_iff, neg_neg]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
    rw [← hpre]
    exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
      (measurableSet_Icc.inter (measurable_neg hs)).nullMeasurableSet).symm
  · exact ae_cond_mem measurableSet_Icc
  · simp only [uniformSqrtThreeLaw, ProbabilityMeasure.coe_mk]
    rw [ProbabilityTheory.cond, integral_smul_measure, hvol, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by linarith : -Real.sqrt 3 ≤ Real.sqrt 3)]
    have hprim : ∀ x ∈ Set.uIcc (-Real.sqrt 3) (Real.sqrt 3),
        HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x := fun x _ ↦ by
      convert (hasDerivAt_pow 3 x).div_const 3 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((continuous_pow 2).intervalIntegrable (-Real.sqrt 3) (Real.sqrt 3))]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hcub : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
      calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
        _ = 3 * Real.sqrt 3 := by rw [hsq]
    have hnegcub : (-Real.sqrt 3) ^ 3 = -(3 * Real.sqrt 3) := by
      calc (-Real.sqrt 3) ^ 3 = -(Real.sqrt 3 ^ 3) := by ring
        _ = -(3 * Real.sqrt 3) := by rw [hcub]
    rw [hcub, hnegcub]
    field_simp [hs3_pos.ne']
    ring

/-- Thinned sign law of $X = \varepsilon \eta / \sqrt{p}$ for fair sign $\varepsilon$ and
independent $\mathrm{Bernoulli}(p)$ variable $\eta$, for $p \in (0, 1]$. -/
noncomputable def thinnedSignLaw {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) : ProbabilityMeasure ℝ :=
  ⟨ENNReal.ofReal (p / 2) • Measure.dirac (-1 / Real.sqrt p) +
    ENNReal.ofReal (1 - p) • Measure.dirac 0 +
    ENNReal.ofReal (p / 2) • Measure.dirac (1 / Real.sqrt p),
    ⟨by
      simp only [add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
      rw [← ENNReal.ofReal_add (by positivity) (sub_nonneg.mpr hp1),
        ← ENNReal.ofReal_add (by linarith) (by positivity)]
      ring_nf
      exact ENNReal.ofReal_one⟩⟩

/-- Thinned signs at density $p \in (0, 1]$ satisfy `IsBoundedSymmetricUnitVar (p⁻¹/²)`. -/
theorem isBoundedSymmetricUnitVar_thinnedSignLaw {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsBoundedSymmetricUnitVar ((Real.sqrt p)⁻¹) (thinnedSignLaw hp0 hp1) := by
  have hs_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hs_le_one : Real.sqrt p ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hp1
  have hb_ge_one : 1 ≤ (Real.sqrt p)⁻¹ := one_le_inv₀ hs_pos |>.mpr hs_le_one
  have hneg : Measurable (Neg.neg : ℝ → ℝ) := measurable_neg
  refine ⟨hb_ge_one, ?_, ?_, ?_⟩
  · simp only [thinnedSignLaw, ProbabilityMeasure.coe_mk]
    rw [Measure.map_add _ _ hneg, Measure.map_add _ _ hneg,
      Measure.map_smul, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac (-1 / Real.sqrt p), Measure.map_dirac (0 : ℝ),
      Measure.map_dirac (1 / Real.sqrt p), neg_zero]
    · have hneg1 : -(-1 / Real.sqrt p) = 1 / Real.sqrt p := by ring
      have hneg2 : -(1 / Real.sqrt p) = -1 / Real.sqrt p := by ring
      rw [hneg1, hneg2]
      ac_rfl
    all_goals exact hneg.aemeasurable
  · rw [ae_iff]
    simp only [thinnedSignLaw, ProbabilityMeasure.coe_mk, add_apply, smul_apply,
      smul_eq_mul, Set.mem_Icc]
    have h1 : -(Real.sqrt p)⁻¹ ≤ -1 / Real.sqrt p ∧ -1 / Real.sqrt p ≤ (Real.sqrt p)⁻¹ := by
      rw [neg_div, one_div]
      exact ⟨le_rfl, neg_le_self (inv_nonneg.mpr hs_pos.le)⟩
    have h2 : -(Real.sqrt p)⁻¹ ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (Real.sqrt p)⁻¹ :=
      ⟨neg_nonpos.mpr (inv_nonneg.mpr hs_pos.le), inv_nonneg.mpr hs_pos.le⟩
    simp [h1, h2]
  · simp only [thinnedSignLaw, ProbabilityMeasure.coe_mk]
    have hi1 : Integrable (fun x : ℝ ↦ x ^ 2)
        (ENNReal.ofReal (p / 2) • Measure.dirac (-1 / Real.sqrt p)) :=
      Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top
    have hi2 : Integrable (fun x : ℝ ↦ x ^ 2)
        (ENNReal.ofReal (1 - p) • Measure.dirac 0) :=
      Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top
    have hi3 : Integrable (fun x : ℝ ↦ x ^ 2)
        (ENNReal.ofReal (p / 2) • Measure.dirac (1 / Real.sqrt p)) :=
      Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top
    rw [integral_add_measure (hi1.add_measure hi2) hi3, integral_add_measure hi1 hi2,
      integral_smul_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_ofReal (by positivity : 0 ≤ p / 2), smul_eq_mul, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, div_pow, one_pow,
      Real.sq_sqrt hp0.le]
    have hneg1 : (-1 : ℝ) ^ 2 = 1 := by norm_num
    rw [hneg1]
    field_simp [hp0.ne']
    ring

/-! ### Product Disorder Laws, Quenched Overlap Measure, and Susceptibility -/

/-- Independent product disorder law on edges `Edge N` with single-edge marginal `ν`. -/
noncomputable def iidDisorder (N : ℕ) (ν : ProbabilityMeasure ℝ) :
    ProbabilityMeasure (Coupling N) :=
  ⟨Measure.pi (fun _ : Edge N ↦ (ν : Measure ℝ)), inferInstance⟩

lemma iidDisorder_def (N : ℕ) (ν : ProbabilityMeasure ℝ) :
    iidDisorder N ν = ⟨Measure.pi (fun _ : Edge N ↦ (ν : Measure ℝ)), inferInstance⟩ := rfl

/-- Standard Gaussian product disorder law $\mathbb{P}_G = \gamma^{\otimes E_N}$. -/
noncomputable def gaussianDisorder (N : ℕ) : ProbabilityMeasure (Coupling N) :=
  iidDisorder N ⟨gaussianReal 0 1, inferInstance⟩

lemma gaussianDisorder_def (N : ℕ) :
    gaussianDisorder N = iidDisorder N ⟨gaussianReal 0 1, inferInstance⟩ := rfl

/-- Quenched empirical measure $\mu_N^J = \langle \delta_{N^{1/3} R_{12}} \rangle_J$ on $\mathbb{R}$
as a `ProbabilityMeasure ℝ`. -/
noncomputable def quenchedOverlapMeasure (N : ℕ) (J : Coupling N) : ProbabilityMeasure ℝ :=
  ⟨Measure.sum (fun σ : Fin 2 → SpinConfig N ↦
      ENNReal.ofReal (skGibbsWeight N J (σ 0) * skGibbsWeight N J (σ 1)) •
        Measure.dirac ((N : ℝ) ^ (1 / 3 : ℝ) * pSpinOverlap (σ 0) (σ 1))),
    ⟨by
      rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
      simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ ↦
        mul_nonneg (skGibbsWeight_pos N J (σ 0)).le (skGibbsWeight_pos N J (σ 1)).le]
      have hsum : ∑ σ : Fin 2 → SpinConfig N, skGibbsWeight N J (σ 0) * skGibbsWeight N J (σ 1) =
          1 := by
        simpa [replicaExpect_def, Fin.prod_univ_two] using replicaExpect_const N 2 J 1
      rw [hsum, ENNReal.ofReal_one]⟩⟩

lemma quenchedOverlapMeasure_def (N : ℕ) (J : Coupling N) :
    quenchedOverlapMeasure N J =
      ⟨Measure.sum (fun σ : Fin 2 → SpinConfig N ↦
          ENNReal.ofReal (skGibbsWeight N J (σ 0) * skGibbsWeight N J (σ 1)) •
            Measure.dirac ((N : ℝ) ^ (1 / 3 : ℝ) * pSpinOverlap (σ 0) (σ 1))),
        ⟨by
          rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
          simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
            mul_one]
          rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ ↦
            mul_nonneg (skGibbsWeight_pos N J (σ 0)).le (skGibbsWeight_pos N J (σ 1)).le]
          have hsum : ∑ σ : Fin 2 → SpinConfig N,
              skGibbsWeight N J (σ 0) * skGibbsWeight N J (σ 1) = 1 := by
            simpa [replicaExpect_def, Fin.prod_univ_two] using replicaExpect_const N 2 J 1
          rw [hsum, ENNReal.ofReal_one]⟩⟩ := rfl

/-- Integration against `quenchedOverlapMeasure N J` equals the $2$-replica Gibbs expectation of
$f(N^{1/3} R_{12})$. -/
theorem integral_quenchedOverlapMeasure (N : ℕ) (J : Coupling N) (f : ℝ → ℝ) :
    ∫ x : ℝ, f x ∂((quenchedOverlapMeasure N J : ProbabilityMeasure ℝ) : Measure ℝ) =
      replicaExpect N 2 J fun σ ↦ f ((N : ℝ) ^ (1 / 3 : ℝ) * pSpinOverlap (σ 0) (σ 1)) := by
  rw [quenchedOverlapMeasure_def, ProbabilityMeasure.coe_mk, integral_sum_measure]
  · rw [tsum_fintype, replicaExpect_def]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (mul_nonneg (skGibbsWeight_pos N J (σ 0)).le
        (skGibbsWeight_pos N J (σ 1)).le), smul_eq_mul, Fin.prod_univ_two]
    ring
  · exact integrable_sum_measure
      (fun σ ↦ Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top)
      Summable.of_finite

/-- Quenched overlap law $\mu_N^J$ viewed in $\mathcal{P}_2(\mathbb{R})$
(`TauCeti.WassersteinSpace 2 ℝ`). -/
noncomputable def quenchedOverlapLaw (N : ℕ) (J : Coupling N) : WassersteinSpace 2 ℝ :=
  WassersteinSpace.mk (quenchedOverlapMeasure N J) <| by
    let S : Finset ℝ := Finset.univ.image fun σ : Fin 2 → SpinConfig N ↦
      (N : ℝ) ^ (1 / 3 : ℝ) * pSpinOverlap (σ 0) (σ 1)
    have hmeas : MeasurableSet {a : ℝ | a ∉ S} := (Finset.measurableSet S).compl
    refine hasFiniteMoment_of_ae_mem_finset (0 : ℝ) (s := S) ?_
    rw [ae_iff, quenchedOverlapMeasure_def, ProbabilityMeasure.coe_mk,
      Measure.sum_apply _ hmeas, tsum_fintype]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hmem : (N : ℝ) ^ (1 / 3 : ℝ) * pSpinOverlap (σ 0) (σ 1) ∈ S :=
      Finset.mem_image_of_mem _ (Finset.mem_univ σ)
    simp only [smul_apply, Measure.dirac_apply' _ hmeas, Set.indicator_apply, Set.mem_ofPred_eq,
      smul_eq_mul, hmem, not_true_eq_false, ↓reduceIte, mul_zero]

lemma quenchedOverlapLaw_def (N : ℕ) (J : Coupling N) :
    (quenchedOverlapLaw N J : ProbabilityMeasure ℝ) = quenchedOverlapMeasure N J :=
  WassersteinSpace.coe_mk _ _

/-- The map $J \mapsto \mu_N^J \in \mathcal{P}_2(\mathbb{R})$ is continuous (hence Borel
measurable). -/
@[fun_prop]
theorem continuous_quenchedOverlapLaw (N : ℕ) :
    Continuous (quenchedOverlapLaw N) := by
  have h1 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  rw [continuous_iff_continuousAt]
  intro J₀
  change Tendsto (quenchedOverlapLaw N) (𝓝 J₀) (𝓝 (quenchedOverlapLaw N J₀))
  rw [WassersteinSpace.tendsto_iff_tendsto_toProbabilityMeasure_and_lintegral
    ENNReal.ofNat_ne_top (0 : ℝ)]
  refine ⟨?_, ?_⟩
  · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    simp_rw [quenchedOverlapLaw_def, integral_quenchedOverlapMeasure]
    exact (continuous_replicaExpect N 2 _).continuousAt
  · have hm : ∀ J : Coupling N,
        (∫⁻ y : ℝ, edist (0 : ℝ) y ^ (2 : ℝ≥0∞).toReal
          ∂(((quenchedOverlapLaw N J : ProbabilityMeasure ℝ) : Measure ℝ))) =
        ENNReal.ofReal (replicaExpect N 2 J fun σ ↦
          ((N : ℝ) ^ (1 / 3 : ℝ) * pSpinOverlap (σ 0) (σ 1)) ^ 2) := fun J ↦ by
      have hint : Integrable (fun y : ℝ ↦ y ^ 2)
          (((quenchedOverlapLaw N J : ProbabilityMeasure ℝ) : Measure ℝ)) := by
        simpa using WassersteinSpace.integrable_dist_rpow (quenchedOverlapLaw N J) (0 : ℝ)
      rw [quenchedOverlapLaw_def] at hint ⊢
      rw [← integral_quenchedOverlapMeasure (f := fun y : ℝ ↦ y ^ 2),
        ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun y ↦ ?_
      rw [ENNReal.toReal_ofNat, edist_dist, Real.dist_eq, zero_sub, abs_neg,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]
    simp_rw [hm]
    exact ENNReal.continuous_ofReal.continuousAt.comp (continuous_replicaExpect N 2 _).continuousAt

/-- Dirac mass at $0$ viewed as an element of $\mathcal{P}_2(\mathbb{R})$. -/
noncomputable def diracZeroW2 : WassersteinSpace 2 ℝ :=
  WassersteinSpace.mk ⟨Measure.dirac (0 : ℝ), inferInstance⟩ (hasFiniteMoment_dirac 2 (0 : ℝ))

lemma diracZeroW2_coe :
    ((diracZeroW2 : ProbabilityMeasure ℝ) : Measure ℝ) = Measure.dirac (0 : ℝ) :=
  congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk _ _)

/-- Every quenched overlap law $\mu_N^J$ satisfies $W_2(\mu_N^J, \delta_0)^2 \le N^{2/3}$. -/
theorem dist_quenchedOverlapLaw_dirac_zero_sq_le (N : ℕ) (J : Coupling N) :
    dist (quenchedOverlapLaw N J) diracZeroW2 ^ 2 ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
  have h1_fact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have h1 : edist (quenchedOverlapLaw N J) diracZeroW2 =
      wassersteinEDist 2 (Measure.dirac (0 : ℝ))
        ((quenchedOverlapMeasure N J : ProbabilityMeasure ℝ) : Measure ℝ) := by
    rw [WassersteinSpace.edist_def, wassersteinEDist_comm measurable_edist,
      quenchedOverlapLaw_def, diracZeroW2_coe]
  have h2 : wassersteinEDist 2 (Measure.dirac (0 : ℝ))
      ((quenchedOverlapMeasure N J : ProbabilityMeasure ℝ) : Measure ℝ) =
      eLpNorm (fun y : ℝ ↦ edist (0 : ℝ) y) 2
        ((quenchedOverlapMeasure N J : ProbabilityMeasure ℝ) : Measure ℝ) :=
    wassersteinEDist_dirac_left measurable_edist 2 (0 : ℝ) _
  have hdist : dist (quenchedOverlapLaw N J) diracZeroW2 ^ 2 =
      ∫ y : ℝ, y ^ 2 ∂((quenchedOverlapMeasure N J : ProbabilityMeasure ℝ) : Measure ℝ) := by
    have hpow : (edist (quenchedOverlapLaw N J) diracZeroW2 ^ (2 : ℕ)).toReal =
        dist (quenchedOverlapLaw N J) diracZeroW2 ^ 2 := by
      rw [ENNReal.toReal_pow, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
    rw [← hpow, h1, h2, ← ENNReal.rpow_natCast,
      show ((2 : ℕ) : ℝ) = (2 : ℝ≥0∞).toReal from rfl,
      eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
        measurable_edist_right.aemeasurable]
    have hint : Integrable (fun y : ℝ ↦ y ^ 2)
        ((quenchedOverlapMeasure N J : ProbabilityMeasure ℝ) : Measure ℝ) := by
      have := WassersteinSpace.integrable_dist_rpow (quenchedOverlapLaw N J) (0 : ℝ)
      rw [quenchedOverlapLaw_def] at this
      simpa using this
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      hint.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun y ↦ ?_
    rw [ENNReal.toReal_ofNat, edist_dist, Real.dist_eq, zero_sub, abs_neg,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]
  rw [hdist, integral_quenchedOverlapMeasure]
  calc replicaExpect N 2 J (fun σ ↦ ((N : ℝ) ^ (1 / 3 : ℝ) * pSpinOverlap (σ 0) (σ 1)) ^ 2)
      ≤ replicaExpect N 2 J (fun _ ↦ (N : ℝ) ^ (2 / 3 : ℝ)) := by
        refine replicaExpect_mono fun σ ↦ ?_
        have hR : pSpinOverlap (σ 0) (σ 1) ^ 2 ≤ 1 := by
          have hb := abs_pSpinOverlap_le_one (σ 0) (σ 1)
          nlinarith [abs_nonneg (pSpinOverlap (σ 0) (σ 1)), sq_abs (pSpinOverlap (σ 0) (σ 1))]
        calc ((N : ℝ) ^ (1 / 3 : ℝ) * pSpinOverlap (σ 0) (σ 1)) ^ 2
            = ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * pSpinOverlap (σ 0) (σ 1) ^ 2 := by ring
          _ ≤ ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left hR (sq_nonneg _)
          _ = (N : ℝ) ^ (2 / 3 : ℝ) := by
              rw [mul_one, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 3 : ℝ)) 2,
                ← Real.rpow_mul (Nat.cast_nonneg N)]
              norm_num
    _ = (N : ℝ) ^ (2 / 3 : ℝ) := replicaExpect_const N 2 J _

/-- Outer law $\zeta_N^\nu = \mathrm{Law}_\nu(\mu_N^J)$ in
$\mathcal{P}_2(\mathcal{P}_2(\mathbb{R}))$ for any disorder marginal $\nu$. -/
noncomputable def outerOverlapLawNu (N : ℕ) (ν : ProbabilityMeasure ℝ) :
    WassersteinSpace 2 (WassersteinSpace 2 ℝ) :=
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let μ_out : ProbabilityMeasure (WassersteinSpace 2 ℝ) :=
    (iidDisorder N ν).map (quenchedOverlapLaw N)
  WassersteinSpace.mk μ_out <| by
    rw [hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
      two_ne_zero ENNReal.ofNat_ne_top diracZeroW2]
    dsimp only [μ_out]
    rw [ProbabilityMeasure.toMeasure_map,
      lintegral_map (measurable_edist_right.pow_const _)
        (continuous_quenchedOverlapLaw N).measurable]
    refine ne_top_of_le_ne_top
      (b := ENNReal.ofReal ((N : ℝ) ^ (2 / 3 : ℝ))) ENNReal.ofReal_ne_top ?_
    calc ∫⁻ J : Coupling N, edist diracZeroW2 (quenchedOverlapLaw N J) ^ (2 : ℝ≥0∞).toReal
          ∂((iidDisorder N ν : ProbabilityMeasure (Coupling N)) : Measure (Coupling N))
        ≤ ∫⁻ _ : Coupling N, ENNReal.ofReal ((N : ℝ) ^ (2 / 3 : ℝ))
          ∂((iidDisorder N ν : ProbabilityMeasure (Coupling N)) : Measure (Coupling N)) := by
          refine lintegral_mono fun J ↦ ?_
          rw [ENNReal.toReal_ofNat, edist_comm, edist_dist]
          norm_cast
          exact (ENNReal.ofReal_pow dist_nonneg 2).symm.trans_le
            (ENNReal.ofReal_le_ofReal (dist_quenchedOverlapLaw_dirac_zero_sq_le N J))
      _ = ENNReal.ofReal ((N : ℝ) ^ (2 / 3 : ℝ)) := by simp

lemma outerOverlapLawNu_coe (N : ℕ) (ν : ProbabilityMeasure ℝ) :
    ((outerOverlapLawNu N ν : ProbabilityMeasure (WassersteinSpace 2 ℝ)) :
        Measure (WassersteinSpace 2 ℝ)) =
      ((iidDisorder N ν : ProbabilityMeasure (Coupling N)) : Measure (Coupling N)).map
        (quenchedOverlapLaw N) := by
  rw [outerOverlapLawNu, WassersteinSpace.coe_mk, ProbabilityMeasure.toMeasure_map]

/-- Outer law $\zeta_N^G = \mathrm{Law}_G(\mu_N^J)$ in
$\mathcal{P}_2(\mathcal{P}_2(\mathbb{R}))$ under standard Gaussian couplings. -/
noncomputable def outerOverlapLawGaussian (N : ℕ) :
    WassersteinSpace 2 (WassersteinSpace 2 ℝ) :=
  outerOverlapLawNu N ⟨gaussianReal 0 1, inferInstance⟩

lemma outerOverlapLawGaussian_def (N : ℕ) :
    outerOverlapLawGaussian N = outerOverlapLawNu N ⟨gaussianReal 0 1, inferInstance⟩ := rfl

/-- Sample spin-glass susceptibility
$\chi_{\mathrm{SG},N}^J = \frac{1}{N} \sum_{i,j=1}^N \langle \sigma_i \sigma_j \rangle_J^2$. -/
noncomputable def spinGlassSusceptibility (N : ℕ) (J : Coupling N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
    (replicaExpect N 1 J fun σ ↦ isingSpin (σ 0 i) * isingSpin (σ 0 j)) ^ 2

lemma spinGlassSusceptibility_def (N : ℕ) (J : Coupling N) :
    spinGlassSusceptibility N J =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        (replicaExpect N 1 J fun σ ↦ isingSpin (σ 0 i) * isingSpin (σ 0 j)) ^ 2 := rfl

/-- Rescaled critical spin-glass susceptibility $S_N^J = N^{-1/3} \chi_{\mathrm{SG},N}^J$. -/
noncomputable def rescaledSusceptibility (N : ℕ) (J : Coupling N) : ℝ :=
  (N : ℝ) ^ (-(1 / 3 : ℝ)) * spinGlassSusceptibility N J

lemma rescaledSusceptibility_def (N : ℕ) (J : Coupling N) :
    rescaledSusceptibility N J = (N : ℝ) ^ (-(1 / 3 : ℝ)) * spinGlassSusceptibility N J := rfl

end Papers.arxiv_2609_14273
