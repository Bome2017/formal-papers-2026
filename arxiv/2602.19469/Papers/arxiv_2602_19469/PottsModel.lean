module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Griffiths, Shuhei Mano, "A Class of
   Gaussian Fields on $\mathbb{Z}_q^d$", arXiv:2602.19469, https://arxiv.org/abs/2602.19469.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2602_19469.GaussianFreeFields
public import Papers.arxiv_2602_19469.KilledGreenFunction
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Continuity

/-!
# Random-Bond Potts Model, Gibbs Measure, and Small-$\beta$ Free Energy

Formalizes Subsection `\label{Pottssection}` (`\label{Potts:00}`, the $q = 3, d = 2$ remark,
the $q = 2$ diagonal Hamiltonian and $\alpha = 0, \alpha \to 1^-$ limits, the Gibbs measure,
annealed partition function $\mathbb{E}[Z]$, small-$\beta$ free energy expansion $F_d(\beta)$,
and Examples (a)–(c)) of Robert Griffiths and Shuhei Mano,
*A Class of Gaussian Fields on $\mathbb{Z}_q^d$*, `arXiv:2602.19469v2`, under standard Lean axioms.

## Main declarations

- `pottsDelta`, `pottsHamiltonian`, `pottsHamiltonian_min_const`: random-bond Potts Hamiltonian
  (`Potts:00`) and minimization at constant spin configurations.
- `gaussianPottsBond`, `gaussianPottsHamiltonian`, `gaussianPottsHamiltonian_eq_sum_bond`,
  `gaussianPottsHamiltonian_q3_d2_expanded`: Gaussian regression Hamiltonian $\mathcal{H}_y(\theta)$
  and the repaired 9-term $q = 3, d = 2$ bond expansion.
- `integral_gaussianPottsHamiltonian`, `integral_mul_star_gaussianPottsHamiltonian`,
  `integral_norm_sq_gaussianPottsHamiltonian`: mean and covariance moments of $\mathcal{H}_y$.
- `realPottsHamTwo`, `pottsTwoVar`, `hasLaw_realPottsHamTwo`, `hasLaw_realPottsHamTwo_zero`,
  `tendsto_pottsTwoVar_one_left`, `tendsto_probMeasure_realPottsHamTwo_one_left`: real-valued
  $q = 2$ diagonal Hamiltonian, exact $\mathcal{N}(0, 1)$ law at $\alpha = 0$, and weak
  convergence to $\mathcal{N}(0, 2^{-d})$ as $\alpha \to 1^-$.
- `pottsPartitionReal`, `pottsGibbsProb`, `pottsGibbsProb_isProbDist`, `pottsPartitionComplex`,
  `expectation_pottsPartitionComplex`, `log_expectation_pottsPartitionTwo`: random Gibbs measure,
  annealed complex partition function, and exact $q = 2$ formula for $\log \mathbb{E}[Z]$.
- `pottsFreeEnergy`, `pottsCGF_taylor_bound`, `pottsFreeEnergy_expansion_bound`,
  `pottsFreeEnergy_two_expansion`: rigorous third-order Taylor remainder bound and small-$\beta$
  free energy asymptotics.
- `gaussianPottsHamiltonian_diag`, `gaussianPottsHamiltonian_example_b`,
  `deFinettiCountField_eq_negBinom_spins`: Examples (a), (b), and repaired Example (c).

## Source correspondence

- `GaussianCircle21SPARevision.tex` lines 1811–1948 (`\label{Pottssection}`, `\label{Potts:00}`
  at line 1818).

## Formalization notes

- Lines 1849, 1854, 1856 (`Pottssection` Remark): `+J_{02}` should be `-J_{02}`, the last
  monomial $(\theta_1^{y_2})^2(\theta_1^{y_2})^2$ should be $(\theta_1^{y_1})^2(\theta_1^{y_2})^2$,
  and at $q = 3$ spins take values in $\{0, 1, 2\}$ with $\theta_1 = e^{2\pi i/3} \ne -1$.
- Lines 1931–1934 (Example (b)): drops the leading minus sign from the line 1829 definition
  $\mathcal{H}_y(\theta) = -\sum_x b(y, x) g_x$.
- Lines 1942–1945 (Example (c)): omits $q^{-d/2}$ and $\sqrt{h_l}$, writes $\mathfrak{g}_x$ in place
  of $\mathfrak{g}_l$, and conflates coordinate dimension $d$ with $q - 1$.
-/

namespace Papers.arxiv_2602_19469

open scoped Asymptotics BigOperators ENNReal NNReal ProbabilityTheory Topology
open MeasureTheory Filter Convexity

public section

/-! ### 1. Random-Bond Potts Hamiltonian (`Potts:00`, lines 1814–1824) -/

/-- The principal $q$-th root-of-unity spin encoding $i \mapsto \theta_1^i$ on `ZMod q` is
injective for $q \ne 0$. -/
theorem rootOfUnityPow_injective {q : ℕ} [NeZero q] :
    Function.Injective (rootOfUnityPow q) := by
  intro a b h
  rw [rootOfUnityPow_def, rootOfUnityPow_def] at h
  have hval : a.val = b.val := (isPrimitiveRoot_rootOfUnity q).pow_inj
    (ZMod.val_lt a) (ZMod.val_lt b) h
  calc a = (a.val : ZMod q) := (ZMod.natCast_zmod_val a).symm
    _ = (b.val : ZMod q) := by rw [hval]
    _ = b := ZMod.natCast_zmod_val b

/-- Potts Kronecker indicator $\delta_{K_s}(\theta_{i_1}, \dots, \theta_{i_s}) = 1$ if all spins
in the tuple are equal and $0$ otherwise (`GaussianCircle21SPARevision.tex:1822-1823`). -/
noncomputable def pottsDelta {ι S : Type*} [Fintype ι] [DecidableEq S] (θ : ι → S) : ℝ :=
  if ∀ i j : ι, θ i = θ j then 1 else 0

theorem pottsDelta_def {ι S : Type*} [Fintype ι] [DecidableEq S] (θ : ι → S) :
    pottsDelta θ = if ∀ i j : ι, θ i = θ j then 1 else 0 := (rfl)

@[simp]
theorem pottsDelta_const_fun {ι S : Type*} [Fintype ι] [DecidableEq S] (c : S) :
    pottsDelta (fun _ : ι ↦ c) = 1 := by
  rw [pottsDelta_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (fun _ _ ↦ rfl) h

theorem pottsDelta_eq_one_of_const {ι S : Type*} [Fintype ι] [DecidableEq S] {θ : ι → S}
    (h : ∀ i j : ι, θ i = θ j) : pottsDelta θ = 1 := by
  rw [pottsDelta_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

theorem pottsDelta_nonneg {ι S : Type*} [Fintype ι] [DecidableEq S] (θ : ι → S) :
    0 ≤ pottsDelta θ := by
  rw [pottsDelta_def]
  split_ifs <;> norm_num

theorem pottsDelta_le_one {ι S : Type*} [Fintype ι] [DecidableEq S] (θ : ι → S) :
    pottsDelta θ ≤ 1 := by
  rw [pottsDelta_def]
  split_ifs <;> norm_num

/-- Invariance of `pottsDelta` under the root-of-unity spin map $a \mapsto \theta_1^a$. -/
theorem pottsDelta_rootOfUnityPow {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι] [DecidableEq ℂ]
    (θ : ι → ZMod q) :
    pottsDelta (fun k ↦ rootOfUnityPow q (θ k)) = pottsDelta θ := by
  rw [pottsDelta_def, pottsDelta_def]
  have hiff : (∀ i j : ι, rootOfUnityPow q (θ i) = rootOfUnityPow q (θ j)) ↔
      (∀ i j : ι, θ i = θ j) :=
    ⟨fun h i j ↦ rootOfUnityPow_injective (h i j), fun h i j ↦ congrArg _ (h i j)⟩
  simp only [hiff]

/-- Random-bond Potts Hamiltonian from **Equation `Potts:00`**
(`GaussianCircle21SPARevision.tex:1816-1818`):
$\mathcal{H}(\theta) = -\sum_{s \le d} a_s \sum_{\mathbf{i} \in \mathrm{bonds}(s)} J_{\mathbf{i}}
\delta_{K_s}(\theta_{i_1}, \dots, \theta_{i_s})$. -/
noncomputable def pottsHamiltonian {q d : ℕ} (a : ℕ → ℝ)
    (J : (s : ℕ) → (Fin s → Fin d) → ℝ)
    (bonds : (s : ℕ) → Finset (Fin s → Fin d)) (θ : Fin d → ZMod q) : ℝ :=
  -∑ s ∈ Finset.range (d + 1), a s *
    ∑ idx ∈ bonds s, J s idx * pottsDelta (fun k : Fin s ↦ θ (idx k))

theorem pottsHamiltonian_def {q d : ℕ} (a : ℕ → ℝ)
    (J : (s : ℕ) → (Fin s → Fin d) → ℝ)
    (bonds : (s : ℕ) → Finset (Fin s → Fin d)) :
    pottsHamiltonian a J bonds = fun θ : Fin d → ZMod q ↦
      -∑ s ∈ Finset.range (d + 1), a s *
        ∑ idx ∈ bonds s, J s idx * pottsDelta (fun k : Fin s ↦ θ (idx k)) := (rfl)

@[simp]
theorem pottsHamiltonian_apply {q d : ℕ} (a : ℕ → ℝ)
    (J : (s : ℕ) → (Fin s → Fin d) → ℝ)
    (bonds : (s : ℕ) → Finset (Fin s → Fin d)) (θ : Fin d → ZMod q) :
    pottsHamiltonian a J bonds θ =
      -∑ s ∈ Finset.range (d + 1), a s *
        ∑ idx ∈ bonds s, J s idx * pottsDelta (fun k : Fin s ↦ θ (idx k)) := (rfl)

/-- **Equation `Potts:00` minimization (`GaussianCircle21SPARevision.tex:1824`)**: when couplings
$a_s$ and random bonds $J_{s, \mathbf{i}}$ are non-negative, every constant spin configuration
minimizes `pottsHamiltonian`. -/
theorem pottsHamiltonian_min_const {q d : ℕ} (a : ℕ → ℝ)
    (J : (s : ℕ) → (Fin s → Fin d) → ℝ)
    (bonds : (s : ℕ) → Finset (Fin s → Fin d))
    (ha : ∀ s ∈ Finset.range (d + 1), 0 ≤ a s)
    (hJ : ∀ s ∈ Finset.range (d + 1), ∀ idx ∈ bonds s, 0 ≤ J s idx)
    (c : ZMod q) (θ : Fin d → ZMod q) :
    pottsHamiltonian a J bonds (fun _ ↦ c) ≤ pottsHamiltonian a J bonds θ := by
  simp only [pottsHamiltonian_apply, pottsDelta_const_fun, mul_one, neg_le_neg_iff]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun idx hidx ↦ ?_) (ha s hs)
  exact mul_le_of_le_one_right (hJ s hs idx hidx) (pottsDelta_le_one _)

/-! ### 2. Gaussian Regression Hamiltonian, $q = 3, d = 2$ Remark, Moments, and $q = 2$ Limits -/

/-- Random spectral bond $J_r = q^{-d/2} \big(1 + \frac{\alpha}{1-\alpha}(1 - \rho_r)\big)^{-1/2}
\mathfrak{g}_r$ (`GaussianCircle21SPARevision.tex:1835-1836`). -/
noncomputable def gaussianPottsBond (q d : ℕ) {Ω : Type*} (α : ℝ)
    (ρ : (Fin d → ZMod q) → ℝ) (g : (Fin d → ZMod q) → Ω → ℝ)
    (r : Fin d → ZMod q) (ω : Ω) : ℂ :=
  (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * (g r ω : ℂ) *
    (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ)⁻¹

theorem gaussianPottsBond_def (q d : ℕ) {Ω : Type*} (α : ℝ)
    (ρ : (Fin d → ZMod q) → ℝ) (g : (Fin d → ZMod q) → Ω → ℝ) :
    gaussianPottsBond q d α ρ g = fun r ω ↦
      (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * (g r ω : ℂ) *
        (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ)⁻¹ := (rfl)

@[simp]
theorem gaussianPottsBond_apply (q d : ℕ) {Ω : Type*} (α : ℝ)
    (ρ : (Fin d → ZMod q) → ℝ) (g : (Fin d → ZMod q) → Ω → ℝ)
    (r : Fin d → ZMod q) (ω : Ω) :
    gaussianPottsBond q d α ρ g r ω =
      (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * (g r ω : ℂ) *
        (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ)⁻¹ := (rfl)

/-- Gaussian regression Potts Hamiltonian $\mathcal{H}_y(\theta) = -\sum_{x \in \mathbb{Z}_q^d}
b(y, x) g_x$ (`GaussianCircle21SPARevision.tex:1829`). -/
noncomputable def gaussianPottsHamiltonian {q d : ℕ} [NeZero q] {Ω : Type*}
    (b : (Fin d → ZMod q) → (Fin d → ZMod q) → ℂ)
    (gField : (Fin d → ZMod q) → Ω → ℂ) (y : Fin d → ZMod q) (ω : Ω) : ℂ :=
  -∑ x : Fin d → ZMod q, b y x * gField x ω

theorem gaussianPottsHamiltonian_def {q d : ℕ} [NeZero q] {Ω : Type*}
    (b : (Fin d → ZMod q) → (Fin d → ZMod q) → ℂ)
    (gField : (Fin d → ZMod q) → Ω → ℂ) :
    gaussianPottsHamiltonian b gField = fun y ω ↦
      -∑ x : Fin d → ZMod q, b y x * gField x ω := (rfl)

@[simp]
theorem gaussianPottsHamiltonian_apply {q d : ℕ} [NeZero q] {Ω : Type*}
    (b : (Fin d → ZMod q) → (Fin d → ZMod q) → ℂ)
    (gField : (Fin d → ZMod q) → Ω → ℂ) (y : Fin d → ZMod q) (ω : Ω) :
    gaussianPottsHamiltonian b gField y ω =
      -∑ x : Fin d → ZMod q, b y x * gField x ω := (rfl)

/-- **Spectral bond expansion (`GaussianCircle21SPARevision.tex:1829-1831`)**: expresses
$\mathcal{H}_y(\theta)$ for `spectralGaussianField α ρ g` as $-\sum_r J_r \sum_x b(y, x)
\theta_1^{x \cdot r}$. -/
theorem gaussianPottsHamiltonian_eq_sum_bond {q d : ℕ} [NeZero q] {Ω : Type*}
    (α : ℝ) (ρ : (Fin d → ZMod q) → ℝ) (g : (Fin d → ZMod q) → Ω → ℝ)
    (b : (Fin d → ZMod q) → (Fin d → ZMod q) → ℂ) (y : Fin d → ZMod q) (ω : Ω) :
    gaussianPottsHamiltonian b (spectralGaussianField α ρ g) y ω =
      -∑ r : Fin d → ZMod q, gaussianPottsBond q d α ρ g r ω *
        ∑ x : Fin d → ZMod q, b y x * rootOfUnityPow q (innerZMod x r) := by
  rw [gaussianPottsHamiltonian_apply]
  congr 1
  simp only [spectralGaussianField_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [gaussianPottsBond_apply]
  ring

private lemma rootOfUnityPow_mul {q : ℕ} [NeZero q] (a b : ZMod q) :
    rootOfUnityPow q (a * b) = rootOfUnityPow q a ^ b.val := by
  rw [rootOfUnityPow_def, rootOfUnityPow_def, ← pow_mul, ZMod.val_mul]
  set m := a.val * b.val
  have hdiv := Nat.div_add_mod m q
  conv_rhs => rw [← hdiv]
  rw [pow_add, pow_mul, rootOfUnity_pow_eq_one, one_pow, one_mul]

private lemma sum_zmod3 {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    ∑ z : ZMod 3, f z = f 0 + f 1 + f 2 := by
  have h : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

/-- **Repaired Remark (`q = 3, d = 2`, `GaussianCircle21SPARevision.tex:1846-1856`)**: double-sum
bond expansion of `gaussianPottsHamiltonian` for $b(y, x) = \delta_{yx}$ across all
$(r_0, r_1) \in \mathbb{Z}_3^2$. -/
theorem gaussianPottsHamiltonian_q3_d2 {Ω : Type*}
    (α : ℝ) (ρ : (Fin 2 → ZMod 3) → ℝ) (g : (Fin 2 → ZMod 3) → Ω → ℝ)
    (y : Fin 2 → ZMod 3) (ω : Ω) :
    gaussianPottsHamiltonian (fun y' x : Fin 2 → ZMod 3 ↦ if y' = x then 1 else 0)
        (spectralGaussianField α ρ g) y ω =
      -∑ r₀ : ZMod 3, ∑ r₁ : ZMod 3,
        gaussianPottsBond 3 2 α ρ g ![r₀, r₁] ω *
          (rootOfUnityPow 3 (y 0)) ^ r₀.val * (rootOfUnityPow 3 (y 1)) ^ r₁.val := by
  rw [gaussianPottsHamiltonian_eq_sum_bond]
  congr 1
  have hdelta (r : Fin 2 → ZMod 3) :
      (∑ x : Fin 2 → ZMod 3,
        (if y = x then (1 : ℂ) else 0) * rootOfUnityPow 3 (innerZMod x r)) =
        rootOfUnityPow 3 (innerZMod y r) := by
    simp [Finset.sum_ite_eq]
  simp_rw [hdelta]
  rw [Fintype.sum_equiv (finTwoArrowEquiv (ZMod 3)) _
      (fun p ↦ gaussianPottsBond 3 2 α ρ g ![p.1, p.2] ω *
        rootOfUnityPow 3 (innerZMod y ![p.1, p.2]))
      (fun r ↦ by
        have hr : ![r 0, r 1] = r := by ext i; fin_cases i <;> rfl
        simp [hr]),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r₀ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦ ?_
  have hprod : rootOfUnityPow 3 (innerZMod y ![r₀, r₁]) =
      (rootOfUnityPow 3 (y 0)) ^ r₀.val * (rootOfUnityPow 3 (y 1)) ^ r₁.val := by
    rw [rootOfUnityPow_innerZMod_eq_prod, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, rootOfUnityPow_mul]
  rw [hprod, mul_assoc]

/-- **Repaired 9-term Remark expansion (`GaussianCircle21SPARevision.tex:1847-1856`)**: writes
out all nine monomials at $q = 3, d = 2$ with the repaired sign $-J_{02}(\theta_1^{y_2})^2$ and
final term $-J_{22}(\theta_1^{y_1})^2(\theta_1^{y_2})^2$. -/
theorem gaussianPottsHamiltonian_q3_d2_expanded {Ω : Type*}
    (α : ℝ) (ρ : (Fin 2 → ZMod 3) → ℝ) (g : (Fin 2 → ZMod 3) → Ω → ℝ)
    (y : Fin 2 → ZMod 3) (ω : Ω) :
    let J := fun r₀ r₁ : ZMod 3 ↦ gaussianPottsBond 3 2 α ρ g ![r₀, r₁] ω
    let θ₁ := rootOfUnityPow 3 (y 0)
    let θ₂ := rootOfUnityPow 3 (y 1)
    gaussianPottsHamiltonian (fun y' x : Fin 2 → ZMod 3 ↦ if y' = x then 1 else 0)
        (spectralGaussianField α ρ g) y ω =
      -(J 0 0 + J 0 1 * θ₂ + J 0 2 * θ₂ ^ 2 +
        J 1 0 * θ₁ + J 1 1 * θ₁ * θ₂ + J 1 2 * θ₁ * θ₂ ^ 2 +
        J 2 0 * θ₁ ^ 2 + J 2 1 * θ₁ ^ 2 * θ₂ + J 2 2 * θ₁ ^ 2 * θ₂ ^ 2) := by
  intro J θ₁ θ₂
  rw [gaussianPottsHamiltonian_q3_d2]
  simp_rw [sum_zmod3]
  have hz0 : (0 : ZMod 3).val = 0 := by decide
  have hz1 : (1 : ZMod 3).val = 1 := by decide
  have hz2 : (2 : ZMod 3).val = 2 := by decide
  simp only [hz0, hz1, hz2, pow_zero, pow_one, mul_one]
  dsimp only [J, θ₁, θ₂]
  ring

/-- Mean zero of $\mathcal{H}_y(\theta)$ (`GaussianCircle21SPARevision.tex:1865`). -/
theorem integral_gaussianPottsHamiltonian {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ}
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (α : ℝ) (ρ : (Fin d → ZMod q) → ℝ)
    (b : (Fin d → ZMod q) → (Fin d → ZMod q) → ℂ) (y : Fin d → ZMod q) :
    ∫ ω, gaussianPottsHamiltonian b (spectralGaussianField α ρ g) y ω ∂P = 0 := by
  have hrew : (fun ω ↦ gaussianPottsHamiltonian b (spectralGaussianField α ρ g) y ω) =
      fun ω ↦ ∑ r : Fin d → ZMod q,
        (-(Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ *
          (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ)⁻¹ *
          ∑ x : Fin d → ZMod q, b y x * rootOfUnityPow q (innerZMod x r)) * (g r ω : ℂ) := by
    ext ω
    rw [gaussianPottsHamiltonian_eq_sum_bond, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [gaussianPottsBond_apply]
    ring
  rw [hrew]
  exact integral_finsetSum_stdGaussian_eq_zero hg_law Finset.univ _

/-- Covariance of $\mathcal{H}_y(\theta)$ and $\mathcal{H}_{y'}(\theta)$
(`GaussianCircle21SPARevision.tex:1866-1867`). -/
theorem integral_mul_star_gaussianPottsHamiltonian {q d : ℕ} [NeZero q] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ZMod q) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1)
    (b : (Fin d → ZMod q) → (Fin d → ZMod q) → ℂ) (y y' : Fin d → ZMod q) :
    ∫ ω, gaussianPottsHamiltonian b (spectralGaussianField α ρ g) y ω *
        star (gaussianPottsHamiltonian b (spectralGaussianField α ρ g) y' ω) ∂P =
      ∑ x : Fin d → ZMod q, ∑ x' : Fin d → ZMod q,
        b y x * star (b y' x') * killedGreenSpectral α (fun r ↦ (ρ r : ℂ)) x x' := by
  have hint (x x' : Fin d → ZMod q) :
      Integrable (fun ω ↦ (b y x * star (b y' x')) *
        (spectralGaussianField α ρ g x ω * star (spectralGaussianField α ρ g x' ω))) P := by
    have hx := (spectralGaussianField_hasGaussianLaw hg_ind hg_law α ρ x).memLp_two
    have hx' := (spectralGaussianField_hasGaussianLaw hg_ind hg_law α ρ x').memLp_two
    have hstar : MemLp (fun ω ↦ star (spectralGaussianField α ρ g x' ω)) 2 P :=
      hx'.norm.mono' hx'.aestronglyMeasurable.star
        (Filter.Eventually.of_forall fun ω ↦ by rw [norm_star])
    exact (hx.integrable_mul hstar).const_mul _
  have hrew (ω : Ω) :
      gaussianPottsHamiltonian b (spectralGaussianField α ρ g) y ω *
          star (gaussianPottsHamiltonian b (spectralGaussianField α ρ g) y' ω) =
        ∑ x : Fin d → ZMod q, ∑ x' : Fin d → ZMod q,
          (b y x * star (b y' x')) *
            (spectralGaussianField α ρ g x ω * star (spectralGaussianField α ρ g x' ω)) := by
    simp only [gaussianPottsHamiltonian_apply, star_neg, neg_mul, mul_neg, neg_neg, star_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [star_mul]
    ring
  simp_rw [hrew]
  rw [integral_finsetSum Finset.univ fun x _ ↦ integrable_finsetSum Finset.univ fun x' _ ↦
    hint x x']
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun x' _ ↦ hint x x']
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [integral_const_mul, cov_spectralGaussianField hg_ind hg_law hα0 hα1 hρ x x']

/-- Second moment $\mathbb{E}[|\mathcal{H}_y(\theta)|^2]$
(`GaussianCircle21SPARevision.tex:1866-1867`). -/
theorem integral_norm_sq_gaussianPottsHamiltonian {q d : ℕ} [NeZero q] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ZMod q) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1)
    (b : (Fin d → ZMod q) → (Fin d → ZMod q) → ℂ) (y : Fin d → ZMod q) :
    ((∫ ω, ‖gaussianPottsHamiltonian b (spectralGaussianField α ρ g) y ω‖ ^ 2 ∂P : ℝ) : ℂ) =
      ∑ x : Fin d → ZMod q, ∑ x' : Fin d → ZMod q,
        b y x * star (b y x') * killedGreenSpectral α (fun r ↦ (ρ r : ℂ)) x x' := by
  have hsq : (fun ω ↦ ((‖gaussianPottsHamiltonian b (spectralGaussianField α ρ g) y ω‖ ^ 2 :
      ℝ) : ℂ)) =
      fun ω ↦ gaussianPottsHamiltonian b (spectralGaussianField α ρ g) y ω *
        star (gaussianPottsHamiltonian b (spectralGaussianField α ρ g) y ω) := by
    ext ω
    change ((‖_‖ ^ 2 : ℝ) : ℂ) = _ * starRingEnd ℂ _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← integral_complex_ofReal, hsq]
  exact integral_mul_star_gaussianPottsHamiltonian hg_ind hg_law hα0 hα1 hρ b y y

/-- Real-valued $q = 2$ diagonal Potts Hamiltonian
$\mathcal{H}_y(\theta) = -\sum_{r \in \mathbb{Z}_2^d} J_r (-1)^{y \cdot r}$
(`GaussianCircle21SPARevision.tex:1869-1870`). -/
noncomputable def realPottsHamTwo (d : ℕ) {Ω : Type*} (α : ℝ)
    (ρ : (Fin d → ZMod 2) → ℝ) (g : (Fin d → ZMod 2) → Ω → ℝ)
    (y : Fin d → ZMod 2) (ω : Ω) : ℝ :=
  -(Real.sqrt ((2 : ℝ) ^ d))⁻¹ * ∑ r : Fin d → ZMod 2,
    (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)))⁻¹ *
      ((-1 : ℝ) ^ (∑ i : Fin d, (y i).val * (r i).val)) * g r ω

theorem realPottsHamTwo_def (d : ℕ) {Ω : Type*} (α : ℝ)
    (ρ : (Fin d → ZMod 2) → ℝ) (g : (Fin d → ZMod 2) → Ω → ℝ) :
    realPottsHamTwo d α ρ g = fun y ω ↦
      -(Real.sqrt ((2 : ℝ) ^ d))⁻¹ * ∑ r : Fin d → ZMod 2,
        (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)))⁻¹ *
          ((-1 : ℝ) ^ (∑ i : Fin d, (y i).val * (r i).val)) * g r ω := (rfl)

@[simp]
theorem realPottsHamTwo_apply (d : ℕ) {Ω : Type*} (α : ℝ)
    (ρ : (Fin d → ZMod 2) → ℝ) (g : (Fin d → ZMod 2) → Ω → ℝ)
    (y : Fin d → ZMod 2) (ω : Ω) :
    realPottsHamTwo d α ρ g y ω =
      -(Real.sqrt ((2 : ℝ) ^ d))⁻¹ * ∑ r : Fin d → ZMod 2,
        (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)))⁻¹ *
          ((-1 : ℝ) ^ (∑ i : Fin d, (y i).val * (r i).val)) * g r ω := (rfl)

private lemma rootOfUnityPow_two_mul (a b : ZMod 2) :
    rootOfUnityPow 2 (a * b) = (-1 : ℂ) ^ (a.val * b.val) := by
  have ha : a = 0 ∨ a = 1 := by revert a; decide
  have hb : b = 0 ∨ b = 1 := by revert b; decide
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [rootOfUnityPow_two, ZMod.val_one]

private lemma rootOfUnityPow_two_innerZMod {d : ℕ} (y r : Fin d → ZMod 2) :
    rootOfUnityPow 2 (innerZMod y r) =
      ((-1 : ℝ) ^ (∑ i : Fin d, (y i).val * (r i).val) : ℂ) := by
  rw [rootOfUnityPow_innerZMod_eq_prod]
  simp_rw [rootOfUnityPow_two_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  norm_cast

/-- Casting `realPottsHamTwo d α ρ g y ω` to $\mathbb{C}$ recovers `gaussianPottsHamiltonian`
at $q = 2$ with $b(y, x) = \delta_{yx}$. -/
theorem realPottsHamTwo_coe_eq_gaussianPottsHamiltonian (d : ℕ) {Ω : Type*} (α : ℝ)
    (ρ : (Fin d → ZMod 2) → ℝ) (g : (Fin d → ZMod 2) → Ω → ℝ)
    (y : Fin d → ZMod 2) (ω : Ω) :
    (realPottsHamTwo d α ρ g y ω : ℂ) =
      gaussianPottsHamiltonian (fun y' x : Fin d → ZMod 2 ↦ if y' = x then 1 else 0)
        (spectralGaussianField α ρ g) y ω := by
  rw [gaussianPottsHamiltonian_eq_sum_bond, realPottsHamTwo_apply]
  have hdelta (r : Fin d → ZMod 2) :
      (∑ x : Fin d → ZMod 2,
        (if y = x then (1 : ℂ) else 0) * rootOfUnityPow 2 (innerZMod x r)) =
        rootOfUnityPow 2 (innerZMod y r) := by
    simp [Finset.sum_ite_eq]
  simp_rw [hdelta, rootOfUnityPow_two_innerZMod, gaussianPottsBond_apply]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- Common marginal variance $\sigma^2(\alpha) = 2^{-d} \sum_{r \in \mathbb{Z}_2^d}
\big(1 + \frac{\alpha}{1-\alpha}(1 - \rho_r)\big)^{-1} = (1 - \alpha) G(y, y; \alpha)$ for
the $q = 2$ Potts Hamiltonian. -/
noncomputable def pottsTwoVar (d : ℕ) (α : ℝ) (ρ : (Fin d → ZMod 2) → ℝ) : ℝ :=
  ((2 : ℝ) ^ d)⁻¹ * ∑ r : Fin d → ZMod 2, (1 + (α / (1 - α)) * (1 - ρ r))⁻¹

theorem pottsTwoVar_def (d : ℕ) (α : ℝ) (ρ : (Fin d → ZMod 2) → ℝ) :
    pottsTwoVar d α ρ =
      ((2 : ℝ) ^ d)⁻¹ * ∑ r : Fin d → ZMod 2, (1 + (α / (1 - α)) * (1 - ρ r))⁻¹ := (rfl)

theorem pottsTwoVar_nonneg {d : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {ρ : (Fin d → ZMod 2) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1) :
    0 ≤ pottsTwoVar d α ρ := by
  rw [pottsTwoVar_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ ↦ inv_nonneg.mpr ?_)
  exact add_nonneg zero_le_one
    (mul_nonneg (div_nonneg hα0 (sub_pos.mpr hα1).le) (sub_nonneg.mpr (abs_le.mp (hρ r)).2))

theorem pottsTwoVar_eq_re_killedGreenSpectral (d : ℕ) (α : ℝ)
    (ρ : (Fin d → ZMod 2) → ℝ) (y : Fin d → ZMod 2) :
    pottsTwoVar d α ρ =
      (killedGreenSpectral α (fun r ↦ (ρ r : ℂ)) y y).re := by
  have hcast : (pottsTwoVar d α ρ : ℂ) = killedGreenSpectral α (fun r ↦ (ρ r : ℂ)) y y := by
    rw [pottsTwoVar_def, killedGreenSpectral_def]
    simp only [sub_self, innerZMod_zero_left, rootOfUnityPow_zero, mul_one, one_div,
      Nat.cast_ofNat]
    push_cast
    rfl
  rw [← hcast, Complex.ofReal_re]

lemma aemeasurable_realPottsHamTwo {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod 2) → Ω → ℝ}
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (α : ℝ) (ρ : (Fin d → ZMod 2) → ℝ) (y : Fin d → ZMod 2) :
    AEMeasurable (realPottsHamTwo d α ρ g y) P := by
  have hrew : realPottsHamTwo d α ρ g y = fun ω ↦
      ∑ r : Fin d → ZMod 2,
        (-(Real.sqrt ((2 : ℝ) ^ d))⁻¹ *
          (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)))⁻¹ *
          ((-1 : ℝ) ^ (∑ i : Fin d, (y i).val * (r i).val))) * g r ω := by
    ext ω
    rw [realPottsHamTwo_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hrew]
  exact Finset.aemeasurable_fun_sum Finset.univ fun r _ ↦
    (hg_law r).aemeasurable.const_mul _

/-- Mean zero for `realPottsHamTwo`. -/
theorem integral_realPottsHamTwo {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : (Fin d → ZMod 2) → Ω → ℝ}
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (α : ℝ) (ρ : (Fin d → ZMod 2) → ℝ) (y : Fin d → ZMod 2) :
    ∫ ω, realPottsHamTwo d α ρ g y ω ∂P = 0 := by
  have h0 := integral_gaussianPottsHamiltonian hg_law α ρ
    (fun y' x : Fin d → ZMod 2 ↦ if y' = x then 1 else 0) y
  have hcoe : (fun ω ↦ (realPottsHamTwo d α ρ g y ω : ℂ)) =
      fun ω ↦ gaussianPottsHamiltonian (fun y' x : Fin d → ZMod 2 ↦ if y' = x then 1 else 0)
        (spectralGaussianField α ρ g) y ω :=
    funext (realPottsHamTwo_coe_eq_gaussianPottsHamiltonian d α ρ g y)
  rw [← hcoe, integral_complex_ofReal] at h0
  exact Complex.ofReal_eq_zero.mp h0

/-- Exact covariance $\mathbb{E}[\mathcal{H}_x \mathcal{H}_{x'}] = (1 - \alpha) G(x, x'; \alpha)$
for the real $q = 2$ Potts Hamiltonian. -/
theorem cov_realPottsHamTwo {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : (Fin d → ZMod 2) → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ZMod 2) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1)
    (x x' : Fin d → ZMod 2) :
    ∫ ω, realPottsHamTwo d α ρ g x ω * realPottsHamTwo d α ρ g x' ω ∂P =
      (killedGreenSpectral α (fun r ↦ (ρ r : ℂ)) x x').re := by
  have hmul := integral_mul_star_gaussianPottsHamiltonian hg_ind hg_law hα0 hα1 hρ
    (fun y z : Fin d → ZMod 2 ↦ if y = z then 1 else 0) x x'
  have hlhs : (fun ω ↦ gaussianPottsHamiltonian
      (fun y z : Fin d → ZMod 2 ↦ if y = z then 1 else 0) (spectralGaussianField α ρ g) x ω *
      star (gaussianPottsHamiltonian
        (fun y z : Fin d → ZMod 2 ↦ if y = z then 1 else 0) (spectralGaussianField α ρ g) x' ω)) =
      fun ω ↦ ((realPottsHamTwo d α ρ g x ω * realPottsHamTwo d α ρ g x' ω : ℝ) : ℂ) := by
    ext ω
    rw [← realPottsHamTwo_coe_eq_gaussianPottsHamiltonian,
      ← realPottsHamTwo_coe_eq_gaussianPottsHamiltonian, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_mul]
  have hrhs : (∑ a : Fin d → ZMod 2, ∑ b : Fin d → ZMod 2,
      (if x = a then (1 : ℂ) else 0) * star (if x' = b then (1 : ℂ) else 0) *
        killedGreenSpectral α (fun r ↦ (ρ r : ℂ)) a b) =
      killedGreenSpectral α (fun r ↦ (ρ r : ℂ)) x x' := by
    rw [Finset.sum_eq_single x _ (fun h ↦ absurd (Finset.mem_univ _) h)]
    · rw [Finset.sum_eq_single x' _ (fun h ↦ absurd (Finset.mem_univ _) h)]
      · simp
      · intro b _ hb; simp [hb.symm]
    · intro a _ ha; simp [ha.symm]
  rw [hlhs, integral_complex_ofReal, hrhs] at hmul
  rw [← hmul, Complex.ofReal_re]

/-- `realPottsHamTwo` is a real Gaussian process (`IsGaussianProcess`). -/
theorem realPottsHamTwo_isGaussianProcess {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod 2) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (α : ℝ) (ρ : (Fin d → ZMod 2) → ℝ) :
    ProbabilityTheory.IsGaussianProcess (realPottsHamTwo d α ρ g) P := by
  refine (iIndepFun_stdGaussian_isGaussianProcess hg_ind hg_law).of_isGaussianProcess fun y ↦ ?_
  refine ⟨Finset.univ,
    { toFun := fun v ↦ -(Real.sqrt ((2 : ℝ) ^ d))⁻¹ * ∑ r : Fin d → ZMod 2,
        (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)))⁻¹ *
          ((-1 : ℝ) ^ (∑ i : Fin d, (y i).val * (r i).val)) * v ⟨r, Finset.mem_univ r⟩
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring },
    fun ω ↦ by simp [realPottsHamTwo_apply]⟩

/-- Marginal Gaussian law of `realPottsHamTwo d α ρ g y`: $\mathcal{H}_y(\theta) \sim
\mathcal{N}(0, \sigma^2(\alpha))$ (`GaussianCircle21SPARevision.tex:1869-1873`). -/
theorem hasLaw_realPottsHamTwo {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : (Fin d → ZMod 2) → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ZMod 2) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1)
    (y : Fin d → ZMod 2) :
    ProbabilityTheory.HasLaw (realPottsHamTwo d α ρ g y)
      (ProbabilityTheory.gaussianReal 0
        (NNReal.mk (pottsTwoVar d α ρ) (pottsTwoVar_nonneg hα0 hα1 hρ))) P := by
  have hgauss : ProbabilityTheory.HasGaussianLaw (realPottsHamTwo d α ρ g y) P :=
    (realPottsHamTwo_isGaussianProcess hg_ind hg_law α ρ).hasGaussianLaw_eval y
  have hmean : ∫ ω, realPottsHamTwo d α ρ g y ω ∂P = 0 :=
    integral_realPottsHamTwo hg_law α ρ y
  have hvar : ProbabilityTheory.variance (realPottsHamTwo d α ρ g y) P = pottsTwoVar d α ρ := by
    rw [ProbabilityTheory.variance_of_integral_eq_zero (aemeasurable_realPottsHamTwo hg_law α ρ y)
      hmean]
    simp_rw [sq, cov_realPottsHamTwo hg_ind hg_law hα0 hα1 hρ y y,
      pottsTwoVar_eq_re_killedGreenSpectral d α ρ y]
  refine ⟨aemeasurable_realPottsHamTwo hg_law α ρ y, ?_⟩
  rw [hgauss.map_eq_gaussianReal, hmean, hvar]
  congr 2
  exact Real.toNNReal_of_nonneg (pottsTwoVar_nonneg hα0 hα1 hρ)

/-- **At $\alpha = 0$ (`GaussianCircle21SPARevision.tex:1871`)**: $\mathcal{H}_y(\theta) \sim
\mathcal{N}(0, 1)$. -/
theorem hasLaw_realPottsHamTwo_zero {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : (Fin d → ZMod 2) → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    {ρ : (Fin d → ZMod 2) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1) (y : Fin d → ZMod 2) :
    ProbabilityTheory.HasLaw (realPottsHamTwo d 0 ρ g y)
      (ProbabilityTheory.gaussianReal 0 1) P := by
  have h := hasLaw_realPottsHamTwo hg_ind hg_law (le_refl 0) zero_lt_one hρ y
  have hv : NNReal.mk (pottsTwoVar d 0 ρ)
      (pottsTwoVar_nonneg (le_refl 0) zero_lt_one hρ) = 1 := by
    ext
    simp only [NNReal.coe_mk, pottsTwoVar_def, zero_div, zero_mul, add_zero, inv_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    exact inv_mul_cancel₀ (pow_ne_zero d (by norm_num))
  rwa [hv] at h

/-- **Variance limit as $\alpha \to 1^-$ (`GaussianCircle21SPARevision.tex:1872`)**: assuming
$\rho_0 = 1$ and $\rho_r < 1$ for $r \ne 0$, $\sigma^2(\alpha) \to 2^{-d}$. -/
theorem tendsto_pottsTwoVar_one_left {d : ℕ} {ρ : (Fin d → ZMod 2) → ℝ}
    (hρ0 : ρ 0 = 1) (hρ_lt : ∀ r ≠ 0, ρ r < 1) :
    Tendsto (fun α ↦ pottsTwoVar d α ρ) (𝓝[<] (1 : ℝ)) (𝓝 ((2 : ℝ)⁻¹ ^ d)) := by
  have hterm_ne : ∀ r : Fin d → ZMod 2, r ≠ 0 →
      Tendsto (fun α ↦ (1 + (α / (1 - α)) * (1 - ρ r))⁻¹) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    intro r hr
    have hr_pos : 0 < 1 - ρ r := sub_pos.mpr (hρ_lt r hr)
    have hnum : Tendsto (fun α : ℝ ↦ α) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds continuousAt_id.tendsto
    have hden : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      have hsub1 : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝 (1 : ℝ)) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (continuousAt_id (x := (1 : ℝ))).tendsto
      refine ⟨tendsto_nhdsWithin_of_tendsto_nhds hsub1, ?_⟩
      exact eventually_nhdsWithin_of_forall fun α (hα : α < 1) ↦ sub_pos.mpr hα
    have hdiv : Tendsto (fun α : ℝ ↦ α / (1 - α)) (𝓝[<] (1 : ℝ)) atTop := by
      simpa [div_eq_mul_inv] using
        hnum.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp hden)
    have hbig : Tendsto (fun α : ℝ ↦ 1 + (α / (1 - α)) * (1 - ρ r)) (𝓝[<] (1 : ℝ)) atTop :=
      tendsto_const_nhds.add_atTop (hdiv.atTop_mul_const hr_pos)
    exact tendsto_inv_atTop_zero.comp hbig
  have hsum : Tendsto (fun α ↦ ∑ r : Fin d → ZMod 2, (1 + (α / (1 - α)) * (1 - ρ r))⁻¹)
      (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have hrew : (fun α ↦ ∑ r : Fin d → ZMod 2, (1 + (α / (1 - α)) * (1 - ρ r))⁻¹) =
        fun α ↦ (1 : ℝ) + ∑ r ∈ Finset.univ.erase (0 : Fin d → ZMod 2),
          (1 + (α / (1 - α)) * (1 - ρ r))⁻¹ := by
      ext α
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d → ZMod 2)), hρ0]
      norm_num
    rw [hrew]
    simpa using tendsto_const_nhds.add (tendsto_finsetSum (Finset.univ.erase (0 : Fin d → ZMod 2))
      fun r hr ↦ hterm_ne r (Finset.mem_erase.mp hr).1)
  have hmul := hsum.const_mul (((2 : ℝ) ^ d)⁻¹)
  simpa [pottsTwoVar_def, inv_pow] using hmul

/-- **Characteristic-function convergence as $\alpha \to 1^-$
(`GaussianCircle21SPARevision.tex:1872`)**: pointwise convergence of
`charFun (P.map (realPottsHamTwo d α ρ g y))` to `charFun (gaussianReal 0 ⟨2^{-d}, _⟩)`. -/
theorem tendsto_charFun_realPottsHamTwo_one_left {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod 2) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    {ρ : (Fin d → ZMod 2) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1) (hρ0 : ρ 0 = 1) (hρ_lt : ∀ r ≠ 0, ρ r < 1)
    (y : Fin d → ZMod 2) (t : ℝ) :
    Tendsto (fun α ↦ charFun (P.map (realPottsHamTwo d α ρ g y)) t) (𝓝[<] (1 : ℝ))
      (𝓝 (charFun (ProbabilityTheory.gaussianReal 0
        (NNReal.mk ((2 : ℝ)⁻¹ ^ d) (by positivity))) t)) := by
  have hcont : Continuous (fun v : ℝ ↦
      Complex.exp ((t : ℂ) * (0 : ℂ) * Complex.I - (v : ℂ) * (t : ℂ) ^ 2 / 2)) := by
    fun_prop
  have hlim : Tendsto (fun α ↦ Complex.exp ((t : ℂ) * (0 : ℂ) * Complex.I -
      (pottsTwoVar d α ρ : ℂ) * (t : ℂ) ^ 2 / 2)) (𝓝[<] (1 : ℝ))
      (𝓝 (charFun (ProbabilityTheory.gaussianReal 0
        (NNReal.mk ((2 : ℝ)⁻¹ ^ d) (by positivity))) t)) := by
    rw [ProbabilityTheory.charFun_gaussianReal]
    simpa only [Function.comp_def, NNReal.coe_mk, Complex.ofReal_zero] using
      (hcont.tendsto ((2 : ℝ)⁻¹ ^ d)).comp (tendsto_pottsTwoVar_one_left hρ0 hρ_lt)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with α (hα : α ∈ Set.Ioo 0 1)
  rw [(hasLaw_realPottsHamTwo hg_ind hg_law hα.1.le hα.2 hρ y).map_eq,
    ProbabilityTheory.charFun_gaussianReal]
  simp

/-- **Weak convergence in `ProbabilityMeasure ℝ` as $\alpha \to 1^-$
(`GaussianCircle21SPARevision.tex:1872`)**:
$\mathcal{H}_y(\theta) \Rightarrow \mathcal{N}(0, 2^{-d})$. -/
theorem tendsto_probMeasure_realPottsHamTwo_one_left {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {g : (Fin d → ZMod 2) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    {ρ : (Fin d → ZMod 2) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1) (hρ0 : ρ 0 = 1) (hρ_lt : ∀ r ≠ 0, ρ r < 1)
    (y : Fin d → ZMod 2) :
    Tendsto (fun α ↦ @Measure.toProbabilityMeasure ℝ _
        (P.map (realPottsHamTwo d α ρ g y))
        ((Measure.isProbabilityMeasure_map_iff
          (aemeasurable_realPottsHamTwo hg_law α ρ y)).mpr inferInstance))
      (𝓝[<] (1 : ℝ))
      (𝓝 ((ProbabilityTheory.gaussianReal 0
        (NNReal.mk ((2 : ℝ)⁻¹ ^ d) (by positivity))).toProbabilityMeasure)) := by
  have hcont : Continuous fun v : ℝ ↦
      (ProbabilityTheory.gaussianReal 0 v.toNNReal).toProbabilityMeasure :=
    TauCeti.Probability.continuous_gaussianReal.comp
      (continuous_const.prodMk continuous_real_toNNReal)
  have hnn : ((2 : ℝ)⁻¹ ^ d).toNNReal = NNReal.mk ((2 : ℝ)⁻¹ ^ d) (by positivity) := by
    ext; simp
  have hlim : Tendsto (fun α ↦ (ProbabilityTheory.gaussianReal 0
      (pottsTwoVar d α ρ).toNNReal).toProbabilityMeasure) (𝓝[<] (1 : ℝ))
      (𝓝 ((ProbabilityTheory.gaussianReal 0
        (NNReal.mk ((2 : ℝ)⁻¹ ^ d) (by positivity))).toProbabilityMeasure)) := by
    rw [← hnn]
    exact (hcont.tendsto ((2 : ℝ)⁻¹ ^ d)).comp (tendsto_pottsTwoVar_one_left hρ0 hρ_lt)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with α (hα : α ∈ Set.Ioo 0 1)
  refine ProbabilityMeasure.toMeasure_injective ?_
  have hmap := (hasLaw_realPottsHamTwo hg_ind hg_law hα.1.le hα.2 hρ y).map_eq
  change ((ProbabilityTheory.gaussianReal 0 (pottsTwoVar d α ρ).toNNReal).toProbabilityMeasure :
    Measure ℝ) = ((P.map (realPottsHamTwo d α ρ g y)).toProbabilityMeasure : Measure ℝ)
  rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure, hmap]
  congr 2; ext
  simp [Real.toNNReal_of_nonneg (pottsTwoVar_nonneg hα.1.le hα.2 hρ)]

/-! ### 3. Random Gibbs Measure, Annealed $\mathbb{E}[Z]$, and $q = 2$ $\log \mathbb{E}[Z]$ -/

/-- Real partition function $Z = \sum_{y \in \mathbb{Z}_q^d} e^{\beta \mathcal{H}_y(\theta)}$
(`GaussianCircle21SPARevision.tex:1881-1883`). -/
noncomputable def pottsPartitionReal {q d : ℕ} [NeZero q] {Ω : Type*} (β : ℝ)
    (H : (Fin d → ZMod q) → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ y : Fin d → ZMod q, Real.exp (β * H y ω)

theorem pottsPartitionReal_def {q d : ℕ} [NeZero q] {Ω : Type*} (β : ℝ)
    (H : (Fin d → ZMod q) → Ω → ℝ) :
    pottsPartitionReal β H = fun ω ↦ ∑ y : Fin d → ZMod q, Real.exp (β * H y ω) := (rfl)

@[simp]
theorem pottsPartitionReal_apply {q d : ℕ} [NeZero q] {Ω : Type*} (β : ℝ)
    (H : (Fin d → ZMod q) → Ω → ℝ) (ω : Ω) :
    pottsPartitionReal β H ω = ∑ y : Fin d → ZMod q, Real.exp (β * H y ω) := (rfl)

theorem pottsPartitionReal_pos {q d : ℕ} [NeZero q] {Ω : Type*} (β : ℝ)
    (H : (Fin d → ZMod q) → Ω → ℝ) (ω : Ω) :
    0 < pottsPartitionReal β H ω := by
  rw [pottsPartitionReal_apply]
  exact Finset.sum_pos (fun y _ ↦ Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩

/-- Random Gibbs probability distribution $\mathbb{P}(y; \beta) =
e^{\beta \mathcal{H}_y(\theta)} / Z$ (`GaussianCircle21SPARevision.tex:1877-1878`). -/
noncomputable def pottsGibbsProb {q d : ℕ} [NeZero q] {Ω : Type*} (β : ℝ)
    (H : (Fin d → ZMod q) → Ω → ℝ) (ω : Ω) (y : Fin d → ZMod q) : ℝ :=
  Real.exp (β * H y ω) / pottsPartitionReal β H ω

theorem pottsGibbsProb_def {q d : ℕ} [NeZero q] {Ω : Type*} (β : ℝ)
    (H : (Fin d → ZMod q) → Ω → ℝ) : pottsGibbsProb β H =
      fun ω y ↦ Real.exp (β * H y ω) / pottsPartitionReal β H ω := (rfl)

@[simp] theorem pottsGibbsProb_apply {q d : ℕ} [NeZero q] {Ω : Type*} (β : ℝ)
    (H : (Fin d → ZMod q) → Ω → ℝ) (ω : Ω) (y : Fin d → ZMod q) :
    pottsGibbsProb β H ω y = Real.exp (β * H y ω) / pottsPartitionReal β H ω := (rfl)

/-- For every $\omega \in \Omega$, `pottsGibbsProb β H ω` is a discrete probability distribution
(`IsProbDist`) on $\mathbb{Z}_q^d$. -/
theorem pottsGibbsProb_isProbDist {q d : ℕ} [NeZero q] {Ω : Type*} (β : ℝ)
    (H : (Fin d → ZMod q) → Ω → ℝ) (ω : Ω) :
    ProbabilityTheory.IsProbDist (pottsGibbsProb β H ω) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun y ↦ div_nonneg (Real.exp_pos _).le (pottsPartitionReal_pos β H ω).le, ?_⟩
  simp_rw [pottsGibbsProb_apply, ← Finset.sum_div, ← pottsPartitionReal_apply]
  exact div_self (pottsPartitionReal_pos β H ω).ne'

/-- Complex partition function $Z = \sum_{y \in \mathbb{Z}_q^d} \exp(\beta \mathcal{H}_y(\theta))$
(`GaussianCircle21SPARevision.tex:1881-1883`). -/
noncomputable def pottsPartitionComplex {q d : ℕ} [NeZero q] {Ω : Type*} (β : ℝ)
    (H : (Fin d → ZMod q) → Ω → ℂ) (ω : Ω) : ℂ :=
  ∑ y : Fin d → ZMod q, Complex.exp ((β : ℂ) * H y ω)

theorem pottsPartitionComplex_def {q d : ℕ} [NeZero q] {Ω : Type*} (β : ℝ)
    (H : (Fin d → ZMod q) → Ω → ℂ) : pottsPartitionComplex β H =
      fun ω ↦ ∑ y : Fin d → ZMod q, Complex.exp ((β : ℂ) * H y ω) := (rfl)

@[simp] theorem pottsPartitionComplex_apply {q d : ℕ} [NeZero q] {Ω : Type*} (β : ℝ)
    (H : (Fin d → ZMod q) → Ω → ℂ) (ω : Ω) : pottsPartitionComplex β H ω =
      ∑ y : Fin d → ZMod q, Complex.exp ((β : ℂ) * H y ω) := (rfl)

private lemma integrable_complexExp_finsetSum_stdGaussian {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ι → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (S : Finset ι) (z : ι → ℂ) :
    Integrable (fun ω ↦ Complex.exp (∑ r ∈ S, z r * (g r ω : ℂ))) P := by
  let X : Ω → ℝ := fun ω ↦ ∑ r : S, (z r.1).re * g r.1 ω
  have hX_meas : AEMeasurable X P :=
    Finset.aemeasurable_fun_sum Finset.univ fun r _ ↦ (hg_law r.1).aemeasurable.const_mul _
  have hX_gauss : ProbabilityTheory.HasGaussianLaw X P := by
    have hcomp : ProbabilityTheory.iIndepFun (fun (r : S) ω ↦ (z r.1).re * g r.1 ω) P :=
      (hg_ind.precomp Subtype.val_injective).comp (fun r x ↦ (z r.1).re * x)
        (fun r ↦ measurable_const_mul _)
    exact ProbabilityTheory.iIndepFun.hasGaussianLaw_fun_sum
      (fun r ↦ (hg_law r.1).hasGaussianLaw.fun_smul (z r.1).re) hcomp
  have hnorm_int : Integrable (fun ω ↦ Real.exp (X ω)) P := by
    have hexp_gauss : Integrable (fun x : ℝ ↦ Real.exp (1 * x))
        (ProbabilityTheory.gaussianReal P[X] Var[X; P].toNNReal) :=
      ProbabilityTheory.integrable_exp_mul_gaussianReal 1
    rw [← hX_gauss.map_eq_gaussianReal] at hexp_gauss
    simpa [Function.comp_def, one_mul] using hexp_gauss.comp_aemeasurable hX_meas
  have hmeas_c : AEStronglyMeasurable
      (fun ω ↦ Complex.exp (∑ r ∈ S, z r * (g r ω : ℂ))) P := by
    have hsum_meas : AEMeasurable (fun ω ↦ ∑ r ∈ S, z r * (g r ω : ℂ)) P :=
      Finset.aemeasurable_fun_sum S fun r _ ↦
        (Complex.continuous_ofReal.measurable.comp_aemeasurable (hg_law r).aemeasurable).const_mul _
    exact (Complex.continuous_exp.measurable.comp_aemeasurable hsum_meas).aestronglyMeasurable
  rw [← integrable_norm_iff hmeas_c]
  refine hnorm_int.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [Complex.norm_exp, Complex.re_sum]; congr 1; dsimp only [X]
  rw [← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [Complex.mul_re]

/-- **Annealed partition function (`GaussianCircle21SPARevision.tex:1885-1893`)**: for deterministic
$b(y, x)$, $0 \le \alpha < 1$, and $|\rho_r| \le 1$,
$\mathbb{E}[Z] = \sum_y \prod_r \exp\left(\frac{\beta^2}{2 q^d}
\frac{(\sum_x b(y, x) \theta_1^{x \cdot r})^2}{1 + \frac{\alpha}{1-\alpha}(1 - \rho_r)}\right)$. -/
theorem expectation_pottsPartitionComplex {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ZMod q) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1)
    (b : (Fin d → ZMod q) → (Fin d → ZMod q) → ℂ) (β : ℝ) :
    ∫ ω, pottsPartitionComplex β
        (gaussianPottsHamiltonian b (spectralGaussianField α ρ g)) ω ∂P =
      ∑ y : Fin d → ZMod q, ∏ r : Fin d → ZMod q, Complex.exp
        (((β : ℂ) ^ 2 / (2 * (q : ℂ) ^ d)) *
          (∑ x : Fin d → ZMod q, b y x * rootOfUnityPow q (innerZMod x r)) ^ 2 /
            (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - (ρ r : ℂ)))) := by
  let coeff (y r : Fin d → ZMod q) : ℂ :=
    -(β : ℂ) * (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ *
      (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ)⁻¹ *
      ∑ x : Fin d → ZMod q, b y x * rootOfUnityPow q (innerZMod x r)
  have hrew (y : Fin d → ZMod q) (ω : Ω) :
      Complex.exp ((β : ℂ) *
        gaussianPottsHamiltonian b (spectralGaussianField α ρ g) y ω) =
        Complex.exp (∑ r : Fin d → ZMod q, coeff y r * (g r ω : ℂ)) := by
    congr 1; rw [gaussianPottsHamiltonian_eq_sum_bond, mul_neg, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [gaussianPottsBond_apply]; dsimp only [coeff]; ring
  have hint (y : Fin d → ZMod q) : Integrable (fun ω ↦ Complex.exp ((β : ℂ) *
      gaussianPottsHamiltonian b (spectralGaussianField α ρ g) y ω)) P := by
    simp_rw [hrew y]; exact integrable_complexExp_finsetSum_stdGaussian hg_ind hg_law Finset.univ _
  simp_rw [pottsPartitionComplex_apply]
  rw [integral_finsetSum Finset.univ fun y _ ↦ hint y]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hprod (ω : Ω) : Complex.exp ((β : ℂ) *
      gaussianPottsHamiltonian b (spectralGaussianField α ρ g) y ω) =
      ∏ r : Fin d → ZMod q, Complex.exp (coeff y r * (g r ω : ℂ)) := by
    rw [hrew y, Complex.exp_sum]
  simp_rw [hprod]
  rw [hg_ind.integral_fun_prod_comp
    (f := fun r (x : ℝ) ↦ Complex.exp (coeff y r * (x : ℂ)))
    (fun r ↦ (hg_law r).aemeasurable)
    (fun r ↦ (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hmgf : ∫ ω, Complex.exp (coeff y r * (g r ω : ℂ)) ∂P =
      Complex.exp ((coeff y r) ^ 2 / 2) := by
    have h := ProbabilityTheory.complexMGF_gaussianReal (hg_law r) (coeff y r)
    rw [ProbabilityTheory.complexMGF] at h; simpa using h
  rw [hmgf]; congr 1
  have hq_nn : 0 ≤ (q : ℝ) ^ d := by positivity
  have hlam_nn : 0 ≤ 1 + (α / (1 - α)) * (1 - ρ r) := add_nonneg zero_le_one
    (mul_nonneg (div_nonneg hα0 (sub_pos.mpr hα1).le) (sub_nonneg.mpr (abs_le.mp (hρ r)).2))
  have hsq_q : ((Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹) ^ 2 = ((q : ℂ) ^ d)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt hq_nn]; push_cast; rfl
  have hsq_lam : ((Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ)⁻¹) ^ 2 =
      (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - (ρ r : ℂ)))⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt hlam_nn]; push_cast; rfl
  dsimp only [coeff]
  calc (-(β : ℂ) * (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ *
        (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ)⁻¹ *
        ∑ x : Fin d → ZMod q, b y x * rootOfUnityPow q (innerZMod x r)) ^ 2 / 2
      = ((β : ℂ) ^ 2 / 2) * ((Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹) ^ 2 *
          ((Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ)⁻¹) ^ 2 *
          (∑ x : Fin d → ZMod q, b y x * rootOfUnityPow q (innerZMod x r)) ^ 2 := by ring
    _ = _ := by rw [hsq_q, hsq_lam]; ring

/-- **Annealed log-partition identity for $q = 2$ (`GaussianCircle21SPARevision.tex:1894-1899`)**:
for $q = 2$ and $\sigma^2 = (1 - \alpha) G(0, 0; \alpha)$,
$\log \mathbb{E}[Z] = d \log 2 + \frac{\beta^2}{2}\sigma^2$. -/
theorem log_expectation_pottsPartitionTwo {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : (Fin d → ZMod 2) → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ZMod 2) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1)
    (β : ℝ) :
    let σsq : ℝ := (killedGreenSpectral α (fun r ↦ (ρ r : ℂ)) 0 0).re
    Real.log (∫ ω, pottsPartitionReal β (realPottsHamTwo d α ρ g) ω ∂P) =
      (d : ℝ) * Real.log 2 + (β ^ 2 / 2) * σsq := by
  intro σsq
  have hint (y : Fin d → ZMod 2) :
      Integrable (fun ω ↦ Real.exp (β * realPottsHamTwo d α ρ g y ω)) P := by
    have hexp : Integrable (fun x : ℝ ↦ Real.exp (β * x))
        (ProbabilityTheory.gaussianReal 0
          (NNReal.mk (pottsTwoVar d α ρ) (pottsTwoVar_nonneg hα0 hα1 hρ))) :=
      ProbabilityTheory.integrable_exp_mul_gaussianReal β
    have hlaw := hasLaw_realPottsHamTwo hg_ind hg_law hα0 hα1 hρ y
    rw [← hlaw.map_eq] at hexp
    simpa [Function.comp_def] using hexp.comp_aemeasurable hlaw.aemeasurable
  have hterm (y : Fin d → ZMod 2) :
      ∫ ω, Real.exp (β * realPottsHamTwo d α ρ g y ω) ∂P =
        Real.exp ((β ^ 2 / 2) * σsq) := by
    have hlaw := hasLaw_realPottsHamTwo hg_ind hg_law hα0 hα1 hρ y
    have hmgf := ProbabilityTheory.mgf_gaussianReal hlaw β
    rw [ProbabilityTheory.mgf] at hmgf
    rw [hmgf]
    congr 1
    have hσ : σsq = pottsTwoVar d α ρ := (pottsTwoVar_eq_re_killedGreenSpectral d α ρ 0).symm
    rw [hσ]
    simp only [NNReal.coe_mk]
    ring
  simp_rw [pottsPartitionReal_apply]
  rw [integral_finsetSum Finset.univ fun y _ ↦ hint y]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_mul (pow_ne_zero d (by norm_num)) (Real.exp_pos _).ne',
    Real.log_pow, Real.log_exp]

/-! ### 4. Small-$\beta$ Free Energy Expansion (`GaussianCircle21SPARevision.tex:1901-1919`) -/

/-- Free energy $F_d(\beta) = \beta^{-1} \mathbb{E}[\log Z]$
(`GaussianCircle21SPARevision.tex:1905`). -/
noncomputable def pottsFreeEnergy {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    (β : ℝ) (H : (Fin d → ZMod q) → Ω → ℝ) (P : Measure Ω) : ℝ :=
  β⁻¹ * ∫ ω, Real.log (pottsPartitionReal β H ω) ∂P

theorem pottsFreeEnergy_def {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    (β : ℝ) (H : (Fin d → ZMod q) → Ω → ℝ) (P : Measure Ω) :
    pottsFreeEnergy β H P = β⁻¹ * ∫ ω, Real.log (pottsPartitionReal β H ω) ∂P := (rfl)

@[simp]
theorem pottsFreeEnergy_apply {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    (β : ℝ) (H : (Fin d → ZMod q) → Ω → ℝ) (P : Measure Ω) :
    pottsFreeEnergy β H P = β⁻¹ * ∫ ω, Real.log (pottsPartitionReal β H ω) ∂P := (rfl)

/-- Deterministic third-order Taylor remainder bound for the finite-spin log-partition cumulant
generating function $\log \sum_{y \in \mathbb{Z}_q^d} e^{\beta h_y}$ valid for all $\beta \ge 0$
and $h : \mathbb{Z}_q^d \to \mathbb{R}$. -/
theorem pottsCGF_taylor_bound {q d : ℕ} [NeZero q]
    (h : (Fin d → ZMod q) → ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    let hBar : ℝ := ((q : ℝ) ^ d)⁻¹ * ∑ y : Fin d → ZMod q, h y
    let hSqBar : ℝ := ((q : ℝ) ^ d)⁻¹ * ∑ y : Fin d → ZMod q, h y ^ 2
    |Real.log (∑ y : Fin d → ZMod q, Real.exp (β * h y)) -
        ((d : ℝ) * Real.log q + β * hBar + (β ^ 2 / 2) * (hSqBar - hBar ^ 2))| ≤
      (4 / 3 : ℝ) * β ^ 3 * ∑ y : Fin d → ZMod q, |h y| ^ 3 := by
  intro hBar hSqBar
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simp only [zero_mul, Real.exp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Real.log_pow, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero]
    rw [sub_self, abs_zero]
    positivity
  let S : ℝ → ℝ := fun t ↦ ∑ y : Fin d → ZMod q, Real.exp (t * h y)
  have hS_pos : ∀ t : ℝ, 0 < S t :=
    fun t ↦ Finset.sum_pos (fun y _ ↦ Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩
  let f : ℝ → ℝ := fun t ↦ Real.log (S t)
  let w : ℝ → (Fin d → ZMod q) → ℝ := fun t y ↦ Real.exp (t * h y - f t)
  let f1 : ℝ → ℝ := fun t ↦ ∑ y : Fin d → ZMod q, h y * w t y
  let f2 : ℝ → ℝ := fun t ↦ (∑ y : Fin d → ZMod q, h y ^ 2 * w t y) - f1 t ^ 2
  let f3 : ℝ → ℝ := fun t ↦ ∑ y : Fin d → ZMod q, (h y - f1 t) ^ 3 * w t y
  have hw_eq (t : ℝ) (y : Fin d → ZMod q) : w t y = Real.exp (t * h y) / S t := by
    dsimp only [w, f]
    rw [Real.exp_sub, Real.exp_log (hS_pos t)]
  have hw_nonneg (t : ℝ) (y : Fin d → ZMod q) : 0 ≤ w t y := (Real.exp_pos _).le
  have hw_sum (t : ℝ) : ∑ y : Fin d → ZMod q, w t y = 1 := by
    simp_rw [hw_eq t, ← Finset.sum_div]
    exact div_self (hS_pos t).ne'
  have hS_deriv (t : ℝ) : HasDerivAt S (∑ y : Fin d → ZMod q, h y * Real.exp (t * h y)) t := by
    simpa [S, mul_comm (h _)] using HasDerivAt.fun_sum (u := Finset.univ)
      (fun y _ ↦ ((hasDerivAt_id t).mul_const (h y)).exp)
  have hf_deriv (t : ℝ) : HasDerivAt f (f1 t) t := by
    have hlog := (hS_deriv t).log (hS_pos t).ne'
    convert hlog using 1
    simp_rw [f1, hw_eq t, mul_div_assoc', ← Finset.sum_div]
  have hw_deriv (t : ℝ) (y : Fin d → ZMod q) :
      HasDerivAt (fun s ↦ w s y) ((h y - f1 t) * w t y) t := by
    have hexp := (((hasDerivAt_id t).mul_const (h y)).sub (hf_deriv t)).exp
    simpa [w, mul_comm (w t y)] using hexp
  have hf1_deriv (t : ℝ) : HasDerivAt f1 (f2 t) t := by
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun y _ ↦ (hw_deriv t y).const_mul (h y)
    convert hs using 1
    calc (∑ y : Fin d → ZMod q, h y ^ 2 * w t y) - f1 t ^ 2
        = ∑ y : Fin d → ZMod q, h y ^ 2 * w t y - f1 t * ∑ y : Fin d → ZMod q, h y * w t y := by
          rw [sq]
      _ = ∑ y : Fin d → ZMod q, h y * ((h y - f1 t) * w t y) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
  have hf2_deriv (t : ℝ) : HasDerivAt f2 (f3 t) t := by
    have hs1 := HasDerivAt.fun_sum (u := Finset.univ) fun y _ ↦ (hw_deriv t y).const_mul (h y ^ 2)
    have hs2 := (hf1_deriv t).pow 2
    convert hs1.sub hs2 using 1
    have hzero : ∑ y : Fin d → ZMod q, (f1 t) ^ 2 * (h y - f1 t) * w t y = 0 := by
      simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
        show ∑ y : Fin d → ZMod q, h y * w t y = f1 t from rfl, hw_sum t]; ring
    have hlin : (2 : ℝ) * f1 t ^ (2 - 1) * f2 t =
        ∑ y : Fin d → ZMod q, 2 * f1 t * h y * (h y - f1 t) * w t y := by
      have hf2_alt : f2 t = ∑ y : Fin d → ZMod q, h y * ((h y - f1 t) * w t y) := by
        dsimp only [f2]
        calc (∑ y : Fin d → ZMod q, h y ^ 2 * w t y) - f1 t ^ 2
            = ∑ y : Fin d → ZMod q, h y ^ 2 * w t y -
                f1 t * ∑ y : Fin d → ZMod q, h y * w t y := by rw [sq]
          _ = ∑ y : Fin d → ZMod q, h y * ((h y - f1 t) * w t y) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun y _ ↦ by ring
      rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, hf2_alt, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    dsimp only [f3]
    calc (∑ y : Fin d → ZMod q, (h y - f1 t) ^ 3 * w t y)
        = ∑ y : Fin d → ZMod q, h y ^ 2 * (h y - f1 t) * w t y -
            ∑ y : Fin d → ZMod q, 2 * f1 t * h y * (h y - f1 t) * w t y +
            ∑ y : Fin d → ZMod q, f1 t ^ 2 * (h y - f1 t) * w t y := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
      _ = (∑ y : Fin d → ZMod q, h y ^ 2 * ((h y - f1 t) * w t y)) -
            ↑2 * f1 t ^ (2 - 1) * f2 t := by
          rw [hzero, add_zero, ← hlin]
          norm_cast
          congr 1
          exact Finset.sum_congr rfl fun y _ ↦ by ring
  have hf_smooth : ContDiff ℝ (3 : ℕ) f := by
    have hS_smooth : ContDiff ℝ (3 : ℕ) S :=
      ContDiff.sum fun y _ ↦ Real.contDiff_exp.comp (contDiff_id.mul contDiff_const)
    exact hS_smooth.log fun t ↦ (hS_pos t).ne'
  have hlag := taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (x := β) (x₀ := 0) (n := 2)
    hβ_pos.ne hf_smooth.contDiffOn
  rcases hlag with ⟨x', _, hx'⟩
  have hderiv1 : deriv f = f1 := funext fun t ↦ (hf_deriv t).deriv
  have hderiv2 : iteratedDeriv 2 f = f2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv1]
    exact funext fun t ↦ (hf1_deriv t).deriv
  have hderiv3 : iteratedDeriv 3 f = f3 := by
    rw [iteratedDeriv_succ, hderiv2]
    exact funext fun t ↦ (hf2_deriv t).deriv
  have hu : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) β) := uniqueDiffOn_uIcc hβ_pos.ne
  have hi0 : iteratedDerivWithin 0 f (Set.uIcc 0 β) 0 = f 0 := by simp
  have hi1 : iteratedDerivWithin 1 f (Set.uIcc 0 β) 0 = f1 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (n := 1) hu
      (hf_smooth.of_le (by norm_num)).contDiffAt Set.left_mem_uIcc,
      iteratedDeriv_one, hderiv1]
  have hi2 : iteratedDerivWithin 2 f (Set.uIcc 0 β) 0 = f2 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (n := 2) hu
      (hf_smooth.of_le (by norm_num)).contDiffAt Set.left_mem_uIcc, hderiv2]
  have hw0 (y : Fin d → ZMod q) : w 0 y = ((q : ℝ) ^ d)⁻¹ := by
    rw [hw_eq]
    simp [S, ZMod.card]
  have hf0 : f 0 = (d : ℝ) * Real.log q := by
    simp [f, S, ZMod.card, Real.log_pow]
  have hf1_0 : f1 0 = hBar := by
    simp only [f1, hw0, hBar, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
  have hf2_0 : f2 0 = hSqBar - hBar ^ 2 := by
    simp only [f2, hf1_0, hw0, hSqBar, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
  have htaylor : taylorWithinEval f 2 (Set.uIcc 0 β) 0 β =
      (d : ℝ) * Real.log q + β * hBar + (β ^ 2 / 2) * (hSqBar - hBar ^ 2) := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [sub_zero, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      smul_eq_mul, Nat.factorial_one, pow_one, Nat.factorial_two, Nat.cast_ofNat, hi0, hi1, hi2,
      hf0, hf1_0, hf2_0]
    ring
  rw [htaylor, hderiv3] at hx'
  obtain ⟨y₀, _, hy₀⟩ := Finset.exists_max_image Finset.univ (fun y ↦ |h y|)
    ⟨0, Finset.mem_univ 0⟩
  have hf1_bd : |f1 x'| ≤ |h y₀| := by
    calc |f1 x'| ≤ ∑ y : Fin d → ZMod q, |h y * w x' y| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : Fin d → ZMod q, |h y| * w x' y :=
          Finset.sum_congr rfl fun y _ ↦ by rw [abs_mul, abs_of_nonneg (hw_nonneg x' y)]
      _ ≤ ∑ y : Fin d → ZMod q, |h y₀| * w x' y :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hy₀ y (Finset.mem_univ y))
            (hw_nonneg x' y)
      _ = |h y₀| := by rw [← Finset.mul_sum, hw_sum x', mul_one]
  have hf3_bd : |f3 x'| ≤ 8 * ∑ y : Fin d → ZMod q, |h y| ^ 3 := by
    have hdiff_bd (y : Fin d → ZMod q) : |h y - f1 x'| ≤ 2 * |h y₀| := by
      linarith [abs_sub (h y) (f1 x'), hy₀ y (Finset.mem_univ y), hf1_bd]
    have hcub_bd : |h y₀| ^ 3 ≤ ∑ y : Fin d → ZMod q, |h y| ^ 3 :=
      Finset.single_le_sum (f := fun y ↦ |h y| ^ 3) (fun y _ ↦ by positivity)
        (Finset.mem_univ y₀)
    calc |f3 x'| ≤ ∑ y : Fin d → ZMod q, |(h y - f1 x') ^ 3 * w x' y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : Fin d → ZMod q, |h y - f1 x'| ^ 3 * w x' y :=
          Finset.sum_congr rfl fun y _ ↦ by rw [abs_mul, abs_pow, abs_of_nonneg (hw_nonneg x' y)]
      _ ≤ ∑ y : Fin d → ZMod q, (2 * |h y₀|) ^ 3 * w x' y :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) (hdiff_bd y) 3) (hw_nonneg x' y)
      _ = 8 * |h y₀| ^ 3 := by rw [← Finset.mul_sum, hw_sum x', mul_one]; ring
      _ ≤ 8 * ∑ y : Fin d → ZMod q, |h y| ^ 3 := by gcongr
  have hrem_eq : Real.log (∑ y : Fin d → ZMod q, Real.exp (β * h y)) -
      ((d : ℝ) * Real.log q + β * hBar + (β ^ 2 / 2) * (hSqBar - hBar ^ 2)) =
      f3 x' * β ^ 3 / 6 := by
    simpa [f, S, sub_zero, Nat.factorial_succ, Nat.factorial_two] using hx'
  rw [hrem_eq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
    abs_of_nonneg (pow_nonneg hβ_pos.le 3)]
  calc |f3 x'| * β ^ 3 / 6 ≤ (8 * ∑ y : Fin d → ZMod q, |h y| ^ 3) * β ^ 3 / 6 := by gcongr
    _ = (4 / 3 : ℝ) * β ^ 3 * ∑ y : Fin d → ZMod q, |h y| ^ 3 := by ring

private lemma integrable_log_pottsPartitionReal {q d : ℕ} [NeZero q] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : (Fin d → ZMod q) → Ω → ℝ} (hH : ∀ y, MemLp (H y) 3 P) (β : ℝ) :
    Integrable (fun ω ↦ Real.log (pottsPartitionReal β H ω)) P := by
  have hH1 (y : Fin d → ZMod q) : Integrable (H y) P := (hH y).integrable (by norm_num)
  have hsum_meas : AEMeasurable (fun ω ↦ pottsPartitionReal β H ω) P := by
    simp_rw [pottsPartitionReal_apply]
    exact Finset.aemeasurable_fun_sum Finset.univ fun y _ ↦
      Real.continuous_exp.measurable.comp_aemeasurable
        ((hH1 y).aemeasurable.const_mul β)
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.log (pottsPartitionReal β H ω)) P :=
    (Real.measurable_log.comp_aemeasurable hsum_meas).aestronglyMeasurable
  have hrhs : Integrable (fun ω ↦
      |β| * |H 0 ω| + |(d : ℝ) * Real.log q| + |β| * ∑ y : Fin d → ZMod q, |H y ω|) P :=
    (((hH1 0).abs.const_mul |β|).add (integrable_const _)).add
      ((integrable_finsetSum Finset.univ fun y _ ↦ (hH1 y).abs).const_mul |β|)
  refine hrhs.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hlow : -(|β| * |H 0 ω|) ≤ Real.log (pottsPartitionReal β H ω) := by
    have hexp_le : Real.exp (β * H 0 ω) ≤ pottsPartitionReal β H ω := by
      rw [pottsPartitionReal_apply]
      exact Finset.single_le_sum (f := fun y ↦ Real.exp (β * H y ω))
        (fun y _ ↦ (Real.exp_pos _).le) (Finset.mem_univ (0 : Fin d → ZMod q))
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp] at hlog
    have habs : -(|β| * |H 0 ω|) ≤ β * H 0 ω := by
      rw [← abs_mul]
      exact neg_abs_le (β * H 0 ω)
    exact habs.trans hlog
  have hupp : Real.log (pottsPartitionReal β H ω) ≤
      (d : ℝ) * Real.log q + |β| * ∑ y : Fin d → ZMod q, |H y ω| := by
    have hsum_le : pottsPartitionReal β H ω ≤
        (q : ℝ) ^ d * Real.exp (|β| * ∑ y : Fin d → ZMod q, |H y ω|) := by
      rw [pottsPartitionReal_apply]
      calc ∑ y : Fin d → ZMod q, Real.exp (β * H y ω)
          ≤ ∑ _y : Fin d → ZMod q, Real.exp (|β| * ∑ y : Fin d → ZMod q, |H y ω|) := by
            refine Finset.sum_le_sum fun y _ ↦ Real.exp_le_exp.mpr ?_
            have hy : β * H y ω ≤ |β| * |H y ω| := by
              rw [← abs_mul]; exact le_abs_self _
            exact hy.trans (mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun z ↦ |H z ω|) (fun z _ ↦ abs_nonneg _)
                (Finset.mem_univ y))
              (abs_nonneg _))
        _ = (q : ℝ) ^ d * Real.exp (|β| * ∑ y : Fin d → ZMod q, |H y ω|) := by
            simp [ZMod.card]
    have hlog := Real.log_le_log (pottsPartitionReal_pos β H ω) hsum_le
    rw [Real.log_mul (pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne q))) (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp] at hlog
    exact hlog
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, ?_⟩
  · linarith [abs_nonneg ((d : ℝ) * Real.log q),
      mul_nonneg (abs_nonneg β)
        (Finset.sum_nonneg (s := Finset.univ) fun y _ ↦ abs_nonneg (H y ω))]
  · linarith [le_abs_self ((d : ℝ) * Real.log q),
      mul_nonneg (abs_nonneg β) (abs_nonneg (H 0 ω))]

/-- **Small-$\beta$ free energy expansion (`GaussianCircle21SPARevision.tex:1905-1914`)**: for any
centered field $H : \mathbb{Z}_q^d \to \Omega \to \mathbb{R}$ with finite third moments and
$\beta > 0$,
$$\left|F_d(\beta) - \left(\frac{d}{\beta}\log q + \frac{\beta}{2q^d}\sum_y \mathbb{E}[H_y^2]
- \frac{\beta}{2q^{2d}}\mathbb{E}\Big[\big(\sum_y H_y\big)^2\Big]\right)\right|
\le \frac{4}{3}\beta^2 \sum_y \mathbb{E}[|H_y|^3].$$ -/
theorem pottsFreeEnergy_expansion_bound {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : (Fin d → ZMod q) → Ω → ℝ}
    (hH : ∀ y, MemLp (H y) 3 P) (hH_mean : ∀ y, ∫ ω, H y ω ∂P = 0)
    {β : ℝ} (hβ : 0 < β) :
    |pottsFreeEnergy β H P -
        (β⁻¹ * (d : ℝ) * Real.log q +
          (β / (2 * (q : ℝ) ^ d)) * ∑ y : Fin d → ZMod q, ∫ ω, H y ω ^ 2 ∂P -
          (β / (2 * (q : ℝ) ^ (2 * d))) * ∫ ω, (∑ y : Fin d → ZMod q, H y ω) ^ 2 ∂P)| ≤
      (4 / 3 : ℝ) * β ^ 2 * ∑ y : Fin d → ZMod q, ∫ ω, |H y ω| ^ 3 ∂P := by
  let C₀ : ℝ := ((q : ℝ) ^ d)⁻¹
  let hBar : Ω → ℝ := fun ω ↦ C₀ * ∑ y : Fin d → ZMod q, H y ω
  let hSqBar : Ω → ℝ := fun ω ↦ C₀ * ∑ y : Fin d → ZMod q, H y ω ^ 2
  have hint_log : Integrable (fun ω ↦ Real.log (pottsPartitionReal β H ω)) P :=
    integrable_log_pottsPartitionReal hH β
  have hint_1 (y : Fin d → ZMod q) : Integrable (H y) P := (hH y).integrable (by norm_num)
  have hint_2 (y : Fin d → ZMod q) : Integrable (fun ω ↦ H y ω ^ 2) P :=
    ((hH y).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3)).integrable_sq
  have hsum_memLp : ∀ s : Finset (Fin d → ZMod q),
      MemLp (fun ω ↦ ∑ y ∈ s, H y ω) 2 P := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => exact MemLp.zero
    | @insert y s hy ih =>
        convert ((hH y).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3)).add ih using 1
        ext ω; simp [Finset.sum_insert hy]
  have hint_sum_sq : Integrable (fun ω ↦ (∑ y : Fin d → ZMod q, H y ω) ^ 2) P :=
    (hsum_memLp Finset.univ).integrable_sq
  have hint_3 (y : Fin d → ZMod q) : Integrable (fun ω ↦ |H y ω| ^ 3) P := by
    simpa [Real.norm_eq_abs] using (hH y).integrable_norm_pow (by norm_num : (3 : ℕ) ≠ 0)
  have hint_hBar : Integrable hBar P :=
    (integrable_finsetSum Finset.univ fun y _ ↦ hint_1 y).const_mul C₀
  have hint_hSqBar : Integrable hSqBar P :=
    (integrable_finsetSum Finset.univ fun y _ ↦ hint_2 y).const_mul C₀
  have hint_hBar_sq : Integrable (fun ω ↦ hBar ω ^ 2) P := by
    simpa [hBar, mul_pow] using hint_sum_sq.const_mul (C₀ ^ 2)
  have hint_const : Integrable (fun _ : Ω ↦ (d : ℝ) * Real.log q) P := integrable_const _
  have hint_lin : Integrable (fun ω ↦ β * hBar ω) P := hint_hBar.const_mul β
  have hint_quad : Integrable (fun ω ↦ (β ^ 2 / 2) * (hSqBar ω - hBar ω ^ 2)) P :=
    (hint_hSqBar.sub hint_hBar_sq).const_mul (β ^ 2 / 2)
  have hint_taylor : Integrable (fun ω ↦
      (d : ℝ) * Real.log q + β * hBar ω + (β ^ 2 / 2) * (hSqBar ω - hBar ω ^ 2)) P :=
    (hint_const.add hint_lin).add hint_quad
  have hint_rhs : Integrable (fun ω ↦ (4 / 3 : ℝ) * β ^ 3 * ∑ y : Fin d → ZMod q, |H y ω| ^ 3) P :=
    (integrable_finsetSum Finset.univ fun y _ ↦ hint_3 y).const_mul _
  have hdiff_bd : |∫ ω, (Real.log (pottsPartitionReal β H ω) -
      ((d : ℝ) * Real.log q + β * hBar ω + (β ^ 2 / 2) * (hSqBar ω - hBar ω ^ 2))) ∂P| ≤
      (4 / 3 : ℝ) * β ^ 3 * ∑ y : Fin d → ZMod q, ∫ ω, |H y ω| ^ 3 ∂P := by
    calc |∫ ω, (Real.log (pottsPartitionReal β H ω) -
          ((d : ℝ) * Real.log q + β * hBar ω + (β ^ 2 / 2) * (hSqBar ω - hBar ω ^ 2))) ∂P|
        ≤ ∫ ω, |Real.log (pottsPartitionReal β H ω) -
            ((d : ℝ) * Real.log q + β * hBar ω +
              (β ^ 2 / 2) * (hSqBar ω - hBar ω ^ 2))| ∂P := by
          have hni := norm_integral_le_integral_norm (μ := P) (fun ω ↦
            Real.log (pottsPartitionReal β H ω) -
              ((d : ℝ) * Real.log q + β * hBar ω + (β ^ 2 / 2) * (hSqBar ω - hBar ω ^ 2)))
          rw [Real.norm_eq_abs] at hni; simp_rw [Real.norm_eq_abs] at hni; exact hni
      _ ≤ ∫ ω, (4 / 3 : ℝ) * β ^ 3 * ∑ y : Fin d → ZMod q, |H y ω| ^ 3 ∂P :=
          integral_mono (hint_log.sub hint_taylor).norm hint_rhs fun ω ↦
            pottsCGF_taylor_bound (fun y ↦ H y ω) hβ.le
      _ = (4 / 3 : ℝ) * β ^ 3 * ∑ y : Fin d → ZMod q, ∫ ω, |H y ω| ^ 3 ∂P := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun y _ ↦ hint_3 y]
  have hhBar_int : ∫ ω, hBar ω ∂P = 0 := by
    simp only [hBar]; rw [integral_const_mul, integral_finsetSum Finset.univ fun y _ ↦ hint_1 y]
    simp [hH_mean]
  have hhSqBar_int : ∫ ω, hSqBar ω ∂P = C₀ * ∑ y : Fin d → ZMod q, ∫ ω, H y ω ^ 2 ∂P := by
    simp only [hSqBar]; rw [integral_const_mul, integral_finsetSum Finset.univ fun y _ ↦ hint_2 y]
  have hhBar_sq_int : ∫ ω, hBar ω ^ 2 ∂P = C₀ ^ 2 * ∫ ω, (∑ y : Fin d → ZMod q, H y ω) ^ 2 ∂P := by
    have hrew : (fun ω ↦ hBar ω ^ 2) = fun ω ↦ C₀ ^ 2 * (∑ y : Fin d → ZMod q, H y ω) ^ 2 := by
      ext ω; dsimp only [hBar]; ring
    rw [hrew, integral_const_mul]
  have hint_lhs : ∫ ω, (Real.log (pottsPartitionReal β H ω) -
      ((d : ℝ) * Real.log q + β * hBar ω + (β ^ 2 / 2) * (hSqBar ω - hBar ω ^ 2))) ∂P =
      (∫ ω, Real.log (pottsPartitionReal β H ω) ∂P) -
        ((d : ℝ) * Real.log q +
          (β ^ 2 / 2) * (C₀ * ∑ y : Fin d → ZMod q, ∫ ω, H y ω ^ 2 ∂P -
            C₀ ^ 2 * ∫ ω, (∑ y : Fin d → ZMod q, H y ω) ^ 2 ∂P)) := by
    rw [integral_sub hint_log hint_taylor,
      integral_add (f := fun ω ↦ (d : ℝ) * Real.log q + β * hBar ω)
        (g := fun ω ↦ (β ^ 2 / 2) * (hSqBar ω - hBar ω ^ 2))
        (hint_const.add hint_lin) hint_quad,
      integral_add (f := fun _ ↦ (d : ℝ) * Real.log q) (g := fun ω ↦ β * hBar ω)
        hint_const hint_lin,
      integral_const, probReal_univ, one_smul, integral_const_mul, hhBar_int, mul_zero, add_zero,
      integral_const_mul, integral_sub hint_hSqBar hint_hBar_sq, hhSqBar_int, hhBar_sq_int]
  rw [hint_lhs] at hdiff_bd
  have hpow2d : ((q : ℝ) ^ d) ^ 2 = (q : ℝ) ^ (2 * d) := by rw [← pow_mul, mul_comm d 2]
  have hlhs_rew : β⁻¹ * ((∫ ω, Real.log (pottsPartitionReal β H ω) ∂P) -
      ((d : ℝ) * Real.log q +
        (β ^ 2 / 2) * (C₀ * ∑ y : Fin d → ZMod q, ∫ ω, H y ω ^ 2 ∂P -
          C₀ ^ 2 * ∫ ω, (∑ y : Fin d → ZMod q, H y ω) ^ 2 ∂P))) =
      pottsFreeEnergy β H P -
        (β⁻¹ * (d : ℝ) * Real.log q +
          (β / (2 * (q : ℝ) ^ d)) * ∑ y : Fin d → ZMod q, ∫ ω, H y ω ^ 2 ∂P -
          (β / (2 * (q : ℝ) ^ (2 * d))) * ∫ ω, (∑ y : Fin d → ZMod q, H y ω) ^ 2 ∂P) := by
    rw [pottsFreeEnergy_apply]; dsimp only [C₀]; rw [inv_pow, hpow2d]
    have hβ0 : β ≠ 0 := hβ.ne'; field_simp [hβ0]; ring
  have hrhs_rew : β⁻¹ * ((4 / 3 : ℝ) * β ^ 3 * ∑ y : Fin d → ZMod q, ∫ ω, |H y ω| ^ 3 ∂P) =
      (4 / 3 : ℝ) * β ^ 2 * ∑ y : Fin d → ZMod q, ∫ ω, |H y ω| ^ 3 ∂P := by
    have hβ0 : β ≠ 0 := hβ.ne'; field_simp [hβ0]
  calc |pottsFreeEnergy β H P -
        (β⁻¹ * (d : ℝ) * Real.log q +
          (β / (2 * (q : ℝ) ^ d)) * ∑ y : Fin d → ZMod q, ∫ ω, H y ω ^ 2 ∂P -
          (β / (2 * (q : ℝ) ^ (2 * d))) * ∫ ω, (∑ y : Fin d → ZMod q, H y ω) ^ 2 ∂P)|
      = β⁻¹ * |∫ ω, Real.log (pottsPartitionReal β H ω) ∂P -
          ((d : ℝ) * Real.log q +
            (β ^ 2 / 2) * (C₀ * ∑ y : Fin d → ZMod q, ∫ ω, H y ω ^ 2 ∂P -
              C₀ ^ 2 * ∫ ω, (∑ y : Fin d → ZMod q, H y ω) ^ 2 ∂P))| := by
        rw [← hlhs_rew, abs_mul, abs_of_pos (inv_pos.mpr hβ)]
    _ ≤ β⁻¹ * ((4 / 3 : ℝ) * β ^ 3 * ∑ y : Fin d → ZMod q, ∫ ω, |H y ω| ^ 3 ∂P) :=
        mul_le_mul_of_nonneg_left hdiff_bd (inv_nonneg.mpr hβ.le)
    _ = (4 / 3 : ℝ) * β ^ 2 * ∑ y : Fin d → ZMod q, ∫ ω, |H y ω| ^ 3 ∂P := hrhs_rew

/-- Asymptotic $O(\beta^2)$ form of `pottsFreeEnergy_expansion_bound` as $\beta \to 0^+$. -/
theorem pottsFreeEnergy_isBigO {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : (Fin d → ZMod q) → Ω → ℝ}
    (hH : ∀ y, MemLp (H y) 3 P) (hH_mean : ∀ y, ∫ ω, H y ω ∂P = 0) :
    (fun β ↦ pottsFreeEnergy β H P -
        (β⁻¹ * (d : ℝ) * Real.log q +
          (β / (2 * (q : ℝ) ^ d)) * ∑ y : Fin d → ZMod q, ∫ ω, H y ω ^ 2 ∂P -
          (β / (2 * (q : ℝ) ^ (2 * d))) * ∫ ω, (∑ y : Fin d → ZMod q, H y ω) ^ 2 ∂P))
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(4 / 3 : ℝ) * ∑ y : Fin d → ZMod q, ∫ ω, |H y ω| ^ 3 ∂P, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg β)]
  calc |pottsFreeEnergy β H P - _|
      ≤ (4 / 3 : ℝ) * β ^ 2 * ∑ y : Fin d → ZMod q, ∫ ω, |H y ω| ^ 3 ∂P :=
        pottsFreeEnergy_expansion_bound hH hH_mean hβ
    _ = ((4 / 3 : ℝ) * ∑ y : Fin d → ZMod q, ∫ ω, |H y ω| ^ 3 ∂P) * β ^ 2 := by ring

/-- **Small-$\beta$ free energy expansion for $q = 2$
(`GaussianCircle21SPARevision.tex:1915-1918`)**:
$$F_d(\beta) = \frac{d}{\beta}\log 2 + \frac{\beta}{2}\left\{\left(1 - 2^{-d}\right)\sigma^2 -
2^{-2d}\sum_{x \ne x'} \mathrm{Cov}(g_x, g_{x'})\right\} + O(\beta^2)$$
as $\beta \to 0^+$. -/
theorem pottsFreeEnergy_two_expansion {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {g : (Fin d → ZMod 2) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ZMod 2) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1)
    {β : ℝ} (hβ : 0 < β) :
    let σsq : ℝ := (killedGreenSpectral α (fun r ↦ (ρ r : ℂ)) 0 0).re
    let offDiag : ℝ := ∑ x : Fin d → ZMod 2, ∑ x' ∈ Finset.univ.erase x,
      (killedGreenSpectral α (fun r ↦ (ρ r : ℂ)) x x').re
    |pottsFreeEnergy β (realPottsHamTwo d α ρ g) P -
        (β⁻¹ * (d : ℝ) * Real.log 2 +
          (β / 2) * ((1 - ((2 : ℝ) ^ d)⁻¹) * σsq - ((2 : ℝ) ^ (2 * d))⁻¹ * offDiag))| ≤
      (4 / 3 : ℝ) * β ^ 2 * ∑ y : Fin d → ZMod 2, ∫ ω, |realPottsHamTwo d α ρ g y ω| ^ 3 ∂P := by
  intro σsq offDiag
  have hH3 (y : Fin d → ZMod 2) : MemLp (realPottsHamTwo d α ρ g y) 3 P :=
    ((realPottsHamTwo_isGaussianProcess hg_ind hg_law α ρ).hasGaussianLaw_eval y).memLp (by simp)
  have hH_mean (y : Fin d → ZMod 2) : ∫ ω, realPottsHamTwo d α ρ g y ω ∂P = 0 :=
    integral_realPottsHamTwo hg_law α ρ y
  have hbd := pottsFreeEnergy_expansion_bound hH3 hH_mean hβ
  have hsq_sum : ∑ y : Fin d → ZMod 2, ∫ ω, realPottsHamTwo d α ρ g y ω ^ 2 ∂P =
      (2 : ℝ) ^ d * σsq := by
    have hdiag (y : Fin d → ZMod 2) : ∫ ω, realPottsHamTwo d α ρ g y ω ^ 2 ∂P = σsq := by
      simp_rw [sq, cov_realPottsHamTwo hg_ind hg_law hα0 hα1 hρ y y,
        ← pottsTwoVar_eq_re_killedGreenSpectral d α ρ y]
      exact pottsTwoVar_eq_re_killedGreenSpectral d α ρ 0
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hsum_sq_int :
      ∫ ω, (∑ y : Fin d → ZMod 2, realPottsHamTwo d α ρ g y ω) ^ 2 ∂P =
        (2 : ℝ) ^ d * σsq + offDiag := by
    have hint2 (x x' : Fin d → ZMod 2) :
        Integrable (fun ω ↦ realPottsHamTwo d α ρ g x ω * realPottsHamTwo d α ρ g x' ω) P :=
      ((hH3 x).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3)).integrable_mul
        ((hH3 x').mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3))
    have hrew (ω : Ω) : (∑ y : Fin d → ZMod 2, realPottsHamTwo d α ρ g y ω) ^ 2 =
        ∑ x : Fin d → ZMod 2, ∑ x' : Fin d → ZMod 2,
          realPottsHamTwo d α ρ g x ω * realPottsHamTwo d α ρ g x' ω := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [Finset.mul_sum]
    simp_rw [hrew]
    rw [integral_finsetSum Finset.univ fun x _ ↦
      integrable_finsetSum Finset.univ fun x' _ ↦ hint2 x x']
    have hsplit : ∑ x : Fin d → ZMod 2, ∫ ω, ∑ x' : Fin d → ZMod 2,
        realPottsHamTwo d α ρ g x ω * realPottsHamTwo d α ρ g x' ω ∂P =
        ∑ x : Fin d → ZMod 2,
          (σsq + ∑ x' ∈ Finset.univ.erase x,
            (killedGreenSpectral α (fun r ↦ (ρ r : ℂ)) x x').re) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun x' _ ↦ hint2 x x']
      simp_rw [cov_realPottsHamTwo hg_ind hg_law hα0 hα1 hρ x]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      congr 1
      rw [← pottsTwoVar_eq_re_killedGreenSpectral d α ρ x]
      exact pottsTwoVar_eq_re_killedGreenSpectral d α ρ 0
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2d : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
  have h22d : (2 : ℝ) ^ (2 * d) = ((2 : ℝ) ^ d) ^ 2 := by
    rw [← pow_mul, mul_comm d 2]
  have halg : β⁻¹ * (d : ℝ) * Real.log 2 +
      (β / (2 * (2 : ℝ) ^ d)) * ∑ y : Fin d → ZMod 2, ∫ ω, realPottsHamTwo d α ρ g y ω ^ 2 ∂P -
      (β / (2 * (2 : ℝ) ^ (2 * d))) *
        ∫ ω, (∑ y : Fin d → ZMod 2, realPottsHamTwo d α ρ g y ω) ^ 2 ∂P =
      β⁻¹ * (d : ℝ) * Real.log 2 +
        (β / 2) * ((1 - ((2 : ℝ) ^ d)⁻¹) * σsq - ((2 : ℝ) ^ (2 * d))⁻¹ * offDiag) := by
    rw [hsq_sum, hsum_sq_int, h22d]
    field_simp [h2d]
    ring
  simp only [Nat.cast_ofNat] at hbd
  rw [halg] at hbd
  exact hbd

/-- Asymptotic $O(\beta^2)$ form of `pottsFreeEnergy_two_expansion` as $\beta \to 0^+$. -/
theorem pottsFreeEnergy_two_isBigO {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {g : (Fin d → ZMod 2) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ZMod 2) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1) :
    let σsq : ℝ := (killedGreenSpectral α (fun r ↦ (ρ r : ℂ)) 0 0).re
    let offDiag : ℝ := ∑ x : Fin d → ZMod 2, ∑ x' ∈ Finset.univ.erase x,
      (killedGreenSpectral α (fun r ↦ (ρ r : ℂ)) x x').re
    (fun β ↦ pottsFreeEnergy β (realPottsHamTwo d α ρ g) P -
        (β⁻¹ * (d : ℝ) * Real.log 2 +
          (β / 2) * ((1 - ((2 : ℝ) ^ d)⁻¹) * σsq - ((2 : ℝ) ^ (2 * d))⁻¹ * offDiag)))
      =O[𝓝[>] (0 : ℝ)] (fun β ↦ β ^ 2) := by
  intro σsq offDiag
  rw [Asymptotics.isBigO_iff]
  refine ⟨(4 / 3 : ℝ) * ∑ y : Fin d → ZMod 2, ∫ ω, |realPottsHamTwo d α ρ g y ω| ^ 3 ∂P, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg β)]
  calc |pottsFreeEnergy β (realPottsHamTwo d α ρ g) P - _|
      ≤ (4 / 3 : ℝ) * β ^ 2 * ∑ y : Fin d → ZMod 2, ∫ ω, |realPottsHamTwo d α ρ g y ω| ^ 3 ∂P :=
        pottsFreeEnergy_two_expansion hg_ind hg_law hα0 hα1 hρ hβ
    _ = ((4 / 3 : ℝ) * ∑ y : Fin d → ZMod 2, ∫ ω, |realPottsHamTwo d α ρ g y ω| ^ 3 ∂P) *
          β ^ 2 := by ring

/-! ### 5. Examples (a), (b), and (c) (`GaussianCircle21SPARevision.tex:1920-1947`) -/

/-- **Example (a) (`GaussianCircle21SPARevision.tex:1923-1927`)**: when $b(y, x) = \delta_{yx}$,
`gaussianPottsHamiltonian b gField y ω = -gField y ω`. -/
theorem gaussianPottsHamiltonian_diag {q d : ℕ} [NeZero q] {Ω : Type*}
    (gField : (Fin d → ZMod q) → Ω → ℂ) (y : Fin d → ZMod q) (ω : Ω) :
    gaussianPottsHamiltonian (fun y' x : Fin d → ZMod q ↦ if y' = x then 1 else 0)
      gField y ω = -gField y ω := by
  rw [gaussianPottsHamiltonian_apply]
  simp [Finset.sum_ite_eq]

/-- **Example (a) Gibbs weights (`GaussianCircle21SPARevision.tex:1926`)**: Gibbs distribution
generated by a real field $H_y(\omega) = -g_y(\omega)$. -/
theorem pottsGibbsProb_neg {q d : ℕ} [NeZero q] {Ω : Type*} (β : ℝ)
    (g : (Fin d → ZMod q) → Ω → ℝ) (ω : Ω) (y : Fin d → ZMod q) :
    pottsGibbsProb β (fun y' ω' ↦ -g y' ω') ω y =
      Real.exp (-β * g y ω) / ∑ y' : Fin d → ZMod q, Real.exp (-β * g y' ω) := by
  simp only [pottsGibbsProb_apply, pottsPartitionReal_apply, mul_neg, neg_mul]

/-- **Example (b) (`GaussianCircle21SPARevision.tex:1928-1938`)**: taking
$b(y, x) = q^{-d/2} \sum_r \sqrt{1 + \frac{\alpha}{1-\alpha}(1 - \rho_r)}\,\theta_1^{(y-x)\cdot r}$
expresses $\mathcal{H}_y(\theta) = -\sum_r \theta_1^{y \cdot r} \mathfrak{g}_r$ via
Fourier inversion `spectralGaussianField_fourier_inversion`
(retaining the minus sign from line 1829). -/
theorem gaussianPottsHamiltonian_example_b {q d : ℕ} [NeZero q] {Ω : Type*}
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ZMod q) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1)
    (g : (Fin d → ZMod q) → Ω → ℝ) (y : Fin d → ZMod q) (ω : Ω) :
    let b : (Fin d → ZMod q) → (Fin d → ZMod q) → ℂ := fun y' x ↦
      (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * ∑ r : Fin d → ZMod q,
        (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ) *
          rootOfUnityPow q (innerZMod (y' - x) r)
    gaussianPottsHamiltonian b (spectralGaussianField α ρ g) y ω =
      -whiteFourierField g y ω := by
  intro b
  have hq_pos : 0 < (q : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) d
  have hsqrt_q : (Real.sqrt ((q : ℝ) ^ d) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hq_pos)
  rw [gaussianPottsHamiltonian_apply, whiteFourierField_apply]
  congr 1
  dsimp only [b]
  have hexp (x : Fin d → ZMod q) :
      ((Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * ∑ r : Fin d → ZMod q,
          (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ) *
            rootOfUnityPow q (innerZMod (y - x) r)) *
          spectralGaussianField α ρ g x ω =
        ∑ r : Fin d → ZMod q,
          (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ *
            (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ) *
            rootOfUnityPow q (innerZMod y r) *
            (rootOfUnityPow q (-innerZMod x r) * spectralGaussianField α ρ g x ω) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [innerZMod_sub_left, sub_eq_add_neg (innerZMod y r) (innerZMod x r), rootOfUnityPow_add]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.mul_sum, ← spectralGaussianField_fourier_inversion α ρ g r ω]
  have hfac_pos : 0 < 1 + (α / (1 - α)) * (1 - ρ r) := lt_of_lt_of_le zero_lt_one
    (le_add_of_nonneg_right (mul_nonneg (div_nonneg hα0 (sub_pos.mpr hα1).le)
      (sub_nonneg.mpr (abs_le.mp (hρ r)).2)))
  have hsqrt_f : (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hfac_pos)
  calc (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ *
        (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ) *
        rootOfUnityPow q (innerZMod y r) *
        ((Real.sqrt ((q : ℝ) ^ d) : ℂ) *
          (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ)⁻¹ * (g r ω : ℂ))
      = ((Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * (Real.sqrt ((q : ℝ) ^ d) : ℂ)) *
          ((Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ) *
            (Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) : ℂ)⁻¹) *
          (rootOfUnityPow q (innerZMod y r) * (g r ω : ℂ)) := by ring
    _ = rootOfUnityPow q (innerZMod y r) * (g r ω : ℂ) := by
          rw [inv_mul_cancel₀ hsqrt_q, mul_inv_cancel₀ hsqrt_f, one_mul, one_mul]

section deFinettiExample

attribute [local instance] stdSimplexMeasurableSpace stdSimplexBorelSpace

/-- **Repaired Example (c) (`GaussianCircle21SPARevision.tex:1939-1946`)**: expresses the de Finetti
field $g_{\mathrm{counts}(x)}$ in spin-coordinate form using half-index negative-binomial
point-process moments $\mathbb{E}[\prod_{k \ne 0} Y_{1/2}[k]^{l_k}]$ over $|l| \le d$ and
orbital character products $\prod_{j=1}^d \theta_1^{x_j r_j}$ (repairing the omitted $q^{-d/2}$,
$\sqrt{h_l}$, $\mathfrak{g}_x$ vs $\mathfrak{g}_l$, and $d$ vs $q - 1$ typos of line 1942). -/
theorem deFinettiCountField_eq_negBinom_spins (q d : ℕ) [NeZero q] {Ω : Type*}
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    (hreal : ∀ l ∈ nonzeroCountSet q d, (deFinettiKappa q μ l).im = 0)
    (g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ) (x : Fin d → ZMod q) (ω : Ω) :
    deFinettiCountField q d α μ g (counts x) ω =
      (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * ∑ l ∈ nonzeroCountSet q d,
        (∑' t : ℕ, ((TauCeti.Probability.negativeBinomialWeightReal (1 / 2) (1 - α) t : ℝ) : ℂ) *
          ∫ pSeq : Fin t → StdSimplex ℝ (ZMod q),
            ∏ k : {k : ZMod q // k ≠ 0}, (meanPointProd q t pSeq k.1) ^ (l k)
            ∂(Measure.pi fun _ : Fin t ↦ μ)) *
          (Real.sqrt (mvKrawtchoukScale q d l) : ℂ) *
          (∑ r ∈ Finset.univ.filter (fun r : Fin d → ZMod q ↦ nonzeroCounts r = l),
            ∏ j : Fin d, rootOfUnityPow q (x j * r j)) * (g l ω : ℂ) := by
  rw [deFinettiCountField_eq_negBinom q d hα0 hα1 μ hreal g (counts x) ω]
  refine congrArg _ (Finset.sum_congr rfl fun l hl ↦ ?_)
  have hl_le : ∑ k : {k : ZMod q // k ≠ 0}, l k ≤ d := (mem_nonzeroCountSet_iff l).mp hl
  rw [← sum_filter_nonzeroCounts_rootOfUnityPow x hl_le]
  simp_rw [rootOfUnityPow_innerZMod_eq_prod]

end deFinettiExample

end

end Papers.arxiv_2602_19469
