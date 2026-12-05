module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Göbel, Matthew Jenssen, Marcus
   Michelen, Marcus Pappik, Will Perkins, Leon Schiller, "A simple proof of rapid mixing on
   random regular graphs beyond uniqueness", arXiv:2606.27545, https://arxiv.org/abs/2606.27545v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.DisjointDecomposition
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Finset.Basic

/-!
# Continuous-Time Glauber Dynamics on Downward-Closed Set Families

Continuous-time Glauber dynamics for a probability distribution $\mu$ fully supported on a
downward-closed family $\mathcal{X} \subseteq \mathcal{P}(V)$, integration-by-parts and
self-adjointness of the generator $L$, spectral-gap equivalence via uniformization, the
conditioned-family commutator identity, the Bochner-type inequality, and the positive-semidefinite
local curvature criterion for a spectral gap lower bound.

## Main declarations

* `IsDownwardClosed`, `IsFullSupportOn`, `birthRate`, `diffMinus`, `diffPlus`, `glauberGen`,
  `expectMu`, `innerMu`, `varMu`, `glauberSpectralGap`.
* `innerMu_neg_glauberGen`, `glauberGen_selfAdjoint`, `innerMu_neg_glauberGen_self_nonneg`,
  `innerMu_neg_glauberGen_self_eq_zero_iff_const`.
* `glauberUniformized`, `glauberSpectralGap_eq_mul_spectralGap`, `glauberSpectralGap_pos`,
  `glauberSpectralGap_eq_sInf_dirichlet_ratio`, `le_glauberSpectralGap_of_forall_bochner`,
  `poincare_of_forall_bochner`.
* `condFamily`, `isDownwardClosed_condFamily`, `condWeight`, `condMeasure`,
  `isFullSupportOn_condMeasure`, `condGen`, `birthRate_condMeasure`,
  `glauberGen_condMeasure_eq_condGen`, `diffPlus_glauberGen`.
* `innerMu_glauberGen_self_ge`.
* `curvatureMatrix`, `isHermitian_curvatureMatrix`, `bochner_curvature_ineq`,
  `poincare_of_posSemidef`, `le_glauberSpectralGap_of_posSemidef`, and `finTwoUniform_nonvacuity`.

## Source correspondence

Formalizes the general framework and proof of the spectral-gap criterion from
`main.tex` (Section "Main results" setup and Section "Proof of
Theorem 1.2").

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix RealInnerProductSpace
open Finset ProbabilityTheory

namespace Papers.arxiv_2606_27545

/-! ### 1. Downward-closed families, full support, rates, and generator -/

section Setup

variable {V : Type*}

/-- A finite set family $\mathcal{X} \subseteq \mathcal{P}(V)$ is downward closed if every subset
of a member of $\mathcal{X}$ belongs to $\mathcal{X}$. -/
def IsDownwardClosed (X : Finset (Finset V)) : Prop :=
  ∀ ⦃σ τ : Finset V⦄, τ ⊆ σ → σ ∈ X → τ ∈ X

lemma isDownwardClosed_def (X : Finset (Finset V)) :
    IsDownwardClosed X = ∀ ⦃σ τ : Finset V⦄, τ ⊆ σ → σ ∈ X → τ ∈ X := rfl
@[simp, grind =]
lemma isDownwardClosed_iff (X : Finset (Finset V)) :
    IsDownwardClosed X ↔ ∀ ⦃σ τ : Finset V⦄, τ ⊆ σ → σ ∈ X → τ ∈ X := Iff.rfl

/-- Any nonempty downward-closed set family contains the empty set. -/
theorem empty_mem_of_isDownwardClosed {X : Finset (Finset V)} (hX : IsDownwardClosed X)
    (hne : X.Nonempty) : ∅ ∈ X := let ⟨σ, hσ⟩ := hne; hX (Finset.empty_subset σ) hσ

/-- A real-valued weight $\mu$ is a probability distribution fully supported on $\mathcal{X}$ if it
is strictly positive on $\mathcal{X}$, vanishes outside $\mathcal{X}$, and sums to $1$ over
$\mathcal{X}$. -/
def IsFullSupportOn (X : Finset (Finset V)) (μ : Finset V → ℝ) : Prop :=
  (∀ σ ∈ X, 0 < μ σ) ∧ (∀ σ ∉ X, μ σ = 0) ∧ ∑ σ ∈ X, μ σ = 1

lemma isFullSupportOn_def (X : Finset (Finset V)) (μ : Finset V → ℝ) :
    IsFullSupportOn X μ =
      ((∀ σ ∈ X, 0 < μ σ) ∧ (∀ σ ∉ X, μ σ = 0) ∧ ∑ σ ∈ X, μ σ = 1) := rfl
@[simp, grind =]
lemma isFullSupportOn_iff (X : Finset (Finset V)) (μ : Finset V → ℝ) :
    IsFullSupportOn X μ ↔
      (∀ σ ∈ X, 0 < μ σ) ∧ (∀ σ ∉ X, μ σ = 0) ∧ ∑ σ ∈ X, μ σ = 1 := Iff.rfl

lemma IsFullSupportOn.pos {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hμ : IsFullSupportOn X μ) {σ : Finset V} (hσ : σ ∈ X) : 0 < μ σ := hμ.1 σ hσ
lemma IsFullSupportOn.eq_zero_of_notMem {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hμ : IsFullSupportOn X μ) {σ : Finset V} (hσ : σ ∉ X) : μ σ = 0 := hμ.2.1 σ hσ
lemma IsFullSupportOn.sum_eq_one {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hμ : IsFullSupportOn X μ) : ∑ σ ∈ X, μ σ = 1 := hμ.2.2
lemma IsFullSupportOn.nonneg {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hμ : IsFullSupportOn X μ) (σ : Finset V) : 0 ≤ μ σ := by
  by_cases hσ : σ ∈ X
  · exact (hμ.pos hσ).le
  · rw [hμ.eq_zero_of_notMem hσ]
lemma IsFullSupportOn.nonempty {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hμ : IsFullSupportOn X μ) : X.Nonempty := by
  by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
  have h1 := hμ.sum_eq_one; rw [hne, Finset.sum_empty] at h1; norm_num at h1
lemma IsFullSupportOn.sum_univ_eq_one [Fintype V] {X : Finset (Finset V)}
    {μ : Finset V → ℝ} (hμ : IsFullSupportOn X μ) : ∑ σ : Finset V, μ σ = 1 := by
  classical
  have h1 : ∑ σ ∈ Finset.univ.filter (· ∈ X), μ σ = ∑ σ ∈ X, μ σ :=
    Finset.sum_congr (by ext σ; simp) fun _ _ ↦ rfl
  have h2 : ∑ σ ∈ Finset.univ.filter (fun σ ↦ σ ∉ X), μ σ = 0 :=
    Finset.sum_eq_zero fun σ hσ ↦ hμ.eq_zero_of_notMem (Finset.mem_filter.mp hσ).2
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ X) μ, h1, h2, add_zero, hμ.sum_eq_one]

/-- Restricting a full-support distribution on $\mathcal{X}$ to the subtype `↥X` gives a finite
probability distribution (`ProbabilityTheory.IsProbDist`). -/
lemma IsFullSupportOn.isProbDist_subtype {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hμ : IsFullSupportOn X μ) : IsProbDist (fun σ : ↥X ↦ μ σ.1) :=
  ⟨fun σ ↦ hμ.nonneg σ.1, by rw [Finset.sum_coe_sort X μ, hμ.sum_eq_one]⟩
end Setup

section RatesAndOps
variable {V : Type*} [DecidableEq V]

/-- Birth rate $r_v(\sigma) = \mu(\sigma \cup \{v\}) / \mu(\sigma)$ when $v \notin \sigma$ and
$\sigma \cup \{v\} \in \mathcal{X}$, and $0$ otherwise. -/
noncomputable def birthRate (X : Finset (Finset V)) (μ : Finset V → ℝ) (v : V)
    (σ : Finset V) : ℝ := if v ∉ σ ∧ insert v σ ∈ X then μ (insert v σ) / μ σ else 0
lemma birthRate_def (X : Finset (Finset V)) (μ : Finset V → ℝ) (v : V) (σ : Finset V) :
    birthRate X μ v σ = if v ∉ σ ∧ insert v σ ∈ X then μ (insert v σ) / μ σ else 0 := rfl
lemma birthRate_nonneg {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hμ : IsFullSupportOn X μ) (v : V) (σ : Finset V) : 0 ≤ birthRate X μ v σ := by
  rw [birthRate_def]; split_ifs; exacts [div_nonneg (hμ.nonneg _) (hμ.nonneg _), le_rfl]
lemma birthRate_eq_zero_of_mem {X : Finset (Finset V)} {μ : Finset V → ℝ} {v : V}
    {σ : Finset V} (hv : v ∈ σ) : birthRate X μ v σ = 0 := by simp [birthRate_def, hv]
lemma birthRate_eq_zero_of_not_mem_insert {X : Finset (Finset V)} {μ : Finset V → ℝ} {v : V}
    {σ : Finset V} (hins : insert v σ ∉ X) : birthRate X μ v σ = 0 := by
  simp [birthRate_def, hins]

/-- Product identity $\mu(\sigma)\,r_v(\sigma) = \mathbf{1}_{v \notin \sigma}\,\mu(\sigma \cup
\{v\})$ under downward closure and full support. -/
lemma mul_birthRate_eq {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) (v : V) (σ : Finset V) :
    μ σ * birthRate X μ v σ = if v ∉ σ then μ (insert v σ) else 0 := by
  rw [birthRate_def]
  by_cases hv : v ∈ σ
  · simp [hv]
  · simp only [hv, not_false_eq_true, true_and, ↓reduceIte]
    by_cases hins : insert v σ ∈ X
    · simp only [hins, ↓reduceIte]
      exact mul_div_cancel₀ _ (hμ.pos (hX (Finset.subset_insert v σ) hins)).ne'
    · simp only [hins, ↓reduceIte, mul_zero, hμ.eq_zero_of_notMem hins]

/-- Removal discrete derivative $(D_v^- f)(\sigma) = f(\sigma \setminus \{v\}) - f(\sigma)$. -/
def diffMinus (v : V) (f : Finset V → ℝ) (σ : Finset V) : ℝ := f (σ.erase v) - f σ
lemma diffMinus_def (v : V) (f : Finset V → ℝ) (σ : Finset V) :
    diffMinus v f σ = f (σ.erase v) - f σ := rfl
@[simp, grind =] lemma diffMinus_apply (v : V) (f : Finset V → ℝ) (σ : Finset V) :
    diffMinus v f σ = f (σ.erase v) - f σ := rfl

/-- Addition discrete derivative $(D_v^+ f)(\sigma) = f(\sigma \cup \{v\}) - f(\sigma)$. -/
def diffPlus (v : V) (f : Finset V → ℝ) (σ : Finset V) : ℝ := f (insert v σ) - f σ
lemma diffPlus_def (v : V) (f : Finset V → ℝ) (σ : Finset V) :
    diffPlus v f σ = f (insert v σ) - f σ := rfl
@[simp, grind =] lemma diffPlus_apply (v : V) (f : Finset V → ℝ) (σ : Finset V) :
    diffPlus v f σ = f (insert v σ) - f σ := rfl
lemma diffMinus_eq_zero_of_notMem {v : V} {f : Finset V → ℝ} {σ : Finset V} (hv : v ∉ σ) :
    diffMinus v f σ = 0 := by simp [Finset.erase_eq_of_notMem hv]
lemma diffPlus_eq_zero_of_mem {v : V} {f : Finset V → ℝ} {σ : Finset V} (hv : v ∈ σ) :
    diffPlus v f σ = 0 := by simp [Finset.insert_eq_of_mem hv]
lemma diffPlus_add (v : V) (f g : Finset V → ℝ) (σ : Finset V) :
    diffPlus v (f + g) σ = diffPlus v f σ + diffPlus v g σ := by
  simp only [diffPlus_apply, Pi.add_apply]; ring
lemma diffPlus_smul (v : V) (c : ℝ) (f : Finset V → ℝ) (σ : Finset V) :
    diffPlus v (c • f) σ = c * diffPlus v f σ := by
  simp only [diffPlus_apply, Pi.smul_apply, smul_eq_mul]; ring
lemma diffPlus_neg (v : V) (f : Finset V → ℝ) (σ : Finset V) :
    diffPlus v (-f) σ = -diffPlus v f σ := by simp only [diffPlus_apply, Pi.neg_apply]; ring
lemma diffPlus_const (v : V) (c : ℝ) (σ : Finset V) : diffPlus v (fun _ ↦ c) σ = 0 := by simp
/-- For distinct $u \ne v$, $D_v^+$ and $D_u^-$ commute. -/
lemma diffPlus_diffMinus_comm {u v : V} (huv : u ≠ v) (f : Finset V → ℝ) (σ : Finset V) :
    diffPlus v (diffMinus u f) σ = diffMinus u (diffPlus v f) σ := by
  simp only [diffPlus_apply, diffMinus_apply, Finset.erase_insert_of_ne huv.symm]; ring
/-- Discrete addition derivatives $D_v^+$ and $D_u^+$ commute unconditionally. -/
lemma diffPlus_diffPlus_comm (u v : V) (f : Finset V → ℝ) (σ : Finset V) :
    diffPlus v (diffPlus u f) σ = diffPlus u (diffPlus v f) σ := by
  simp only [diffPlus_apply, Finset.insert_comm u v σ]; ring
/-- When $v \notin \sigma$, $(D_v^+ D_v^- f)(\sigma) = -(D_v^+ f)(\sigma)$. -/
lemma diffPlus_diffMinus_self {v : V} {f : Finset V → ℝ} {σ : Finset V} (hv : v ∉ σ) :
    diffPlus v (diffMinus v f) σ = -diffPlus v f σ := by
  simp only [diffPlus_apply, diffMinus_apply, Finset.erase_insert hv,
    Finset.erase_eq_of_notMem hv, sub_self, sub_zero, neg_sub]
/-- Discrete Leibniz rule $D_v^+(g h)(\sigma) = (D_v^+ g)(\sigma) h(\sigma) +
g(\sigma \cup \{v\}) (D_v^+ h)(\sigma)$. -/
lemma diffPlus_mul (v : V) (g h : Finset V → ℝ) (σ : Finset V) :
    diffPlus v (fun τ ↦ g τ * h τ) σ =
      diffPlus v g σ * h σ + g (insert v σ) * diffPlus v h σ := by
  simp only [diffPlus_apply]; ring
end RatesAndOps

section GeneratorAndMoments
variable {V : Type*}
/-- Continuous-time Glauber generator
$(Lf)(\sigma) = \sum_{v \in V} (r_v(\sigma)\,(D_v^+ f)(\sigma) + (D_v^- f)(\sigma))$. -/
noncomputable def glauberGen [Fintype V] [DecidableEq V] (X : Finset (Finset V))
    (μ : Finset V → ℝ) (f : Finset V → ℝ) (σ : Finset V) : ℝ :=
  ∑ v : V, (birthRate X μ v σ * diffPlus v f σ + diffMinus v f σ)
lemma glauberGen_def [Fintype V] [DecidableEq V] (X : Finset (Finset V))
    (μ : Finset V → ℝ) (f : Finset V → ℝ) (σ : Finset V) :
    glauberGen X μ f σ = ∑ v : V, (birthRate X μ v σ * diffPlus v f σ + diffMinus v f σ) := rfl
@[simp, grind =] lemma glauberGen_apply [Fintype V] [DecidableEq V] (X : Finset (Finset V))
    (μ : Finset V → ℝ) (f : Finset V → ℝ) (σ : Finset V) :
    glauberGen X μ f σ = ∑ v : V, (birthRate X μ v σ * diffPlus v f σ + diffMinus v f σ) := rfl
lemma glauberGen_add [Fintype V] [DecidableEq V] (X : Finset (Finset V)) (μ : Finset V → ℝ)
    (f g : Finset V → ℝ) : glauberGen X μ (f + g) = glauberGen X μ f + glauberGen X μ g := by
  ext σ; simp only [glauberGen_apply, Pi.add_apply, diffPlus_apply, diffMinus_apply,
    ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
lemma glauberGen_smul [Fintype V] [DecidableEq V] (X : Finset (Finset V)) (μ : Finset V → ℝ)
    (c : ℝ) (f : Finset V → ℝ) : glauberGen X μ (c • f) = c • glauberGen X μ f := by
  ext σ; simp only [glauberGen_apply, Pi.smul_apply, smul_eq_mul, diffPlus_apply, diffMinus_apply,
    mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
lemma glauberGen_neg [Fintype V] [DecidableEq V] (X : Finset (Finset V)) (μ : Finset V → ℝ)
    (f : Finset V → ℝ) : glauberGen X μ (-f) = -glauberGen X μ f := by
  ext σ; simp only [glauberGen_apply, Pi.neg_apply, diffPlus_apply, diffMinus_apply,
    ← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
lemma glauberGen_const [Fintype V] [DecidableEq V] (X : Finset (Finset V)) (μ : Finset V → ℝ)
    (c : ℝ) : glauberGen X μ (fun _ ↦ c) = 0 := by ext σ; simp
/-- Expectation $\mathbb{E}_\mu[f] = \sum_{\sigma \in \mathcal{X}} \mu(\sigma)\,f(\sigma)$. -/
def expectMu (X : Finset (Finset V)) (μ f : Finset V → ℝ) : ℝ := ∑ σ ∈ X, μ σ * f σ
lemma expectMu_def (X : Finset (Finset V)) (μ f : Finset V → ℝ) :
    expectMu X μ f = ∑ σ ∈ X, μ σ * f σ := rfl
lemma expectMu_nonneg {X : Finset (Finset V)} {μ f : Finset V → ℝ}
    (hμ : ∀ σ ∈ X, 0 ≤ μ σ) (hf : ∀ σ ∈ X, 0 ≤ f σ) : 0 ≤ expectMu X μ f :=
  sum_nonneg fun σ hσ ↦ mul_nonneg (hμ σ hσ) (hf σ hσ)
lemma expectMu_add (X : Finset (Finset V)) (μ f g : Finset V → ℝ) :
    expectMu X μ (f + g) = expectMu X μ f + expectMu X μ g := by
  simp only [expectMu_def, Pi.add_apply, mul_add, sum_add_distrib]
lemma expectMu_smul (X : Finset (Finset V)) (μ : Finset V → ℝ) (c : ℝ) (f : Finset V → ℝ) :
    expectMu X μ (c • f) = c * expectMu X μ f := by
  simp only [expectMu_def, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring
/-- Weighted $\ell^2(\mu)$ inner product
$\langle f, g \rangle_\mu = \sum_{\sigma \in \mathcal{X}} \mu(\sigma)\,f(\sigma)\,g(\sigma)$. -/
def innerMu (X : Finset (Finset V)) (μ f g : Finset V → ℝ) : ℝ :=
  ∑ σ ∈ X, μ σ * (f σ * g σ)
lemma innerMu_def (X : Finset (Finset V)) (μ f g : Finset V → ℝ) :
    innerMu X μ f g = ∑ σ ∈ X, μ σ * (f σ * g σ) := rfl
lemma innerMu_comm (X : Finset (Finset V)) (μ f g : Finset V → ℝ) :
    innerMu X μ f g = innerMu X μ g f := sum_congr rfl fun _ _ ↦ by rw [mul_comm (f _)]
lemma innerMu_add_left (X : Finset (Finset V)) (μ f₁ f₂ g : Finset V → ℝ) :
    innerMu X μ (f₁ + f₂) g = innerMu X μ f₁ g + innerMu X μ f₂ g := by
  simp only [innerMu_def, Pi.add_apply, ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
lemma innerMu_add_right (X : Finset (Finset V)) (μ f g₁ g₂ : Finset V → ℝ) :
    innerMu X μ f (g₁ + g₂) = innerMu X μ f g₁ + innerMu X μ f g₂ := by
  rw [innerMu_comm, innerMu_add_left, innerMu_comm X μ f g₁, innerMu_comm X μ f g₂]
lemma innerMu_smul_left (X : Finset (Finset V)) (μ : Finset V → ℝ) (c : ℝ) (f g : Finset V → ℝ) :
    innerMu X μ (c • f) g = c * innerMu X μ f g := by
  simp only [innerMu_def, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring
lemma innerMu_smul_right (X : Finset (Finset V)) (μ : Finset V → ℝ) (c : ℝ) (f g : Finset V → ℝ) :
    innerMu X μ f (c • g) = c * innerMu X μ f g := by
  rw [innerMu_comm, innerMu_smul_left, innerMu_comm]
lemma innerMu_neg_left (X : Finset (Finset V)) (μ f g : Finset V → ℝ) :
    innerMu X μ (-f) g = -innerMu X μ f g := by
  simp only [innerMu_def, Pi.neg_apply, ← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
lemma innerMu_neg_right (X : Finset (Finset V)) (μ f g : Finset V → ℝ) :
    innerMu X μ f (-g) = -innerMu X μ f g := by
  rw [innerMu_comm, innerMu_neg_left, innerMu_comm]
/-- Variance $\mathrm{Var}_\mu(f) = \langle f, f \rangle_\mu - \mathbb{E}_\mu[f]^2$. -/
def varMu (X : Finset (Finset V)) (μ f : Finset V → ℝ) : ℝ :=
  innerMu X μ f f - expectMu X μ f ^ 2
lemma varMu_def (X : Finset (Finset V)) (μ f : Finset V → ℝ) :
    varMu X μ f = innerMu X μ f f - expectMu X μ f ^ 2 := rfl
/-- Bridge between `innerMu` and `ProbabilityTheory.l2Inner` on `↥X`. -/
theorem innerMu_eq_l2Inner (X : Finset (Finset V)) (μ f g : Finset V → ℝ) :
    innerMu X μ f g =
      l2Inner (fun σ : ↥X ↦ μ σ.1) (fun σ : ↥X ↦ f σ.1) (fun σ : ↥X ↦ g σ.1) := by
  rw [innerMu_def, l2Inner_def, Finset.sum_coe_sort X (fun σ ↦ μ σ * (f σ * g σ))]
lemma expectMu_eq_l2Inner_one (X : Finset (Finset V)) (μ f : Finset V → ℝ) :
    expectMu X μ f = l2Inner (fun σ : ↥X ↦ μ σ.1) (fun σ : ↥X ↦ f σ.1) (fun _ ↦ 1) := by
  rw [expectMu_def, l2Inner_def, ← Finset.sum_coe_sort X (fun σ ↦ μ σ * f σ)]; simp only [mul_one]
/-- Bridge between `varMu` and `ProbabilityTheory.l2Var` on `↥X`. -/
theorem varMu_eq_l2Var (X : Finset (Finset V)) (μ f : Finset V → ℝ) :
    varMu X μ f = l2Var (fun σ : ↥X ↦ μ σ.1) (fun σ : ↥X ↦ f σ.1) := by
  rw [varMu_def, l2Var_def, innerMu_eq_l2Inner, expectMu_eq_l2Inner_one]
lemma varMu_nonneg {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hμ : IsFullSupportOn X μ) (f : Finset V → ℝ) : 0 ≤ varMu X μ f := by
  rw [varMu_eq_l2Var]; exact l2Var_nonneg hμ.isProbDist_subtype _
/-- Spectral gap $\gamma(L) = \inf \{\langle f, -Lf \rangle_\mu / \mathrm{Var}_\mu(f) \mid
\mathrm{Var}_\mu(f) > 0\}$. -/
noncomputable def glauberSpectralGap [Fintype V] [DecidableEq V] (X : Finset (Finset V))
    (μ : Finset V → ℝ) : ℝ :=
  sInf ((fun f : Finset V → ℝ ↦ innerMu X μ f (-glauberGen X μ f) / varMu X μ f) ''
    {f : Finset V → ℝ | 0 < varMu X μ f})
lemma glauberSpectralGap_def [Fintype V] [DecidableEq V] (X : Finset (Finset V))
    (μ : Finset V → ℝ) :
    glauberSpectralGap X μ =
      sInf ((fun f : Finset V → ℝ ↦ innerMu X μ f (-glauberGen X μ f) / varMu X μ f) ''
        {f : Finset V → ℝ | 0 < varMu X μ f}) := rfl
end GeneratorAndMoments

/-! ### 2. Integration by parts and self-adjointness -/

section IntegrationByParts

variable {V : Type*} [DecidableEq V]

private lemma sum_neg_term_eq_birthRate {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) (v : V) (f g : Finset V → ℝ) :
    -(∑ σ ∈ X, μ σ * (f σ * (birthRate X μ v σ * diffPlus v g σ + diffMinus v g σ))) =
      ∑ σ ∈ X, μ σ * (birthRate X μ v σ * diffPlus v f σ * diffPlus v g σ) := by
  have hpart1 :
      ∑ σ ∈ X, μ σ * birthRate X μ v σ * f σ * diffPlus v g σ =
        ∑ σ ∈ X.filter (v ∉ ·), μ σ * birthRate X μ v σ * f σ * diffPlus v g σ := by
    rw [← Finset.sum_filter_add_sum_filter_not X (v ∉ ·)]
    have h0 : ∑ σ ∈ X.filter (fun σ ↦ ¬v ∉ σ),
        μ σ * birthRate X μ v σ * f σ * diffPlus v g σ = 0 :=
      sum_eq_zero fun σ hσ ↦ by
        have hv : v ∈ σ := by simpa using (Finset.mem_filter.mp hσ).2
        simp [birthRate_eq_zero_of_mem hv]
    rw [h0, add_zero]
  have hpart2 :
      ∑ σ ∈ X, μ σ * f σ * diffMinus v g σ =
        -(∑ τ ∈ X.filter (v ∉ ·), μ τ * birthRate X μ v τ * f (insert v τ) * diffPlus v g τ) := by
    rw [← Finset.sum_filter_add_sum_filter_not X (v ∈ ·)]
    have h0 : ∑ σ ∈ X.filter (fun σ ↦ v ∉ σ), μ σ * f σ * diffMinus v g σ = 0 :=
      sum_eq_zero fun σ hσ ↦ by
        rw [diffMinus_eq_zero_of_notMem (Finset.mem_filter.mp hσ).2, mul_zero]
    rw [h0, add_zero]
    have hsplit_tau :
        ∑ τ ∈ X.filter (v ∉ ·), μ τ * birthRate X μ v τ * f (insert v τ) * diffPlus v g τ =
          ∑ τ ∈ X.filter (fun τ ↦ v ∉ τ ∧ insert v τ ∈ X),
            μ τ * birthRate X μ v τ * f (insert v τ) * diffPlus v g τ := by
      have hp := Finset.sum_filter_add_sum_filter_not (X.filter (v ∉ ·)) (fun τ ↦ insert v τ ∈ X)
        (fun τ ↦ μ τ * birthRate X μ v τ * f (insert v τ) * diffPlus v g τ)
      simp only [Finset.filter_filter] at hp
      have hz : ∑ τ ∈ X.filter (fun τ ↦ v ∉ τ ∧ insert v τ ∉ X),
          μ τ * birthRate X μ v τ * f (insert v τ) * diffPlus v g τ = 0 :=
        sum_eq_zero fun τ hτ ↦ by
          rw [birthRate_eq_zero_of_not_mem_insert (Finset.mem_filter.mp hτ).2.2, mul_zero,
            zero_mul, zero_mul]
      rw [← hp, hz, add_zero]
    rw [hsplit_tau, ← Finset.sum_neg_distrib]; symm
    refine Finset.sum_bij (fun τ _ ↦ insert v τ)
      (fun τ hτ ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).2.2, Finset.mem_insert_self v τ⟩)
      (fun τ₁ hτ₁ τ₂ hτ₂ heq ↦ by
        have h := congrArg (fun s ↦ Finset.erase s v) heq
        simpa [Finset.erase_insert (Finset.mem_filter.mp hτ₁).2.1,
          Finset.erase_insert (Finset.mem_filter.mp hτ₂).2.1] using h)
      (fun σ hσ ↦ by
        obtain ⟨hσX, hvσ⟩ := Finset.mem_filter.mp hσ
        exact ⟨σ.erase v, Finset.mem_filter.mpr ⟨hX (Finset.erase_subset v σ) hσX,
          Finset.notMem_erase v σ, by simpa [Finset.insert_erase hvσ] using hσX⟩,
          Finset.insert_erase hvσ⟩)
      (fun τ hτ ↦ by
        have hvτ : v ∉ τ := (Finset.mem_filter.mp hτ).2.1
        simp only [mul_assoc, mul_birthRate_eq hX hμ v τ, hvτ, not_false_eq_true, ↓reduceIte,
          diffPlus_apply, diffMinus_apply, Finset.erase_insert hvτ]; ring)
  have hrhs :
      ∑ σ ∈ X, μ σ * (birthRate X μ v σ * diffPlus v f σ * diffPlus v g σ) =
        ∑ σ ∈ X.filter (v ∉ ·), μ σ * (birthRate X μ v σ * diffPlus v f σ * diffPlus v g σ) := by
    rw [← Finset.sum_filter_add_sum_filter_not X (v ∉ ·)]
    have h0 : ∑ σ ∈ X.filter (fun σ ↦ ¬v ∉ σ),
        μ σ * (birthRate X μ v σ * diffPlus v f σ * diffPlus v g σ) = 0 :=
      sum_eq_zero fun σ hσ ↦ by
        have hv : v ∈ σ := by simpa using (Finset.mem_filter.mp hσ).2
        simp [birthRate_eq_zero_of_mem hv]
    rw [h0, add_zero]
  have hsplit :
      ∑ σ ∈ X, μ σ * (f σ * (birthRate X μ v σ * diffPlus v g σ + diffMinus v g σ)) =
        ∑ σ ∈ X, μ σ * birthRate X μ v σ * f σ * diffPlus v g σ +
          ∑ σ ∈ X, μ σ * f σ * diffMinus v g σ := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun σ _ ↦ by ring
  rw [hsplit, hpart1, hpart2, hrhs, ← sub_eq_add_neg, neg_sub, ← sum_sub_distrib]
  exact sum_congr rfl fun σ _ ↦ by simp only [diffPlus_apply]; ring

/-- Integration-by-parts identity for the continuous-time Glauber generator:
$-\langle f, L g \rangle_\mu = \sum_{v \in V} \mathbb{E}_\mu[r_v(\sigma)\,(D_v^+ f)(\sigma)\,
(D_v^+ g)(\sigma)]$. -/
theorem innerMu_neg_glauberGen [Fintype V] {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) (f g : Finset V → ℝ) :
    innerMu X μ f (-glauberGen X μ g) =
      ∑ v : V, expectMu X μ (fun σ ↦ birthRate X μ v σ * diffPlus v f σ * diffPlus v g σ) := by
  rw [innerMu_neg_right, innerMu_def]; simp only [glauberGen_apply, mul_sum, ← sum_neg_distrib]
  rw [sum_comm]; refine sum_congr rfl fun v _ ↦ ?_
  rw [sum_neg_distrib, expectMu_def]; exact sum_neg_term_eq_birthRate hX hμ v f g

/-- Self-adjointness of $L$ with respect to $\langle \cdot, \cdot \rangle_\mu$. -/
theorem glauberGen_selfAdjoint [Fintype V] {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) (f g : Finset V → ℝ) :
    innerMu X μ f (glauberGen X μ g) = innerMu X μ (glauberGen X μ f) g := by
  have h1 : innerMu X μ f (glauberGen X μ g) = -innerMu X μ f (-glauberGen X μ g) := by
    rw [innerMu_neg_right, neg_neg]
  have h2 : innerMu X μ (glauberGen X μ f) g = -innerMu X μ g (-glauberGen X μ f) := by
    rw [innerMu_comm, innerMu_neg_right, neg_neg]
  rw [h1, h2, innerMu_neg_glauberGen hX hμ f g, innerMu_neg_glauberGen hX hμ g f]
  congr 1; exact sum_congr rfl fun v _ ↦ sum_congr rfl fun σ _ ↦ by ring

/-- Nonnegativity of the Dirichlet form $\langle f, -L f \rangle_\mu$. -/
theorem innerMu_neg_glauberGen_self_nonneg [Fintype V] {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) (f : Finset V → ℝ) :
    0 ≤ innerMu X μ f (-glauberGen X μ f) := by
  rw [innerMu_neg_glauberGen hX hμ f f]
  refine sum_nonneg fun v _ ↦ expectMu_nonneg (fun σ _ ↦ hμ.nonneg σ) fun σ _ ↦ ?_
  rw [mul_assoc]; exact mul_nonneg (birthRate_nonneg hμ v σ) (mul_self_nonneg _)

/-- Under downward closure and full support, $\langle f, -L f \rangle_\mu = 0$ if and only if
$f$ is constant on $\mathcal{X}$. -/
theorem innerMu_neg_glauberGen_self_eq_zero_iff_const [Fintype V] {X : Finset (Finset V)}
    {μ : Finset V → ℝ} (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) (f : Finset V → ℝ) :
    innerMu X μ f (-glauberGen X μ f) = 0 ↔ ∃ c : ℝ, ∀ σ ∈ X, f σ = c := by
  rw [innerMu_neg_glauberGen hX hμ f f]; refine ⟨fun h0 ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hall_v : ∀ v ∈ (Finset.univ : Finset V),
        expectMu X μ (fun σ ↦ birthRate X μ v σ * diffPlus v f σ * diffPlus v f σ) = 0 :=
      (sum_eq_zero_iff_of_nonneg fun v _ ↦ expectMu_nonneg (fun σ _ ↦ hμ.nonneg σ) fun σ _ ↦ by
        rw [mul_assoc]; exact mul_nonneg (birthRate_nonneg hμ v σ) (mul_self_nonneg _)).mp h0
    have hedge : ∀ (v : V) (σ : Finset V), σ ∈ X → v ∉ σ → insert v σ ∈ X →
        f (insert v σ) = f σ := by
      intro v σ hσ hvσ hins; have hv0 := hall_v v (Finset.mem_univ v); rw [expectMu_def] at hv0
      have hterm := (sum_eq_zero_iff_of_nonneg fun τ _ ↦ by
        rw [mul_assoc]; exact mul_nonneg (hμ.nonneg τ)
          (mul_nonneg (birthRate_nonneg hμ v τ) (mul_self_nonneg _))).mp hv0 σ hσ
      have hpos : 0 < μ σ * birthRate X μ v σ := by
        simp only [mul_birthRate_eq hX hμ v σ, hvσ, not_false_eq_true, ↓reduceIte]
        exact hμ.pos hins
      have hsq : diffPlus v f σ * diffPlus v f σ = 0 := by
        have h' : (μ σ * birthRate X μ v σ) * (diffPlus v f σ * diffPlus v f σ) = 0 := by linarith
        exact (mul_eq_zero.mp h').resolve_left hpos.ne'
      exact sub_eq_zero.mp (mul_self_eq_zero.mp hsq)
    refine ⟨f ∅, fun σ hσ ↦ ?_⟩
    induction σ using Finset.induction_on with
    | empty => rfl
    | @insert v τ hvτ ih =>
      have hτX : τ ∈ X := hX (Finset.subset_insert v τ) hσ
      rw [hedge v τ hτX hvτ hσ, ih hτX]
  · refine sum_eq_zero fun v _ ↦ sum_eq_zero fun σ hσ ↦ ?_
    by_cases hv : v ∈ σ
    · simp [birthRate_eq_zero_of_mem hv]
    · by_cases hins : insert v σ ∈ X
      · simp [diffPlus_apply, hc (insert v σ) hins, hc σ hσ]
      · simp [birthRate_eq_zero_of_not_mem_insert hins]
end IntegrationByParts

/-! ### 3. Uniformization, spectral-gap attainment, and ratio equivalence -/

section SpectralGapEquiv
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Total jump rate from configuration $\sigma$ to configuration $\tau$ in the continuous-time
Glauber chain on $\mathcal{X}$. -/
noncomputable def glauberRate (X : Finset (Finset V)) (μ : Finset V → ℝ) (σ τ : ↥X) : ℝ :=
  ∑ v : V, ((if v ∉ σ.1 ∧ insert v σ.1 = τ.1 then birthRate X μ v σ.1 else 0) +
    (if v ∈ σ.1 ∧ σ.1.erase v = τ.1 then 1 else 0))
lemma glauberRate_def (X : Finset (Finset V)) (μ : Finset V → ℝ) (σ τ : ↥X) :
    glauberRate X μ σ τ =
      ∑ v : V, ((if v ∉ σ.1 ∧ insert v σ.1 = τ.1 then birthRate X μ v σ.1 else 0) +
        (if v ∈ σ.1 ∧ σ.1.erase v = τ.1 then 1 else 0)) := rfl
lemma glauberRate_nonneg {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hμ : IsFullSupportOn X μ) (σ τ : ↥X) : 0 ≤ glauberRate X μ σ τ :=
  sum_nonneg fun v _ ↦ add_nonneg
    (by split_ifs; exacts [birthRate_nonneg hμ v σ.1, le_rfl]) (by split_ifs <;> norm_num)
lemma glauberRate_self (X : Finset (Finset V)) (μ : Finset V → ℝ) (σ : ↥X) :
    glauberRate X μ σ σ = 0 := by
  refine sum_eq_zero fun v _ ↦ ?_
  have h1 : ¬(v ∉ σ.1 ∧ insert v σ.1 = σ.1) := fun ⟨hv, heq⟩ ↦
    hv (heq ▸ Finset.mem_insert_self v σ.1)
  have h2 : ¬(v ∈ σ.1 ∧ σ.1.erase v = σ.1) := fun ⟨hv, heq⟩ ↦
    Finset.notMem_erase v σ.1 (heq.symm ▸ hv)
  rw [if_neg_helper h1, if_neg_helper h2, add_zero]
where
  if_neg_helper {P : Prop} [Decidable P] (h : ¬P) {a b : ℝ} : (if P then a else b) = b :=
    ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma sum_glauberRate_le {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hμ : IsFullSupportOn X μ) (σ : ↥X) :
    ∑ ρ ∈ Finset.univ.erase σ, glauberRate X μ σ ρ ≤ ∑ v : V, (birthRate X μ v σ.1 + 1) := by
  simp only [glauberRate_def]
  rw [Finset.sum_comm]
  refine sum_le_sum fun v _ ↦ ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · by_cases hv : v ∉ σ.1 ∧ insert v σ.1 ∈ X
    · have hmem : (⟨insert v σ.1, hv.2⟩ : ↥X) ∈ Finset.univ.erase σ :=
        Finset.mem_erase.mpr
          ⟨fun h ↦ hv.1 (congrArg Subtype.val h ▸ Finset.mem_insert_self v _), Finset.mem_univ _⟩
      rw [Finset.sum_eq_single ⟨insert v σ.1, hv.2⟩]
      · simp [hv.1]
      · intro ρ _ hρ; have hne : insert v σ.1 ≠ ρ.1 := fun h ↦ hρ (Subtype.ext h.symm); simp [hne]
      · exact fun h ↦ absurd hmem h
    · rw [Finset.sum_eq_zero fun ρ _ ↦ by
        split_ifs with h
        · exact absurd ⟨h.1, h.2 ▸ ρ.2⟩ hv
        · rfl]
      exact birthRate_nonneg hμ v σ.1
  · by_cases hv : v ∈ σ.1 ∧ σ.1.erase v ∈ X
    · have hmem : (⟨σ.1.erase v, hv.2⟩ : ↥X) ∈ Finset.univ.erase σ :=
        Finset.mem_erase.mpr ⟨fun h ↦ Finset.notMem_erase v σ.1
          ((congrArg (v ∈ ·) (congrArg Subtype.val h)).mpr hv.1), Finset.mem_univ _⟩
      rw [Finset.sum_eq_single ⟨σ.1.erase v, hv.2⟩]
      · simp [hv.1]
      · intro ρ _ hρ; have hne : σ.1.erase v ≠ ρ.1 := fun h ↦ hρ (Subtype.ext h.symm); simp [hne]
      · exact fun h ↦ absurd hmem h
    · rw [Finset.sum_eq_zero fun ρ _ ↦ by
        split_ifs with h
        · exact absurd ⟨h.1, h.2 ▸ ρ.2⟩ hv
        · rfl]
      norm_num

private lemma sum_glauberRate_mul_sub {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hX : IsDownwardClosed X) (σ : ↥X) (f : Finset V → ℝ) :
    ∑ τ ∈ Finset.univ.erase σ, glauberRate X μ σ τ * (f τ.1 - f σ.1) =
      glauberGen X μ f σ.1 := by
  simp only [glauberRate_def, Finset.sum_mul, glauberGen_apply]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  simp_rw [add_mul, Finset.sum_add_distrib]
  congr 1
  · by_cases hv : v ∉ σ.1 ∧ insert v σ.1 ∈ X
    · have hmem : (⟨insert v σ.1, hv.2⟩ : ↥X) ∈ Finset.univ.erase σ :=
        Finset.mem_erase.mpr
          ⟨fun h ↦ hv.1 (congrArg Subtype.val h ▸ Finset.mem_insert_self v _), Finset.mem_univ _⟩
      rw [Finset.sum_eq_single ⟨insert v σ.1, hv.2⟩]
      · simp [hv.1, diffPlus_apply]
      · intro τ _ hτ; have hne : insert v σ.1 ≠ τ.1 := fun h ↦ hτ (Subtype.ext h.symm); simp [hne]
      · exact fun h ↦ absurd hmem h
    · rw [Finset.sum_eq_zero fun τ _ ↦ by
        split_ifs with h
        · exact absurd ⟨h.1, h.2 ▸ τ.2⟩ hv
        · simp]
      by_cases hv1 : v ∈ σ.1
      · simp [birthRate_eq_zero_of_mem hv1]
      · simp [birthRate_eq_zero_of_not_mem_insert fun h2 ↦ hv ⟨hv1, h2⟩]
  · by_cases hv : v ∈ σ.1
    · have her : σ.1.erase v ∈ X := hX (Finset.erase_subset v σ.1) σ.2
      have hmem : (⟨σ.1.erase v, her⟩ : ↥X) ∈ Finset.univ.erase σ :=
        Finset.mem_erase.mpr ⟨fun h ↦ Finset.notMem_erase v σ.1
          ((congrArg (v ∈ ·) (congrArg Subtype.val h)).mpr hv), Finset.mem_univ _⟩
      rw [Finset.sum_eq_single ⟨σ.1.erase v, her⟩]
      · simp [hv, diffMinus_apply]
      · intro τ _ hτ; have hne : σ.1.erase v ≠ τ.1 := fun h ↦ hτ (Subtype.ext h.symm); simp [hne]
      · exact fun h ↦ absurd hmem h
    · simp [hv]

/-- Canonical uniformization rate $c = \sum_{\sigma \in \mathcal{X}} \sum_{v \in V} r_v(\sigma) +
|V| + 1$ dominating every state's total jump rate. -/
noncomputable def glauberUniformizationRate (X : Finset (Finset V)) (μ : Finset V → ℝ) : ℝ :=
  (∑ σ ∈ X, ∑ v : V, birthRate X μ v σ) + (Fintype.card V : ℝ) + 1
lemma glauberUniformizationRate_pos {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hμ : IsFullSupportOn X μ) : 0 < glauberUniformizationRate X μ := by
  rw [glauberUniformizationRate]
  have h1 : 0 ≤ ∑ σ ∈ X, ∑ v : V, birthRate X μ v σ :=
    sum_nonneg fun σ _ ↦ sum_nonneg fun v _ ↦ birthRate_nonneg hμ v σ
  positivity
lemma sum_rate_le_glauberUniformizationRate {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hμ : IsFullSupportOn X μ) {σ : Finset V} (hσ : σ ∈ X) :
    ∑ v : V, (birthRate X μ v σ + 1) ≤ glauberUniformizationRate X μ := by
  rw [glauberUniformizationRate, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  have hle : ∑ v : V, birthRate X μ v σ ≤ ∑ τ ∈ X, ∑ v : V, birthRate X μ v τ :=
    Finset.single_le_sum (f := fun τ ↦ ∑ v : V, birthRate X μ v τ)
      (fun τ _ ↦ sum_nonneg fun v _ ↦ birthRate_nonneg hμ v τ) hσ
  linarith

/-- Uniformized discrete-time transition matrix on `↥X` with uniformization parameter $c$. -/
noncomputable def glauberUniformized (X : Finset (Finset V)) (μ : Finset V → ℝ) (c : ℝ) :
    Matrix ↥X ↥X ℝ :=
  Matrix.of fun σ τ ↦
    if σ = τ then 1 - (∑ ρ ∈ Finset.univ.erase σ, glauberRate X μ σ ρ) / c
    else glauberRate X μ σ τ / c
lemma glauberUniformized_def (X : Finset (Finset V)) (μ : Finset V → ℝ) (c : ℝ) :
    glauberUniformized X μ c = Matrix.of fun σ τ ↦
      if σ = τ then 1 - (∑ ρ ∈ Finset.univ.erase σ, glauberRate X μ σ ρ) / c
      else glauberRate X μ σ τ / c := rfl
@[simp, grind =] lemma glauberUniformized_apply (X : Finset (Finset V)) (μ : Finset V → ℝ)
    (c : ℝ) (σ τ : ↥X) :
    glauberUniformized X μ c σ τ =
      if σ = τ then 1 - (∑ ρ ∈ Finset.univ.erase σ, glauberRate X μ σ ρ) / c
      else glauberRate X μ σ τ / c := rfl

/-- `glauberUniformized X μ c` is row-stochastic whenever $c > 0$ dominates all total exit
rates. -/
theorem isStochasticMatrix_glauberUniformized {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hμ : IsFullSupportOn X μ) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ σ ∈ X, ∑ v : V, (birthRate X μ v σ + 1) ≤ c) :
    IsStochasticMatrix (glauberUniformized X μ c) := by
  refine ⟨fun σ τ ↦ ?_, fun σ ↦ ?_⟩
  · rw [glauberUniformized_apply]; split_ifs
    · rw [sub_nonneg, div_le_one hc]; exact (sum_glauberRate_le hμ σ).trans (hbound σ.1 σ.2)
    · exact div_nonneg (glauberRate_nonneg hμ σ τ) hc.le
  · rw [← Finset.add_sum_erase Finset.univ (fun τ ↦ glauberUniformized X μ c σ τ)
      (Finset.mem_univ σ)]
    simp only [glauberUniformized_apply, ↓reduceIte]
    have hoff : ∑ τ ∈ Finset.univ.erase σ,
        (if σ = τ then 1 - (∑ ρ ∈ Finset.univ.erase σ, glauberRate X μ σ ρ) / c
          else glauberRate X μ σ τ / c) =
        (∑ τ ∈ Finset.univ.erase σ, glauberRate X μ σ τ) / c := by
      rw [Finset.sum_div]; exact sum_congr rfl fun τ hτ ↦ by simp [(Finset.ne_of_mem_erase hτ).symm]
    rw [hoff]; ring

/-- Detailed balance of `glauberUniformized X μ c` for the stationary measure $\mu$ on `↥X`. -/
theorem isReversibleMeasure_glauberUniformized {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) (c : ℝ) :
    IsReversibleMeasure (glauberUniformized X μ c) (fun σ : ↥X ↦ μ σ.1) := by
  intro σ τ
  by_cases hστ : σ = τ
  · subst hστ; rfl
  · simp only [glauberUniformized_apply, hστ, Ne.symm hστ, ↓reduceIte, mul_div_assoc']
    congr 1; simp only [glauberRate_def, Finset.mul_sum]; refine sum_congr rfl fun v _ ↦ ?_
    rw [mul_add, mul_add, add_comm]
    have heqv1 : (v ∉ σ.1 ∧ insert v σ.1 = τ.1) ↔ (v ∈ τ.1 ∧ τ.1.erase v = σ.1) :=
      ⟨fun ⟨hv, heq⟩ ↦ ⟨heq ▸ Finset.mem_insert_self v _, by rw [← heq, Finset.erase_insert hv]⟩,
       fun ⟨hv, heq⟩ ↦ ⟨heq ▸ Finset.notMem_erase v _, by rw [← heq, Finset.insert_erase hv]⟩⟩
    have heqv2 : (v ∈ σ.1 ∧ σ.1.erase v = τ.1) ↔ (v ∉ τ.1 ∧ insert v τ.1 = σ.1) :=
      ⟨fun ⟨hv, heq⟩ ↦ ⟨heq ▸ Finset.notMem_erase v _, by rw [← heq, Finset.insert_erase hv]⟩,
       fun ⟨hv, heq⟩ ↦ ⟨heq ▸ Finset.mem_insert_self v _, by rw [← heq, Finset.erase_insert hv]⟩⟩
    congr 1
    · by_cases h1 : v ∈ σ.1 ∧ σ.1.erase v = τ.1 <;>
        by_cases h2 : v ∉ τ.1 ∧ insert v τ.1 = σ.1
      · have h' := heqv2.mp h1; rw [if_pos_t h1, if_pos_t h2, mul_one, mul_birthRate_eq hX hμ v τ.1]
        simp [h'.1, h'.2]
      · exact absurd (heqv2.mp h1) h2
      · exact absurd (heqv2.mpr h2) h1
      · simp [h1, h2]
    · by_cases h1 : v ∉ σ.1 ∧ insert v σ.1 = τ.1 <;>
        by_cases h2 : v ∈ τ.1 ∧ τ.1.erase v = σ.1
      · rw [if_pos_t h1, if_pos_t h2, mul_one, mul_birthRate_eq hX hμ v σ.1]; simp [h1.1, h1.2]
      · exact absurd (heqv1.mp h1) h2
      · exact absurd (heqv1.mpr h2) h1
      · simp [h1, h2]
where
  if_pos_t {P : Prop} [Decidable P] (h : P) {a b : ℝ} : (if P then a else b) = a :=
    ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma sub_glauberUniformized_mulVec {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ σ ∈ X, ∑ v : V, (birthRate X μ v σ + 1) ≤ c) (f : Finset V → ℝ) (σ : ↥X) :
    ((fun τ : ↥X ↦ f τ.1) - glauberUniformized X μ c *ᵥ (fun τ : ↥X ↦ f τ.1)) σ =
      -(1 / c) * glauberGen X μ f σ.1 := by
  have hrow := (isStochasticMatrix_glauberUniformized hμ hc hbound).row_sum σ
  have hid : (fun τ : ↥X ↦ f τ.1) σ -
      (glauberUniformized X μ c *ᵥ (fun τ : ↥X ↦ f τ.1)) σ =
      ∑ τ : ↥X, glauberUniformized X μ c σ τ * (f σ.1 - f τ.1) := by
    simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hrow, one_mul]
  rw [Pi.sub_apply, hid, ← Finset.add_sum_erase Finset.univ
    (fun τ ↦ glauberUniformized X μ c σ τ * (f σ.1 - f τ.1)) (Finset.mem_univ σ),
    sub_self, mul_zero, zero_add]
  have hoff : ∑ τ ∈ Finset.univ.erase σ, glauberUniformized X μ c σ τ * (f σ.1 - f τ.1) =
      -(1 / c) * ∑ τ ∈ Finset.univ.erase σ, glauberRate X μ σ τ * (f τ.1 - f σ.1) := by
    rw [Finset.mul_sum]; refine sum_congr rfl fun τ hτ ↦ ?_
    simp only [glauberUniformized_apply, (Finset.ne_of_mem_erase hτ).symm, ↓reduceIte]; ring
  rw [hoff, sum_glauberRate_mul_sub hX σ f]

private lemma dirichletEnergy_glauberUniformized_eq {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ σ ∈ X, ∑ v : V, (birthRate X μ v σ + 1) ≤ c) (f : Finset V → ℝ) :
    c * (glauberUniformized X μ c).dirichletEnergy (fun σ : ↥X ↦ μ σ.1)
        (fun σ : ↥X ↦ f σ.1) =
      innerMu X μ f (-glauberGen X μ f) := by
  rw [Matrix.dirichletEnergy_def, Matrix.dirichletForm_def]
  have hsub : (fun τ : ↥X ↦ f τ.1) - glauberUniformized X μ c *ᵥ (fun τ : ↥X ↦ f τ.1) =
      fun σ : ↥X ↦ (1 / c) * (-glauberGen X μ f σ.1) := by
    ext σ; rw [sub_glauberUniformized_mulVec hX hμ hc hbound f σ]; ring
  rw [hsub, ← innerMu_eq_l2Inner X μ f (fun τ ↦ (1 / c) * (-glauberGen X μ f τ)),
    innerMu_def, innerMu_def, Finset.mul_sum]
  refine sum_congr rfl fun σ _ ↦ ?_; simp only [Pi.neg_apply]; field_simp [hc.ne']

/-- Equivalence between `glauberSpectralGap X μ` and `c * (glauberUniformized X μ c).spectralGap`
on a nontrivial configuration space `↥X`. -/
theorem glauberSpectralGap_eq_mul_spectralGap {X : Finset (Finset V)} [Nontrivial ↥X]
    {μ : Finset V → ℝ} (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ)
    {c : ℝ} (hc : 0 < c) (hbound : ∀ σ ∈ X, ∑ v : V, (birthRate X μ v σ + 1) ≤ c) :
    glauberSpectralGap X μ = c * (glauberUniformized X μ c).spectralGap := by
  classical
  let P := glauberUniformized X μ c
  let π : ↥X → ℝ := fun σ ↦ μ σ.1
  have hP := isStochasticMatrix_glauberUniformized hμ hc hbound
  have hrev := isReversibleMeasure_glauberUniformized hX hμ c
  have hπ_prob := hμ.isProbDist_subtype
  have hπ_pos : ∀ σ : ↥X, 0 < π σ := fun σ ↦ hμ.pos σ.2
  obtain ⟨g₀, hvar₀, hdir₀⟩ :=
    Matrix.exists_l2Var_eq_one_and_dirichletEnergy_eq_spectralGap hP hrev hπ_prob hπ_pos
  let f₀ : Finset V → ℝ := fun σ ↦ if h : σ ∈ X then g₀ ⟨σ, h⟩ else 0
  have hf₀_res : (fun σ : ↥X ↦ f₀ σ.1) = g₀ := by ext σ; simp [f₀, σ.2]
  have hf₀_var : varMu X μ f₀ = 1 := by rw [varMu_eq_l2Var, hf₀_res, hvar₀]
  have hf₀_dir : innerMu X μ f₀ (-glauberGen X μ f₀) = c * P.spectralGap := by
    rw [← dirichletEnergy_glauberUniformized_eq hX hμ hc hbound f₀, hf₀_res, hdir₀]
  have hmem : c * P.spectralGap ∈
      (fun f : Finset V → ℝ ↦ innerMu X μ f (-glauberGen X μ f) / varMu X μ f) ''
        {f : Finset V → ℝ | 0 < varMu X μ f} :=
    ⟨f₀, by simp [hf₀_var], by dsimp only; rw [hf₀_dir, hf₀_var, div_one]⟩
  have hlb : ∀ r ∈
      (fun f : Finset V → ℝ ↦ innerMu X μ f (-glauberGen X μ f) / varMu X μ f) ''
        {f : Finset V → ℝ | 0 < varMu X μ f}, c * P.spectralGap ≤ r := by
    rintro _ ⟨f, hf_pos, rfl⟩; refine (le_div_iff₀ hf_pos).mpr ?_
    rw [← dirichletEnergy_glauberUniformized_eq hX hμ hc hbound f, varMu_eq_l2Var, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (Matrix.spectralGap_mul_l2Var_le_dirichletEnergy hP hrev hπ_prob hπ_pos _) hc.le
  rw [glauberSpectralGap_def]
  exact le_antisymm (csInf_le ⟨c * P.spectralGap, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)

/-- Strict positivity of `glauberSpectralGap X μ` on `[Nontrivial ↥X]`. -/
theorem glauberSpectralGap_pos {X : Finset (Finset V)} [Nontrivial ↥X] {μ : Finset V → ℝ}
    (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) : 0 < glauberSpectralGap X μ := by
  classical
  let c := glauberUniformizationRate X μ
  have hc : 0 < c := glauberUniformizationRate_pos hμ
  have hbound : ∀ σ ∈ X, ∑ v : V, (birthRate X μ v σ + 1) ≤ c :=
    fun σ hσ ↦ sum_rate_le_glauberUniformizationRate hμ hσ
  rw [glauberSpectralGap_eq_mul_spectralGap hX hμ hc hbound]
  let P := glauberUniformized X μ c
  let π : ↥X → ℝ := fun σ ↦ μ σ.1
  have hP := isStochasticMatrix_glauberUniformized hμ hc hbound
  have hrev := isReversibleMeasure_glauberUniformized hX hμ c
  have hπ_prob := hμ.isProbDist_subtype; have hπ_pos : ∀ σ : ↥X, 0 < π σ := fun σ ↦ hμ.pos σ.2
  obtain ⟨g₀, hvar₀, hdir₀⟩ :=
    Matrix.exists_l2Var_eq_one_and_dirichletEnergy_eq_spectralGap hP hrev hπ_prob hπ_pos
  by_contra hle; rw [not_lt] at hle
  have hcgap : c * P.spectralGap = 0 :=
    le_antisymm hle (mul_nonneg hc.le (Matrix.spectralGap_nonneg hP))
  have hP0 : P.spectralGap = 0 := (mul_eq_zero.mp hcgap).resolve_left hc.ne'
  let f₀ : Finset V → ℝ := fun σ ↦ if h : σ ∈ X then g₀ ⟨σ, h⟩ else 0
  have hf₀_res : (fun σ : ↥X ↦ f₀ σ.1) = g₀ := by ext σ; simp [f₀, σ.2]
  have hdir0 : innerMu X μ f₀ (-glauberGen X μ f₀) = 0 := by
    rw [← dirichletEnergy_glauberUniformized_eq hX hμ hc hbound f₀, hf₀_res, hdir₀, hP0, mul_zero]
  obtain ⟨a, ha⟩ := (innerMu_neg_glauberGen_self_eq_zero_iff_const hX hμ f₀).mp hdir0
  have hg₀ : g₀ = fun _ ↦ a := by ext σ; rw [← hf₀_res]; exact ha σ.1 σ.2
  rw [hg₀, l2Var_const hπ_prob a] at hvar₀; norm_num at hvar₀

omit [Fintype V] [DecidableEq V] in
private lemma meanZero_centered_mem {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hμ : IsFullSupportOn X μ) (f : Finset V → ℝ) :
    WithLp.toLp 2 (fun σ : ↥X ↦ √(μ σ.1) * (f σ.1 - expectMu X μ f)) ∈
      Matrix.meanZeroSubmodule (fun σ : ↥X ↦ μ σ.1) := by
  refine (Matrix.mem_meanZeroSubmodule_mul_sqrt_iff hμ.isProbDist_subtype.nonneg _).mpr ?_
  rw [show (fun σ : ↥X ↦ f σ.1 - expectMu X μ f) =
      fun σ : ↥X ↦ (fun τ : ↥X ↦ f τ.1 - expectMu X μ f) σ from rfl,
    ← expectMu_eq_l2Inner_one X μ (fun σ ↦ f σ - expectMu X μ f)]
  simp only [expectMu_def, mul_sub, sum_sub_distrib, ← sum_mul, hμ.sum_eq_one]; ring

private lemma spectral_expansion_glauber {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) (f : Finset V → ℝ) :
    let c := glauberUniformizationRate X μ; let π : ↥X → ℝ := fun σ ↦ μ σ.1
    let hP := isStochasticMatrix_glauberUniformized hμ (glauberUniformizationRate_pos hμ)
      (fun _ hσ ↦ sum_rate_le_glauberUniformizationRate hμ hσ)
    let hrev := isReversibleMeasure_glauberUniformized hX hμ c
    let hπ_pos : ∀ σ : ↥X, 0 < π σ := fun σ ↦ hμ.pos σ.2
    let m := expectMu X μ f; let g : ↥X → ℝ := fun σ ↦ f σ.1 - m
    let w : Matrix.meanZeroSubmodule π :=
      ⟨WithLp.toLp 2 (fun σ ↦ √(π σ) * g σ), meanZero_centered_mem hμ f⟩
    let b := Matrix.meanZeroEigenvectorBasis hP hrev hπ_pos
    let lam := Matrix.meanZeroEigenvalues hP hrev hπ_pos
    innerMu X μ f (-glauberGen X μ f) = ∑ j, c * (1 - lam j) * ⟪b j, w⟫ ^ 2 ∧
      innerMu X μ (glauberGen X μ f) (glauberGen X μ f) =
        ∑ j, (c * (1 - lam j)) ^ 2 * ⟪b j, w⟫ ^ 2 := by
  intro c π hP hrev hπ_pos m g w b lam
  let P := glauberUniformized X μ c; have hπ_prob := hμ.isProbDist_subtype
  have hact_g : (Matrix.symmetrizedMarkov P π).toEuclideanLin (w : EuclideanSpace ℝ ↥X) =
      WithLp.toLp 2 (fun σ ↦ √(π σ) * (P *ᵥ g) σ) := by
    ext σ; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.symmetrizedMarkov_apply, PiLp.toLp_apply, mul_sum, w]
    exact sum_congr rfl fun τ _ ↦ by
      have hst : √(π τ) ≠ 0 := (Real.sqrt_pos.mpr (hπ_pos τ)).ne'; field_simp [hst]
  let T := Matrix.symmetrizedMarkovRestrict hP hrev hπ_pos
  have hP_const : P *ᵥ (fun _ : ↥X ↦ m) = fun _ ↦ m := by
    ext σ; simp only [Matrix.mulVec, dotProduct, ← sum_mul]
    rw [show ∑ i : ↥X, P σ i = 1 from hP.row_sum σ, one_mul]
  have hIPg : (fun σ : ↥X ↦ f σ.1) - P *ᵥ (fun σ : ↥X ↦ f σ.1) = g - P *ᵥ g := by
    ext σ; have h1 : (P *ᵥ (fun τ : ↥X ↦ f τ.1)) σ - m = (P *ᵥ g) σ := by
      have hlin : P *ᵥ g = P *ᵥ (fun τ : ↥X ↦ f τ.1) - P *ᵥ (fun _ : ↥X ↦ m) := by
        rw [← Matrix.mulVec_sub]; rfl
      rw [hlin, Pi.sub_apply, hP_const]
    simp only [Pi.sub_apply, g]; linarith
  have hgen_eq : g - P *ᵥ g = fun σ : ↥X ↦ (1 / c) * (-glauberGen X μ f σ.1) := by
    rw [← hIPg]; ext σ; rw [sub_glauberUniformized_mulVec hX hμ (glauberUniformizationRate_pos hμ)
      (fun τ hτ ↦ sum_rate_le_glauberUniformizationRate hμ hτ) f σ]; ring
  have hTw_eq : ((w - T w : Matrix.meanZeroSubmodule π) : EuclideanSpace ℝ ↥X) =
      WithLp.toLp 2 (fun σ ↦ √(π σ) * (g - P *ᵥ g) σ) := by
    ext σ; have hcoe : ((T w : Matrix.meanZeroSubmodule π) : EuclideanSpace ℝ ↥X) =
        (Matrix.symmetrizedMarkov P π).toEuclideanLin (w : EuclideanSpace ℝ ↥X) := rfl
    simp only [Submodule.coe_sub, PiLp.sub_apply, hcoe, hact_g, Pi.sub_apply, w]; ring
  have hnorm : l2Inner π g g = ∑ j, ⟪b j, w⟫ ^ 2 := by
    rw [Matrix.l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg g g, real_inner_self_eq_norm_sq,
      show ‖(WithLp.toLp 2 (fun σ ↦ √(π σ) * g σ) : EuclideanSpace ℝ ↥X)‖ = ‖w‖ from rfl,
      ← b.sum_sq_norm_inner_right w]
    exact sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hinner_Tw : l2Inner π g (P *ᵥ g) = ∑ j, lam j * ⟪b j, w⟫ ^ 2 := by
    have hTw : l2Inner π g (P *ᵥ g) = ⟪w, T w⟫ := by
      rw [Matrix.l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg g (P *ᵥ g), ← hact_g]; rfl
    rw [hTw, ← b.sum_inner_mul_inner w (T w)]; refine sum_congr rfl fun j _ ↦ ?_
    rw [← (Matrix.isSymmetric_symmetrizedMarkovRestrict hP hrev hπ_pos) (b j) w,
      Matrix.apply_meanZeroEigenvectorBasis hP hrev hπ_pos j]
    change ⟪(w : EuclideanSpace ℝ ↥X), (b j : EuclideanSpace ℝ ↥X)⟫ *
        ⟪lam j • (b j : EuclideanSpace ℝ ↥X), (w : EuclideanSpace ℝ ↥X)⟫ =
      lam j * ⟪(b j : EuclideanSpace ℝ ↥X), (w : EuclideanSpace ℝ ↥X)⟫ ^ 2
    rw [real_inner_smul_left, real_inner_comm (w : EuclideanSpace ℝ ↥X)]; ring
  have hdir_g : c * P.dirichletEnergy π g = innerMu X μ f (-glauberGen X μ f) := by
    have hsub_const := Matrix.dirichletEnergy_sub_const hP (hrev.isStationaryMeasure hP)
      (fun σ : ↥X ↦ f σ.1) m
    change P.dirichletEnergy π g = P.dirichletEnergy π (fun σ : ↥X ↦ f σ.1) at hsub_const
    rw [hsub_const]; exact dirichletEnergy_glauberUniformized_eq hX hμ
      (glauberUniformizationRate_pos hμ) (fun τ hτ ↦ sum_rate_le_glauberUniformizationRate hμ hτ) f
  refine ⟨?_, ?_⟩
  · rw [← hdir_g, Matrix.dirichletEnergy_def, Matrix.dirichletForm_def,
      show l2Inner π g (g - P *ᵥ g) = l2Inner π g g - l2Inner π g (P *ᵥ g) by
        simp only [l2Inner_def, Pi.sub_apply, mul_sub, sum_sub_distrib],
      hnorm, hinner_Tw, ← sum_sub_distrib, Finset.mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  · have hsq : innerMu X μ (glauberGen X μ f) (glauberGen X μ f) =
        c ^ 2 * l2Inner π (g - P *ᵥ g) (g - P *ᵥ g) := by
      rw [hgen_eq, ← innerMu_eq_l2Inner X μ (fun τ ↦ (1 / c) * (-glauberGen X μ f τ))
        (fun τ ↦ (1 / c) * (-glauberGen X μ f τ)), innerMu_def, innerMu_def, Finset.mul_sum]
      refine sum_congr rfl fun σ _ ↦ ?_; have hc0 : c ≠ 0 := (glauberUniformizationRate_pos hμ).ne'
      change μ σ * (glauberGen X μ f σ * glauberGen X μ f σ) =
        c ^ 2 * (μ σ * ((1 / c * -glauberGen X μ f σ) * (1 / c * -glauberGen X μ f σ)))
      field_simp [hc0]
    rw [hsq, Matrix.l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg (g - P *ᵥ g) (g - P *ᵥ g),
      ← hTw_eq, real_inner_self_eq_norm_sq, show ‖((w - T w : Matrix.meanZeroSubmodule π) :
        EuclideanSpace ℝ ↥X)‖ = ‖w - T w‖ from rfl, ← b.sum_sq_norm_inner_right (w - T w),
      Finset.mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    have hcoeff : ⟪b j, w - T w⟫ = (1 - lam j) * ⟪b j, w⟫ := by
      rw [inner_sub_right, ← (Matrix.isSymmetric_symmetrizedMarkovRestrict hP hrev hπ_pos) (b j) w,
        Matrix.apply_meanZeroEigenvectorBasis hP hrev hπ_pos j, real_inner_smul_left]; ring
    rw [Real.norm_eq_abs, sq_abs, hcoeff]; ring

private lemma exists_eigenvector_glauberSpectralGap {X : Finset (Finset V)} {μ : Finset V → ℝ}
    [Nontrivial ↥X] (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) :
    ∃ f₀ : Finset V → ℝ,
      innerMu X μ f₀ (-glauberGen X μ f₀) = glauberSpectralGap X μ ∧
        innerMu X μ (glauberGen X μ f₀) (glauberGen X μ f₀) = glauberSpectralGap X μ ^ 2 := by
  classical
  let c := glauberUniformizationRate X μ; let P := glauberUniformized X μ c
  let π : ↥X → ℝ := fun σ ↦ μ σ.1; have hc : 0 < c := glauberUniformizationRate_pos hμ
  have hbound : ∀ σ ∈ X, ∑ v : V, (birthRate X μ v σ + 1) ≤ c :=
    fun σ hσ ↦ sum_rate_le_glauberUniformizationRate hμ hσ
  have hP := isStochasticMatrix_glauberUniformized hμ hc hbound
  have hrev := isReversibleMeasure_glauberUniformized hX hμ c
  have hπ_prob := hμ.isProbDist_subtype; have hπ_pos : ∀ σ : ↥X, 0 < π σ := fun σ ↦ hμ.pos σ.2
  obtain ⟨j₀, _, hj₀⟩ := exists_mem_eq_sup' (Matrix.meanZeroFin_nonempty hπ_prob)
    (Matrix.meanZeroEigenvalues hP hrev hπ_pos)
  set u : EuclideanSpace ℝ ↥X :=
    (Matrix.meanZeroEigenvectorBasis hP hrev hπ_pos j₀ : EuclideanSpace ℝ ↥X)
  let g₀ : ↥X → ℝ := fun σ ↦ u σ / √(π σ)
  have hmul (σ : ↥X) : √(π σ) * g₀ σ = u σ :=
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hπ_pos σ)).ne'
  have hlp : (WithLp.toLp 2 (fun σ ↦ √(π σ) * g₀ σ) : EuclideanSpace ℝ ↥X) = u := by
    ext σ; exact hmul σ
  have hu1 : ‖u‖ = 1 :=
    (Matrix.meanZeroEigenvectorBasis hP hrev hπ_pos).orthonormal.norm_eq_one j₀
  have hnorm : l2Inner π g₀ g₀ = 1 := by
    rw [Matrix.l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg g₀ g₀, hlp, real_inner_self_eq_norm_sq,
      hu1, one_pow]
  have heig : P *ᵥ g₀ = Matrix.meanZeroEigenvalues hP hrev hπ_pos j₀ • g₀ := by
    rw [Matrix.mulVec_eq_smul_iff_symmetrizedMarkov hπ_pos, funext hmul]
    exact Matrix.mulVec_meanZeroEigenvectorBasis hP hrev hπ_pos j₀
  let f₀ : Finset V → ℝ := fun σ ↦ if h : σ ∈ X then g₀ ⟨σ, h⟩ else 0
  have hf₀_res : (fun σ : ↥X ↦ f₀ σ.1) = g₀ := by ext σ; simp [f₀, σ.2]
  have hgap : glauberSpectralGap X μ = c * (1 - Matrix.meanZeroEigenvalues hP hrev hπ_pos j₀) := by
    rw [glauberSpectralGap_eq_mul_spectralGap hX hμ hc hbound, Matrix.spectralGap_def,
      Matrix.secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrev hπ_prob hπ_pos, hj₀]
  have hf₀_norm : innerMu X μ f₀ f₀ = 1 := by rw [innerMu_eq_l2Inner, hf₀_res, hnorm]
  have hf₀_eig : ∀ σ ∈ X, glauberGen X μ f₀ σ = -glauberSpectralGap X μ * f₀ σ := by
    intro σ hσ; have hstep := sub_glauberUniformized_mulVec hX hμ hc hbound f₀ ⟨σ, hσ⟩
    rw [hf₀_res, heig, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hstep
    have hmulc := congrArg (fun t ↦ -c * t) hstep; dsimp only at hmulc
    have hleft : -c * (g₀ ⟨σ, hσ⟩ - Matrix.meanZeroEigenvalues hP hrev hπ_pos j₀ * g₀ ⟨σ, hσ⟩) =
        -glauberSpectralGap X μ * f₀ σ := by rw [hgap]; simp only [f₀, hσ, ↓reduceDIte]; ring
    have hright : -c * (-(1 / c) * glauberGen X μ f₀ σ) = glauberGen X μ f₀ σ := by
      field_simp [hc.ne']
    linarith
  refine ⟨f₀, ?_, ?_⟩
  · rw [innerMu_def]
    have ht : ∑ σ ∈ X, μ σ * (f₀ σ * (-glauberGen X μ f₀) σ) =
        glauberSpectralGap X μ * innerMu X μ f₀ f₀ := by
      rw [innerMu_def, Finset.mul_sum]
      exact sum_congr rfl fun σ hσ ↦ by simp only [Pi.neg_apply, hf₀_eig σ hσ]; ring
    rw [ht, hf₀_norm, mul_one]
  · rw [innerMu_def]
    have ht : ∑ σ ∈ X, μ σ * (glauberGen X μ f₀ σ * glauberGen X μ f₀ σ) =
        glauberSpectralGap X μ ^ 2 * innerMu X μ f₀ f₀ := by
      rw [innerMu_def, Finset.mul_sum]
      exact sum_congr rfl fun σ hσ ↦ by simp only [hf₀_eig σ hσ]; ring
    rw [ht, hf₀_norm, mul_one]

/-- Characterization of `glauberSpectralGap X μ` as the infimum of the Bochner quotient
$\langle L f, L f \rangle_\mu / \langle f, -L f \rangle_\mu$ on `[Nontrivial ↥X]`. -/
theorem glauberSpectralGap_eq_sInf_dirichlet_ratio {X : Finset (Finset V)} [Nontrivial ↥X]
    {μ : Finset V → ℝ} (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) :
    glauberSpectralGap X μ =
      sInf ((fun f : Finset V → ℝ ↦
        innerMu X μ (glauberGen X μ f) (glauberGen X μ f) /
          innerMu X μ f (-glauberGen X μ f)) ''
        {f : Finset V → ℝ | 0 < innerMu X μ f (-glauberGen X μ f)}) := by
  classical
  let c := glauberUniformizationRate X μ; let π : ↥X → ℝ := fun σ ↦ μ σ.1
  have hc : 0 < c := glauberUniformizationRate_pos hμ
  have hbound : ∀ σ ∈ X, ∑ v : V, (birthRate X μ v σ + 1) ≤ c :=
    fun σ hσ ↦ sum_rate_le_glauberUniformizationRate hμ hσ
  have hP := isStochasticMatrix_glauberUniformized hμ hc hbound
  have hrev := isReversibleMeasure_glauberUniformized hX hμ c
  have hπ_prob := hμ.isProbDist_subtype; have hπ_pos : ∀ σ : ↥X, 0 < π σ := fun σ ↦ hμ.pos σ.2
  have hlb : ∀ r ∈ (fun f : Finset V → ℝ ↦
      innerMu X μ (glauberGen X μ f) (glauberGen X μ f) /
        innerMu X μ f (-glauberGen X μ f)) ''
      {f : Finset V → ℝ | 0 < innerMu X μ f (-glauberGen X μ f)},
      glauberSpectralGap X μ ≤ r := by
    rintro _ ⟨f, hf_pos, rfl⟩; refine (le_div_iff₀ hf_pos).mpr ?_
    obtain ⟨h1, h2⟩ := spectral_expansion_glauber hX hμ f
    change glauberSpectralGap X μ * innerMu X μ f (-glauberGen X μ f) ≤
      innerMu X μ (glauberGen X μ f) (glauberGen X μ f)
    rw [h1, h2, Finset.mul_sum]; refine sum_le_sum fun j _ ↦ ?_
    have hlam_le : Matrix.meanZeroEigenvalues hP hrev hπ_pos j ≤ 1 :=
      (abs_le.mp (Matrix.abs_meanZeroEigenvalues_le_one hP hrev hπ_prob hπ_pos j)).2
    let b := Matrix.meanZeroEigenvectorBasis hP hrev hπ_pos
    let lam := Matrix.meanZeroEigenvalues hP hrev hπ_pos
    let w : Matrix.meanZeroSubmodule π :=
      ⟨WithLp.toLp 2 (fun σ ↦ √(π σ) * (f σ.1 - expectMu X μ f)), meanZero_centered_mem hμ f⟩
    have hterm_nonneg : 0 ≤ c * (1 - lam j) * ⟪b j, w⟫ ^ 2 :=
      mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hlam_le)) (sq_nonneg _)
    have hgap_le : glauberSpectralGap X μ ≤ c * (1 - lam j) := by
      rw [glauberSpectralGap_eq_mul_spectralGap hX hμ hc hbound, Matrix.spectralGap_def,
        Matrix.secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrev hπ_prob hπ_pos]
      have hsup := Finset.le_sup' (Matrix.meanZeroEigenvalues hP hrev hπ_pos) (Finset.mem_univ j)
      exact mul_le_mul_of_nonneg_left (by linarith) hc.le
    calc glauberSpectralGap X μ * (c * (1 - lam j) * ⟪b j, w⟫ ^ 2)
        ≤ (c * (1 - lam j)) * (c * (1 - lam j) * ⟪b j, w⟫ ^ 2) :=
          mul_le_mul_of_nonneg_right hgap_le hterm_nonneg
      _ = (c * (1 - lam j)) ^ 2 * ⟪b j, w⟫ ^ 2 := by ring
  obtain ⟨f₀, hdir₀, hsq₀⟩ := exists_eigenvector_glauberSpectralGap hX hμ
  have hpos_gap : 0 < glauberSpectralGap X μ := glauberSpectralGap_pos hX hμ
  have hmem : glauberSpectralGap X μ ∈
      (fun f : Finset V → ℝ ↦ innerMu X μ (glauberGen X μ f) (glauberGen X μ f) /
        innerMu X μ f (-glauberGen X μ f)) ''
      {f : Finset V → ℝ | 0 < innerMu X μ f (-glauberGen X μ f)} :=
    ⟨f₀, by simp [hdir₀, hpos_gap],
      by dsimp only; rw [hsq₀, hdir₀, sq, mul_div_cancel_right₀ _ hpos_gap.ne']⟩
  exact le_antisymm (le_csInf ⟨_, hmem⟩ hlb) (csInf_le ⟨glauberSpectralGap X μ, hlb⟩ hmem)

/-- Bochner spectral-gap lower bound: if $\delta\,\langle f, -L f \rangle_\mu \le \langle L f,
L f \rangle_\mu$ for all $f$, then $\delta \le \gamma(L)$ on `[Nontrivial ↥X]`. -/
theorem le_glauberSpectralGap_of_forall_bochner {X : Finset (Finset V)} [Nontrivial ↥X]
    {μ : Finset V → ℝ} (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) {δ : ℝ}
    (hboch : ∀ f : Finset V → ℝ,
      δ * innerMu X μ f (-glauberGen X μ f) ≤
        innerMu X μ (glauberGen X μ f) (glauberGen X μ f)) :
    δ ≤ glauberSpectralGap X μ := by
  obtain ⟨f₀, hdir₀, hsq₀⟩ := exists_eigenvector_glauberSpectralGap hX hμ
  have hpos_gap : 0 < glauberSpectralGap X μ := glauberSpectralGap_pos hX hμ
  have hf := hboch f₀; rw [hdir₀, hsq₀, sq] at hf; exact le_of_mul_le_mul_right hf hpos_gap

/-- Unconditional Poincaré inequality from the Bochner inequality:
$\delta\,\mathrm{Var}_\mu(f) \le \langle f, -L f \rangle_\mu$ for every $f$. -/
theorem poincare_of_forall_bochner {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) {δ : ℝ}
    (hboch : ∀ f : Finset V → ℝ,
      δ * innerMu X μ f (-glauberGen X μ f) ≤
        innerMu X μ (glauberGen X μ f) (glauberGen X μ f))
    (f : Finset V → ℝ) :
    δ * varMu X μ f ≤ innerMu X μ f (-glauberGen X μ f) := by
  by_cases hsub : Subsingleton ↥X
  · have hvar : varMu X μ f = 0 := by
      rw [varMu_eq_l2Var]; exact l2Var_of_subsingleton hμ.isProbDist_subtype _
    rw [hvar, mul_zero]; exact innerMu_neg_glauberGen_self_nonneg hX hμ f
  · have : Nontrivial ↥X := not_subsingleton_iff_nontrivial.mp hsub
    have hle := le_glauberSpectralGap_of_forall_bochner hX hμ hboch
    let c := glauberUniformizationRate X μ; have hc : 0 < c := glauberUniformizationRate_pos hμ
    have hbound : ∀ σ ∈ X, ∑ v : V, (birthRate X μ v σ + 1) ≤ c :=
      fun σ hσ ↦ sum_rate_le_glauberUniformizationRate hμ hσ
    rw [glauberSpectralGap_eq_mul_spectralGap hX hμ hc hbound] at hle
    have hP := isStochasticMatrix_glauberUniformized hμ hc hbound
    have hrev := isReversibleMeasure_glauberUniformized hX hμ c
    have hπ_prob := hμ.isProbDist_subtype; have hπ_pos : ∀ σ : ↥X, 0 < μ σ.1 := fun σ ↦ hμ.pos σ.2
    calc δ * varMu X μ f
        ≤ (c * (glauberUniformized X μ c).spectralGap) * varMu X μ f :=
          mul_le_mul_of_nonneg_right hle (varMu_nonneg hμ f)
      _ = c * ((glauberUniformized X μ c).spectralGap *
            l2Var (fun σ : ↥X ↦ μ σ.1) (fun σ : ↥X ↦ f σ.1)) := by rw [varMu_eq_l2Var]; ring
      _ ≤ c * (glauberUniformized X μ c).dirichletEnergy (fun σ : ↥X ↦ μ σ.1)
            (fun σ : ↥X ↦ f σ.1) :=
          mul_le_mul_of_nonneg_left
            (Matrix.spectralGap_mul_l2Var_le_dirichletEnergy hP hrev hπ_prob hπ_pos _) hc.le
      _ = innerMu X μ f (-glauberGen X μ f) :=
          dirichletEnergy_glauberUniformized_eq hX hμ hc hbound f

end SpectralGapEquiv

/-! ### 4. Conditioned family and commutator identity -/

section ConditionedFamily

variable {V : Type*} [DecidableEq V]

/-- Conditioned set family $\mathcal{X}^{(v)} = \{\sigma \in \mathcal{X} \mid v \notin \sigma,\;
\sigma \cup \{v\} \in \mathcal{X}\}$. -/
def condFamily (X : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  X.filter (fun σ ↦ v ∉ σ ∧ insert v σ ∈ X)
lemma condFamily_def (X : Finset (Finset V)) (v : V) :
    condFamily X v = X.filter (fun σ ↦ v ∉ σ ∧ insert v σ ∈ X) := rfl
@[simp, grind =] lemma mem_condFamily_iff (X : Finset (Finset V)) (v : V) (σ : Finset V) :
    σ ∈ condFamily X v ↔ σ ∈ X ∧ v ∉ σ ∧ insert v σ ∈ X := by simp [condFamily_def]

/-- The conditioned family $\mathcal{X}^{(v)}$ inherits downward closure from $\mathcal{X}$. -/
theorem isDownwardClosed_condFamily {X : Finset (Finset V)} (hX : IsDownwardClosed X) (v : V) :
    IsDownwardClosed (condFamily X v) := by
  intro σ τ hτσ hσ; obtain ⟨hσX, hvσ, hins⟩ := (mem_condFamily_iff X v σ).mp hσ
  exact (mem_condFamily_iff X v τ).mpr
    ⟨hX hτσ hσX, fun hvτ ↦ hvσ (hτσ hvτ), hX (Finset.insert_subset_insert v hτσ) hins⟩

/-- Normalizing weight $Z^{(v)} = \sum_{\tau \in \mathcal{X}^{(v)}} \mu(\tau \cup \{v\})$. -/
def condWeight (X : Finset (Finset V)) (μ : Finset V → ℝ) (v : V) : ℝ :=
  ∑ τ ∈ condFamily X v, μ (insert v τ)
lemma condWeight_def (X : Finset (Finset V)) (μ : Finset V → ℝ) (v : V) :
    condWeight X μ v = ∑ τ ∈ condFamily X v, μ (insert v τ) := rfl
lemma condWeight_nonneg {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hμ : IsFullSupportOn X μ) (v : V) : 0 ≤ condWeight X μ v :=
  sum_nonneg fun τ _ ↦ hμ.nonneg (insert v τ)
lemma condWeight_pos {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hμ : IsFullSupportOn X μ) {v : V} (hne : (condFamily X v).Nonempty) :
    0 < condWeight X μ v := by
  obtain ⟨τ₀, hτ₀⟩ := hne
  exact lt_of_lt_of_le (hμ.pos ((mem_condFamily_iff X v τ₀).mp hτ₀).2.2)
    (Finset.single_le_sum (fun τ _ ↦ hμ.nonneg (insert v τ)) hτ₀)

/-- Conditioned measure $\mu^{(v)}(\sigma) = \mu(\sigma \cup \{v\}) / Z^{(v)}$ on
$\mathcal{X}^{(v)}$ and $0$ outside $\mathcal{X}^{(v)}$. -/
noncomputable def condMeasure (X : Finset (Finset V)) (μ : Finset V → ℝ) (v : V)
    (σ : Finset V) : ℝ := if σ ∈ condFamily X v then μ (insert v σ) / condWeight X μ v else 0
lemma condMeasure_def (X : Finset (Finset V)) (μ : Finset V → ℝ) (v : V) (σ : Finset V) :
    condMeasure X μ v σ =
      if σ ∈ condFamily X v then μ (insert v σ) / condWeight X μ v else 0 := rfl
@[simp, grind =] lemma condMeasure_apply (X : Finset (Finset V)) (μ : Finset V → ℝ) (v : V)
    (σ : Finset V) : condMeasure X μ v σ =
      if σ ∈ condFamily X v then μ (insert v σ) / condWeight X μ v else 0 := rfl

/-- Whenever $\mathcal{X}^{(v)}$ is nonempty, `condMeasure X μ v` is fully supported on
$\mathcal{X}^{(v)}$. -/
theorem isFullSupportOn_condMeasure {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hμ : IsFullSupportOn X μ) {v : V} (hne : (condFamily X v).Nonempty) :
    IsFullSupportOn (condFamily X v) (condMeasure X μ v) := by
  have hZ : 0 < condWeight X μ v := condWeight_pos hμ hne
  refine ⟨fun σ hσ ↦ ?_, fun σ hσ ↦ by simp [hσ], ?_⟩
  · simp only [condMeasure_apply, hσ, ↓reduceIte]
    exact div_pos (hμ.pos ((mem_condFamily_iff X v σ).mp hσ).2.2) hZ
  · calc (∑ σ ∈ condFamily X v, condMeasure X μ v σ)
        = ∑ σ ∈ condFamily X v, μ (insert v σ) / condWeight X μ v :=
          sum_congr rfl fun σ hσ ↦ by simp [hσ]
      _ = condWeight X μ v / condWeight X μ v := by rw [← Finset.sum_div, condWeight_def]
      _ = 1 := div_self hZ.ne'

/-- Conditioned Glauber generator
$(L^{(v)} h)(\sigma) = \sum_{u \in V \setminus \{v\}} (r_u(\sigma \cup \{v\})\,(D_u^+ h)(\sigma) +
(D_u^- h)(\sigma))$. -/
noncomputable def condGen [Fintype V] (X : Finset (Finset V)) (μ : Finset V → ℝ) (v : V)
    (h : Finset V → ℝ) (σ : Finset V) : ℝ :=
  ∑ u ∈ Finset.univ.erase v, (birthRate X μ u (insert v σ) * diffPlus u h σ + diffMinus u h σ)
lemma condGen_def [Fintype V] (X : Finset (Finset V)) (μ : Finset V → ℝ) (v : V)
    (h : Finset V → ℝ) (σ : Finset V) :
    condGen X μ v h σ = ∑ u ∈ Finset.univ.erase v,
      (birthRate X μ u (insert v σ) * diffPlus u h σ + diffMinus u h σ) := rfl
@[simp, grind =] lemma condGen_apply [Fintype V] (X : Finset (Finset V)) (μ : Finset V → ℝ)
    (v : V) (h : Finset V → ℝ) (σ : Finset V) :
    condGen X μ v h σ = ∑ u ∈ Finset.univ.erase v,
      (birthRate X μ u (insert v σ) * diffPlus u h σ + diffMinus u h σ) := rfl

/-- On $\sigma \in \mathcal{X}^{(v)}$ and $u \ne v$, the birth rate of $\mu^{(v)}$ coincides with
$r_u(\sigma \cup \{v\})$. -/
lemma birthRate_condMeasure {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) {v u : V} (huv : u ≠ v)
    {σ : Finset V} (hσ : σ ∈ condFamily X v) :
    birthRate (condFamily X v) (condMeasure X μ v) u σ = birthRate X μ u (insert v σ) := by
  obtain ⟨_, hvσ, _⟩ := (mem_condFamily_iff X v σ).mp hσ
  have hZ : 0 < condWeight X μ v := condWeight_pos hμ ⟨σ, hσ⟩
  by_cases huσ : u ∈ σ
  · rw [birthRate_eq_zero_of_mem huσ, birthRate_eq_zero_of_mem (Finset.mem_insert_of_mem huσ)]
  · have hu_ins : u ∉ insert v σ := by simp [huσ, huv]
    have hv_ins : v ∉ insert u σ := by simp [hvσ, huv.symm]
    by_cases hins_u : insert u σ ∈ condFamily X v
    · have hvu_mem : insert v (insert u σ) ∈ X :=
        ((mem_condFamily_iff X v (insert u σ)).mp hins_u).2.2
      simp only [birthRate_def, huσ, hu_ins, not_false_eq_true, hins_u, true_and, ↓reduceIte,
        condMeasure_apply, hσ, Finset.insert_comm u v σ, hvu_mem]
      field_simp [hZ.ne']
    · have hins_uv : insert u (insert v σ) ∉ X := by
        intro hmem; have hmem' : insert v (insert u σ) ∈ X := by rwa [Finset.insert_comm v u σ]
        exact hins_u ((mem_condFamily_iff X v (insert u σ)).mpr
          ⟨hX (Finset.subset_insert v _) hmem', hv_ins, hmem'⟩)
      rw [birthRate_eq_zero_of_not_mem_insert hins_u, birthRate_eq_zero_of_not_mem_insert hins_uv]

/-- On $\sigma \in \mathcal{X}^{(v)}$, the Glauber generator of $\mu^{(v)}$ coincides with
$L^{(v)}$. -/
theorem glauberGen_condMeasure_eq_condGen [Fintype V] {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) {v : V} {σ : Finset V}
    (hσ : σ ∈ condFamily X v) (h : Finset V → ℝ) :
    glauberGen (condFamily X v) (condMeasure X μ v) h σ = condGen X μ v h σ := by
  rw [glauberGen_apply, ← Finset.add_sum_erase Finset.univ
    (fun u ↦ birthRate (condFamily X v) (condMeasure X μ v) u σ * diffPlus u h σ +
      diffMinus u h σ) (Finset.mem_univ v)]
  have hvσ : v ∉ σ := ((mem_condFamily_iff X v σ).mp hσ).2.1
  have hins_v : insert v σ ∉ condFamily X v := fun hmem ↦
    ((mem_condFamily_iff X v (insert v σ)).mp hmem).2.1 (Finset.mem_insert_self v σ)
  rw [birthRate_eq_zero_of_not_mem_insert hins_v, zero_mul, diffMinus_eq_zero_of_notMem hvσ,
    add_zero, zero_add, condGen_apply]
  exact sum_congr rfl fun u hu ↦ by
    rw [birthRate_condMeasure hX hμ (Finset.ne_of_mem_erase hu) hσ]

/-- Commutator identity: for $v \notin \sigma$,
$(D_v^+ L f)(\sigma) = L^{(v)}(D_v^+ f)(\sigma) - (D_v^+ f)(\sigma) +
\sum_{u \in V} (D_v^+ r_u)(\sigma)\,(D_u^+ f)(\sigma)$. -/
theorem diffPlus_glauberGen [Fintype V] (X : Finset (Finset V)) (μ : Finset V → ℝ) (v : V)
    (f : Finset V → ℝ) {σ : Finset V} (hv : v ∉ σ) :
    diffPlus v (glauberGen X μ f) σ =
      condGen X μ v (diffPlus v f) σ - diffPlus v f σ +
        ∑ u : V, diffPlus v (birthRate X μ u) σ * diffPlus u f σ := by
  have hexp : diffPlus v (glauberGen X μ f) σ =
      ∑ u : V, (diffPlus v (fun τ ↦ birthRate X μ u τ * diffPlus u f τ) σ +
        diffPlus v (diffMinus u f) σ) := by
    simp only [diffPlus_apply, glauberGen_apply, ← sum_sub_distrib]
    exact sum_congr rfl fun u _ ↦ by ring
  rw [hexp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
    ← Finset.add_sum_erase Finset.univ
      (fun u ↦ diffPlus v (birthRate X μ u) σ * diffPlus u f σ) (Finset.mem_univ v)]
  have hv_term :
      diffPlus v (fun τ ↦ birthRate X μ v τ * diffPlus v f τ) σ +
        diffPlus v (diffMinus v f) σ =
        diffPlus v (birthRate X μ v) σ * diffPlus v f σ - diffPlus v f σ := by
    rw [diffPlus_mul, birthRate_eq_zero_of_mem (Finset.mem_insert_self v σ), zero_mul, add_zero,
      diffPlus_diffMinus_self hv]; ring
  have hu_term : ∀ u ∈ Finset.univ.erase v,
      diffPlus v (fun τ ↦ birthRate X μ u τ * diffPlus u f τ) σ +
        diffPlus v (diffMinus u f) σ =
        (birthRate X μ u (insert v σ) * diffPlus u (diffPlus v f) σ +
          diffMinus u (diffPlus v f) σ) +
          diffPlus v (birthRate X μ u) σ * diffPlus u f σ := fun u hu ↦ by
    rw [diffPlus_mul, diffPlus_diffPlus_comm u v f σ,
      diffPlus_diffMinus_comm (Finset.ne_of_mem_erase hu) f σ]; ring
  rw [hv_term, Finset.sum_congr rfl hu_term, Finset.sum_add_distrib, ← condGen_apply]; ring

end ConditionedFamily

/-! ### 5. Bochner-type inequality -/

section Bochner

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Bochner-type lower bound on $\langle L f, L f \rangle_\mu$:
$\langle L f, L f \rangle_\mu \ge -\langle f, L f \rangle_\mu - \mathbb{E}_\mu\!\left[\sum_{u,v}
r_v(\sigma)\,(D_v^+ r_u)(\sigma)\,(D_v^+ f)(\sigma)\,(D_u^+ f)(\sigma)\right]$. -/
theorem innerMu_glauberGen_self_ge {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) (f : Finset V → ℝ) :
    innerMu X μ (glauberGen X μ f) (glauberGen X μ f) ≥
      -innerMu X μ f (glauberGen X μ f) -
        expectMu X μ (fun σ ↦ ∑ u : V, ∑ v : V,
          birthRate X μ v σ * diffPlus v (birthRate X μ u) σ *
            diffPlus v f σ * diffPlus u f σ) := by
  have h1 : innerMu X μ (glauberGen X μ f) (glauberGen X μ f) =
      -innerMu X μ f (-glauberGen X μ (glauberGen X μ f)) := by
    rw [← glauberGen_selfAdjoint hX hμ f (glauberGen X μ f), innerMu_neg_right, neg_neg]
  rw [h1, innerMu_neg_glauberGen hX hμ f (glauberGen X μ f)]
  have hterm_cond : ∀ v : V,
      0 ≤ -expectMu X μ (fun σ ↦
        birthRate X μ v σ * diffPlus v f σ * condGen X μ v (diffPlus v f) σ) := by
    intro v
    by_cases hne : (condFamily X v).Nonempty
    · have heq : -expectMu X μ (fun σ ↦
          birthRate X μ v σ * diffPlus v f σ * condGen X μ v (diffPlus v f) σ) =
          condWeight X μ v *
            innerMu (condFamily X v) (condMeasure X μ v) (diffPlus v f)
              (-glauberGen (condFamily X v) (condMeasure X μ v) (diffPlus v f)) := by
        rw [expectMu_def, innerMu_neg_right, innerMu_def, mul_neg, Finset.mul_sum]
        have hsplitX : ∑ σ ∈ X, μ σ * (birthRate X μ v σ * diffPlus v f σ *
              condGen X μ v (diffPlus v f) σ) =
            ∑ σ ∈ condFamily X v, μ σ * (birthRate X μ v σ * diffPlus v f σ *
              condGen X μ v (diffPlus v f) σ) := by
          rw [← Finset.sum_filter_add_sum_filter_not X (fun σ ↦ v ∉ σ ∧ insert v σ ∈ X)]
          have hz : ∑ σ ∈ X.filter (fun σ ↦ ¬(v ∉ σ ∧ insert v σ ∈ X)),
              μ σ * (birthRate X μ v σ * diffPlus v f σ * condGen X μ v (diffPlus v f) σ) = 0 :=
            sum_eq_zero fun σ hσ ↦ by
              by_cases hv : v ∈ σ
              · simp [birthRate_eq_zero_of_mem hv]
              · simp [birthRate_eq_zero_of_not_mem_insert fun h2 ↦
                  (Finset.mem_filter.mp hσ).2 ⟨hv, h2⟩]
          rw [hz, add_zero, condFamily_def]
        rw [hsplitX]; congr 1; refine sum_congr rfl fun σ hσ ↦ ?_
        have hvσ : v ∉ σ := ((mem_condFamily_iff X v σ).mp hσ).2.1
        simp only [← mul_assoc, mul_birthRate_eq hX hμ v σ, hvσ, not_false_eq_true, ↓reduceIte,
          glauberGen_condMeasure_eq_condGen hX hμ hσ (diffPlus v f), condMeasure_apply, hσ]
        field_simp [(condWeight_pos hμ hne).ne']
      rw [heq]; exact mul_nonneg (condWeight_nonneg hμ v)
        (innerMu_neg_glauberGen_self_nonneg (isDownwardClosed_condFamily hX v)
          (isFullSupportOn_condMeasure hμ hne) (diffPlus v f))
    · have hempty : condFamily X v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hzero : expectMu X μ (fun σ ↦
          birthRate X μ v σ * diffPlus v f σ * condGen X μ v (diffPlus v f) σ) = 0 :=
        sum_eq_zero fun σ hσ ↦ by
          by_cases hv : v ∈ σ
          · simp [birthRate_eq_zero_of_mem hv]
          · have hins : insert v σ ∉ X := fun hmem ↦ by
              have hcf : σ ∈ condFamily X v := (mem_condFamily_iff X v σ).mpr ⟨hσ, hv, hmem⟩
              rw [hempty] at hcf; exact Finset.notMem_empty σ hcf
            simp [birthRate_eq_zero_of_not_mem_insert hins]
      rw [hzero, neg_zero]
  have hsum_comm :
      -(∑ v : V, expectMu X μ (fun σ ↦
          birthRate X μ v σ * diffPlus v f σ * diffPlus v (glauberGen X μ f) σ)) =
        (-innerMu X μ f (glauberGen X μ f) -
          expectMu X μ (fun σ ↦ ∑ u : V, ∑ v : V,
            birthRate X μ v σ * diffPlus v (birthRate X μ u) σ *
              diffPlus v f σ * diffPlus u f σ)) +
          ∑ v : V, -expectMu X μ (fun σ ↦
            birthRate X μ v σ * diffPlus v f σ * condGen X μ v (diffPlus v f) σ) := by
    have hsplit_v : ∀ v : V,
        -expectMu X μ (fun σ ↦
            birthRate X μ v σ * diffPlus v f σ * diffPlus v (glauberGen X μ f) σ) =
          expectMu X μ (fun σ ↦ birthRate X μ v σ * diffPlus v f σ * diffPlus v f σ) -
            expectMu X μ (fun σ ↦
              ∑ u : V, birthRate X μ v σ * diffPlus v (birthRate X μ u) σ *
                diffPlus v f σ * diffPlus u f σ) +
            (-expectMu X μ (fun σ ↦
              birthRate X μ v σ * diffPlus v f σ * condGen X μ v (diffPlus v f) σ)) := by
      intro v
      simp only [expectMu_def, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine sum_congr rfl fun σ _ ↦ ?_
      by_cases hv : v ∈ σ
      · simp [birthRate_eq_zero_of_mem hv]
      · rw [diffPlus_glauberGen X μ v f hv]
        have hsum_u : μ σ * (birthRate X μ v σ * diffPlus v f σ *
              ∑ x : V, diffPlus v (birthRate X μ x) σ * diffPlus x f σ) =
            ∑ x : V, μ σ * (birthRate X μ v σ * diffPlus v (birthRate X μ x) σ *
              diffPlus v f σ * diffPlus x f σ) := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact sum_congr rfl fun x _ ↦ by ring
        have h1 : μ σ * (birthRate X μ v σ * diffPlus v f σ *
              (condGen X μ v (diffPlus v f) σ - diffPlus v f σ +
                ∑ u : V, diffPlus v (birthRate X μ u) σ * diffPlus u f σ)) =
            μ σ * (birthRate X μ v σ * diffPlus v f σ * condGen X μ v (diffPlus v f) σ) -
              μ σ * (birthRate X μ v σ * diffPlus v f σ * diffPlus v f σ) +
              μ σ * (birthRate X μ v σ * diffPlus v f σ *
                ∑ u : V, diffPlus v (birthRate X μ u) σ * diffPlus u f σ) := by ring
        rw [h1, hsum_u]
        have hm2 : ∑ u : V, μ σ * (birthRate X μ v σ * diffPlus v (birthRate X μ u) σ *
              diffPlus v f σ * diffPlus u f σ) =
            μ σ * ∑ u : V, birthRate X μ v σ * diffPlus v (birthRate X μ u) σ *
              diffPlus v f σ * diffPlus u f σ := by rw [Finset.mul_sum]
        rw [hm2]; ring
    have hsplit_sum : -(∑ v : V, expectMu X μ (fun σ ↦
          birthRate X μ v σ * diffPlus v f σ * diffPlus v (glauberGen X μ f) σ)) =
        ∑ v : V, (expectMu X μ (fun σ ↦ birthRate X μ v σ * diffPlus v f σ * diffPlus v f σ) -
          expectMu X μ (fun σ ↦ ∑ u : V, birthRate X μ v σ * diffPlus v (birthRate X μ u) σ *
            diffPlus v f σ * diffPlus u f σ) + (-expectMu X μ (fun σ ↦
            birthRate X μ v σ * diffPlus v f σ * condGen X μ v (diffPlus v f) σ))) := by
      rw [← Finset.sum_neg_distrib]; exact sum_congr rfl fun v _ ↦ hsplit_v v
    rw [hsplit_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hibp :
        ∑ v : V, expectMu X μ (fun σ ↦ birthRate X μ v σ * diffPlus v f σ * diffPlus v f σ) =
          -innerMu X μ f (glauberGen X μ f) := by
      rw [← innerMu_neg_glauberGen hX hμ f f, innerMu_neg_right]
    have hinter : ∑ v : V, expectMu X μ (fun σ ↦
          ∑ u : V, birthRate X μ v σ * diffPlus v (birthRate X μ u) σ *
            diffPlus v f σ * diffPlus u f σ) =
        expectMu X μ (fun σ ↦ ∑ u : V, ∑ v : V,
          birthRate X μ v σ * diffPlus v (birthRate X μ u) σ *
            diffPlus v f σ * diffPlus u f σ) := by
      simp only [expectMu_def, Finset.mul_sum]; rw [Finset.sum_comm]
      exact sum_congr rfl fun σ _ ↦ Finset.sum_comm
    rw [hibp, hinter]
  rw [hsum_comm]; exact le_add_of_nonneg_right (sum_nonneg fun v _ ↦ hterm_cond v)

end Bochner

/-! ### 6. Curvature matrix and spectral-gap criterion -/

section CurvatureMatrixDef

variable {V : Type*} [DecidableEq V]

/-- Local curvature matrix $M_\sigma(u, v) = (1 - \delta)\,r_v(\sigma)\,\mathbf{1}_{u = v} -
r_v(\sigma)\,(D_v^+ r_u)(\sigma)$ at configuration $\sigma$. -/
noncomputable def curvatureMatrix (X : Finset (Finset V)) (μ : Finset V → ℝ) (δ : ℝ)
    (σ : Finset V) : Matrix V V ℝ :=
  Matrix.of fun u v ↦
    (1 - δ) * birthRate X μ v σ * (if u = v then 1 else 0) -
      birthRate X μ v σ * diffPlus v (birthRate X μ u) σ
lemma curvatureMatrix_def (X : Finset (Finset V)) (μ : Finset V → ℝ) (δ : ℝ) (σ : Finset V) :
    curvatureMatrix X μ δ σ = Matrix.of fun u v ↦
      (1 - δ) * birthRate X μ v σ * (if u = v then 1 else 0) -
        birthRate X μ v σ * diffPlus v (birthRate X μ u) σ := rfl
@[simp, grind =] lemma curvatureMatrix_apply (X : Finset (Finset V)) (μ : Finset V → ℝ) (δ : ℝ)
    (σ : Finset V) (u v : V) :
    curvatureMatrix X μ δ σ u v =
      (1 - δ) * birthRate X μ v σ * (if u = v then 1 else 0) -
        birthRate X μ v σ * diffPlus v (birthRate X μ u) σ := rfl

private lemma birthRate_mul_birthRate_insert_symm {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) {σ : Finset V} (u v : V) :
    birthRate X μ v σ * birthRate X μ u (insert v σ) =
      birthRate X μ u σ * birthRate X μ v (insert u σ) := by
  by_cases huv : u = v
  · subst huv; rfl
  · by_cases hv : v ∉ σ ∧ insert v σ ∈ X
    · by_cases hu : u ∉ σ ∧ insert u σ ∈ X
      · have hu_ins : u ∉ insert v σ := by simp [hu.1, huv]
        have hv_ins : v ∉ insert u σ := by simp [hv.1, Ne.symm huv]
        by_cases hvu_mem : insert v (insert u σ) ∈ X
        · simp only [birthRate_def, hv, hu, hu_ins, hv_ins, hvu_mem, not_false_eq_true,
            and_self, ↓reduceIte, Finset.insert_comm u v σ]
          field_simp [(hμ.pos hv.2).ne', (hμ.pos hu.2).ne']
        · have huv_mem : insert u (insert v σ) ∉ X := by rwa [Finset.insert_comm u v σ]
          rw [birthRate_eq_zero_of_not_mem_insert huv_mem,
            birthRate_eq_zero_of_not_mem_insert hvu_mem, mul_zero, mul_zero]
      · have hleft : birthRate X μ u (insert v σ) = 0 := by
          by_cases hu1 : u ∈ σ
          · exact birthRate_eq_zero_of_mem (Finset.mem_insert_of_mem hu1)
          · exact birthRate_eq_zero_of_not_mem_insert fun hmem ↦
              hu ⟨hu1, hX (Finset.insert_subset_insert u (Finset.subset_insert v σ)) hmem⟩
        have hright : birthRate X μ u σ = 0 := by
          by_cases hu1 : u ∈ σ
          · exact birthRate_eq_zero_of_mem hu1
          · exact birthRate_eq_zero_of_not_mem_insert fun h2 ↦ hu ⟨hu1, h2⟩
        rw [hleft, hright, mul_zero, zero_mul]
    · have hleft : birthRate X μ v σ = 0 := by
        by_cases hv1 : v ∈ σ
        · exact birthRate_eq_zero_of_mem hv1
        · exact birthRate_eq_zero_of_not_mem_insert fun h2 ↦ hv ⟨hv1, h2⟩
      have hright : birthRate X μ v (insert u σ) = 0 := by
        by_cases hv1 : v ∈ σ
        · exact birthRate_eq_zero_of_mem (Finset.mem_insert_of_mem hv1)
        · exact birthRate_eq_zero_of_not_mem_insert fun hmem ↦
            hv ⟨hv1, hX (Finset.insert_subset_insert v (Finset.subset_insert u σ)) hmem⟩
      rw [hleft, hright, zero_mul, mul_zero]

/-- For every configuration $\sigma$, the local curvature matrix $M_\sigma$ is symmetric
(`IsHermitian`). -/
theorem isHermitian_curvatureMatrix {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) (δ : ℝ) (σ : Finset V) :
    (curvatureMatrix X μ δ σ).IsHermitian := by
  ext u v; simp only [Matrix.conjTranspose_apply, star_trivial, curvatureMatrix_apply,
    diffPlus_apply]
  by_cases huv : u = v
  · subst huv; rfl
  · simp only [huv, Ne.symm huv, ↓reduceIte, mul_zero, zero_sub, neg_inj]
    rw [mul_sub, mul_sub, birthRate_mul_birthRate_insert_symm hX hμ u v,
      mul_comm (birthRate X μ u σ) (birthRate X μ v σ)]
end CurvatureMatrixDef

section CurvatureCriterion
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Integrated Bochner curvature inequality: if $M_\sigma$ is positive semidefinite for every
$\sigma \in \mathcal{X}$, then $\langle L f, L f \rangle_\mu + \delta\,\langle f, L f \rangle_\mu
\ge 0$ for all $f$. -/
theorem bochner_curvature_ineq {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) {δ : ℝ}
    (hpos : ∀ σ ∈ X, (curvatureMatrix X μ δ σ).PosSemidef) (f : Finset V → ℝ) :
    0 ≤ innerMu X μ (glauberGen X μ f) (glauberGen X μ f) +
      δ * innerMu X μ f (glauberGen X μ f) := by
  have hboch := innerMu_glauberGen_self_ge hX hμ f
  have hquad : expectMu X μ (fun σ ↦ star (fun u ↦ diffPlus u f σ) ⬝ᵥ
        (curvatureMatrix X μ δ σ *ᵥ (fun u ↦ diffPlus u f σ))) =
      (1 - δ) * innerMu X μ f (-glauberGen X μ f) -
        expectMu X μ (fun σ ↦ ∑ u : V, ∑ v : V, birthRate X μ v σ *
          diffPlus v (birthRate X μ u) σ * diffPlus v f σ * diffPlus u f σ) := by
    rw [innerMu_neg_glauberGen hX hμ f f]
    have hswap : (1 - δ) * ∑ v : V, expectMu X μ (fun σ ↦
          birthRate X μ v σ * diffPlus v f σ * diffPlus v f σ) =
        expectMu X μ (fun σ ↦ ∑ v : V, (1 - δ) * birthRate X μ v σ *
          (diffPlus v f σ * diffPlus v f σ)) := by
      simp only [expectMu_def, Finset.mul_sum]; rw [Finset.sum_comm]
      exact sum_congr rfl fun σ _ ↦ sum_congr rfl fun v _ ↦ by ring
    rw [hswap, expectMu_def, expectMu_def, expectMu_def, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun σ _ ↦ ?_
    have hpt : star (fun u ↦ diffPlus u f σ) ⬝ᵥ
          (curvatureMatrix X μ δ σ *ᵥ (fun u ↦ diffPlus u f σ)) =
        (∑ v : V, (1 - δ) * birthRate X μ v σ * (diffPlus v f σ * diffPlus v f σ)) -
          ∑ u : V, ∑ v : V, birthRate X μ v σ * diffPlus v (birthRate X μ u) σ *
            diffPlus v f σ * diffPlus u f σ := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, curvatureMatrix_apply, Pi.star_apply]
      have hterm (u v : V) :
          diffPlus u f σ * (((1 - δ) * birthRate X μ v σ * (if u = v then 1 else 0) -
              birthRate X μ v σ * diffPlus v (birthRate X μ u) σ) * diffPlus v f σ) =
            ((1 - δ) * birthRate X μ v σ * (diffPlus v f σ * diffPlus v f σ) *
              (if u = v then 1 else 0)) -
              birthRate X μ v σ * diffPlus v (birthRate X μ u) σ *
                diffPlus v f σ * diffPlus u f σ := by
        by_cases huv : u = v <;> simp [huv] <;> ring
      simp_rw [Finset.mul_sum, hterm, Finset.sum_sub_distrib]; congr 1; rw [Finset.sum_comm]
      refine sum_congr rfl fun v _ ↦ ?_
      have hdiag (u : V) : (1 - δ) * birthRate X μ v σ * (diffPlus v f σ * diffPlus v f σ) *
            (if u = v then (1 : ℝ) else 0) =
          if u = v then (1 - δ) * birthRate X μ v σ * (diffPlus v f σ * diffPlus v f σ) else 0 := by
        by_cases huv : u = v <;> simp [huv]
      simp_rw [hdiag, Finset.sum_ite_eq', Finset.mem_univ]; rfl
    rw [hpt, mul_sub]
  have hquad_nonneg : 0 ≤ expectMu X μ (fun σ ↦ star (fun u ↦ diffPlus u f σ) ⬝ᵥ
      (curvatureMatrix X μ δ σ *ᵥ (fun u ↦ diffPlus u f σ))) :=
    expectMu_nonneg (fun σ _ ↦ hμ.nonneg σ) fun σ hσ ↦
      (hpos σ hσ).dotProduct_mulVec_nonneg (fun u ↦ diffPlus u f σ)
  rw [hquad] at hquad_nonneg
  have hid : (1 - δ) * innerMu X μ f (-glauberGen X μ f) =
      -innerMu X μ f (glauberGen X μ f) + δ * innerMu X μ f (glauberGen X μ f) := by
    rw [innerMu_neg_right]; ring
  linarith

/-- Poincaré inequality deduced from positive semidefiniteness of every local curvature matrix
$M_\sigma$. -/
theorem poincare_of_posSemidef {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) {δ : ℝ}
    (hpos : ∀ σ ∈ X, (curvatureMatrix X μ δ σ).PosSemidef) (f : Finset V → ℝ) :
    δ * varMu X μ f ≤ innerMu X μ f (-glauberGen X μ f) := by
  refine poincare_of_forall_bochner hX hμ (fun g ↦ ?_) f
  have h := bochner_curvature_ineq hX hμ hpos g; rw [innerMu_neg_right]; linarith

/-- Local curvature criterion for the Glauber spectral gap: for any $\delta \in \mathbb{R}$, if
$M_\sigma(\delta)$ is positive semidefinite for every $\sigma \in \mathcal{X}$, then
$\gamma(L) \ge \delta$. -/
theorem le_glauberSpectralGap_of_posSemidef {X : Finset (Finset V)} {μ : Finset V → ℝ} {δ : ℝ}
    (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) [Nontrivial ↥X]
    (hpos : ∀ σ ∈ X, (curvatureMatrix X μ δ σ).PosSemidef) :
    δ ≤ glauberSpectralGap X μ := by
  refine le_glauberSpectralGap_of_forall_bochner hX hμ fun f ↦ ?_
  have h := bochner_curvature_ineq hX hμ hpos f; rw [innerMu_neg_right]; linarith
end CurvatureCriterion

/-! ### 7. Concrete non-vacuity witness -/

section NonVacuity
/-- Uniform measure on the power set of `Fin 2`: a concrete non-degenerate configuration family
satisfying downward closure, full support, `[Nontrivial ↥X]`, and positive semidefiniteness of
every curvature matrix for $\delta = 1/2$. -/
lemma finTwoUniform_nonvacuity :
    let X : Finset (Finset (Fin 2)) := Finset.univ
    let μ : Finset (Fin 2) → ℝ := fun _ ↦ (1 / 4 : ℝ)
    let δ : ℝ := (1 / 2 : ℝ)
    0 < δ ∧ δ < 1 ∧ X.Nonempty ∧ IsDownwardClosed X ∧ IsFullSupportOn X μ ∧
      Nontrivial ↥X ∧ (∀ σ ∈ X, (curvatureMatrix X μ δ σ).PosSemidef) ∧
      δ ≤ glauberSpectralGap X μ := by
  intro X μ δ; have hne : X.Nonempty := ⟨∅, Finset.mem_univ _⟩
  have hX : IsDownwardClosed X := fun _ _ _ _ ↦ Finset.mem_univ _
  have hμ : IsFullSupportOn X μ := by
    refine ⟨fun _ _ ↦ by norm_num, fun σ hσ ↦ False.elim (hσ (Finset.mem_univ σ)), ?_⟩
    have hcard : X.card = 4 := by decide
    simp [μ, hcard]
  have hnt : Nontrivial ↥X :=
    ⟨⟨⟨∅, Finset.mem_univ _⟩, ⟨{0}, Finset.mem_univ _⟩,
      fun h ↦ absurd (congrArg Subtype.val h) (by decide)⟩⟩
  have hpos : ∀ σ ∈ X, (curvatureMatrix X μ δ σ).PosSemidef := by
    intro σ hσ; refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_curvatureMatrix hX hμ δ σ) fun x ↦ ?_
    have hdiag : ∀ u v : Fin 2, curvatureMatrix X μ δ σ u v =
        if u = v then (if u ∈ σ then (0 : ℝ) else 3 / 2) else 0 := by
      intro u v; by_cases huv : u = v
      · subst huv; by_cases hu : u ∈ σ
        · simp [curvatureMatrix_apply, birthRate_eq_zero_of_mem hu, hu]
        · simp only [curvatureMatrix_apply, ↓reduceIte, mul_one, hu, diffPlus_apply,
            birthRate_eq_zero_of_mem (Finset.mem_insert_self u σ), zero_sub, mul_neg,
            sub_neg_eq_add]
          dsimp only [X, μ, δ]; simp [birthRate_def, hu]; norm_num
      · by_cases hv : v ∈ σ
        · simp [curvatureMatrix_apply, huv, birthRate_eq_zero_of_mem hv]
        · have hbr : birthRate X μ u (insert v σ) = birthRate X μ u σ := by
            by_cases hu : u ∈ σ
            · rw [birthRate_eq_zero_of_mem (Finset.mem_insert_of_mem hu),
                birthRate_eq_zero_of_mem hu]
            · have hu' : u ∉ insert v σ := by simp [hu, huv]
              dsimp only [X, μ]; simp [birthRate_def, hu, hu']
          simp [curvatureMatrix_apply, huv, diffPlus_apply, hbr]
    have hsum : star x ⬝ᵥ (curvatureMatrix X μ δ σ *ᵥ x) =
        ∑ u : Fin 2, (if u ∈ σ then (0 : ℝ) else 3 / 2) * (x u * x u) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Pi.star_apply, hdiag]
      refine sum_congr rfl fun u _ ↦ ?_
      have hterm (v : Fin 2) : (if u = v then if u ∈ σ then (0 : ℝ) else 3 / 2 else 0) * x v =
          if v = u then (if u ∈ σ then (0 : ℝ) else 3 / 2) * x u else 0 := by
        by_cases hvu : v = u
        · subst hvu; simp
        · simp [hvu, Ne.symm hvu]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [hsum]
    exact sum_nonneg fun u _ ↦ mul_nonneg (by split_ifs <;> norm_num) (mul_self_nonneg _)
  exact ⟨by norm_num, by norm_num, hne, hX, hμ, hnt, hpos,
    le_glauberSpectralGap_of_posSemidef hX hμ hpos⟩
end NonVacuity

end Papers.arxiv_2606_27545
