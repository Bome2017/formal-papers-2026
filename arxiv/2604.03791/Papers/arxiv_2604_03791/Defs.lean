module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoki Sadatoshi, Antonis
   Papachristodoulou, Yutaka Hori, "Acceleration of Moment Bound Optimization for Stochastic
   Chemical Reactions Using Reaction-wise Sparsity of Moment Equations", arXiv:2604.03791,
   https://arxiv.org/abs/2604.03791. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PosSemidefCompletion
public import PaperLib.Optimization.SumOfSquares.FlatTruncation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Stochastic Chemical Reaction Networks and Moment-Bounding SDPs

This module formalizes the foundational objects of Sadatoshi, Papachristodoulou, and Hori
(`arXiv:2604.03791`, Section 2):

- Elementary mass-action reaction types, stoichiometric vectors, reactant index sets
  $\mathcal{K}_i$, stoichiometric supports $\mathcal{S}_i$, and propensity polynomials
  $w_i(\bm{x}) \in \mathbb{R}[\bm{x}]$ (Table I).
- The polynomial generator $\{(\bm{x} + \bm{s}_i)^{\bm{\alpha}} - \bm{x}^{\bm{\alpha}}\}
  w_i(\bm{x})$ of the $i$-th reaction's contribution to the moment equations (Eq. 1).
- Stationary Markov processes on $\mathbb{N}_0^\sigma$ satisfying Assumption 1, together with
  their induced moment linear functional
  $\mathcal{L}^* : \mathbb{R}[\bm{x}] \to_{\mathbb{R}} \mathbb{R}$ and stationary moment vector
  $\bm{m}^*$.
- The baseline semidefinite programming feasibility conditions (Eqs. 2–7, Theorem 1) expressed
  via `Optimization.SumOfSquares.momentMatrix` and `Optimization.SumOfSquares.localizingMatrix`.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory MvPolynomial Optimization.SumOfSquares

namespace Papers.arxiv_2604_03791

/-! ### 1. Elementary mass-action reactions and propensity polynomials (Table I) -/

/-- Classification of elementary mass-action chemical reactions in Table I of `arXiv:2604.03791`:
- `zerothOrder`: $\emptyset \to \text{Products}$, propensity $w_i(\bm{x}) = \theta_i$;
- `unimolecular j`: $X_j \to \text{Products}$, propensity $w_i(\bm{x}) = \theta_i x_j$;
- `homoBimolecular j`: $2 X_j \to \text{Products}$,
  propensity $w_i(\bm{x}) = \theta_i x_j(x_j - 1)/2$;
- `heteroBimolecular j k hjk`: $X_j + X_k \to \text{Products}$ ($j \neq k$), propensity
  $w_i(\bm{x}) = \theta_i x_j x_k$. -/
inductive ElementaryReactionType (σ : Type*) : Type _
  | zerothOrder : ElementaryReactionType σ
  | unimolecular (j : σ) : ElementaryReactionType σ
  | homoBimolecular (j : σ) : ElementaryReactionType σ
  | heteroBimolecular (j k : σ) (hjk : j ≠ k) : ElementaryReactionType σ
  deriving DecidableEq

/-- A single elementary mass-action chemical reaction on species indexed by `σ`, carrying its
reaction type, rate constant $\theta_i \in \mathbb{R}$, and stoichiometric vector
$\bm{s}_i \in \mathbb{Z}^\sigma$. -/
structure ElementaryReaction (σ : Type*) : Type _ where
  /-- Elementary mass-action reaction type from Table I. -/
  kind : ElementaryReactionType σ
  /-- Reaction rate constant $\theta_i$. -/
  rate : ℝ
  /-- Stoichiometric change vector $\bm{s}_i \in \mathbb{Z}^\sigma$. -/
  stoich : σ → ℤ

/-- A stochastic chemical reaction network with reactions indexed by `ι` and molecular species
indexed by `σ`. -/
structure ReactionNetwork (ι σ : Type*) : Type _ where
  /-- Family of elementary reactions $\{\mathcal{R}_i\}_{i \in \iota}$. -/
  reactions : ι → ElementaryReaction σ

namespace ElementaryReaction

variable {σ : Type*}

/-- The mass-action propensity polynomial $w_i(\bm{x}) \in \mathbb{R}[\bm{x}]$ of an elementary
reaction (Table I). -/
noncomputable def propensity (R : ElementaryReaction σ) : MvPolynomial σ ℝ :=
  match R.kind with
  | .zerothOrder => C R.rate
  | .unimolecular j => C R.rate * X j
  | .homoBimolecular j => C (R.rate / 2) * (X j * (X j - 1))
  | .heteroBimolecular j k _ => C R.rate * (X j * X k)

/-- Definitional expansion of `ElementaryReaction.propensity`. -/
lemma propensity_def (R : ElementaryReaction σ) :
    R.propensity =
      match R.kind with
      | .zerothOrder => C R.rate
      | .unimolecular j => C R.rate * X j
      | .homoBimolecular j => C (R.rate / 2) * (X j * (X j - 1))
      | .heteroBimolecular j k _ => C R.rate * (X j * X k) := rfl

@[simp]
lemma propensity_zerothOrder (θ : ℝ) (s : σ → ℤ) :
    ({ kind := .zerothOrder, rate := θ, stoich := s } : ElementaryReaction σ).propensity =
      C θ := rfl

@[simp]
lemma propensity_unimolecular (j : σ) (θ : ℝ) (s : σ → ℤ) :
    ({ kind := .unimolecular j, rate := θ, stoich := s } : ElementaryReaction σ).propensity =
      C θ * X j := rfl

@[simp]
lemma propensity_homoBimolecular (j : σ) (θ : ℝ) (s : σ → ℤ) :
    ({ kind := .homoBimolecular j, rate := θ, stoich := s } : ElementaryReaction σ).propensity =
      C (θ / 2) * (X j * (X j - 1)) := rfl

@[simp]
lemma propensity_heteroBimolecular (j k : σ) (hjk : j ≠ k) (θ : ℝ) (s : σ → ℤ) :
    ({ kind := .heteroBimolecular j k hjk, rate := θ, stoich := s } :
        ElementaryReaction σ).propensity = C θ * (X j * X k) := rfl

/-- Evaluation of `R.propensity` at a state vector `x : σ → ℝ`. -/
theorem eval_propensity (R : ElementaryReaction σ) (x : σ → ℝ) :
    eval x R.propensity =
      match R.kind with
      | .zerothOrder => R.rate
      | .unimolecular j => R.rate * x j
      | .homoBimolecular j => R.rate / 2 * (x j * (x j - 1))
      | .heteroBimolecular j k _ => R.rate * (x j * x k) := by
  cases R with
  | mk kind rate stoich =>
    cases kind <;> simp [propensity]

/-- The set $\mathcal{K}_i$ of reactant species indices involved in reaction `R`. -/
def reactantSet [DecidableEq σ] (R : ElementaryReaction σ) : Finset σ :=
  match R.kind with
  | .zerothOrder => ∅
  | .unimolecular j => {j}
  | .homoBimolecular j => {j}
  | .heteroBimolecular j k _ => {j, k}

@[simp]
lemma reactantSet_zerothOrder [DecidableEq σ] (θ : ℝ) (s : σ → ℤ) :
    ({ kind := .zerothOrder, rate := θ, stoich := s } : ElementaryReaction σ).reactantSet =
      ∅ := rfl

@[simp]
lemma reactantSet_unimolecular [DecidableEq σ] (j : σ) (θ : ℝ) (s : σ → ℤ) :
    ({ kind := .unimolecular j, rate := θ, stoich := s } : ElementaryReaction σ).reactantSet =
      {j} := rfl

@[simp]
lemma reactantSet_homoBimolecular [DecidableEq σ] (j : σ) (θ : ℝ) (s : σ → ℤ) :
    ({ kind := .homoBimolecular j, rate := θ, stoich := s } : ElementaryReaction σ).reactantSet =
      {j} := rfl

@[simp]
lemma reactantSet_heteroBimolecular [DecidableEq σ] (j k : σ) (hjk : j ≠ k) (θ : ℝ) (s : σ → ℤ) :
    ({ kind := .heteroBimolecular j k hjk, rate := θ, stoich := s } :
        ElementaryReaction σ).reactantSet = {j, k} := rfl

/-- The stoichiometric support $\mathcal{S}_i = \{j \in \sigma \mid s_{ij} \neq 0\}$ of species
whose copy numbers change under reaction `R`. -/
def stoichSupport [Fintype σ] (R : ElementaryReaction σ) : Finset σ :=
  Finset.univ.filter fun j ↦ R.stoich j ≠ 0

@[simp]
theorem mem_stoichSupport_iff [Fintype σ] (R : ElementaryReaction σ) (j : σ) :
    j ∈ R.stoichSupport ↔ R.stoich j ≠ 0 := by
  simp [stoichSupport]

/-- The multi-index exponent $\bm{d} \in \mathbb{N}_0^\sigma$ of the highest-degree monomial
$\bm{x}^{\bm{d}}$ appearing in `R.propensity` (Theorem 2, Eq. 9). -/
noncomputable def maxDegreeIndex (R : ElementaryReaction σ) : σ →₀ ℕ :=
  match R.kind with
  | .zerothOrder => 0
  | .unimolecular j => Finsupp.single j 1
  | .homoBimolecular j => Finsupp.single j 2
  | .heteroBimolecular j k _ => Finsupp.single j 1 + Finsupp.single k 1

@[simp]
lemma maxDegreeIndex_zerothOrder (θ : ℝ) (s : σ → ℤ) :
    ({ kind := .zerothOrder, rate := θ, stoich := s } : ElementaryReaction σ).maxDegreeIndex =
      0 := rfl

@[simp]
lemma maxDegreeIndex_unimolecular (j : σ) (θ : ℝ) (s : σ → ℤ) :
    ({ kind := .unimolecular j, rate := θ, stoich := s } : ElementaryReaction σ).maxDegreeIndex =
      Finsupp.single j 1 := rfl

@[simp]
lemma maxDegreeIndex_homoBimolecular (j : σ) (θ : ℝ) (s : σ → ℤ) :
    ({ kind := .homoBimolecular j, rate := θ, stoich := s } : ElementaryReaction σ).maxDegreeIndex =
      Finsupp.single j 2 := rfl

@[simp]
lemma maxDegreeIndex_heteroBimolecular (j k : σ) (hjk : j ≠ k) (θ : ℝ) (s : σ → ℤ) :
    ({ kind := .heteroBimolecular j k hjk, rate := θ, stoich := s } :
        ElementaryReaction σ).maxDegreeIndex = Finsupp.single j 1 + Finsupp.single k 1 := rfl

/-- Positivity of `R.maxDegreeIndex j` characterizes membership in `R.reactantSet`. -/
theorem one_le_maxDegreeIndex_iff_mem_reactantSet [DecidableEq σ]
    (R : ElementaryReaction σ) (l : σ) :
    1 ≤ R.maxDegreeIndex l ↔ l ∈ R.reactantSet := by
  cases R with
  | mk kind rate stoich =>
    cases kind with
    | zerothOrder => simp
    | unimolecular j =>
      rcases eq_or_ne j l with rfl | h
      · simp
      · simp [h.symm]
    | homoBimolecular j =>
      rcases eq_or_ne j l with rfl | h
      · simp
      · simp [h.symm]
    | heteroBimolecular j k hjk =>
      rcases eq_or_ne j l with rfl | hj
      · simp
      · rcases eq_or_ne k l with rfl | hk
        · simp
        · simp [hj.symm, hk.symm]

/-- Outside `R.reactantSet`, `R.maxDegreeIndex` vanishes. -/
theorem maxDegreeIndex_eq_zero_of_not_mem_reactantSet [DecidableEq σ]
    (R : ElementaryReaction σ) {l : σ} (hl : l ∉ R.reactantSet) :
    R.maxDegreeIndex l = 0 := by
  have h := (one_le_maxDegreeIndex_iff_mem_reactantSet R l).not.mpr hl
  omega

/-- The shifted monomial polynomial $(\bm{x} + \bm{s}_i)^{\bm{\alpha}} \in \mathbb{R}[\bm{x}]$. -/
noncomputable def shiftedMonomial (R : ElementaryReaction σ) (α : σ →₀ ℕ) : MvPolynomial σ ℝ :=
  MvPolynomial.aeval (fun j ↦ X j + C (R.stoich j : ℝ)) (monomial α 1)

/-- The moment-equation generator polynomial
$g_{i, \bm{\alpha}}(\bm{x}) := \{(\bm{x} + \bm{s}_i)^{\bm{\alpha}} - \bm{x}^{\bm{\alpha}}\}
w_i(\bm{x})$ appearing in Eq. (1) of `arXiv:2604.03791`. -/
noncomputable def genPoly (R : ElementaryReaction σ) (α : σ →₀ ℕ) : MvPolynomial σ ℝ :=
  (R.shiftedMonomial α - monomial α 1) * R.propensity

/-- Definitional expansion of `ElementaryReaction.genPoly`. -/
lemma genPoly_def (R : ElementaryReaction σ) (α : σ →₀ ℕ) :
    R.genPoly α = (R.shiftedMonomial α - monomial α 1) * R.propensity := rfl

/-- Evaluation of `R.genPoly α` at `x : σ → ℝ` yields
$\{(\bm{x} + \bm{s}_i)^{\bm{\alpha}} - \bm{x}^{\bm{\alpha}}\} w_i(\bm{x})$. -/
theorem eval_genPoly (R : ElementaryReaction σ) (α : σ →₀ ℕ) (x : σ → ℝ) :
    eval x (R.genPoly α) =
      ((∏ j ∈ α.support, (x j + (R.stoich j : ℝ)) ^ α j) -
        (∏ j ∈ α.support, x j ^ α j)) * eval x R.propensity := by
  simp only [genPoly, shiftedMonomial, map_mul, map_sub, eval_monomial, one_mul, aeval_monomial,
    map_one, map_finsuppProd, map_pow, map_add, eval_X, eval_C]
  rfl

end ElementaryReaction

/-! ### 2. Truncation half-degrees, stationary processes (Assumption 1), and baseline SDP -/

/-- Half-degree $\lceil \mu / 2 \rceil = (\mu + 1) / 2$ indexing the moment matrix $M(\bm{m})$
in Eq. (2). -/
def momentHalfDegree (μ : ℕ) : ℕ := (μ + 1) / 2

/-- Half-degree $\lceil (\mu - 1) / 2 \rceil = \mu / 2$ indexing the localizing matrices
$N^{(k)}(\bm{m})$ in Eq. (3). -/
def localizingHalfDegree (μ : ℕ) : ℕ := μ / 2

@[simp]
lemma momentHalfDegree_def (μ : ℕ) : momentHalfDegree μ = (μ + 1) / 2 := rfl

@[simp]
lemma localizingHalfDegree_def (μ : ℕ) : localizingHalfDegree μ = μ / 2 := rfl

theorem two_mul_momentHalfDegree_le (μ : ℕ) : 2 * momentHalfDegree μ ≤ μ + 1 := by
  simp [momentHalfDegree]; omega

theorem one_add_two_mul_localizingHalfDegree_le (μ : ℕ) :
    1 + 2 * localizingHalfDegree μ ≤ μ + 1 := by
  simp [localizingHalfDegree]; omega

theorem localizingHalfDegree_le_momentHalfDegree (μ : ℕ) :
    localizingHalfDegree μ ≤ momentHalfDegree μ := by
  simp [localizingHalfDegree, momentHalfDegree]; omega

/-- Cast a discrete copy-number state `x : σ → ℕ` to a real vector `σ → ℝ`. -/
def stateToReal {σ : Type*} (x : σ → ℕ) : σ → ℝ := fun j ↦ (x j : ℝ)

@[simp]
lemma stateToReal_apply {σ : Type*} (x : σ → ℕ) (j : σ) : stateToReal x j = (x j : ℝ) := rfl

/-- A stationary distribution on $\mathbb{N}_0^\sigma$ for a chemical reaction network
satisfying Assumption 1 of `arXiv:2604.03791`:
1. `prob` is a probability measure on `σ → ℕ` (stationary distribution of the CME);
2. every monomial $\bm{x}^{\bm{\alpha}}$ has finite expectation (`integrable_monomial`);
3. all stationary moment equations $\sum_{i} \mathbb{E}[\{(\bm{x} + \bm{s}_i)^{\bm{\alpha}} -
   \bm{x}^{\bm{\alpha}}\} w_i(\bm{x})] = 0$ hold (`stationary_momentEq`). -/
structure StationaryProcess {ι σ : Type*} [Fintype ι] [MeasurableSpace (σ → ℕ)]
    (N : ReactionNetwork ι σ) where
  /-- Stationary probability measure $\mathbb{P}$ on `σ → ℕ`. -/
  prob : Measure (σ → ℕ)
  /-- $\mathbb{P}$ is a probability measure. -/
  isProb : IsProbabilityMeasure prob
  /-- Every monomial $\bm{x}^{\bm{\alpha}}$ is integrable with respect to $\mathbb{P}$. -/
  integrable_monomial : ∀ α : σ →₀ ℕ,
    Integrable (fun x ↦ eval (stateToReal x) (monomial α 1)) prob
  /-- Stationarity of the moment equations
  (Eq. 1 with $\frac{d}{dt} \mathbb{E}[\bm{x}^{\bm{\alpha}}] = 0$). -/
  stationary_momentEq : ∀ α : σ →₀ ℕ,
    ∑ i : ι, ∫ x, eval (stateToReal x) ((N.reactions i).genPoly α) ∂prob = 0

namespace StationaryProcess

variable {ι σ : Type*} [Fintype ι] [MeasurableSpace (σ → ℕ)]
  {N : ReactionNetwork ι σ} (P : StationaryProcess N)

/-- Every polynomial $p \in \mathbb{R}[\bm{x}]$ is integrable under a stationary process with
finite moments of all orders. -/
theorem integrable_eval (p : MvPolynomial σ ℝ) :
    Integrable (fun x ↦ eval (stateToReal x) p) P.prob := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    have hadd : (fun x ↦ eval (stateToReal x) (p + q)) =
        (fun x ↦ eval (stateToReal x) p) + (fun x ↦ eval (stateToReal x) q) := by
      ext x; simp
    rw [hadd]
    exact hp.add hq
  | monomial α c =>
    have hsmul : (fun x ↦ eval (stateToReal x) (monomial α c)) =
        fun x ↦ c * eval (stateToReal x) (monomial α 1) := by
      ext x; simp [eval_monomial]
    rw [hsmul]
    exact (P.integrable_monomial α).const_mul c

/-- The stationary expectation linear functional
$\mathcal{L}^* : \mathbb{R}[\bm{x}] \to_{\mathbb{R}} \mathbb{R}$ defined by
$\mathcal{L}^*(p) = \mathbb{E}_{\mathbb{P}}[p(\bm{x})]$ (Eq. 4). -/
noncomputable def functional : MvPolynomial σ ℝ →ₗ[ℝ] ℝ where
  toFun p := ∫ x, eval (stateToReal x) p ∂P.prob
  map_add' p q := by
    simp only [map_add]
    exact integral_add (P.integrable_eval p) (P.integrable_eval q)
  map_smul' c p := by
    simp only [Algebra.smul_def, map_mul, algebraMap_eq, eval_C, RingHom.id_apply]
    exact integral_const_mul c _

@[simp]
lemma functional_apply (p : MvPolynomial σ ℝ) :
    P.functional p = ∫ x, eval (stateToReal x) p ∂P.prob := rfl

/-- Normalization $\mathcal{L}^*(1) = 1$. -/
theorem functional_one : P.functional 1 = 1 := by
  have : IsProbabilityMeasure P.prob := P.isProb
  simp [functional]

/-- For every polynomial $p$, $\mathcal{L}^*(p^2) \ge 0$. -/
theorem functional_sq_nonneg (p : MvPolynomial σ ℝ) : 0 ≤ P.functional (p ^ 2) := by
  rw [functional_apply]
  refine integral_nonneg fun x ↦ ?_
  simp only [map_pow]
  exact sq_nonneg _

/-- For every species $k \in \sigma$ and polynomial $p$, $\mathcal{L}^*(x_k p^2) \ge 0$ because
$x_k \in \mathbb{N}_0$ satisfies $x_k \ge 0$ everywhere on the support. -/
theorem functional_X_mul_sq_nonneg (k : σ) (p : MvPolynomial σ ℝ) :
    0 ≤ P.functional (X k * p ^ 2) := by
  rw [functional_apply]
  refine integral_nonneg fun x ↦ ?_
  simp only [map_mul, map_pow, eval_X, stateToReal_apply]
  exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- The stationary moment vector $\bm{m}^*$ up to degree $\mu + 1$ defined by
$(\bm{m}^*)_{\bm{\alpha}} = \mathcal{L}^*(\bm{x}^{\bm{\alpha}})$ (Eq. 4). -/
noncomputable def momentVector (μ : ℕ) : BoundedDegreeIndex σ (μ + 1) → ℝ :=
  fun α ↦ P.functional (monomial α.1 1)

@[simp]
lemma momentVector_apply (μ : ℕ) (α : BoundedDegreeIndex σ (μ + 1)) :
    P.momentVector μ α = P.functional (monomial α.1 1) := rfl

end StationaryProcess

/-! ### 3. Baseline SDP feasibility (Theorem 1, Eqs. 2–7) -/

/-- A linear functional $\mathcal{L} : \mathbb{R}[\bm{x}] \to_{\mathbb{R}} \mathbb{R}$ is feasible
for the baseline moment-bounding SDP of truncation order $\mu$ (Theorem 1, Eqs. 2–7) if:
1. $\mathcal{L}(1) = 1$ (probability normalization);
2. $\sum_{i \in \iota} \mathcal{L}(g_{i, \bm{\alpha}}) = 0$ for all $|\bm{\alpha}| \le \mu$
   (truncated stationary moment equations, Eq. 5);
3. $M(\mathcal{L}) := \text{momentMatrix}(\lceil \mu/2 \rceil, \mathcal{L}) \succeq O$ (Eqs. 2, 6);
4. $N^{(k)}(\mathcal{L}) := \text{localizingMatrix}(\lceil (\mu-1)/2 \rceil, x_k, \mathcal{L})
   \succeq O$ for every species $k \in \sigma$ (Eqs. 3, 7). -/
def IsOriginalFeasible {ι σ : Type*} [Fintype ι]
    (N : ReactionNetwork ι σ) (μ : ℕ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) : Prop :=
  L 1 = 1 ∧
  (∀ α : BoundedDegreeIndex σ μ, ∑ i : ι, L ((N.reactions i).genPoly α.1) = 0) ∧
  (momentMatrix (momentHalfDegree μ) L).PosSemidef ∧
  (∀ k : σ, (localizingMatrix (localizingHalfDegree μ) (X k) L).PosSemidef)

/-- Definitional expansion of `IsOriginalFeasible`. -/
lemma isOriginalFeasible_def {ι σ : Type*} [Fintype ι]
    (N : ReactionNetwork ι σ) (μ : ℕ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    IsOriginalFeasible N μ L =
      (L 1 = 1 ∧
      (∀ α : BoundedDegreeIndex σ μ, ∑ i : ι, L ((N.reactions i).genPoly α.1) = 0) ∧
      (momentMatrix (momentHalfDegree μ) L).PosSemidef ∧
      (∀ k : σ, (localizingMatrix (localizingHalfDegree μ) (X k) L).PosSemidef)) := rfl

/-- The stationary moment functional $\mathcal{L}^*$ of any stationary process (Assumption 1) is
feasible for the baseline SDP of any truncation order $\mu$. -/
theorem StationaryProcess.isOriginalFeasible {ι σ : Type*} [Fintype ι] [Finite σ]
    [MeasurableSpace (σ → ℕ)] {N : ReactionNetwork ι σ} (P : StationaryProcess N) (μ : ℕ) :
    IsOriginalFeasible N μ P.functional := by
  refine ⟨P.functional_one, fun α ↦ P.stationary_momentEq α.1, ?_, fun k ↦ ?_⟩
  · rw [posSemidef_momentMatrix_iff]
    intro p hp
    rw [isBoundedDegreeSOS_iff] at hp
    rcases hp with ⟨m, h, _, rfl⟩
    rw [map_sum]
    exact Finset.sum_nonneg fun j _ ↦ P.functional_sq_nonneg (h j)
  · rw [posSemidef_localizingMatrix_iff]
    intro p hp
    rw [isBoundedDegreeSOS_iff] at hp
    rcases hp with ⟨m, h, _, rfl⟩
    rw [Finset.mul_sum, map_sum]
    exact Finset.sum_nonneg fun j _ ↦ P.functional_X_mul_sq_nonneg k (h j)

end Papers.arxiv_2604_03791
