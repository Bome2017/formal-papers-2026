module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyotishka Ray Choudhury, Kabir Aladin
   Verchand, Richard J. Samworth, Ashwin Pananjady, "Assumption-lean logistic regression with
   missing covariates", arXiv:2610.07292 (v1), https://arxiv.org/abs/2610.07292. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Statistics.HighDimensional.MinimaxRisk
public import Papers.arxiv_2610_07292.Model

/-!
# Monotone Operator, Projected SA, Variance Proxy, and Minimax Risk Definitions

Algorithmic and decision-theoretic definitions for assumption-lean logistic regression with MCAR
covariates (`arXiv:2610.07292v1`, Sections 2.1–2.3):

- Population operator $\Psi(\theta)$ (`popOp`), population exponential surrogate $\Phi(\theta)$
  (`popExpLoss`), coordinate factor $\widehat{f}_j(\theta)$ (`coordFactorHat`), unbiased stochastic
  operator $\widehat{\Psi}(\theta; Y, M, Z)$ (`stochOp`), and projected stochastic approximation
  (`projSAIterate`) built on `TauCeti.projClosedBall 0 R` and connected to
  `GameTheory.hilbertProjection` (`projSAIterate_succ_eq_hilbertProjection`).
- Variance profile $\phi_q$ (`phiProfile`), coordinate variance factors $b_j(\boldsymbol{q}, R)$
  (`coordVarFactor`), and variance proxy $V_{\boldsymbol{q}, R}$ (`varianceProxy`).
- Fixed-dimension and dimension-free minimax risk $\mathfrak{R}_n(R, \mu, q)$ (`ModelIndex`,
  `dimMinimaxRisk`, `minimaxRiskHomog`) built on `ProbabilityTheory.minimaxRisk`, together with
  zero-estimator upper bounds and deterministic-estimator risk bridges.

## Main declarations

- `Papers.arxiv_2610_07292.popOp`, `Papers.arxiv_2610_07292.popExpLoss`,
  `Papers.arxiv_2610_07292.stochOp`
- `Papers.arxiv_2610_07292.projSAIterate`,
  `Papers.arxiv_2610_07292.projSAIterate_succ_eq_hilbertProjection`
- `Papers.arxiv_2610_07292.phiProfile`, `Papers.arxiv_2610_07292.coordVarFactor`,
  `Papers.arxiv_2610_07292.varianceProxy`
- `Papers.arxiv_2610_07292.ModelIndex`, `Papers.arxiv_2610_07292.dimMinimaxRisk`,
  `Papers.arxiv_2610_07292.minimaxRiskHomog`

## Source correspondence

- `main.tex` (`arXiv:2610.07292v1`), Section 2:
  - , , , ,
    , , , :
    `popOp`, `popExpLoss`, `coordFactorHat`, `stochOp`, `alphaModulus`, `saStepSize`,
    `projSAIterate`, `projSAIterate_succ_eq_hilbertProjection`.
  - , , : `phiProfile`,
    `varFeasibleSet`, `coordVarFactor`, `varianceProxy`.
  - : `ModelIndex`, `iidModelKernel`, `sqEuclidLoss`, `dimMinimaxRisk`,
    `minimaxRiskHomog`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07292

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace

/-! ### Population monotone operator, stochastic operator, and Algorithm 1 -/

/-- Population monotone operator $\Psi(\theta) := \mathbb{E}[-Y X \exp(-\frac{1}{2} Y \langle X,
\theta \rangle)]$. -/
noncomputable def popOp {d : ℕ} (P_X : Measure (EuclideanSpace ℝ (Fin d)))
    (θStar θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ p, (-respSign p.2 * Real.exp (-(1 / 2 : ℝ) * respSign p.2 * ⟪p.1, θ⟫_ℝ)) • p.1
    ∂(completeLaw P_X θStar)

lemma popOp_def {d : ℕ} (P_X : Measure (EuclideanSpace ℝ (Fin d)))
    (θStar θ : EuclideanSpace ℝ (Fin d)) :
    popOp P_X θStar θ =
      ∫ p, (-respSign p.2 * Real.exp (-(1 / 2 : ℝ) * respSign p.2 * ⟪p.1, θ⟫_ℝ)) • p.1
        ∂(completeLaw P_X θStar) := rfl

/-- Population exponential objective $\Phi(\theta) := 2\,\mathbb{E}[\exp(-\frac{1}{2} Y \langle X,
\theta \rangle)]$. -/
noncomputable def popExpLoss {d : ℕ} (P_X : Measure (EuclideanSpace ℝ (Fin d)))
    (θStar θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * ∫ p, Real.exp (-(1 / 2 : ℝ) * respSign p.2 * ⟪p.1, θ⟫_ℝ) ∂(completeLaw P_X θStar)

lemma popExpLoss_def {d : ℕ} (P_X : Measure (EuclideanSpace ℝ (Fin d)))
    (θStar θ : EuclideanSpace ℝ (Fin d)) :
    popExpLoss P_X θStar θ =
      2 * ∫ p, Real.exp (-(1 / 2 : ℝ) * respSign p.2 * ⟪p.1, θ⟫_ℝ)
        ∂(completeLaw P_X θStar) := rfl

/-- Strong monotonicity modulus $\alpha_R := \frac{\mu}{2 \cosh(R / 2)}$. -/
noncomputable def alphaModulus (R μ : ℝ) : ℝ := μ / (2 * Real.cosh (R / 2))

lemma alphaModulus_def (R μ : ℝ) : alphaModulus R μ = μ / (2 * Real.cosh (R / 2)) := rfl

lemma alphaModulus_pos {R μ : ℝ} (hμ : 0 < μ) : 0 < alphaModulus R μ := by
  rw [alphaModulus_def]
  exact div_pos hμ (mul_pos zero_lt_two (Real.cosh_pos _))

/-- Stochastic approximation step size $\eta_t := \{\alpha_R (t + 2)\}^{-1}$. -/
noncomputable def saStepSize (R μ : ℝ) (t : ℕ) : ℝ :=
  1 / (alphaModulus R μ * ((t : ℝ) + 2))

lemma saStepSize_def (R μ : ℝ) (t : ℕ) :
    saStepSize R μ t = 1 / (alphaModulus R μ * ((t : ℝ) + 2)) := rfl

/-- Coordinate scalar factor $\widehat{f}_j(\theta) := 1 + \frac{M_j}{q_j}[\exp(-\frac{1}{2} Y
\theta_j Z_j) - 1]$. -/
noncomputable def coordFactorHat {d : ℕ} (q : Fin d → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (obs : Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d)) (j : Fin d) : ℝ :=
  1 + ((if obs.2.1 j then (1 : ℝ) else 0) / q j) *
    (Real.exp (-(1 / 2 : ℝ) * respSign obs.1 * θ j * obs.2.2 j) - 1)

lemma coordFactorHat_def {d : ℕ} (q : Fin d → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (obs : Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    coordFactorHat q θ obs j =
      1 + ((if obs.2.1 j then (1 : ℝ) else 0) / q j) *
        (Real.exp (-(1 / 2 : ℝ) * respSign obs.1 * θ j * obs.2.2 j) - 1) := rfl

/-- Distribution-free unbiased stochastic operator $\widehat{\Psi}(\theta; Y, M, Z)$. -/
noncomputable def stochOp {d : ℕ} (q : Fin d → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (obs : Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦
    -respSign obs.1 * (obs.2.2 j / q j) *
      Real.exp (-(1 / 2 : ℝ) * respSign obs.1 * θ j * obs.2.2 j) *
      ∏ k ∈ Finset.univ.erase j, coordFactorHat q θ obs k

@[simp, grind =] lemma stochOp_apply {d : ℕ} (q : Fin d → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (obs : Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    stochOp q θ obs j =
      -respSign obs.1 * (obs.2.2 j / q j) *
        Real.exp (-(1 / 2 : ℝ) * respSign obs.1 * θ j * obs.2.2 j) *
        ∏ k ∈ Finset.univ.erase j, coordFactorHat q θ obs k := rfl

private lemma projClosedBall_zero_eq_hilbertProjection {d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (z : EuclideanSpace ℝ (Fin d)) :
    TauCeti.projClosedBall (0 : EuclideanSpace ℝ (Fin d)) R z =
      GameTheory.hilbertProjection (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
        (Metric.nonempty_closedBall.mpr hR) Metric.isClosed_closedBall.isComplete
        (convex_closedBall 0 R) z := by
  refine (GameTheory.eq_hilbertProjection_iff (Metric.nonempty_closedBall.mpr hR)
    Metric.isClosed_closedBall.isComplete (convex_closedBall 0 R)).mpr
    ⟨TauCeti.mem_closedBall_projClosedBall hR z, fun y hy ↦
      TauCeti.inner_sub_projClosedBall_nonpos 0 R z hy⟩

/-- Projected stochastic approximation iterates $\widehat{\theta}^{(n)}$, defined recursively
over the observed sample sequence
`samples : Fin n → Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d)` using closed-ball projection
`TauCeti.projClosedBall 0 R`. -/
noncomputable def projSAIterate {d : ℕ} (R μ : ℝ) (q : Fin d → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ n : ℕ, (Fin n → Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d)
  | 0, _ => θ₀
  | t + 1, samples =>
    let θ_t := projSAIterate R μ q θ₀ t (Fin.init samples)
    TauCeti.projClosedBall 0 R (θ_t - saStepSize R μ t • stochOp q θ_t (samples (Fin.last t)))

@[simp, grind =] lemma projSAIterate_zero {d : ℕ} (R μ : ℝ) (q : Fin d → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d))
    (samples : Fin 0 → Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d)) :
    projSAIterate R μ q θ₀ 0 samples = θ₀ := rfl

lemma projSAIterate_succ {d : ℕ} (R μ : ℝ) (q : Fin d → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (samples : Fin (t + 1) → Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d)) :
    projSAIterate R μ q θ₀ (t + 1) samples =
      TauCeti.projClosedBall 0 R (projSAIterate R μ q θ₀ t (Fin.init samples) -
        saStepSize R μ t •
          stochOp q (projSAIterate R μ q θ₀ t (Fin.init samples)) (samples (Fin.last t))) :=
  rfl

/-- Each projected SA update coincides with the Hilbert metric projection
`GameTheory.hilbertProjection` onto `Metric.closedBall 0 R`. -/
theorem projSAIterate_succ_eq_hilbertProjection {d : ℕ} {R : ℝ} (hR : 0 ≤ R) (μ : ℝ)
    (q : Fin d → ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (samples : Fin (t + 1) → Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d)) :
    projSAIterate R μ q θ₀ (t + 1) samples =
      GameTheory.hilbertProjection (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
        (Metric.nonempty_closedBall.mpr hR) Metric.isClosed_closedBall.isComplete
        (convex_closedBall 0 R)
        (projSAIterate R μ q θ₀ t (Fin.init samples) -
          saStepSize R μ t •
            stochOp q (projSAIterate R μ q θ₀ t (Fin.init samples)) (samples (Fin.last t))) := by
  rw [projSAIterate_succ, projClosedBall_zero_eq_hilbertProjection hR]

lemma projSAIterate_mem_closedBall {d : ℕ} {R : ℝ} (hR : 0 ≤ R) (μ : ℝ) (q : Fin d → ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin d)}
    (hθ₀ : θ₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :
    ∀ (n : ℕ) (samples : Fin n → Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d)),
      projSAIterate R μ q θ₀ n samples ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  | 0, _ => hθ₀
  | t + 1, samples => by
    rw [projSAIterate_succ]
    exact TauCeti.mem_closedBall_projClosedBall hR _

/-! ### Variance profiles $\phi_q$, $b_j(\boldsymbol{q}, R)$, and $V_{\boldsymbol{q}, R}$ -/

/-- Missingness variance profile $\phi_q(s) := \log(1 + \frac{1 - q}{q} s^2)$. -/
noncomputable def phiProfile (q s : ℝ) : ℝ :=
  Real.log (1 + (1 - q) / q * s ^ 2)

lemma phiProfile_def (q s : ℝ) : phiProfile q s = Real.log (1 + (1 - q) / q * s ^ 2) := rfl

@[simp, grind =] lemma phiProfile_zero_right (q : ℝ) : phiProfile q 0 = 0 := by
  simp [phiProfile_def]

lemma phiProfile_one_right {q : ℝ} (hq0 : 0 < q) : phiProfile q 1 = Real.log (1 / q) := by
  rw [phiProfile_def, one_pow, mul_one]
  congr 1
  field_simp [hq0.ne']
  ring

lemma phiProfile_nonneg {q s : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) : 0 ≤ phiProfile q s := by
  rw [phiProfile_def]
  refine Real.log_nonneg ?_
  have h1 : 0 ≤ (1 - q) / q := div_nonneg (sub_nonneg.mpr hq1) hq0.le
  nlinarith [sq_nonneg s]

/-- Feasible simplex-box $\bigl\{ \boldsymbol{s} \in [0, 1]^d : \sum_{k=1}^d s_k \le R / 2 \bigr\}$
in the definition of $b_j(\boldsymbol{q}, R)$. -/
def varFeasibleSet (d : ℕ) (R : ℝ) : Set (Fin d → ℝ) :=
  { s : Fin d → ℝ | (∀ k : Fin d, s k ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ k : Fin d, s k ≤ R / 2 }

lemma zero_mem_varFeasibleSet {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    (0 : Fin d → ℝ) ∈ varFeasibleSet d R := by
  refine ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩
  simp only [Pi.zero_apply, Finset.sum_const_zero]
  positivity

/-- Coordinate variance factor $b_j(\boldsymbol{q}, R) := \sup_{\boldsymbol{s} \in [0,1]^d,
\sum_k s_k \le R/2} \frac{1}{q_j} \exp(\sum_{k \neq j} \phi_{q_k}(s_k))$. -/
noncomputable def coordVarFactor {d : ℕ} (q : Fin d → ℝ) (R : ℝ) (j : Fin d) : ℝ :=
  sSup ((fun s : Fin d → ℝ ↦
    (1 / q j) * Real.exp (∑ k ∈ Finset.univ.erase j, phiProfile (q k) (s k))) ''
    varFeasibleSet d R)

lemma coordVarFactor_def {d : ℕ} (q : Fin d → ℝ) (R : ℝ) (j : Fin d) :
    coordVarFactor q R j =
      sSup ((fun s : Fin d → ℝ ↦
        (1 / q j) * Real.exp (∑ k ∈ Finset.univ.erase j, phiProfile (q k) (s k))) ''
        varFeasibleSet d R) := rfl

private lemma coordVarFactor_term_le_inv_prod {d : ℕ} {q : Fin d → ℝ}
    (hq : ∀ k, q k ∈ Set.Ioc (0 : ℝ) 1) {R : ℝ} (j : Fin d) {s : Fin d → ℝ}
    (hs : s ∈ varFeasibleSet d R) :
    (1 / q j) * Real.exp (∑ k ∈ Finset.univ.erase j, phiProfile (q k) (s k)) ≤
      (∏ k : Fin d, q k)⁻¹ := by
  have hphi_le : ∀ k ∈ Finset.univ.erase j, phiProfile (q k) (s k) ≤ Real.log (1 / q k) := by
    intro k _
    have hqk0 := (hq k).1
    have hqk1 := (hq k).2
    have hsk0 := (hs.1 k).1
    have hsk1 := (hs.1 k).2
    have hsq : s k ^ 2 ≤ 1 := by nlinarith
    rw [phiProfile_def]
    refine Real.log_le_log ?_ ?_
    · have : 0 ≤ (1 - q k) / q k * s k ^ 2 :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr hqk1) hqk0.le) (sq_nonneg _)
      linarith
    · have hnonneg : 0 ≤ (1 - q k) / q k := div_nonneg (sub_nonneg.mpr hqk1) hqk0.le
      calc 1 + (1 - q k) / q k * s k ^ 2
          ≤ 1 + (1 - q k) / q k * 1 := by nlinarith
        _ = 1 / q k := by field_simp [hqk0.ne']; ring
  calc (1 / q j) * Real.exp (∑ k ∈ Finset.univ.erase j, phiProfile (q k) (s k))
      ≤ (1 / q j) * Real.exp (∑ k ∈ Finset.univ.erase j, Real.log (1 / q k)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (Finset.sum_le_sum hphi_le))
          (div_nonneg zero_le_one (hq j).1.le)
    _ = (1 / q j) * ∏ k ∈ Finset.univ.erase j, (1 / q k) := by
        rw [Real.exp_sum]
        congr 1
        exact Finset.prod_congr rfl fun k _ ↦ Real.exp_log (div_pos zero_lt_one (hq k).1)
    _ = ∏ k : Fin d, (1 / q k) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ 1 / q k) (Finset.mem_univ j)]
    _ = (∏ k : Fin d, q k)⁻¹ := by
        simp [one_div, Finset.prod_inv_distrib]

lemma bddAbove_coordVarFactor_image {d : ℕ} {q : Fin d → ℝ}
    (hq : ∀ k, q k ∈ Set.Ioc (0 : ℝ) 1) (R : ℝ) (j : Fin d) :
    BddAbove ((fun s : Fin d → ℝ ↦
      (1 / q j) * Real.exp (∑ k ∈ Finset.univ.erase j, phiProfile (q k) (s k))) ''
      varFeasibleSet d R) := by
  refine ⟨(∏ k : Fin d, q k)⁻¹, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact coordVarFactor_term_le_inv_prod hq j hs

/-- Upper bound $b_j(\boldsymbol{q}, R) \le (\prod_{k=1}^d q_k)^{-1}$ for all $j \in [d]$. -/
lemma coordVarFactor_le_inv_prod {d : ℕ} {q : Fin d → ℝ}
    (hq : ∀ k, q k ∈ Set.Ioc (0 : ℝ) 1) {R : ℝ} (hR : 0 ≤ R) (j : Fin d) :
    coordVarFactor q R j ≤ (∏ k : Fin d, q k)⁻¹ := by
  rw [coordVarFactor_def]
  refine csSup_le ⟨_, ⟨0, zero_mem_varFeasibleSet hR, rfl⟩⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  exact coordVarFactor_term_le_inv_prod hq j hs

/-- Lower bound $1 / q_j \le b_j(\boldsymbol{q}, R)$ attained at $\boldsymbol{s} = 0$. -/
lemma one_div_le_coordVarFactor {d : ℕ} {q : Fin d → ℝ}
    (hq : ∀ k, q k ∈ Set.Ioc (0 : ℝ) 1) {R : ℝ} (hR : 0 ≤ R) (j : Fin d) :
    1 / q j ≤ coordVarFactor q R j := by
  rw [coordVarFactor_def]
  have hmem : (1 / q j : ℝ) ∈ (fun s : Fin d → ℝ ↦
      (1 / q j) * Real.exp (∑ k ∈ Finset.univ.erase j, phiProfile (q k) (s k))) ''
      varFeasibleSet d R := by
    refine ⟨0, zero_mem_varFeasibleSet hR, ?_⟩
    simp
  exact le_csSup (bddAbove_coordVarFactor_image hq R j) hmem

/-- Variance proxy $V_{\boldsymbol{q}, R} := \sum_{j=1}^d \mathbb{E}[X_j^2] \, b_j(\boldsymbol{q},
R)$. -/
noncomputable def varianceProxy {d : ℕ} (P_X : Measure (EuclideanSpace ℝ (Fin d)))
    (q : Fin d → ℝ) (R : ℝ) : ℝ :=
  ∑ j : Fin d, (∫ x, x j ^ 2 ∂P_X) * coordVarFactor q R j

lemma varianceProxy_def {d : ℕ} (P_X : Measure (EuclideanSpace ℝ (Fin d)))
    (q : Fin d → ℝ) (R : ℝ) :
    varianceProxy P_X q R = ∑ j : Fin d, (∫ x, x j ^ 2 ∂P_X) * coordVarFactor q R j := rfl

/-! ### Minimax risk $\mathfrak{R}_n(R, \mu, q)$ -/

/-- Valid model index space $\mathcal{P}_\mu \times \Theta_R$ in dimension `d`, equipped with the
discrete measurable space so that every parameter-indexed family of probability measures forms a
Markov kernel (`ProbabilityTheory.minimaxRisk`). -/
def ModelIndex (d : ℕ) (R μ : ℝ) : Type :=
  { p : Measure (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) //
    IsCovariateLaw μ p.1 ∧ p.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R }

instance instMeasurableSpaceModelIndex (d : ℕ) (R μ : ℝ) :
    MeasurableSpace (ModelIndex d R μ) := ⊤

instance instDiscreteMeasurableSpaceModelIndex (d : ℕ) (R μ : ℝ) :
    DiscreteMeasurableSpace (ModelIndex d R μ) := ⟨fun _ ↦ trivial⟩

/-- $n$-sample i.i.d. homogeneous-MCAR Markov kernel on `ModelIndex d R μ`. -/
noncomputable def iidModelKernel (n d : ℕ) (R μ q : ℝ) :
    Kernel (ModelIndex d R μ) (Fin n → Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d)) where
  toFun m := iidObservedLaw n m.1.1 m.1.2 (fun _ ↦ q)
  measurable' := Measurable.of_discrete

instance instIsMarkovKernelIidModelKernel (n d : ℕ) (R μ q : ℝ) :
    IsMarkovKernel (iidModelKernel n d R μ q) :=
  ⟨fun m ↦ by
    let _ := m.2.1.isProb
    dsimp [iidModelKernel]
    infer_instance⟩

/-- Squared Euclidean estimation loss $\ell((P_X, \theta^\star), \widehat{\theta}) :=
\|\widehat{\theta} - \theta^\star\|_2^2$ valued in `ℝ≥0∞`. -/
noncomputable def sqEuclidLoss (d : ℕ) (R μ : ℝ) (m : ModelIndex d R μ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (‖y - m.1.2‖ ^ 2)

@[fun_prop] lemma measurable_sqEuclidLoss (d : ℕ) (R μ : ℝ) (m : ModelIndex d R μ) :
    Measurable (sqEuclidLoss d R μ m) := by
  unfold sqEuclidLoss
  fun_prop

/-- Fixed-dimension minimax risk $\mathfrak{R}_{n, d}(R, \mu, q)$ in `ℝ≥0∞`, defined via
`ProbabilityTheory.minimaxRisk` (`Mathlib.Probability.Decision.Risk.Defs`). -/
noncomputable def dimMinimaxERisk (n d : ℕ) (R μ q : ℝ) : ℝ≥0∞ :=
  ProbabilityTheory.minimaxRisk (sqEuclidLoss d R μ) (iidModelKernel n d R μ q)

/-- Fixed-dimension real minimax risk $\mathfrak{R}_{n, d}(R, \mu, q)$. -/
noncomputable def dimMinimaxRisk (n d : ℕ) (R μ q : ℝ) : ℝ :=
  (dimMinimaxERisk n d R μ q).toReal

/-- Dimension-free minimax risk $\mathfrak{R}_n(R, \mu, q)$: worst-case
minimax $\ell_2^2$ estimation risk over all dimensions $d \ge 1$, covariate laws
$P_X \in \mathcal{P}_\mu$, and parameters $\theta^\star \in \Theta_R$ under homogeneous MCAR
observation probability $q$. -/
noncomputable def minimaxRiskHomog (n : ℕ) (R μ q : ℝ) : ℝ :=
  (⨅ (κ : ∀ d : ℕ,
        Kernel (Fin n → Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d)))
      (_ : ∀ d : ℕ, IsMarkovKernel (κ d)),
    ⨆ (d : ℕ) (_ : 1 ≤ d) (m : ModelIndex d R μ),
      ProbabilityTheory.estimatorRisk (sqEuclidLoss d R μ)
        (iidModelKernel n d R μ q) (κ d) m).toReal

lemma minimaxRiskHomog_nonneg (n : ℕ) (R μ q : ℝ) : 0 ≤ minimaxRiskHomog n R μ q :=
  ENNReal.toReal_nonneg

/-- Trivial zero-estimator upper bound: the all-zero estimator incurs risk at most $R^2$ across
all dimensions and admissible problem instances, ensuring finiteness of the minimax risk. -/
lemma iInf_iSup_estimatorRisk_le_R_sq (n : ℕ) {R : ℝ} (hR : 0 ≤ R) (μ q : ℝ) :
    (⨅ (κ : ∀ d : ℕ,
          Kernel (Fin n → Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d))
            (EuclideanSpace ℝ (Fin d)))
        (_ : ∀ d : ℕ, IsMarkovKernel (κ d)),
      ⨆ (d : ℕ) (_ : 1 ≤ d) (m : ModelIndex d R μ),
        ProbabilityTheory.estimatorRisk (sqEuclidLoss d R μ)
          (iidModelKernel n d R μ q) (κ d) m) ≤ ENNReal.ofReal (R ^ 2) := by
  let κ₀ : ∀ d : ℕ,
      Kernel (Fin n → Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d)) :=
    fun d ↦ Kernel.const _ (Measure.dirac 0)
  have hκ₀ : ∀ d : ℕ, IsMarkovKernel (κ₀ d) := fun _ ↦ inferInstance
  refine iInf₂_le_of_le κ₀ hκ₀ (iSup₂_le fun d _ ↦ iSup_le fun m ↦ ?_)
  rw [ProbabilityTheory.estimatorRisk_def]
  have hcomp : ((κ₀ d ∘ₖ iidModelKernel n d R μ q) m) = Measure.dirac 0 := by
    simp [κ₀]
  rw [hcomp, lintegral_dirac]
  dsimp [sqEuclidLoss]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [zero_sub, norm_neg]
  have hm : ‖m.1.2‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using m.2.2
  nlinarith [norm_nonneg m.1.2]

lemma dimMinimaxERisk_le_R_sq (n d : ℕ) {R : ℝ} (hR : 0 ≤ R) (μ q : ℝ) :
    dimMinimaxERisk n d R μ q ≤ ENNReal.ofReal (R ^ 2) := by
  rw [dimMinimaxERisk, ProbabilityTheory.minimaxRisk_eq_iInf_iSup_estimatorRisk]
  let κ₀ : Kernel (Fin n → Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) := Kernel.const _ (Measure.dirac 0)
  refine iInf₂_le_of_le κ₀ inferInstance (iSup_le fun m ↦ ?_)
  rw [ProbabilityTheory.estimatorRisk_def]
  have hcomp : ((κ₀ ∘ₖ iidModelKernel n d R μ q) m) = Measure.dirac 0 := by simp [κ₀]
  rw [hcomp, lintegral_dirac]
  dsimp [sqEuclidLoss]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [zero_sub, norm_neg]
  have hm : ‖m.1.2‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using m.2.2
  nlinarith [norm_nonneg m.1.2]

lemma minimaxRiskHomog_le_R_sq (n : ℕ) {R : ℝ} (hR : 0 ≤ R) (μ q : ℝ) :
    minimaxRiskHomog n R μ q ≤ R ^ 2 := by
  rw [minimaxRiskHomog, ← ENNReal.toReal_ofReal (sq_nonneg R)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (iInf_iSup_estimatorRisk_le_R_sq n hR μ q)

/-- Every fixed-dimension minimax risk $\mathfrak{R}_{n, d}(R, \mu, q)$ ($d \ge 1$) lower-bounds
the dimension-free minimax risk $\mathfrak{R}_n(R, \mu, q)$. -/
theorem dimMinimaxRisk_le_minimaxRiskHomog (n : ℕ) {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 ≤ R)
    (μ q : ℝ) :
    dimMinimaxRisk n d R μ q ≤ minimaxRiskHomog n R μ q := by
  have htop : (⨅ (κ : ∀ d' : ℕ,
        Kernel (Fin n → Bool × (Fin d' → Bool) × EuclideanSpace ℝ (Fin d'))
          (EuclideanSpace ℝ (Fin d')))
      (_ : ∀ d' : ℕ, IsMarkovKernel (κ d')),
    ⨆ (d' : ℕ) (_ : 1 ≤ d') (m : ModelIndex d' R μ),
      ProbabilityTheory.estimatorRisk (sqEuclidLoss d' R μ)
        (iidModelKernel n d' R μ q) (κ d') m) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf_iSup_estimatorRisk_le_R_sq n hR μ q)
  refine ENNReal.toReal_mono htop ?_
  rw [dimMinimaxERisk, ProbabilityTheory.minimaxRisk_eq_iInf_iSup_estimatorRisk]
  refine le_iInf₂ fun κ hκ ↦ iInf₂_le_of_le (κ d) (hκ d) ?_
  exact le_iSup₂_of_le d hd le_rfl

/-- Any family of measurable deterministic estimators `θHat d` with bounded worst-case Bochner
expected squared error `B` upper-bounds `minimaxRiskHomog n R μ q`. -/
theorem minimaxRiskHomog_le_of_deterministic_family (n : ℕ) (R μ q : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (θHat : ∀ d : ℕ,
      (Fin n → Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (hmeas : ∀ d : ℕ, Measurable (θHat d))
    (hint : ∀ (d : ℕ), 1 ≤ d → ∀ m : ModelIndex d R μ,
      Integrable (fun ω ↦ ‖θHat d ω - m.1.2‖ ^ 2)
        (iidObservedLaw n m.1.1 m.1.2 (fun _ ↦ q)))
    (hbound : ∀ (d : ℕ), 1 ≤ d → ∀ m : ModelIndex d R μ,
      (∫ ω, ‖θHat d ω - m.1.2‖ ^ 2 ∂(iidObservedLaw n m.1.1 m.1.2 (fun _ ↦ q))) ≤ B) :
    minimaxRiskHomog n R μ q ≤ B := by
  let κ : ∀ d : ℕ,
      Kernel (Fin n → Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d)) :=
    fun d ↦ Kernel.deterministic (θHat d) (hmeas d)
  have hκ : ∀ d : ℕ, IsMarkovKernel (κ d) := fun _ ↦ inferInstance
  have hle : (⨅ (κ' : ∀ d : ℕ,
        Kernel (Fin n → Bool × (Fin d → Bool) × EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d)))
      (_ : ∀ d : ℕ, IsMarkovKernel (κ' d)),
    ⨆ (d : ℕ) (_ : 1 ≤ d) (m : ModelIndex d R μ),
      ProbabilityTheory.estimatorRisk (sqEuclidLoss d R μ)
        (iidModelKernel n d R μ q) (κ' d) m) ≤ ENNReal.ofReal B := by
    refine iInf₂_le_of_le κ hκ (iSup₂_le fun d hd ↦ iSup_le fun m ↦ ?_)
    let _ := m.2.1.isProb
    rw [ProbabilityTheory.estimatorRisk_def]
    have hcomp : ((κ d ∘ₖ iidModelKernel n d R μ q) m) =
        (iidObservedLaw n m.1.1 m.1.2 (fun _ ↦ q)).map (θHat d) := by
      simp only [κ, Kernel.deterministic_comp_eq_map, Kernel.map_apply _ (hmeas d)]
      rfl
    rw [hcomp, lintegral_map (measurable_sqEuclidLoss d R μ m) (hmeas d)]
    dsimp [sqEuclidLoss]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint d hd m)
      (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hbound d hd m)
  rw [minimaxRiskHomog, ← ENNReal.toReal_ofReal hB]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

end Papers.arxiv_2610_07292
