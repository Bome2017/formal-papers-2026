module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eren Ercan, "A $(\log n)^{1/4}$ Bound for
   the Komlós Problem", arXiv:2609.08885, https://arxiv.org/abs/2609.08885. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08885.Defs
public import Papers.arxiv_2609_08885.Derivatives

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Step Exponential Estimate and Covariance Cancellation

This module formalizes the finite-step exponential estimate for a fixed predecessor, column, and
size class in Ercan's $(\log n)^{1/4}$ bound for the Komlós problem (`arXiv:2609.08885`), under
standard Lean axioms.

Given an old live signed family indexed by a finite type `A`, we define the linear and quadratic
step responses, signed response matrix and covariance, diagonal and normalized weighted energies,
smooth auxiliary increment $\mathcal{H}(t, v)$, outer expectation
$F(t) = \mathbb{E}[e^{\mathcal{H}(t, v) / K_k}]$, and the coordinate, affine, and mass-cap
covariance slacks. We prove the exact second-derivative covariance cancellation identity at
$t = 0$, the buffered negative-curvature bound from coordinate spectral independence, the uniform
class-schedule fourth-derivative bound and positive analytic mesh $h_*$, and the one-step
exponential bound for both smooth and capped complete-event increments.

## Main declarations

* `Papers.arxiv_2609_08885.localLinearResp`, `Papers.arxiv_2609_08885.localQuadResp`,
  `Papers.arxiv_2609_08885.localRespMatrix`, `Papers.arxiv_2609_08885.localRespCov`,
  `Papers.arxiv_2609_08885.localDiagEnergy`: local directional responses, response matrix,
  response covariance $C_{ab} = e_a^{\mathsf T} Q e_b$, and diagonal energy $D_a$.
* `Papers.arxiv_2609_08885.smoothIncrement`, `Papers.arxiv_2609_08885.smoothOuter`,
  `Papers.arxiv_2609_08885.local_uniform_bounds`,
  `Papers.arxiv_2609_08885.cappedIncrement_le_smoothIncrement`: smooth upper increment
  $\mathcal{H}(t, v)$, outer expectation $F(t)$, uniform directional bounds, and pointwise
  domination of the capped complete-event increment.
* `Papers.arxiv_2609_08885.coordSlack`, `Papers.arxiv_2609_08885.affineSlack`,
  `Papers.arxiv_2609_08885.capSlack`,
  `Papers.arxiv_2609_08885.slacks_nonneg_and_second_deriv_zero`: covariance slacks and the exact
  second-derivative cancellation identity at $t = 0$.
* `Papers.arxiv_2609_08885.weightedEnergy`,
  `Papers.arxiv_2609_08885.localRespCov_diag_le_buffer`,
  `Papers.arxiv_2609_08885.second_deriv_zero_le_neg_buffer`: normalized weighted energy
  $\mathcal{D}$ and buffered negative curvature of $F''(0)$.
* `Papers.arxiv_2609_08885.classFourthSigma`, `Papers.arxiv_2609_08885.classFourthP0`,
  `Papers.arxiv_2609_08885.classFourthQ0`, `Papers.arxiv_2609_08885.classHb`,
  `Papers.arxiv_2609_08885.classC4`, `Papers.arxiv_2609_08885.classGamma4`,
  `Papers.arxiv_2609_08885.classAnalyticMesh`,
  `Papers.arxiv_2609_08885.abs_iteratedDeriv_four_smoothOuter_le`: uniform fourth-derivative
  schedule parameters, positive analytic mesh $h_*$, and averaged fourth-derivative bound.
* `Papers.arxiv_2609_08885.one_step_exponential_bound_smooth`,
  `Papers.arxiv_2609_08885.one_step_exponential_bound`,
  `Papers.arxiv_2609_08885.one_step_exponential_bound_capped`: the finite-step exponential
  estimate for smooth, dominated, and capped complete-event increments.

## Source correspondence

Anchored to `sections/local-estimate.tex`:

* `\label{eq:local-responses}`, `\label{eq:actual-smooth-comparison}`: `localLinearResp`,
  `localQuadResp`, `localRespMatrix`, `localRespCov`, `localDiagEnergy`, `localCovSum`,
  `smoothIncrement`, `smoothOuter`, `local_uniform_bounds`, `cappedIncrement_le_smoothIncrement`.
* `\label{sec:cancellation}`, `\label{eq:second-direct}`:
  `coordSlack`, `affineSlack`, `capSlack`, `contDiff_smoothOuter`, `smoothOuter_zero`,
  `smoothOuter_even`, `second_deriv_zero_direct`, `slacks_nonneg_and_second_deriv_zero`.
* `\label{sec:buffer}`,
  `\label{eq:negative-curvature}`: `weightedEnergy`, `localRespCov_diag_le_buffer`,
  `coordSlack_ge_buffer`, `second_deriv_zero_le_neg_buffer`.
* `\label{eq:fourth-substitution}`, `\label{eq:averaged-fourth}`:
  `classFourthSigma`, `classFourthP0`, `classFourthQ0`, `classHb`, `classC4`, `classGamma4`,
  `classAnalyticMesh`, `classHb_pos`, `classGamma4_pos`, `classAnalyticMesh_pos`,
  `classAnalyticMesh_le_half`, `abs_iteratedDeriv_four_smoothOuter_le`.
* `\label{thm:local-estimate}`, `\label{eq:one-step}`: `one_step_exponential_bound_smooth`,
  `one_step_exponential_bound`, `one_step_exponential_bound_capped`,
  `smoothOuter_eq_one_of_weightedEnergy_eq_zero`.

## Formalization Notes

None.
-/

public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2609_08885

/-! ### Local directional responses, response covariance, and smooth increment -/

/-- Signed linear directional response $u_a(v) = \langle e_a(x), v \rangle$ of a class-$k$ record
along direction $v$. -/
noncomputable def localLinearResp {J : Type*} [Fintype J] (R : ℝ) (k : ℕ) (x c : J → ℝ)
    (ε : Sign) (v : J → ℝ) : ℝ :=
  movingGrad (classBeta R k) c ε x ⬝ᵥ v

lemma localLinearResp_def {J : Type*} [Fintype J] (R : ℝ) (k : ℕ) (x c : J → ℝ) (ε : Sign)
    (v : J → ℝ) :
    localLinearResp R k x c ε v = movingGrad (classBeta R k) c ε x ⬝ᵥ v := by rfl

/-- Quadratic directional response $d_a(v) = \sum_p c_a(p)^2 v(p)^2$ along direction $v$. -/
def localQuadResp {J : Type*} [Fintype J] (c v : J → ℝ) : ℝ :=
  ∑ p : J, c p ^ 2 * v p ^ 2

lemma localQuadResp_def {J : Type*} [Fintype J] (c v : J → ℝ) :
    localQuadResp c v = ∑ p : J, c p ^ 2 * v p ^ 2 := by rfl

/-- Signed moving-gradient matrix $E \in \mathbb{R}^{A \times J}$ with rows
$E_{a, p} = e_{c_a}^{\varepsilon_a}(x)(p)$. -/
noncomputable def localRespMatrix {A J : Type*} (R : ℝ) (k : ℕ) (x : J → ℝ) (c : A → J → ℝ)
    (ε : A → Sign) : Matrix A J ℝ :=
  fun a p ↦ movingGrad (classBeta R k) (c a) (ε a) x p

lemma localRespMatrix_def {A J : Type*} (R : ℝ) (k : ℕ) (x : J → ℝ) (c : A → J → ℝ)
    (ε : A → Sign) :
    localRespMatrix R k x c ε = fun a p ↦ movingGrad (classBeta R k) (c a) (ε a) x p := by rfl

@[simp, grind =]
lemma localRespMatrix_apply {A J : Type*} (R : ℝ) (k : ℕ) (x : J → ℝ) (c : A → J → ℝ)
    (ε : A → Sign) (a : A) (p : J) :
    localRespMatrix R k x c ε a p = movingGrad (classBeta R k) (c a) (ε a) x p := by rfl

/-- Signed response covariance matrix $C = E Q E^{\mathsf T} \in \mathbb{R}^{A \times A}$ with
entries $C_{ab} = e_a^{\mathsf T} Q e_b$. -/
noncomputable def localRespCov {A J : Type*} [Fintype J] (R : ℝ) (k : ℕ) (x : J → ℝ)
    (c : A → J → ℝ) (ε : A → Sign) (Q : Matrix J J ℝ) : Matrix A A ℝ :=
  localRespMatrix R k x c ε * Q * (localRespMatrix R k x c ε)ᵀ

lemma localRespCov_def {A J : Type*} [Fintype J] (R : ℝ) (k : ℕ) (x : J → ℝ) (c : A → J → ℝ)
    (ε : A → Sign) (Q : Matrix J J ℝ) :
    localRespCov R k x c ε Q =
      localRespMatrix R k x c ε * Q * (localRespMatrix R k x c ε)ᵀ := by rfl

/-- Entry $(a, b)$ of `localRespCov` equals $e_a \cdot (Q e_b)$. -/
theorem localRespCov_apply {A J : Type*} [Fintype J] (R : ℝ) (k : ℕ) (x : J → ℝ)
    (c : A → J → ℝ) (ε : A → Sign) (Q : Matrix J J ℝ) (a b : A) :
    localRespCov R k x c ε Q a b =
      movingGrad (classBeta R k) (c a) (ε a) x ⬝ᵥ
        (Q *ᵥ movingGrad (classBeta R k) (c b) (ε b) x) := by
  rw [localRespCov_def]
  calc (localRespMatrix R k x c ε * Q * (localRespMatrix R k x c ε)ᵀ) a b
      = ∑ q : J, ∑ p : J,
          localRespMatrix R k x c ε a p * (Q p q * localRespMatrix R k x c ε b q) := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ p : J, localRespMatrix R k x c ε a p *
          ∑ q : J, Q p q * localRespMatrix R k x c ε b q := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = movingGrad (classBeta R k) (c a) (ε a) x ⬝ᵥ
          (Q *ᵥ movingGrad (classBeta R k) (c b) (ε b) x) := by rfl

/-- Diagonal energy $D_a = \sum_{p \in J} c_a(p)^2 Q(p, p)$ of a coefficient vector $c$ against
covariance $Q$. -/
def localDiagEnergy {J : Type*} [Fintype J] (c : J → ℝ) (Q : Matrix J J ℝ) : ℝ :=
  ∑ p : J, c p ^ 2 * Q p p

lemma localDiagEnergy_def {J : Type*} [Fintype J] (c : J → ℝ) (Q : Matrix J J ℝ) :
    localDiagEnergy c Q = ∑ p : J, c p ^ 2 * Q p p := by rfl

/-- Weighted diagonal response variance sum $S = \sum_{a \in A} r_a C_{aa}$, where
$r_a = q_a^{(j)} X_a$. -/
noncomputable def localCovSum {A J : Type*} [Fintype A] [Fintype J] (R : ℝ) (k : ℕ) (j : J)
    (x : J → ℝ) (c : A → J → ℝ) (ε : A → Sign) (X : A → ℝ) (Q : Matrix J J ℝ) : ℝ :=
  ∑ a : A, (slotWeight k (c a) j * X a) * localRespCov R k x c ε Q a a

lemma localCovSum_def {A J : Type*} [Fintype A] [Fintype J] (R : ℝ) (k : ℕ) (j : J) (x : J → ℝ)
    (c : A → J → ℝ) (ε : A → Sign) (X : A → ℝ) (Q : Matrix J J ℝ) :
    localCovSum R k j x c ε X Q =
      ∑ a : A, (slotWeight k (c a) j * X a) * localRespCov R k x c ε Q a a := by rfl

/-- Smooth auxiliary increment
$\mathcal{H}(t, v) = \sum_{a \in A} (q_a^{(j)} X_a)
(\exp(\lambda_k t u_a(v) - \lambda_k \beta_k t^2 d_a(v)) - 1)$. -/
noncomputable def smoothIncrement {A J : Type*} [Fintype A] [Fintype J] (R : ℝ) (k : ℕ) (j : J)
    (x : J → ℝ) (c : A → J → ℝ) (ε : A → Sign) (X : A → ℝ) (t : ℝ) (v : J → ℝ) : ℝ :=
  ∑ a : A, (slotWeight k (c a) j * X a) *
    (Real.exp (classLambda R k * t * localLinearResp R k x (c a) (ε a) v -
      classLambda R k * classBeta R k * t ^ 2 * localQuadResp (c a) v) - 1)

lemma smoothIncrement_def {A J : Type*} [Fintype A] [Fintype J] (R : ℝ) (k : ℕ) (j : J)
    (x : J → ℝ) (c : A → J → ℝ) (ε : A → Sign) (X : A → ℝ) (t : ℝ) (v : J → ℝ) :
    smoothIncrement R k j x c ε X t v =
      ∑ a : A, (slotWeight k (c a) j * X a) *
        (Real.exp (classLambda R k * t * localLinearResp R k x (c a) (ε a) v -
          classLambda R k * classBeta R k * t ^ 2 * localQuadResp (c a) v) - 1) := by rfl

/-- Outer exponential expectation $F(t) = \mathbb{E}_L[\exp(\mathcal{H}(t, v) / K_k)]$. -/
noncomputable def smoothOuter {A J : Type*} [Fintype A] [Fintype J] (L : DirectionLaw J) (R : ℝ)
    (k : ℕ) (j : J) (x : J → ℝ) (c : A → J → ℝ) (ε : A → Sign) (X : A → ℝ) (t : ℝ) : ℝ :=
  L.expect (fun v ↦ Real.exp (smoothIncrement R k j x c ε X t v / classNormK R k))

lemma smoothOuter_def {A J : Type*} [Fintype A] [Fintype J] (L : DirectionLaw J) (R : ℝ) (k : ℕ)
    (j : J) (x : J → ℝ) (c : A → J → ℝ) (ε : A → Sign) (X : A → ℝ) (t : ℝ) :
    smoothOuter L R k j x c ε X t =
      L.expect (fun v ↦ Real.exp (smoothIncrement R k j x c ε X t v / classNormK R k)) := by rfl

/-- Coordinate spectral-independence slack
$\Delta_{\mathrm{coord}} = \sum_{a \in A} r_a (4 \eta D_a - C_{aa})$. -/
noncomputable def coordSlack {A J : Type*} [Fintype A] [Fintype J] (R : ℝ) (k : ℕ) (j : J)
    (x : J → ℝ) (c : A → J → ℝ) (ε : A → Sign) (X : A → ℝ) (Q : Matrix J J ℝ) : ℝ :=
  ∑ a : A, (slotWeight k (c a) j * X a) *
    (4 * coordSI * localDiagEnergy (c a) Q - localRespCov R k x c ε Q a a)

lemma coordSlack_def {A J : Type*} [Fintype A] [Fintype J] (R : ℝ) (k : ℕ) (j : J) (x : J → ℝ)
    (c : A → J → ℝ) (ε : A → Sign) (X : A → ℝ) (Q : Matrix J J ℝ) :
    coordSlack R k j x c ε X Q =
      ∑ a : A, (slotWeight k (c a) j * X a) *
        (4 * coordSI * localDiagEnergy (c a) Q - localRespCov R k x c ε Q a a) := by rfl

/-- Signed affine spectral-independence slack
$\Delta_{\mathrm{aff}} = \alpha_k \sum_{a \in A} r_a^2 C_{aa} - r^{\mathsf T} C r$. -/
noncomputable def affineSlack {A J : Type*} [Fintype A] [Fintype J] (R : ℝ) (k : ℕ) (j : J)
    (x : J → ℝ) (c : A → J → ℝ) (ε : A → Sign) (X : A → ℝ) (Q : Matrix J J ℝ) : ℝ :=
  let r : A → ℝ := fun a ↦ slotWeight k (c a) j * X a
  let C := localRespCov R k x c ε Q
  affineSI k * (∑ a : A, r a ^ 2 * C a a) - r ⬝ᵥ (C *ᵥ r)

lemma affineSlack_def {A J : Type*} [Fintype A] [Fintype J] (R : ℝ) (k : ℕ) (j : J) (x : J → ℝ)
    (c : A → J → ℝ) (ε : A → Sign) (X : A → ℝ) (Q : Matrix J J ℝ) :
    affineSlack R k j x c ε X Q =
      let r : A → ℝ := fun a ↦ slotWeight k (c a) j * X a
      let C := localRespCov R k x c ε Q
      affineSI k * (∑ a : A, r a ^ 2 * C a a) - r ⬝ᵥ (C *ᵥ r) := by rfl

/-- Mass-cap covariance slack
$\Delta_{\mathrm{cap}} = \rho_k e^{L_k} S - \alpha_k \sum_{a \in A} r_a^2 C_{aa}$. -/
noncomputable def capSlack {A J : Type*} [Fintype A] [Fintype J] (R : ℝ) (k : ℕ) (j : J)
    (x : J → ℝ) (c : A → J → ℝ) (ε : A → Sign) (X : A → ℝ) (Q : Matrix J J ℝ) : ℝ :=
  let r : A → ℝ := fun a ↦ slotWeight k (c a) j * X a
  let C := localRespCov R k x c ε Q
  classRho R k * Real.exp (classLogParam k) * (∑ a : A, r a * C a a) -
    affineSI k * ∑ a : A, r a ^ 2 * C a a

lemma capSlack_def {A J : Type*} [Fintype A] [Fintype J] (R : ℝ) (k : ℕ) (j : J) (x : J → ℝ)
    (c : A → J → ℝ) (ε : A → Sign) (X : A → ℝ) (Q : Matrix J J ℝ) :
    capSlack R k j x c ε X Q =
      let r : A → ℝ := fun a ↦ slotWeight k (c a) j * X a
      let C := localRespCov R k x c ε Q
      classRho R k * Real.exp (classLogParam k) * (∑ a : A, r a * C a a) -
        affineSI k * ∑ a : A, r a ^ 2 * C a a := by rfl

/-! ### Uniform directional response bounds and capped-to-smooth comparison -/

private lemma two_mul_classBeta_mul_abs_le_one {J : Type*} {R : ℝ} (hR : 0 ≤ R) {k : ℕ}
    {c : J → ℝ} {p : J} (hc : |c p| ≤ classSize k / classThreshold R k) :
    2 * classBeta R k * |c p| ≤ 1 := by
  have hs : 0 < classSize k := classSize_pos k
  have hB : 0 < classThreshold R k := classThreshold_pos hR k
  have hβ : 0 ≤ classBeta R k := (classBeta_pos hR k).le
  calc 2 * classBeta R k * |c p|
      ≤ 2 * classBeta R k * (classSize k / classThreshold R k) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 1 := by
        rw [classBeta_def]
        field_simp [hs.ne', hB.ne']

/-- Nonnegativity of the quadratic directional response $d_a(v) \ge 0$. -/
theorem localQuadResp_nonneg {J : Type*} [Fintype J] (c v : J → ℝ) :
    0 ≤ localQuadResp c v := by
  rw [localQuadResp_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Uniform directional bounds on the weighted slot mass $\sum_a r_a \le 2 e^{L_k} / s_k$,
linear response $|u_a(v)| \le 2 \sqrt{s_k}$, and quadratic response
$0 \le d_a(v) \le s_k^2 / B_k^2$ for any vector $v$ with $\sum_p v(p)^2 \le 1$. -/
theorem local_uniform_bounds {A J : Type*} [Fintype A] [Fintype J] {R : ℝ} (hR : 0 ≤ R)
    {k : ℕ} {j : J} {x : J → ℝ} (hx : x ∈ Set.Icc (-1 : J → ℝ) 1)
    {c : A → J → ℝ} (hc_l2 : ∀ a : A, ∑ p : J, c a p ^ 2 ≤ classSize k)
    (hc_inf : ∀ a : A, ∀ p : J, |c a p| ≤ classSize k / classThreshold R k)
    {ε : A → Sign} {X : A → ℝ} (hX_le : ∀ a : A, X a ≤ Real.exp (classLogParam k))
    (hq_sum : ∑ a : A, slotWeight k (c a) j ≤ 2 / classSize k)
    {v : J → ℝ} (hv : ∑ p : J, v p ^ 2 ≤ 1) :
    ∑ a : A, slotWeight k (c a) j * X a ≤ 2 * Real.exp (classLogParam k) / classSize k ∧
      (∀ a : A, |localLinearResp R k x (c a) (ε a) v| ≤ 2 * √(classSize k)) ∧
      (∀ a : A, 0 ≤ localQuadResp (c a) v ∧
        localQuadResp (c a) v ≤ classSize k ^ 2 / classThreshold R k ^ 2) := by
  have hs : 0 < classSize k := classSize_pos k
  refine ⟨?_, ?_, ?_⟩
  · calc ∑ a : A, slotWeight k (c a) j * X a
        ≤ ∑ a : A, slotWeight k (c a) j * Real.exp (classLogParam k) :=
          Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (hX_le a) (slotWeight_nonneg k (c a) j)
      _ = (∑ a : A, slotWeight k (c a) j) * Real.exp (classLogParam k) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (2 / classSize k) * Real.exp (classLogParam k) :=
          mul_le_mul_of_nonneg_right hq_sum (Real.exp_pos _).le
      _ = 2 * Real.exp (classLogParam k) / classSize k := by ring
  · intro a
    rw [localLinearResp_def]
    set e := movingGrad (classBeta R k) (c a) (ε a) x
    set α := 2 * √(classSize k)
    have hα_pos : 0 < α := mul_pos two_pos (Real.sqrt_pos.mpr hs)
    have hα_sq : α ^ 2 = 4 * classSize k := by
      rw [show α ^ 2 = 4 * (√(classSize k)) ^ 2 by ring, Real.sq_sqrt hs.le]
    have he_sq : ∑ p : J, e p ^ 2 ≤ 4 * classSize k :=
      sum_sq_movingGrad_le_four_mul (ε a) (classBeta_pos hR k).le
        (fun p ↦ two_mul_classBeta_mul_abs_le_one hR (hc_inf a p)) hx (hc_l2 a)
    have hbd : ∀ s : ℝ, s ^ 2 = 1 → 2 * α * (s * (e ⬝ᵥ v)) ≤ 2 * α ^ 2 := fun s hs1 ↦ by
      calc 2 * α * (s * (e ⬝ᵥ v))
          = ∑ p : J, 2 * α * s * (e p * v p) := by rw [dotProduct, ← mul_assoc, Finset.mul_sum]
        _ ≤ ∑ p : J, (e p ^ 2 + α ^ 2 * v p ^ 2) :=
            Finset.sum_le_sum fun p _ ↦ by
              have h1 : s ^ 2 * α ^ 2 * v p ^ 2 = α ^ 2 * v p ^ 2 := by rw [hs1, one_mul]
              nlinarith [sq_nonneg (e p - s * α * v p)]
        _ = (∑ p : J, e p ^ 2) + α ^ 2 * ∑ p : J, v p ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ 4 * classSize k + α ^ 2 * 1 :=
            add_le_add he_sq (mul_le_mul_of_nonneg_left hv (sq_nonneg α))
        _ = 2 * α ^ 2 := by rw [hα_sq]; ring
    exact abs_le.mpr ⟨by nlinarith [hbd (-1) (by norm_num)], by nlinarith [hbd 1 (by norm_num)]⟩
  · intro a
    refine ⟨localQuadResp_nonneg (c a) v, ?_⟩
    rw [localQuadResp_def]
    have hB : 0 < classThreshold R k := classThreshold_pos hR k
    calc ∑ p : J, c a p ^ 2 * v p ^ 2
        ≤ ∑ p : J, (classSize k ^ 2 / classThreshold R k ^ 2) * v p ^ 2 :=
          Finset.sum_le_sum fun p _ ↦ by
            have hsq := pow_le_pow_left₀ (abs_nonneg _) (hc_inf a p) 2
            rw [sq_abs, div_pow] at hsq
            exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = (classSize k ^ 2 / classThreshold R k ^ 2) * ∑ p : J, v p ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ classSize k ^ 2 / classThreshold R k ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_left hv (by positivity :
            0 ≤ classSize k ^ 2 / classThreshold R k ^ 2)]

/-- Pointwise comparison between the capped complete-event exponential-sum increment and the
smooth auxiliary increment $\mathcal{H}(\gamma, v)$. -/
theorem cappedIncrement_le_smoothIncrement {A J : Type*} [Fintype A] [Fintype J]
    (R : ℝ) (k : ℕ) (j : J) (x : J → ℝ) (c u : A → J → ℝ) (ε : A → Sign) (X : A → ℝ)
    (γ : ℝ) (v : J → ℝ) :
    ∑ a : A, slotWeight k (c a) j *
        (min (Real.exp (classLogParam k))
          (X a * Real.exp (classLambda R k *
            (regDiscrepancy (classBeta R k) (c a) (u a) (ε a) (x + γ • v) -
              regDiscrepancy (classBeta R k) (c a) (u a) (ε a) x))) - X a) ≤
      smoothIncrement R k j x c ε X γ v := by
  rw [smoothIncrement_def]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hexp :
      classLambda R k *
          (regDiscrepancy (classBeta R k) (c a) (u a) (ε a) (x + γ • v) -
            regDiscrepancy (classBeta R k) (c a) (u a) (ε a) x) =
        classLambda R k * γ * localLinearResp R k x (c a) (ε a) v -
          classLambda R k * classBeta R k * γ ^ 2 * localQuadResp (c a) v := by
    rw [regDiscrepancy_add_smul_sub, localLinearResp_def, localQuadResp_def]
    ring
  rw [hexp]
  have hmin :
      min (Real.exp (classLogParam k))
          (X a * Real.exp (classLambda R k * γ * localLinearResp R k x (c a) (ε a) v -
            classLambda R k * classBeta R k * γ ^ 2 * localQuadResp (c a) v)) - X a ≤
        X a * (Real.exp (classLambda R k * γ * localLinearResp R k x (c a) (ε a) v -
          classLambda R k * classBeta R k * γ ^ 2 * localQuadResp (c a) v) - 1) := by
    linarith [min_le_right (Real.exp (classLogParam k))
      (X a * Real.exp (classLambda R k * γ * localLinearResp R k x (c a) (ε a) v -
        classLambda R k * classBeta R k * γ ^ 2 * localQuadResp (c a) v))]
  nlinarith [slotWeight_nonneg k (c a) j]

/-! ### Exact second derivative and covariance cancellation -/

private noncomputable def smoothOmega {A J : Type*} (R : ℝ) (k : ℕ) (j : J) (c : A → J → ℝ)
    (X : A → ℝ) : A → ℝ :=
  fun a ↦ slotWeight k (c a) j * X a / classNormK R k

private noncomputable def smoothP {A J : Type*} [Fintype J] (R : ℝ) (k : ℕ) (x : J → ℝ)
    (c : A → J → ℝ) (ε : A → Sign) (v : J → ℝ) : A → ℝ :=
  fun a ↦ classLambda R k * localLinearResp R k x (c a) (ε a) v

private noncomputable def smoothQ {A J : Type*} [Fintype J] (R : ℝ) (k : ℕ) (c : A → J → ℝ)
    (v : J → ℝ) : A → ℝ :=
  fun a ↦ classLambda R k * classBeta R k * localQuadResp (c a) v

private lemma smoothIncrement_div_eq_quadExpSum {A J : Type*} [Fintype A] [Fintype J] (R : ℝ)
    (k : ℕ) (j : J) (x : J → ℝ) (c : A → J → ℝ) (ε : A → Sign) (X : A → ℝ) (t : ℝ)
    (v : J → ℝ) :
    smoothIncrement R k j x c ε X t v / classNormK R k =
      quadExpSum (smoothOmega R k j c X) (smoothP R k x c ε v) (smoothQ R k c v) t := by
  rw [smoothIncrement_def, quadExpSum_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only [smoothOmega, smoothP, smoothQ]
  have hexp :
      classLambda R k * t * localLinearResp R k x (c a) (ε a) v -
          classLambda R k * classBeta R k * t ^ 2 * localQuadResp (c a) v =
        classLambda R k * localLinearResp R k x (c a) (ε a) v * t -
          classLambda R k * classBeta R k * localQuadResp (c a) v * t ^ 2 := by ring
  rw [hexp, mul_div_right_comm]

private lemma iteratedDeriv_sum_const_mul {V : Type*} (s : Finset V) (w : V → ℝ)
    (g : V → ℝ → ℝ) (hg : ∀ v ∈ s, ContDiff ℝ ⊤ (g v)) :
    ∀ (n : ℕ) (t : ℝ),
      iteratedDeriv n (fun y ↦ ∑ v ∈ s, w v * g v y) t =
        ∑ v ∈ s, w v * iteratedDeriv n (g v) t
  | 0, t => by simp only [iteratedDeriv_zero]
  | n + 1, t => by
      have ih : iteratedDeriv n (fun y ↦ ∑ v ∈ s, w v * g v y) =
          fun y ↦ ∑ v ∈ s, w v * iteratedDeriv n (g v) y :=
        funext (iteratedDeriv_sum_const_mul s w g hg n)
      have hderiv : HasDerivAt (fun y ↦ ∑ v ∈ s, w v * iteratedDeriv n (g v) y)
          (∑ v ∈ s, w v * iteratedDeriv (n + 1) (g v) t) t := by
        refine HasDerivAt.fun_sum fun v hv ↦ ?_
        have hdiff : Differentiable ℝ (iteratedDeriv n (g v)) :=
          (hg v hv).differentiable_iteratedDeriv n (WithTop.coe_lt_top (n : ℕ∞))
        have hd : HasDerivAt (iteratedDeriv n (g v)) (iteratedDeriv (n + 1) (g v) t) t := by
          rw [iteratedDeriv_succ]
          exact (hdiff t).hasDerivAt
        exact hd.const_mul (w v)
      rw [iteratedDeriv_succ, ih, hderiv.deriv]

private lemma iteratedDeriv_smoothOuter_eq {A J : Type*} [Fintype A] [Fintype J]
    (L : DirectionLaw J) (R : ℝ) (k : ℕ) (j : J) (x : J → ℝ) (c : A → J → ℝ) (ε : A → Sign)
    (X : A → ℝ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (smoothOuter L R k j x c ε X) t =
      L.expect (fun v ↦ iteratedDeriv n
        (fun s ↦ Real.exp (quadExpSum (smoothOmega R k j c X) (smoothP R k x c ε v)
          (smoothQ R k c v) s)) t) := by
  have hfun : smoothOuter L R k j x c ε X =
      fun y ↦ ∑ v ∈ L.atoms, L.prob v *
        Real.exp (quadExpSum (smoothOmega R k j c X) (smoothP R k x c ε v)
          (smoothQ R k c v) y) := by
    ext y
    simp only [smoothOuter_def, DirectionLaw.expect_def, smul_eq_mul,
      smoothIncrement_div_eq_quadExpSum]
  rw [hfun, DirectionLaw.expect_def]
  simp only [smul_eq_mul]
  exact iteratedDeriv_sum_const_mul L.atoms L.prob _
    (fun v _ ↦ contDiff_exp_quadExpSum _ _ _) n t

/-- The outer exponential expectation $t \mapsto F(t)$ is $C^4$ smooth on $\mathbb{R}$. -/
theorem contDiff_smoothOuter {A J : Type*} [Fintype A] [Fintype J] (L : DirectionLaw J)
    (R : ℝ) (k : ℕ) (j : J) (x : J → ℝ) (c : A → J → ℝ) (ε : A → Sign) (X : A → ℝ) :
    ContDiff ℝ 4 (smoothOuter L R k j x c ε X) := by
  have hfun : smoothOuter L R k j x c ε X =
      fun t ↦ ∑ v ∈ L.atoms, L.prob v *
        Real.exp (quadExpSum (smoothOmega R k j c X) (smoothP R k x c ε v)
          (smoothQ R k c v) t) := by
    ext t
    simp only [smoothOuter_def, DirectionLaw.expect_def, smul_eq_mul,
      smoothIncrement_div_eq_quadExpSum]
  rw [hfun]
  refine ContDiff.sum fun v _ ↦ contDiff_const.mul ?_
  exact (contDiff_exp_quadExpSum _ _ _).of_le le_top

/-- Normalization $F(0) = 1$ of `smoothOuter` under any probability `DirectionLaw`. -/
theorem smoothOuter_zero {A J : Type*} [Fintype A] [Fintype J] {L : DirectionLaw J}
    {Q : Matrix J J ℝ} (hL : IsSymmetricUnitLaw L Q) (R : ℝ) (k : ℕ) (j : J) (x : J → ℝ)
    (c : A → J → ℝ) (ε : A → Sign) (X : A → ℝ) :
    smoothOuter L R k j x c ε X 0 = 1 := by
  rw [smoothOuter_def]
  have hzero : ∀ v : J → ℝ,
      Real.exp (smoothIncrement R k j x c ε X 0 v / classNormK R k) = 1 := fun v ↦ by
    rw [smoothIncrement_div_eq_quadExpSum, quadExpSum_zero, Real.exp_zero]
  simp_rw [hzero]
  exact hL.expect_const 1

/-- Reversing the auxiliary time sign in `smoothIncrement` negates the direction:
$\mathcal{H}(-t, v) = \mathcal{H}(t, -v)$. -/
theorem smoothIncrement_neg_left {A J : Type*} [Fintype A] [Fintype J] (R : ℝ) (k : ℕ) (j : J)
    (x : J → ℝ) (c : A → J → ℝ) (ε : A → Sign) (X : A → ℝ) (t : ℝ) (v : J → ℝ) :
    smoothIncrement R k j x c ε X (-t) v = smoothIncrement R k j x c ε X t (-v) := by
  rw [smoothIncrement_def, smoothIncrement_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hlin : localLinearResp R k x (c a) (ε a) (-v) =
      -localLinearResp R k x (c a) (ε a) v := by
    rw [localLinearResp_def, localLinearResp_def, dotProduct_neg]
  have hquad : localQuadResp (c a) (-v) = localQuadResp (c a) v := by
    simp only [localQuadResp_def, Pi.neg_apply, neg_sq]
  rw [hlin, hquad]
  congr 2
  congr 1
  ring

/-- Evenness $F(-t) = F(t)$ of `smoothOuter` under a centrally symmetric direction law. -/
theorem smoothOuter_even {A J : Type*} [Fintype A] [Fintype J] {L : DirectionLaw J}
    {Q : Matrix J J ℝ} (hL : IsSymmetricUnitLaw L Q) (R : ℝ) (k : ℕ) (j : J) (x : J → ℝ)
    (c : A → J → ℝ) (ε : A → Sign) (X : A → ℝ) (t : ℝ) :
    smoothOuter L R k j x c ε X (-t) = smoothOuter L R k j x c ε X t := by
  rw [smoothOuter_def, smoothOuter_def]
  simp_rw [smoothIncrement_neg_left]
  exact hL.expect_neg_comp_eq
    (fun v ↦ Real.exp (smoothIncrement R k j x c ε X t v / classNormK R k))

private lemma expect_const_mul {J : Type*} (L : DirectionLaw J) (c : ℝ) (f : (J → ℝ) → ℝ) :
    L.expect (fun v ↦ c * f v) = c * L.expect f := by
  simpa only [smul_eq_mul] using L.expect_smul c f

private lemma expect_finset_sum {J α : Type*} (L : DirectionLaw J) (s : Finset α)
    (f : α → (J → ℝ) → ℝ) :
    L.expect (fun v ↦ ∑ a ∈ s, f a v) = ∑ a ∈ s, L.expect (f a) := by
  simp only [DirectionLaw.expect_def, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

private lemma expect_localLinearResp_mul {A J : Type*} [Fintype J] {L : DirectionLaw J}
    {Q : Matrix J J ℝ} (hL : IsSymmetricUnitLaw L Q) (R : ℝ) (k : ℕ) (x : J → ℝ)
    (c : A → J → ℝ) (ε : A → Sign) (a b : A) :
    L.expect (fun v ↦ localLinearResp R k x (c a) (ε a) v *
      localLinearResp R k x (c b) (ε b) v) = localRespCov R k x c ε Q a b := by
  set ea := movingGrad (classBeta R k) (c a) (ε a) x
  set eb := movingGrad (classBeta R k) (c b) (ε b) x
  have hexpand : ∀ v : J → ℝ,
      localLinearResp R k x (c a) (ε a) v * localLinearResp R k x (c b) (ε b) v =
        ∑ p : J, ∑ q : J, (ea p * eb q) * (v p * v q) := fun v ↦ by
    rw [localLinearResp_def, localLinearResp_def, dotProduct, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  simp_rw [hexpand]
  rw [expect_finset_sum]
  have hinner : ∀ p : J,
      L.expect (fun v ↦ ∑ q : J, (ea p * eb q) * (v p * v q)) =
        ea p * ∑ q : J, Q p q * eb q := fun p ↦ by
    rw [expect_finset_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [expect_const_mul, ← L.cov_apply p q, hL.cov_eq]
    ring
  simp_rw [hinner]
  rw [localRespCov_apply]
  rfl

private lemma expect_localLinearResp_sq {A J : Type*} [Fintype J] {L : DirectionLaw J}
    {Q : Matrix J J ℝ} (hL : IsSymmetricUnitLaw L Q) (R : ℝ) (k : ℕ) (x : J → ℝ)
    (c : A → J → ℝ) (ε : A → Sign) (a : A) :
    L.expect (fun v ↦ localLinearResp R k x (c a) (ε a) v ^ 2) =
      localRespCov R k x c ε Q a a := by
  simp_rw [sq]
  exact expect_localLinearResp_mul hL R k x c ε a a

private lemma expect_localQuadResp {J : Type*} [Fintype J] {L : DirectionLaw J}
    {Q : Matrix J J ℝ} (hL : IsSymmetricUnitLaw L Q) (c : J → ℝ) :
    L.expect (localQuadResp c) = localDiagEnergy c Q := by
  have hexpand : localQuadResp c = fun v ↦ ∑ p : J, c p ^ 2 * (v p * v p) := by
    ext v; rw [localQuadResp_def]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexpand, expect_finset_sum, localDiagEnergy_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [expect_const_mul, ← L.cov_apply p p, hL.cov_eq]

/-- Direct second-derivative expansion of `smoothOuter` at $t = 0$:
$(K_k)^2 F''(0) = -2 \lambda_k \beta_k K_k \sum_a r_a D_a + \lambda_k^2 K_k S +
\lambda_k^2 r^{\mathsf T} C r$. -/
theorem second_deriv_zero_direct {A J : Type*} [Fintype A] [Fintype J] {L : DirectionLaw J}
    {Q : Matrix J J ℝ} (hL : IsSymmetricUnitLaw L Q) {R : ℝ} (hR : 0 ≤ R) (k : ℕ) (j : J)
    (x : J → ℝ) (c : A → J → ℝ) (ε : A → Sign) (X : A → ℝ) :
    let r : A → ℝ := fun a ↦ slotWeight k (c a) j * X a
    let C := localRespCov R k x c ε Q
    (classNormK R k) ^ 2 * iteratedDeriv 2 (smoothOuter L R k j x c ε X) 0 =
      -2 * classLambda R k * classBeta R k * classNormK R k *
          (∑ a : A, r a * localDiagEnergy (c a) Q) +
        (classLambda R k) ^ 2 * classNormK R k * localCovSum R k j x c ε X Q +
        (classLambda R k) ^ 2 * (r ⬝ᵥ (C *ᵥ r)) := by
  intro r C
  have hK_ne : classNormK R k ≠ 0 := (classNormK_pos hR k).ne'
  rw [iteratedDeriv_smoothOuter_eq]
  simp_rw [iteratedDeriv_two_exp_quadExpSum_zero]
  have hK_ω : ∀ a : A, classNormK R k * smoothOmega R k j c X a = r a := fun a ↦
    mul_div_cancel₀ (r a) hK_ne
  have hpointwise : ∀ v : J → ℝ,
      (classNormK R k) ^ 2 *
          ((∑ a : A, smoothOmega R k j c X a * smoothP R k x c ε v a) ^ 2 +
            ∑ a : A, smoothOmega R k j c X a *
              (smoothP R k x c ε v a ^ 2 - 2 * smoothQ R k c v a)) =
        (classLambda R k) ^ 2 *
            (∑ a : A, ∑ b : A, (r a * r b) *
              (localLinearResp R k x (c a) (ε a) v * localLinearResp R k x (c b) (ε b) v)) +
          ∑ a : A, (classNormK R k * r a) *
            ((classLambda R k) ^ 2 * localLinearResp R k x (c a) (ε a) v ^ 2 -
              2 * classLambda R k * classBeta R k * localQuadResp (c a) v) := fun v ↦ by
    have h1 : classNormK R k * (∑ a : A, smoothOmega R k j c X a * smoothP R k x c ε v a) =
        classLambda R k * ∑ a : A, r a * localLinearResp R k x (c a) (ε a) v := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only [smoothP]
      linear_combination (classLambda R k * localLinearResp R k x (c a) (ε a) v) * hK_ω a
    have hsq_sum :
        (∑ a : A, r a * localLinearResp R k x (c a) (ε a) v) ^ 2 =
          ∑ a : A, ∑ b : A, (r a * r b) *
            (localLinearResp R k x (c a) (ε a) v * localLinearResp R k x (c b) (ε b) v) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    have h2 :
        (classNormK R k) ^ 2 *
            (∑ a : A, smoothOmega R k j c X a *
              (smoothP R k x c ε v a ^ 2 - 2 * smoothQ R k c v a)) =
          ∑ a : A, (classNormK R k * r a) *
            ((classLambda R k) ^ 2 * localLinearResp R k x (c a) (ε a) v ^ 2 -
              2 * classLambda R k * classBeta R k * localQuadResp (c a) v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only [smoothP, smoothQ]
      linear_combination (classNormK R k *
        ((classLambda R k) ^ 2 * localLinearResp R k x (c a) (ε a) v ^ 2 -
          2 * classLambda R k * classBeta R k * localQuadResp (c a) v)) * hK_ω a
    calc (classNormK R k) ^ 2 *
            ((∑ a : A, smoothOmega R k j c X a * smoothP R k x c ε v a) ^ 2 +
              ∑ a : A, smoothOmega R k j c X a *
                (smoothP R k x c ε v a ^ 2 - 2 * smoothQ R k c v a))
        = (classNormK R k * ∑ a : A, smoothOmega R k j c X a * smoothP R k x c ε v a) ^ 2 +
            (classNormK R k) ^ 2 *
              ∑ a : A, smoothOmega R k j c X a *
                (smoothP R k x c ε v a ^ 2 - 2 * smoothQ R k c v a) := by ring
      _ = _ := by rw [h1, h2, mul_pow, hsq_sum]
  rw [← expect_const_mul]
  simp_rw [hpointwise]
  rw [L.expect_add]
  have houter :
      L.expect (fun v ↦ (classLambda R k) ^ 2 *
          ∑ a : A, ∑ b : A, (r a * r b) *
            (localLinearResp R k x (c a) (ε a) v * localLinearResp R k x (c b) (ε b) v)) =
        (classLambda R k) ^ 2 * (r ⬝ᵥ (C *ᵥ r)) := by
    rw [expect_const_mul]
    congr 1
    rw [expect_finset_sum]
    have hquad_form : r ⬝ᵥ (C *ᵥ r) = ∑ a : A, ∑ b : A, (r a * r b) * C a b := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hquad_form]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [expect_finset_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [expect_const_mul, expect_localLinearResp_mul hL R k x c ε a b]
  have hdiag :
      L.expect (fun v ↦ ∑ a : A, (classNormK R k * r a) *
          ((classLambda R k) ^ 2 * localLinearResp R k x (c a) (ε a) v ^ 2 -
            2 * classLambda R k * classBeta R k * localQuadResp (c a) v)) =
        (classLambda R k) ^ 2 * classNormK R k * localCovSum R k j x c ε X Q -
          2 * classLambda R k * classBeta R k * classNormK R k *
            ∑ a : A, r a * localDiagEnergy (c a) Q := by
    rw [expect_finset_sum, localCovSum_def]
    have hterm : ∀ a : A,
        L.expect (fun v ↦ (classNormK R k * r a) *
            ((classLambda R k) ^ 2 * localLinearResp R k x (c a) (ε a) v ^ 2 -
              2 * classLambda R k * classBeta R k * localQuadResp (c a) v)) =
          (classLambda R k) ^ 2 * classNormK R k * (r a * C a a) -
            2 * classLambda R k * classBeta R k * classNormK R k *
              (r a * localDiagEnergy (c a) Q) := fun a ↦ by
      have hsplit : (fun v ↦ (classNormK R k * r a) *
            ((classLambda R k) ^ 2 * localLinearResp R k x (c a) (ε a) v ^ 2 -
              2 * classLambda R k * classBeta R k * localQuadResp (c a) v)) =
          fun v ↦ ((classNormK R k * r a * (classLambda R k) ^ 2) *
              localLinearResp R k x (c a) (ε a) v ^ 2) +
            ((-2 * classLambda R k * classBeta R k * classNormK R k * r a) *
              localQuadResp (c a) v) := by ext v; ring
      rw [hsplit, L.expect_add, expect_const_mul, expect_const_mul,
        expect_localLinearResp_sq hL R k x c ε a, expect_localQuadResp hL (c a)]
      ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [houter, hdiag]
  ring

private lemma four_mul_coordSI_mul_classTheta (R : ℝ) (k : ℕ) :
    4 * coordSI * classTheta R k = classBeta R k := by
  have hs : 0 < classSize k := classSize_pos k
  have heta : 0 < coordSI := coordSI_pos
  rw [classTheta_def, classBeta_def]
  field_simp [hs.ne', heta.ne']
  ring

private lemma localRespCov_diag_nonneg {A J : Type*} [Fintype J] {Q : Matrix J J ℝ}
    (hQ_psd : Q.PosSemidef) (R : ℝ) (k : ℕ) (x : J → ℝ) (c : A → J → ℝ) (ε : A → Sign)
    (a : A) :
    0 ≤ localRespCov R k x c ε Q a a := by
  rw [localRespCov_apply]
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ_psd).2
    (movingGrad (classBeta R k) (c a) (ε a) x)
  simpa only [star_trivial] using h

private lemma localRespCov_diag_le_four_mul {A J : Type*} [Fintype J] [DecidableEq J]
    {R : ℝ} (hR : 0 ≤ R) {k : ℕ} {x : J → ℝ} (hx : x ∈ Set.Icc (-1 : J → ℝ) 1)
    {c : A → J → ℝ} (hc_inf : ∀ a : A, ∀ p : J, |c a p| ≤ classSize k / classThreshold R k)
    (ε : A → Sign) {Q : Matrix J J ℝ} (hQ_psd : Q.PosSemidef)
    (hQ_coord : Q ≤ coordSI • diagMat Q) (a : A) :
    localRespCov R k x c ε Q a a ≤ 4 * coordSI * localDiagEnergy (c a) Q := by
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ_psd.isHermitian
  set e := movingGrad (classBeta R k) (c a) (ε a) x
  have hquad := (le_smul_diagMat_iff hQ_symm).mp hQ_coord e
  rw [localRespCov_apply, localDiagEnergy_def]
  calc e ⬝ᵥ (Q *ᵥ e)
      ≤ coordSI * ∑ p : J, e p ^ 2 * Q p p := hquad
    _ ≤ coordSI * ∑ p : J, (4 * c a p ^ 2) * Q p p := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) coordSI_pos.le
        have hxp : |x p| ≤ 1 := abs_le.mpr ⟨(Set.mem_Icc.mp hx).1 p, (Set.mem_Icc.mp hx).2 p⟩
        have habs := abs_movingGrad_le_two_mul_abs (ε a) (classBeta_pos hR k).le
          (two_mul_classBeta_mul_abs_le_one hR (hc_inf a p)) hxp
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [sq_abs] at hsq
        have h4 : e p ^ 2 ≤ 4 * c a p ^ 2 := by
          calc e p ^ 2 ≤ (2 * |c a p|) ^ 2 := hsq
            _ = 4 * |c a p| ^ 2 := by ring
            _ = 4 * c a p ^ 2 := by rw [sq_abs]
        exact mul_le_mul_of_nonneg_right h4 hQ_psd.diag_nonneg
    _ = 4 * coordSI * ∑ p : J, c a p ^ 2 * Q p p := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity of all three covariance slacks and the exact second-derivative cancellation
identity
$(K_k)^2 F''(0) = -2 \lambda_k \theta_k K_k \Delta_{\mathrm{coord}} -
\lambda_k^2 \Delta_{\mathrm{aff}} - \lambda_k^2 \Delta_{\mathrm{cap}}$. -/
theorem slacks_nonneg_and_second_deriv_zero {A J : Type*} [Fintype A] [Fintype J]
    [DecidableEq A] [DecidableEq J] {L : DirectionLaw J} {Q : Matrix J J ℝ}
    {R : ℝ} (hR : 0 ≤ R) {k : ℕ} (j : J) {x : J → ℝ} (hx : x ∈ Set.Icc (-1 : J → ℝ) 1)
    {c : A → J → ℝ} {ε : A → Sign} {X : A → ℝ}
    (hX_nonneg : ∀ a : A, 0 ≤ X a) (hX_le : ∀ a : A, X a ≤ Real.exp (classLogParam k))
    (hc_inf : ∀ a : A, ∀ p : J, |c a p| ≤ classSize k / classThreshold R k)
    (hL : IsSymmetricUnitLaw L Q) (hQ_psd : Q.PosSemidef)
    (hQ_coord : Q ≤ coordSI • diagMat Q)
    (hC_aff : localRespCov R k x c ε Q ≤ affineSI k • diagMat (localRespCov R k x c ε Q)) :
    (0 ≤ coordSlack R k j x c ε X Q ∧
      0 ≤ affineSlack R k j x c ε X Q ∧
      0 ≤ capSlack R k j x c ε X Q) ∧
    (classNormK R k) ^ 2 * iteratedDeriv 2 (smoothOuter L R k j x c ε X) 0 =
      -2 * classLambda R k * classTheta R k * classNormK R k * coordSlack R k j x c ε X Q -
        (classLambda R k) ^ 2 * affineSlack R k j x c ε X Q -
        (classLambda R k) ^ 2 * capSlack R k j x c ε X Q := by
  have hs : 0 < classSize k := classSize_pos k
  have hB : 0 < classThreshold R k := classThreshold_pos hR k
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ_psd.isHermitian
  set r : A → ℝ := fun a ↦ slotWeight k (c a) j * X a
  set C := localRespCov R k x c ε Q
  have hr_nonneg : ∀ a : A, 0 ≤ r a := fun a ↦
    mul_nonneg (slotWeight_nonneg k (c a) j) (hX_nonneg a)
  have hcoord : 0 ≤ coordSlack R k j x c ε X Q := by
    rw [coordSlack_def]
    refine Finset.sum_nonneg fun a _ ↦ mul_nonneg (hr_nonneg a) ?_
    linarith [localRespCov_diag_le_four_mul hR hx hc_inf ε hQ_psd hQ_coord a]
  have hC_symm : C.IsSymm := by
    dsimp only [C]
    rw [Matrix.IsSymm, localRespCov_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hQ_symm.eq, Matrix.mul_assoc]
  have haff : 0 ≤ affineSlack R k j x c ε X Q := by
    rw [affineSlack_def]
    have hquad := (le_smul_diagMat_iff hC_symm).mp hC_aff r
    linarith
  have hcap : 0 ≤ capSlack R k j x c ε X Q := by
    rw [capSlack_def]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun a _ ↦ ?_
    have hCaa : 0 ≤ C a a := localRespCov_diag_nonneg hQ_psd R k x c ε a
    have hq_cap : affineSI k * slotWeight k (c a) j ≤ classRho R k := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hc_inf a j) 2
      rw [sq_abs] at hsq
      rw [affineSI_def, slotWeight_apply, classRho_def]
      calc (1973 / (100 * classSize k)) * (c a j ^ 2 / classSize k)
          ≤ (1973 / (100 * classSize k)) *
              ((classSize k / classThreshold R k) ^ 2 / classSize k) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq hs.le) (by positivity)
        _ = 1973 / (100 * classThreshold R k ^ 2) := by field_simp [hs.ne', hB.ne']
    have hr_cap : affineSI k * r a ≤ classRho R k * Real.exp (classLogParam k) := by
      calc affineSI k * (slotWeight k (c a) j * X a)
          = (affineSI k * slotWeight k (c a) j) * X a := by ring
        _ ≤ classRho R k * Real.exp (classLogParam k) :=
            mul_le_mul hq_cap (hX_le a) (hX_nonneg a) (classRho_pos hR k).le
    have hr_sq := mul_le_mul_of_nonneg_right hr_cap (hr_nonneg a)
    nlinarith
  refine ⟨⟨hcoord, haff, hcap⟩, ?_⟩
  rw [second_deriv_zero_direct hL hR k j x c ε X, coordSlack_def, affineSlack_def, capSlack_def,
    localCovSum_def]
  have hβ_eq : classBeta R k = 4 * coordSI * classTheta R k :=
    (four_mul_coordSI_mul_classTheta R k).symm
  have hle : classLambda R k ≤ classTheta R k := classLambda_le_classTheta hR k
  have hlam : 0 < classLambda R k := classLambda_pos hR k
  have hden : 2 * (classTheta R k - classLambda R k / 2) ≠ 0 := by linarith
  have hK_norm :
      2 * (classTheta R k - classLambda R k / 2) * classNormK R k =
        classLambda R k * classRho R k * Real.exp (classLogParam k) := by
    rw [classNormK_def]; exact mul_div_cancel₀ _ hden
  have hcancel :
      (-2 * classLambda R k * classTheta R k * classNormK R k +
          (classLambda R k) ^ 2 * classNormK R k +
          (classLambda R k) ^ 2 * classRho R k * Real.exp (classLogParam k)) = 0 := by
    nlinarith [hK_norm]
  have hcoord_split :
      ∑ a : A, r a * (4 * coordSI * localDiagEnergy (c a) Q - C a a) =
        4 * coordSI * (∑ a : A, r a * localDiagEnergy (c a) Q) - ∑ a : A, r a * C a a := by
    rw [show (∑ a : A, r a * (4 * coordSI * localDiagEnergy (c a) Q - C a a)) =
        ∑ a : A, (4 * coordSI * (r a * localDiagEnergy (c a) Q) - r a * C a a) from
      Finset.sum_congr rfl fun _ _ ↦ by ring, Finset.sum_sub_distrib, ← Finset.mul_sum]
  dsimp only
  rw [hcoord_split, hβ_eq]
  linear_combination (∑ a : A, r a * C a a) * hcancel

/-! ### Negative curvature from the coordinate buffer -/

/-- Normalized weighted energy
$\mathcal{D} = \frac{1}{K_k} \sum_{a \in A} (q_a^{(j)} X_a) D_a$. -/
noncomputable def weightedEnergy {A J : Type*} [Fintype A] [Fintype J] (R : ℝ) (k : ℕ) (j : J)
    (c : A → J → ℝ) (X : A → ℝ) (Q : Matrix J J ℝ) : ℝ :=
  (1 / classNormK R k) * ∑ a : A, (slotWeight k (c a) j * X a) * localDiagEnergy (c a) Q

lemma weightedEnergy_def {A J : Type*} [Fintype A] [Fintype J] (R : ℝ) (k : ℕ) (j : J)
    (c : A → J → ℝ) (X : A → ℝ) (Q : Matrix J J ℝ) :
    weightedEnergy R k j c X Q =
      (1 / classNormK R k) *
        ∑ a : A, (slotWeight k (c a) j * X a) * localDiagEnergy (c a) Q := by rfl

/-- Nonnegativity $\mathcal{D} \ge 0$ of `weightedEnergy` when $0 \le R$, $X_a \ge 0$, and
$Q \succeq 0$. -/
theorem weightedEnergy_nonneg {A J : Type*} [Fintype A] [Fintype J] {R : ℝ} (hR : 0 ≤ R)
    {k : ℕ} (j : J) (c : A → J → ℝ) {X : A → ℝ} (hX_nonneg : ∀ a : A, 0 ≤ X a)
    {Q : Matrix J J ℝ} (hQ_psd : Q.PosSemidef) :
    0 ≤ weightedEnergy R k j c X Q := by
  rw [weightedEnergy_def]
  have hK : 0 < classNormK R k := classNormK_pos hR k
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ ↦ ?_)
  refine mul_nonneg (mul_nonneg (slotWeight_nonneg k (c a) j) (hX_nonneg a)) ?_
  rw [localDiagEnergy_def]
  exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (sq_nonneg _) hQ_psd.diag_nonneg

/-- Buffered response variance bound $C_{aa} \le \eta (2 - \delta)^2 D_a$ when $Q$ vanishes on
coordinates with $|x(p)| > 1 - \delta$ and $\delta \le 1$. -/
theorem localRespCov_diag_le_buffer {A J : Type*} [Fintype J] [DecidableEq J]
    {R δ : ℝ} (hR : 0 ≤ R) (hδ1 : δ ≤ 1) {k : ℕ} {x : J → ℝ}
    {c : A → J → ℝ} (hc_inf : ∀ a : A, ∀ p : J, |c a p| ≤ classSize k / classThreshold R k)
    (ε : A → Sign) {Q : Matrix J J ℝ} (hQ_psd : Q.PosSemidef)
    (hQ_coord : Q ≤ coordSI • diagMat Q) (hQ_supp : ∀ p : J, 1 - δ < |x p| → Q p p = 0)
    (a : A) :
    localRespCov R k x c ε Q a a ≤ coordSI * (2 - δ) ^ 2 * localDiagEnergy (c a) Q := by
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ_psd.isHermitian
  set e := movingGrad (classBeta R k) (c a) (ε a) x
  have hquad := (le_smul_diagMat_iff hQ_symm).mp hQ_coord e
  rw [localRespCov_apply, localDiagEnergy_def]
  calc e ⬝ᵥ (Q *ᵥ e)
      ≤ coordSI * ∑ p : J, e p ^ 2 * Q p p := hquad
    _ ≤ coordSI * ∑ p : J, ((2 - δ) ^ 2 * c a p ^ 2) * Q p p := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) coordSI_pos.le
        rcases le_or_gt |x p| (1 - δ) with hxp | hxp
        · have habs := abs_movingGrad_le_of_buffer (ε a) (classBeta_pos hR k).le
            (two_mul_classBeta_mul_abs_le_one hR (hc_inf a p)) hxp hδ1
          have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rw [sq_abs, mul_pow, sq_abs] at hsq
          exact mul_le_mul_of_nonneg_right hsq hQ_psd.diag_nonneg
        · rw [hQ_supp p hxp, mul_zero, mul_zero]
    _ = coordSI * (2 - δ) ^ 2 * ∑ p : J, c a p ^ 2 * Q p p := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Lower bound $\Delta_{\mathrm{coord}} \ge \eta (4 \delta - \delta^2) K_k \mathcal{D}$ on the
coordinate slack when $Q$ is supported on $\{p : |x(p)| \le 1 - \delta\}$. -/
theorem coordSlack_ge_buffer {A J : Type*} [Fintype A] [Fintype J] [DecidableEq J]
    {R δ : ℝ} (hR : 0 ≤ R) (hδ1 : δ ≤ 1) {k : ℕ} (j : J) {x : J → ℝ}
    {c : A → J → ℝ} (hc_inf : ∀ a : A, ∀ p : J, |c a p| ≤ classSize k / classThreshold R k)
    (ε : A → Sign) {X : A → ℝ} (hX_nonneg : ∀ a : A, 0 ≤ X a)
    {Q : Matrix J J ℝ} (hQ_psd : Q.PosSemidef) (hQ_coord : Q ≤ coordSI • diagMat Q)
    (hQ_supp : ∀ p : J, 1 - δ < |x p| → Q p p = 0) :
    coordSI * (4 * δ - δ ^ 2) * classNormK R k * weightedEnergy R k j c X Q ≤
      coordSlack R k j x c ε X Q := by
  have hK_ne : classNormK R k ≠ 0 := (classNormK_pos hR k).ne'
  rw [weightedEnergy_def, coordSlack_def]
  have hcancel :
      coordSI * (4 * δ - δ ^ 2) * classNormK R k *
          ((1 / classNormK R k) *
            ∑ a : A, (slotWeight k (c a) j * X a) * localDiagEnergy (c a) Q) =
        ∑ a : A, (slotWeight k (c a) j * X a) *
          (coordSI * (4 * δ - δ ^ 2) * localDiagEnergy (c a) Q) := by
    calc coordSI * (4 * δ - δ ^ 2) * classNormK R k *
            ((1 / classNormK R k) *
              ∑ a : A, (slotWeight k (c a) j * X a) * localDiagEnergy (c a) Q)
        = coordSI * (4 * δ - δ ^ 2) *
            ∑ a : A, (slotWeight k (c a) j * X a) * localDiagEnergy (c a) Q := by
          field_simp [hK_ne]
      _ = ∑ a : A, (slotWeight k (c a) j * X a) *
            (coordSI * (4 * δ - δ ^ 2) * localDiagEnergy (c a) Q) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcancel]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (slotWeight_nonneg k (c a) j) (hX_nonneg a))
  have hbuf := localRespCov_diag_le_buffer hR hδ1 hc_inf ε hQ_psd hQ_coord hQ_supp a
  linarith [show 4 * coordSI * localDiagEnergy (c a) Q -
      coordSI * (2 - δ) ^ 2 * localDiagEnergy (c a) Q =
    coordSI * (4 * δ - δ ^ 2) * localDiagEnergy (c a) Q by ring]

/-- Buffered negative curvature estimate
$F''(0) \le -\frac{\lambda_k \beta_k}{2} (4 \delta - \delta^2) \mathcal{D}$ when $Q$ vanishes
outside $\{p : |x(p)| \le 1 - \delta\}$. -/
theorem second_deriv_zero_le_neg_buffer {A J : Type*} [Fintype A] [Fintype J]
    [DecidableEq A] [DecidableEq J] {L : DirectionLaw J} {Q : Matrix J J ℝ}
    {R δ : ℝ} (hR : 0 ≤ R) (hδ1 : δ ≤ 1) {k : ℕ} (j : J) {x : J → ℝ}
    (hx : x ∈ Set.Icc (-1 : J → ℝ) 1) {c : A → J → ℝ} {ε : A → Sign} {X : A → ℝ}
    (hX_nonneg : ∀ a : A, 0 ≤ X a) (hX_le : ∀ a : A, X a ≤ Real.exp (classLogParam k))
    (hc_inf : ∀ a : A, ∀ p : J, |c a p| ≤ classSize k / classThreshold R k)
    (hL : IsSymmetricUnitLaw L Q) (hQ_psd : Q.PosSemidef)
    (hQ_coord : Q ≤ coordSI • diagMat Q)
    (hC_aff : localRespCov R k x c ε Q ≤ affineSI k • diagMat (localRespCov R k x c ε Q))
    (hQ_supp : ∀ p : J, 1 - δ < |x p| → Q p p = 0) :
    iteratedDeriv 2 (smoothOuter L R k j x c ε X) 0 ≤
      -(classLambda R k * classBeta R k / 2) * (4 * δ - δ ^ 2) * weightedEnergy R k j c X Q := by
  obtain ⟨⟨_, haff, hcap⟩, hid⟩ :=
    slacks_nonneg_and_second_deriv_zero hR j hx hX_nonneg hX_le hc_inf hL hQ_psd hQ_coord hC_aff
  have hbuf := coordSlack_ge_buffer hR hδ1 j hc_inf ε hX_nonneg hQ_psd hQ_coord hQ_supp
  have hlam : 0 < classLambda R k := classLambda_pos hR k
  have hth : 0 < classTheta R k := classTheta_pos hR k
  have hK : 0 < classNormK R k := classNormK_pos hR k
  have hβ_eq : 4 * coordSI * classTheta R k = classBeta R k :=
    four_mul_coordSI_mul_classTheta R k
  have hscaled :
      (classNormK R k) ^ 2 * iteratedDeriv 2 (smoothOuter L R k j x c ε X) 0 ≤
        (classNormK R k) ^ 2 *
          (-(classLambda R k * classBeta R k / 2) * (4 * δ - δ ^ 2) *
            weightedEnergy R k j c X Q) := by
    have hmul := mul_le_mul_of_nonneg_left hbuf
      (by positivity : 0 ≤ 2 * classLambda R k * classTheta R k * classNormK R k)
    have hrhs_eq :
        2 * classLambda R k * classTheta R k * classNormK R k *
            (coordSI * (4 * δ - δ ^ 2) * classNormK R k * weightedEnergy R k j c X Q) =
          (classNormK R k) ^ 2 *
            ((classLambda R k * classBeta R k / 2) * (4 * δ - δ ^ 2) *
              weightedEnergy R k j c X Q) := by rw [← hβ_eq]; ring
    nlinarith [sq_nonneg (classLambda R k)]
  exact le_of_mul_le_mul_left hscaled (sq_pos_of_pos hK)

/-! ### Uniform fourth-derivative schedule parameters and analytic mesh -/

/-- Uniform weight-sum bound $\sigma = 2 e^{L_k} / (s_k K_k)$ for the fourth-derivative estimate
in class $k$. -/
noncomputable def classFourthSigma (R : ℝ) (k : ℕ) : ℝ :=
  2 * Real.exp (classLogParam k) / (classSize k * classNormK R k)

lemma classFourthSigma_def (R : ℝ) (k : ℕ) :
    classFourthSigma R k =
      2 * Real.exp (classLogParam k) / (classSize k * classNormK R k) := by rfl

/-- Uniform linear-coefficient bound $P_0 = \lambda_k (1 + s_k)$ for the fourth-derivative
estimate in class $k$. -/
noncomputable def classFourthP0 (R : ℝ) (k : ℕ) : ℝ :=
  classLambda R k * (1 + classSize k)

lemma classFourthP0_def (R : ℝ) (k : ℕ) :
    classFourthP0 R k = classLambda R k * (1 + classSize k) := by rfl

/-- Uniform quadratic-coefficient bound $Q_0 = \lambda_k s_k / (2 B_k)$ for the fourth-derivative
estimate in class $k$. -/
noncomputable def classFourthQ0 (R : ℝ) (k : ℕ) : ℝ :=
  classLambda R k * classSize k / (2 * classThreshold R k)

lemma classFourthQ0_def (R : ℝ) (k : ℕ) :
    classFourthQ0 R k = classLambda R k * classSize k / (2 * classThreshold R k) := by rfl

/-- Uniform fourth-derivative step-size radius $h_b$ for class $k$ at depth $R$. -/
noncomputable def classHb (R : ℝ) (k : ℕ) : ℝ :=
  fourthHb (classFourthSigma R k) (classFourthP0 R k) (classFourthQ0 R k)

lemma classHb_def (R : ℝ) (k : ℕ) :
    classHb R k =
      fourthHb (classFourthSigma R k) (classFourthP0 R k) (classFourthQ0 R k) := by rfl

/-- Uniform fourth-derivative constant $C_4$ for class $k$ at depth $R$. -/
noncomputable def classC4 (R : ℝ) (k : ℕ) : ℝ :=
  fourthC4 (classFourthSigma R k) (classFourthP0 R k) (classFourthQ0 R k)

lemma classC4_def (R : ℝ) (k : ℕ) :
    classC4 R k =
      fourthC4 (classFourthSigma R k) (classFourthP0 R k) (classFourthQ0 R k) := by rfl

/-- Combined averaged fourth-derivative constant
$\Gamma_4 = C_4 (4 \eta \lambda_k^2 + \lambda_k \beta_k)$ in class $k$. -/
noncomputable def classGamma4 (R : ℝ) (k : ℕ) : ℝ :=
  classC4 R k * (4 * coordSI * classLambda R k ^ 2 + classLambda R k * classBeta R k)

lemma classGamma4_def (R : ℝ) (k : ℕ) :
    classGamma4 R k =
      classC4 R k * (4 * coordSI * classLambda R k ^ 2 + classLambda R k * classBeta R k) := by
  rfl

/-- Uniform analytic step-size mesh
$h_* = \min\{1 / 2, h_b, 6 \lambda_k \beta_k / \Gamma_4\}$ in class $k$. -/
noncomputable def classAnalyticMesh (R : ℝ) (k : ℕ) : ℝ :=
  min (1 / 2 : ℝ) (min (classHb R k) (6 * classLambda R k * classBeta R k / classGamma4 R k))

lemma classAnalyticMesh_def (R : ℝ) (k : ℕ) :
    classAnalyticMesh R k =
      min (1 / 2 : ℝ)
        (min (classHb R k) (6 * classLambda R k * classBeta R k / classGamma4 R k)) := by rfl

private lemma classFourthParams_pos {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    0 < classFourthSigma R k ∧ 0 < classFourthP0 R k ∧ 0 < classFourthQ0 R k := by
  have hs : 0 < classSize k := classSize_pos k
  have hB : 0 < classThreshold R k := classThreshold_pos hR k
  have hlam : 0 < classLambda R k := classLambda_pos hR k
  have hK : 0 < classNormK R k := classNormK_pos hR k
  rw [classFourthSigma_def, classFourthP0_def, classFourthQ0_def]
  exact ⟨by positivity, by positivity, by positivity⟩

/-- Strict positivity $h_b > 0$ of `classHb` for $0 \le R$. -/
theorem classHb_pos {R : ℝ} (hR : 0 ≤ R) (k : ℕ) : 0 < classHb R k := by
  obtain ⟨hσ, hP₀, hQ₀⟩ := classFourthParams_pos hR k
  rw [classHb_def]
  exact fourthHb_pos hσ.le hP₀.le hQ₀.le

/-- Strict positivity $C_4 > 0$ of `classC4` for $0 \le R$. -/
theorem classC4_pos {R : ℝ} (hR : 0 ≤ R) (k : ℕ) : 0 < classC4 R k := by
  obtain ⟨hσ, hP₀, hQ₀⟩ := classFourthParams_pos hR k
  rw [classC4_def]
  exact fourthC4_pos hσ.le hP₀ hQ₀.le

/-- Strict positivity $\Gamma_4 > 0$ of `classGamma4` for $0 \le R$. -/
theorem classGamma4_pos {R : ℝ} (hR : 0 ≤ R) (k : ℕ) : 0 < classGamma4 R k := by
  have hC4 : 0 < classC4 R k := classC4_pos hR k
  have heta : 0 < coordSI := coordSI_pos
  have hlam : 0 < classLambda R k := classLambda_pos hR k
  have hβ : 0 < classBeta R k := classBeta_pos hR k
  rw [classGamma4_def]
  positivity

/-- Strict positivity $h_* > 0$ of `classAnalyticMesh` for $0 \le R$. -/
theorem classAnalyticMesh_pos {R : ℝ} (hR : 0 ≤ R) (k : ℕ) : 0 < classAnalyticMesh R k := by
  have hhb : 0 < classHb R k := classHb_pos hR k
  have hlam : 0 < classLambda R k := classLambda_pos hR k
  have hβ : 0 < classBeta R k := classBeta_pos hR k
  have hΓ : 0 < classGamma4 R k := classGamma4_pos hR k
  rw [classAnalyticMesh_def]
  exact lt_min (by norm_num) (lt_min hhb (by positivity))

/-- The analytic mesh satisfies $h_* \le 1 / 2$. -/
theorem classAnalyticMesh_le_half (R : ℝ) (k : ℕ) : classAnalyticMesh R k ≤ 1 / 2 :=
  min_le_left _ _

/-- Expected fourth-derivative weight identity and upper bound:
$\mathbb{E}_L[W(v)] = \frac{1}{K_k} \sum_a r_a (\lambda_k^2 C_{aa} + \lambda_k \beta_k D_a) \le
(4 \eta \lambda_k^2 + \lambda_k \beta_k) \mathcal{D}$. -/
theorem expect_fourthWeight_eq_and_le {A J : Type*} [Fintype A] [Fintype J] [DecidableEq J]
    {L : DirectionLaw J} {Q : Matrix J J ℝ} {R : ℝ} (hR : 0 ≤ R) {k : ℕ} (j : J)
    {x : J → ℝ} (hx : x ∈ Set.Icc (-1 : J → ℝ) 1)
    {c : A → J → ℝ} (hc_inf : ∀ a : A, ∀ p : J, |c a p| ≤ classSize k / classThreshold R k)
    (ε : A → Sign) {X : A → ℝ} (hX_nonneg : ∀ a : A, 0 ≤ X a)
    (hL : IsSymmetricUnitLaw L Q) (hQ_psd : Q.PosSemidef)
    (hQ_coord : Q ≤ coordSI • diagMat Q) :
    L.expect (fun v ↦ ∑ a : A, (slotWeight k (c a) j * X a / classNormK R k) *
        ((classLambda R k * localLinearResp R k x (c a) (ε a) v) ^ 2 +
          classLambda R k * classBeta R k * localQuadResp (c a) v)) =
      (1 / classNormK R k) * ∑ a : A, (slotWeight k (c a) j * X a) *
        (classLambda R k ^ 2 * localRespCov R k x c ε Q a a +
          classLambda R k * classBeta R k * localDiagEnergy (c a) Q) ∧
    L.expect (fun v ↦ ∑ a : A, (slotWeight k (c a) j * X a / classNormK R k) *
        ((classLambda R k * localLinearResp R k x (c a) (ε a) v) ^ 2 +
          classLambda R k * classBeta R k * localQuadResp (c a) v)) ≤
      (4 * coordSI * classLambda R k ^ 2 + classLambda R k * classBeta R k) *
        weightedEnergy R k j c X Q := by
  have heq :
      L.expect (fun v ↦ ∑ a : A, (slotWeight k (c a) j * X a / classNormK R k) *
          ((classLambda R k * localLinearResp R k x (c a) (ε a) v) ^ 2 +
            classLambda R k * classBeta R k * localQuadResp (c a) v)) =
        (1 / classNormK R k) * ∑ a : A, (slotWeight k (c a) j * X a) *
          (classLambda R k ^ 2 * localRespCov R k x c ε Q a a +
            classLambda R k * classBeta R k * localDiagEnergy (c a) Q) := by
    rw [expect_finset_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    set ωa := slotWeight k (c a) j * X a / classNormK R k
    have hsplit :
        (fun v ↦ ωa * ((classLambda R k * localLinearResp R k x (c a) (ε a) v) ^ 2 +
            classLambda R k * classBeta R k * localQuadResp (c a) v)) =
          fun v ↦ (ωa * classLambda R k ^ 2) * localLinearResp R k x (c a) (ε a) v ^ 2 +
            (ωa * classLambda R k * classBeta R k) * localQuadResp (c a) v := by
      ext v; ring
    rw [hsplit, L.expect_add, expect_const_mul, expect_const_mul,
      expect_localLinearResp_sq hL R k x c ε a, expect_localQuadResp hL (c a)]
    dsimp only [ωa]
    ring
  refine ⟨heq, ?_⟩
  rw [heq, weightedEnergy_def]
  have hK : 0 < classNormK R k := classNormK_pos hR k
  calc (1 / classNormK R k) * ∑ a : A, (slotWeight k (c a) j * X a) *
          (classLambda R k ^ 2 * localRespCov R k x c ε Q a a +
            classLambda R k * classBeta R k * localDiagEnergy (c a) Q)
      ≤ (1 / classNormK R k) * ∑ a : A, (slotWeight k (c a) j * X a) *
          ((4 * coordSI * classLambda R k ^ 2 + classLambda R k * classBeta R k) *
            localDiagEnergy (c a) Q) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (slotWeight_nonneg k (c a) j) (hX_nonneg a))
        have hCaa := localRespCov_diag_le_four_mul hR hx hc_inf ε hQ_psd hQ_coord a
        nlinarith [sq_nonneg (classLambda R k)]
    _ = (4 * coordSI * classLambda R k ^ 2 + classLambda R k * classBeta R k) *
          ((1 / classNormK R k) *
            ∑ a : A, (slotWeight k (c a) j * X a) * localDiagEnergy (c a) Q) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma atom_fourth_deriv_bound {A J : Type*} [Fintype A] [Fintype J] {R : ℝ} (hR : 0 ≤ R)
    {k : ℕ} {j : J} {x : J → ℝ} (hx : x ∈ Set.Icc (-1 : J → ℝ) 1)
    {c : A → J → ℝ} (hc_l2 : ∀ a : A, ∑ p : J, c a p ^ 2 ≤ classSize k)
    (hc_inf : ∀ a : A, ∀ p : J, |c a p| ≤ classSize k / classThreshold R k)
    {ε : A → Sign} {X : A → ℝ} (hX_nonneg : ∀ a : A, 0 ≤ X a)
    (hX_le : ∀ a : A, X a ≤ Real.exp (classLogParam k))
    (hq_sum : ∑ a : A, slotWeight k (c a) j ≤ 2 / classSize k)
    {v : J → ℝ} (hv : ∑ p : J, v p ^ 2 = 1) {t : ℝ} (ht : |t| ≤ classHb R k) :
    |iteratedDeriv 4
        (fun s ↦ Real.exp (quadExpSum (smoothOmega R k j c X) (smoothP R k x c ε v)
          (smoothQ R k c v) s)) t| ≤
      classC4 R k * ∑ a : A, smoothOmega R k j c X a *
        (smoothP R k x c ε v a ^ 2 + smoothQ R k c v a) := by
  obtain ⟨hσ_pos, hP₀_pos, hQ₀_pos⟩ := classFourthParams_pos hR k
  obtain ⟨hr_sum, hlin, hquad⟩ :=
    local_uniform_bounds hR hx hc_l2 hc_inf hX_le hq_sum hv.le (ε := ε)
  have hK : 0 < classNormK R k := classNormK_pos hR k
  have hs : 0 < classSize k := classSize_pos k
  have hB : 0 < classThreshold R k := classThreshold_pos hR k
  have hlam : 0 < classLambda R k := classLambda_pos hR k
  have hβ : 0 < classBeta R k := classBeta_pos hR k
  have hω_nonneg : ∀ a : A, 0 ≤ smoothOmega R k j c X a := fun a ↦
    div_nonneg (mul_nonneg (slotWeight_nonneg k (c a) j) (hX_nonneg a)) hK.le
  have hω_sum : ∑ a : A, smoothOmega R k j c X a ≤ classFourthSigma R k := by
    dsimp only [smoothOmega]
    rw [← Finset.sum_div, classFourthSigma_def, ← div_div]
    exact div_le_div_of_nonneg_right hr_sum hK.le
  have hp_le : ∀ a : A, |smoothP R k x c ε v a| ≤ classFourthP0 R k := fun a ↦ by
    dsimp only [smoothP]
    rw [abs_mul, abs_of_pos hlam, classFourthP0_def]
    refine mul_le_mul_of_nonneg_left ?_ hlam.le
    have h2sqrt : 2 * √(classSize k) ≤ 1 + classSize k := by
      have hsq : (√(classSize k)) ^ 2 = classSize k := Real.sq_sqrt hs.le
      nlinarith [sq_nonneg (√(classSize k) - 1)]
    exact (hlin a).trans h2sqrt
  have hq_nonneg : ∀ a : A, 0 ≤ smoothQ R k c v a := fun a ↦ by
    dsimp only [smoothQ]
    exact mul_nonneg (mul_nonneg hlam.le hβ.le) (hquad a).1
  have hq_le : ∀ a : A, smoothQ R k c v a ≤ classFourthQ0 R k := fun a ↦ by
    dsimp only [smoothQ]
    calc classLambda R k * classBeta R k * localQuadResp (c a) v
        ≤ classLambda R k * classBeta R k * (classSize k ^ 2 / classThreshold R k ^ 2) :=
          mul_le_mul_of_nonneg_left (hquad a).2 (by positivity)
      _ = classFourthQ0 R k := by
          rw [classBeta_def, classFourthQ0_def]
          field_simp [hs.ne', hB.ne']
  rw [classC4_def]
  rw [classHb_def] at ht
  exact abs_iteratedDeriv_four_exp_quadExpSum_le hσ_pos.le hP₀_pos.le hQ₀_pos.le
    hω_nonneg hω_sum hp_le hq_nonneg hq_le ht

/-- Averaged fourth-derivative bound $|F^{(4)}(t)| \le \Gamma_4 \mathcal{D}$ on $|t| \le h_b$. -/
theorem abs_iteratedDeriv_four_smoothOuter_le {A J : Type*} [Fintype A] [Fintype J]
    [DecidableEq J] {L : DirectionLaw J} {Q : Matrix J J ℝ} {R : ℝ} (hR : 0 ≤ R)
    {k : ℕ} (j : J) {x : J → ℝ} (hx : x ∈ Set.Icc (-1 : J → ℝ) 1)
    {c : A → J → ℝ} (hc_l2 : ∀ a : A, ∑ p : J, c a p ^ 2 ≤ classSize k)
    (hc_inf : ∀ a : A, ∀ p : J, |c a p| ≤ classSize k / classThreshold R k)
    (ε : A → Sign) {X : A → ℝ} (hX_nonneg : ∀ a : A, 0 ≤ X a)
    (hX_le : ∀ a : A, X a ≤ Real.exp (classLogParam k))
    (hq_sum : ∑ a : A, slotWeight k (c a) j ≤ 2 / classSize k)
    (hL : IsSymmetricUnitLaw L Q) (hQ_psd : Q.PosSemidef)
    (hQ_coord : Q ≤ coordSI • diagMat Q) {t : ℝ} (ht : |t| ≤ classHb R k) :
    |iteratedDeriv 4 (smoothOuter L R k j x c ε X) t| ≤
      classGamma4 R k * weightedEnergy R k j c X Q := by
  rw [iteratedDeriv_smoothOuter_eq, DirectionLaw.expect_def]
  simp only [smul_eq_mul]
  calc |∑ v ∈ L.atoms, L.prob v * iteratedDeriv 4
          (fun s ↦ Real.exp (quadExpSum (smoothOmega R k j c X) (smoothP R k x c ε v)
            (smoothQ R k c v) s)) t|
      ≤ ∑ v ∈ L.atoms, |L.prob v * iteratedDeriv 4
          (fun s ↦ Real.exp (quadExpSum (smoothOmega R k j c X) (smoothP R k x c ε v)
            (smoothQ R k c v) s)) t| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ v ∈ L.atoms, L.prob v * |iteratedDeriv 4
          (fun s ↦ Real.exp (quadExpSum (smoothOmega R k j c X) (smoothP R k x c ε v)
            (smoothQ R k c v) s)) t| := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [abs_mul, abs_of_pos (hL.prob_pos v hv)]
    _ ≤ ∑ v ∈ L.atoms, L.prob v * (classC4 R k * ∑ a : A, smoothOmega R k j c X a *
          (smoothP R k x c ε v a ^ 2 + smoothQ R k c v a)) := by
        refine Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left ?_ (hL.prob_pos v hv).le
        exact atom_fourth_deriv_bound hR hx hc_l2 hc_inf hX_nonneg hX_le hq_sum
          (hL.sum_sq_eq_one v hv) ht
    _ = classC4 R k * L.expect (fun v ↦ ∑ a : A, smoothOmega R k j c X a *
          (smoothP R k x c ε v a ^ 2 + smoothQ R k c v a)) := by
        rw [DirectionLaw.expect_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp only [smul_eq_mul]; ring
    _ ≤ classC4 R k *
          ((4 * coordSI * classLambda R k ^ 2 + classLambda R k * classBeta R k) *
            weightedEnergy R k j c X Q) := by
        refine mul_le_mul_of_nonneg_left ?_ (classC4_pos hR k).le
        exact (expect_fourthWeight_eq_and_le hR j hx hc_inf ε hX_nonneg hL hQ_psd hQ_coord).2
    _ = classGamma4 R k * weightedEnergy R k j c X Q := by
        rw [classGamma4_def]; ring

/-! ### One-step exponential bound for smooth and complete-event increments -/

private lemma diag_eq_zero_of_atoms_supp_aliveSet {J : Type*} [Fintype J] {L : DirectionLaw J}
    {Q : Matrix J J ℝ} (hL : IsSymmetricUnitLaw L Q) {γ : ℝ} {x : J → ℝ}
    (hsupp : ∀ v ∈ L.atoms, ∀ p ∉ aliveSet γ x, v p = 0) :
    ∀ p : J, 1 - γ < |x p| → Q p p = 0 := by
  intro p hp
  have hp_not : p ∉ aliveSet γ x := by
    rw [mem_aliveSet_iff]
    linarith
  rw [← hL.cov_eq, L.cov_apply, DirectionLaw.expect_def]
  refine Finset.sum_eq_zero fun v hv ↦ ?_
  rw [hsupp v hv p hp_not, mul_zero, smul_zero]

/-- One-step exponential bound for the smooth outer expectation $F(\gamma)$:
$F(\gamma) \le 1 - \frac{1}{2} \lambda_k \beta_k \gamma^3 \mathcal{D} \le 1$. -/
theorem one_step_exponential_bound_smooth {A J : Type*} [Fintype A] [Fintype J]
    [DecidableEq A] [DecidableEq J] {L : DirectionLaw J} {Q : Matrix J J ℝ}
    {R : ℝ} (hR : 0 ≤ R) {k : ℕ} (j : J) {x : J → ℝ} (hx : x ∈ Set.Icc (-1 : J → ℝ) 1)
    {c : A → J → ℝ} (hc_l2 : ∀ a : A, ∑ p : J, c a p ^ 2 ≤ classSize k)
    (hc_inf : ∀ a : A, ∀ p : J, |c a p| ≤ classSize k / classThreshold R k)
    (ε : A → Sign) {X : A → ℝ} (hX_nonneg : ∀ a : A, 0 ≤ X a)
    (hX_le : ∀ a : A, X a ≤ Real.exp (classLogParam k))
    (hq_sum : ∑ a : A, slotWeight k (c a) j ≤ 2 / classSize k)
    (hL : IsSymmetricUnitLaw L Q) (hQ_psd : Q.PosSemidef)
    {γ : ℝ} (hsupp : ∀ v ∈ L.atoms, ∀ p ∉ aliveSet γ x, v p = 0)
    (hQ_coord : Q ≤ coordSI • diagMat Q)
    (hC_aff : localRespCov R k x c ε Q ≤ affineSI k • diagMat (localRespCov R k x c ε Q))
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ classAnalyticMesh R k) :
    smoothOuter L R k j x c ε X γ ≤
        1 - (1 / 2 : ℝ) * classLambda R k * classBeta R k * γ ^ 3 *
          weightedEnergy R k j c X Q ∧
      1 - (1 / 2 : ℝ) * classLambda R k * classBeta R k * γ ^ 3 *
          weightedEnergy R k j c X Q ≤ 1 := by
  have hγ_half : γ ≤ 1 / 2 := hγ_le.trans (classAnalyticMesh_le_half R k)
  have hγ_one : γ ≤ 1 := by linarith
  have hγ_hb : γ ≤ classHb R k :=
    hγ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ_ratio : γ ≤ 6 * classLambda R k * classBeta R k / classGamma4 R k :=
    hγ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hΓ_pos : 0 < classGamma4 R k := classGamma4_pos hR k
  have hΓ_mul : classGamma4 R k * γ ≤ 6 * classLambda R k * classBeta R k := by
    have h := mul_le_mul_of_nonneg_left hγ_ratio hΓ_pos.le
    rwa [mul_div_cancel₀ _ hΓ_pos.ne'] at h
  set D := weightedEnergy R k j c X Q
  have hD_nonneg : 0 ≤ D := weightedEnergy_nonneg hR j c hX_nonneg hQ_psd
  have hlam : 0 < classLambda R k := classLambda_pos hR k
  have hβ : 0 < classBeta R k := classBeta_pos hR k
  have htaylor := even_four_taylor_upper_bound
    (contDiff_smoothOuter L R k j x c ε X)
    (smoothOuter_zero hL R k j x c ε X)
    (smoothOuter_even hL R k j x c ε X)
    (fun t ht ↦ abs_iteratedDeriv_four_smoothOuter_le hR j hx hc_l2 hc_inf ε
      hX_nonneg hX_le hq_sum hL hQ_psd hQ_coord ht)
    hγ_pos.le hγ_hb
  have hcurv := second_deriv_zero_le_neg_buffer hR hγ_one j hx hX_nonneg hX_le hc_inf
    hL hQ_psd hQ_coord hC_aff (diag_eq_zero_of_atoms_supp_aliveSet hL hsupp)
  have hγ3 : 0 ≤ γ ^ 3 := pow_nonneg hγ_pos.le 3
  have hterm2 := mul_le_mul_of_nonneg_left hcurv (by positivity : 0 ≤ γ ^ 2 / 2)
  have hterm4 := mul_le_mul_of_nonneg_right hΓ_mul (by positivity : 0 ≤ γ ^ 3 * D / 24)
  have hprod_nonneg : 0 ≤ classLambda R k * classBeta R k * γ ^ 3 * D := by positivity
  have hrem_nonneg : 0 ≤ ((1 - γ) / 4) * (classLambda R k * classBeta R k * γ ^ 3 * D) :=
    mul_nonneg (by linarith) hprod_nonneg
  have halg :
      (γ ^ 2 / 2) * (-(classLambda R k * classBeta R k / 2) * (4 * γ - γ ^ 2) * D) +
        (6 * classLambda R k * classBeta R k) * (γ ^ 3 * D / 24) +
        ((1 - γ) / 4) * (classLambda R k * classBeta R k * γ ^ 3 * D) =
      -(1 / 2 : ℝ) * classLambda R k * classBeta R k * γ ^ 3 * D := by ring
  have hrem4 : (classGamma4 R k * D) * γ ^ 4 / 24 =
      (classGamma4 R k * γ) * (γ ^ 3 * D / 24) := by ring
  exact ⟨by linarith, by linarith⟩

/-- One-step exponential bound for any increment functional $\Delta G(v)$ dominated atomwise by
$\mathcal{H}(\gamma, v)$:
$\mathbb{E}_L[\exp(\Delta G(v) / K_k)] \le
1 - \frac{1}{2} \lambda_k \beta_k \gamma^3 \mathcal{D} \le 1$. -/
theorem one_step_exponential_bound {A J : Type*} [Fintype A] [Fintype J]
    [DecidableEq A] [DecidableEq J] {L : DirectionLaw J} {Q : Matrix J J ℝ}
    {R : ℝ} (hR : 0 ≤ R) {k : ℕ} (j : J) {x : J → ℝ} (hx : x ∈ Set.Icc (-1 : J → ℝ) 1)
    {c : A → J → ℝ} (hc_l2 : ∀ a : A, ∑ p : J, c a p ^ 2 ≤ classSize k)
    (hc_inf : ∀ a : A, ∀ p : J, |c a p| ≤ classSize k / classThreshold R k)
    (ε : A → Sign) {X : A → ℝ} (hX_nonneg : ∀ a : A, 0 ≤ X a)
    (hX_le : ∀ a : A, X a ≤ Real.exp (classLogParam k))
    (hq_sum : ∑ a : A, slotWeight k (c a) j ≤ 2 / classSize k)
    (hL : IsSymmetricUnitLaw L Q) (hQ_psd : Q.PosSemidef)
    {γ : ℝ} (hsupp : ∀ v ∈ L.atoms, ∀ p ∉ aliveSet γ x, v p = 0)
    (hQ_coord : Q ≤ coordSI • diagMat Q)
    (hC_aff : localRespCov R k x c ε Q ≤ affineSI k • diagMat (localRespCov R k x c ε Q))
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ classAnalyticMesh R k)
    {ΔG : (J → ℝ) → ℝ} (hΔG : ∀ v ∈ L.atoms, ΔG v ≤ smoothIncrement R k j x c ε X γ v) :
    L.expect (fun v ↦ Real.exp (ΔG v / classNormK R k)) ≤
        1 - (1 / 2 : ℝ) * classLambda R k * classBeta R k * γ ^ 3 *
          weightedEnergy R k j c X Q ∧
      1 - (1 / 2 : ℝ) * classLambda R k * classBeta R k * γ ^ 3 *
          weightedEnergy R k j c X Q ≤ 1 := by
  have hK : 0 < classNormK R k := classNormK_pos hR k
  have hmono : L.expect (fun v ↦ Real.exp (ΔG v / classNormK R k)) ≤
      smoothOuter L R k j x c ε X γ := by
    rw [smoothOuter_def]
    refine hL.expect_mono fun v hv ↦ Real.exp_le_exp.mpr ?_
    exact div_le_div_of_nonneg_right (hΔG v hv) hK.le
  obtain ⟨hsmooth, hle_one⟩ := one_step_exponential_bound_smooth hR j hx hc_l2 hc_inf ε
    hX_nonneg hX_le hq_sum hL hQ_psd hsupp hQ_coord hC_aff hγ_pos hγ_le
  exact ⟨hmono.trans hsmooth, hle_one⟩

/-- One-step exponential bound for the exact capped complete-event increment
$\Delta G_{\mathrm{cap}}(v) = \sum_{a \in A} q_a^{(j)} (\min\{e^{L_k}, X_a \exp(\lambda_k
(Z_a(x + \gamma v) - Z_a(x)))\} - X_a)$. -/
theorem one_step_exponential_bound_capped {A J : Type*} [Fintype A] [Fintype J]
    [DecidableEq A] [DecidableEq J] {L : DirectionLaw J} {Q : Matrix J J ℝ}
    {R : ℝ} (hR : 0 ≤ R) {k : ℕ} (j : J) {x : J → ℝ} (hx : x ∈ Set.Icc (-1 : J → ℝ) 1)
    {c : A → J → ℝ} (hc_l2 : ∀ a : A, ∑ p : J, c a p ^ 2 ≤ classSize k)
    (hc_inf : ∀ a : A, ∀ p : J, |c a p| ≤ classSize k / classThreshold R k)
    (u : A → J → ℝ) (ε : A → Sign) {X : A → ℝ} (hX_nonneg : ∀ a : A, 0 ≤ X a)
    (hX_le : ∀ a : A, X a ≤ Real.exp (classLogParam k))
    (hq_sum : ∑ a : A, slotWeight k (c a) j ≤ 2 / classSize k)
    (hL : IsSymmetricUnitLaw L Q) (hQ_psd : Q.PosSemidef)
    {γ : ℝ} (hsupp : ∀ v ∈ L.atoms, ∀ p ∉ aliveSet γ x, v p = 0)
    (hQ_coord : Q ≤ coordSI • diagMat Q)
    (hC_aff : localRespCov R k x c ε Q ≤ affineSI k • diagMat (localRespCov R k x c ε Q))
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ classAnalyticMesh R k) :
    L.expect (fun v ↦ Real.exp
        ((∑ a : A, slotWeight k (c a) j *
          (min (Real.exp (classLogParam k))
            (X a * Real.exp (classLambda R k *
              (regDiscrepancy (classBeta R k) (c a) (u a) (ε a) (x + γ • v) -
                regDiscrepancy (classBeta R k) (c a) (u a) (ε a) x))) - X a)) /
          classNormK R k)) ≤
        1 - (1 / 2 : ℝ) * classLambda R k * classBeta R k * γ ^ 3 *
          weightedEnergy R k j c X Q ∧
      1 - (1 / 2 : ℝ) * classLambda R k * classBeta R k * γ ^ 3 *
          weightedEnergy R k j c X Q ≤ 1 :=
  one_step_exponential_bound hR j hx hc_l2 hc_inf ε hX_nonneg hX_le hq_sum hL hQ_psd
    hsupp hQ_coord hC_aff hγ_pos hγ_le
    (fun v _ ↦ cappedIncrement_le_smoothIncrement R k j x c u ε X γ v)

/-- Degenerate zero-energy identity: when $\mathcal{D} = 0$, the smooth outer expectation equals
$1$ identically for all $t \in \mathbb{R}$. -/
theorem smoothOuter_eq_one_of_weightedEnergy_eq_zero {A J : Type*} [Fintype A] [Fintype J]
    [DecidableEq J] {L : DirectionLaw J} {Q : Matrix J J ℝ} {R : ℝ} (hR : 0 ≤ R)
    {k : ℕ} (j : J) {x : J → ℝ} (hx : x ∈ Set.Icc (-1 : J → ℝ) 1)
    {c : A → J → ℝ} (hc_inf : ∀ a : A, ∀ p : J, |c a p| ≤ classSize k / classThreshold R k)
    (ε : A → Sign) {X : A → ℝ} (hX_nonneg : ∀ a : A, 0 ≤ X a)
    (hL : IsSymmetricUnitLaw L Q) (hQ_psd : Q.PosSemidef)
    (hQ_coord : Q ≤ coordSI • diagMat Q) (hD0 : weightedEnergy R k j c X Q = 0) (t : ℝ) :
    smoothOuter L R k j x c ε X t = 1 := by
  have hK : 0 < classNormK R k := classNormK_pos hR k
  have hlam : 0 < classLambda R k := classLambda_pos hR k
  have hβ : 0 < classBeta R k := classBeta_pos hR k
  have hexpW := (expect_fourthWeight_eq_and_le hR j hx hc_inf ε hX_nonneg hL hQ_psd hQ_coord).2
  rw [hD0, mul_zero] at hexpW
  set W : (J → ℝ) → ℝ := fun v ↦ ∑ a : A, smoothOmega R k j c X a *
    (smoothP R k x c ε v a ^ 2 + smoothQ R k c v a)
  change L.expect W ≤ 0 at hexpW
  have hω_nonneg : ∀ a : A, 0 ≤ smoothOmega R k j c X a := fun a ↦
    div_nonneg (mul_nonneg (slotWeight_nonneg k (c a) j) (hX_nonneg a)) hK.le
  have hq_nonneg : ∀ v : J → ℝ, ∀ a : A, 0 ≤ smoothQ R k c v a := fun v a ↦
    mul_nonneg (mul_nonneg hlam.le hβ.le) (localQuadResp_nonneg (c a) v)
  have hW_nonneg : ∀ v : J → ℝ, 0 ≤ W v := fun v ↦
    Finset.sum_nonneg fun a _ ↦
      mul_nonneg (hω_nonneg a) (add_nonneg (sq_nonneg _) (hq_nonneg v a))
  have hW_zero : ∀ v ∈ L.atoms, W v = 0 := by
    intro v hv
    by_contra hne
    have hpos : 0 < L.prob v * W v :=
      mul_pos (hL.prob_pos v hv) (lt_of_le_of_ne (hW_nonneg v) (Ne.symm hne))
    have hsum_pos : 0 < L.expect W := by
      rw [DirectionLaw.expect_def]
      simp only [smul_eq_mul]
      exact Finset.sum_pos' (fun w hw ↦ mul_nonneg (hL.prob_pos w hw).le (hW_nonneg w))
        ⟨v, hv, hpos⟩
    linarith
  have hquad_zero : ∀ v ∈ L.atoms,
      quadExpSum (smoothOmega R k j c X) (smoothP R k x c ε v) (smoothQ R k c v) t = 0 := by
    intro v hv
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      mul_nonneg (hω_nonneg a) (add_nonneg (sq_nonneg _) (hq_nonneg v a))).mp (hW_zero v hv)
    rw [quadExpSum_def]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rcases mul_eq_zero.mp (hall a ha) with hω0 | hpq0
    · rw [hω0, zero_mul]
    · have hp0 : smoothP R k x c ε v a = 0 := by
        have hsq0 : smoothP R k x c ε v a ^ 2 = 0 := by
          linarith [sq_nonneg (smoothP R k x c ε v a), hq_nonneg v a]
        exact sq_eq_zero_iff.mp hsq0
      have hq0 : smoothQ R k c v a = 0 := by
        linarith [sq_nonneg (smoothP R k x c ε v a), hq_nonneg v a]
      rw [hp0, hq0]
      simp
  rw [smoothOuter_def]
  calc L.expect (fun v ↦ Real.exp (smoothIncrement R k j x c ε X t v / classNormK R k))
      = ∑ v ∈ L.atoms, L.prob v * 1 := by
        rw [DirectionLaw.expect_def]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [smul_eq_mul, smoothIncrement_div_eq_quadExpSum, hquad_zero v hv, Real.exp_zero]
    _ = ∑ v ∈ L.atoms, L.prob v := Finset.sum_congr rfl fun _ _ ↦ mul_one _
    _ = 1 := hL.sum_prob

end Papers.arxiv_2609_08885
