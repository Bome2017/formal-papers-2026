module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ernesto G. Birgin, Alberto De Marchi,
and Patrick Mehlitz, "Elastically safeguarded augmented Lagrangian methods",
arXiv:2607.02697 (submitted 2026-07-02, updated 2026-07-07), https://arxiv.org/abs/2607.02697.
Original paper copyright (c) 2026 Ernesto G. Birgin, Alberto De Marchi, and Patrick Mehlitz,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_02697.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Worst-Case Outer and Total Complexity Bounds for Algorithm 2

Section 4 complexity analysis of Birgin, De Marchi, and Mehlitz (`arXiv:2607.02697`,
submitted `2026-07-02`, updated `2026-07-07`):

1. **Repaired iteration-complexity functions**: `penUpdatesBound`, `outerIterBound`,
   `innerTolIndex`, `innerIterBound`, and `totalIterBound`.
2. **Mutual exclusivity and Birgin–Martínez residual implication**:
   `NLP.not_isApproxKKTTol_and_isApproxFeasStatTol`,
   `ElasticALM.residual_le_imp_isApproxKKTTol`.
3. **Worst-case outer and total iteration complexity** (repaired Theorems 4.1 and 4.2):
   `ElasticALM.IsElasticALM.complexity_outer`,
   `ElasticALM.IsElasticALM.total_count_iterations`.
4. **Intended-domain `EuclideanSpace ℝ (Fin 2)` witness**:
   `exists_complexity_witness_fin2`.

## Formalization notes

Four formula/indexing discrepancies in Section 4 are repaired in the definitions and theorems
below (see `README.md` Notes 2–5 and `Errata.lean`):

1. In Eq. (4.3) (and the threshold in the proof of Theorem 4.1), the first term inside the
   maximum omits the initial scaling product `υ₀ ϱ₀` from `υ_k ϱ_k = η^{u(k)} υ₀ ϱ₀`; here
   Term 1 divides `δ_low` by `2 c_D υ₀ ϱ₀`.
2. In Eq. (4.2), combining the inner-tolerance threshold `K` with the penalty-update bound via
   `max` rather than addition fails when `K` exceeds the second term; here `outerIterBound` adds
   `max K 1` and the penalty-update phase length.
3. In Eq. (4.2) (and hence `N_tot` in Theorem 4.2), taking `⌈·⌉` outside the product
   `(log(δ / c_viol) / log τ) N_upd` underestimates the outer iteration count when
   `log(δ / c_viol) / log τ` is small; here `outerIterBound` takes `Nat.ceil` of the inner ratio
   before multiplying by `N_upd`.
4. Because `V_{-1} = +∞` forces `υ₁ = υ₀` at `k = 0`, `outerIterBound` starts the
   penalty-update phase at `max K 1` rather than bare `K` when `K = 0`.

## Main declarations

- `Papers.arxiv_2607_02697.penUpdatesBound`, `Papers.arxiv_2607_02697.outerIterBound`,
  `Papers.arxiv_2607_02697.innerTolIndex`, `Papers.arxiv_2607_02697.innerIterBound`,
  `Papers.arxiv_2607_02697.totalIterBound`.
- `Papers.arxiv_2607_02697.NLP.not_isApproxKKTTol_and_isApproxFeasStatTol`,
  `Papers.arxiv_2607_02697.ElasticALM.residual_le_imp_isApproxKKTTol`.
- `Papers.arxiv_2607_02697.ElasticALM.IsElasticALM.complexity_outer`,
  `Papers.arxiv_2607_02697.ElasticALM.IsElasticALM.total_count_iterations`,
  `Papers.arxiv_2607_02697.exists_complexity_witness_fin2`.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2607_02697

/-! ### 1. Complexity Bound Definitions -/

section Definitions

/-- Repaired upper bound `N_upd(δ, δ_low)` on penalty decreases before approximate feasibility
stationarity or inactive-constraint multiplier vanishing holds (with `υ₀ ϱ₀` included in the
first logarithm denominator). -/
noncomputable def penUpdatesBound {n m l : ℕ} (alg : ElasticALM n m l)
    (cf cg ch delta deltaLow : ℝ) : ℕ :=
  let cD := cg * setExtent alg.safeG + ch * setExtent alg.safeH
  max
    (max
      (Nat.ceil (Real.log (deltaLow / (2 * cD * alg.upsilon0 * alg.rho 0)) / Real.log alg.eta))
      (Nat.ceil (Real.log (min 1 (deltaLow / (4 * cf)) / alg.upsilon0) / Real.log alg.gamma)))
    (Nat.ceil (Real.log (delta / (setExtent alg.safeG * alg.upsilon0 * alg.rho 0)) /
      Real.log alg.eta))

/-- Definitional unfolding of `penUpdatesBound`. -/
theorem penUpdatesBound_def {n m l : ℕ} (alg : ElasticALM n m l)
    (cf cg ch delta deltaLow : ℝ) :
    penUpdatesBound alg cf cg ch delta deltaLow =
      max
        (max
          (Nat.ceil (Real.log (deltaLow /
            (2 * (cg * setExtent alg.safeG + ch * setExtent alg.safeH) *
              alg.upsilon0 * alg.rho 0)) / Real.log alg.eta))
          (Nat.ceil (Real.log (min 1 (deltaLow / (4 * cf)) / alg.upsilon0) / Real.log alg.gamma)))
        (Nat.ceil (Real.log (delta / (setExtent alg.safeG * alg.upsilon0 * alg.rho 0)) /
          Real.log alg.eta)) := rfl

/-- Repaired worst-case outer iteration bound `max K 1 + N_upd * ⌈log(δ / c_viol) / log τ⌉`. -/
noncomputable def outerIterBound {n m l : ℕ} (alg : ElasticALM n m l) (K : ℕ)
    (cf cg ch cviol delta deltaLow : ℝ) : ℕ :=
  max K 1 + penUpdatesBound alg cf cg ch delta deltaLow *
    Nat.ceil (Real.log (delta / cviol) / Real.log alg.tau)

/-- Definitional unfolding of `outerIterBound`. -/
theorem outerIterBound_def {n m l : ℕ} (alg : ElasticALM n m l) (K : ℕ)
    (cf cg ch cviol delta deltaLow : ℝ) :
    outerIterBound alg K cf cg ch cviol delta deltaLow =
      max K 1 + penUpdatesBound alg cf cg ch delta deltaLow *
        Nat.ceil (Real.log (delta / cviol) / Real.log alg.tau) := rfl

/-- Threshold index `K(ε, δ_low)` after which `max{min{ε, δ_low/4}, γ_ε^k ε₀} ≤ min{ε, δ_low/4}`. -/
noncomputable def innerTolIndex (eps0 gammaEps epsilon deltaLow : ℝ) : ℕ :=
  Nat.ceil (Real.log (min epsilon (deltaLow / 4) / eps0) / Real.log gammaEps)

/-- Definitional unfolding of `innerTolIndex`. -/
theorem innerTolIndex_def (eps0 gammaEps epsilon deltaLow : ℝ) :
    innerTolIndex eps0 gammaEps epsilon deltaLow =
      Nat.ceil (Real.log (min epsilon (deltaLow / 4) / eps0) / Real.log gammaEps) := rfl

/-- Inner subproblem complexity bound `N_in(υ, ε) = c_in / (υ ε)²`. -/
noncomputable def innerIterBound (cin upsilon eps : ℝ) : ℝ :=
  cin / (upsilon * eps) ^ 2

/-- Definitional unfolding of `innerIterBound`. -/
theorem innerIterBound_def (cin upsilon eps : ℝ) :
    innerIterBound cin upsilon eps = cin / (upsilon * eps) ^ 2 := rfl

/-- Repaired total inner-iteration bound `N_tot` corresponding to `outerIterBound`. -/
noncomputable def totalIterBound {n m l : ℕ} (alg : ElasticALM n m l) (K : ℕ)
    (cf cg ch cviol delta deltaLow cin eps0 gammaEps : ℝ) : ℕ :=
  let N := outerIterBound alg K cf cg ch cviol delta deltaLow
  let theta := (alg.gamma * gammaEps)⁻¹ ^ 2
  Nat.ceil ((cin / (alg.upsilon0 * eps0) ^ 2) * ((theta ^ (N + 1) - 1) / (theta - 1)))

/-- Definitional unfolding of `totalIterBound`. -/
theorem totalIterBound_def {n m l : ℕ} (alg : ElasticALM n m l) (K : ℕ)
    (cf cg ch cviol delta deltaLow cin eps0 gammaEps : ℝ) :
    totalIterBound alg K cf cg ch cviol delta deltaLow cin eps0 gammaEps =
      Nat.ceil ((cin / (alg.upsilon0 * eps0) ^ 2) *
        ((((alg.gamma * gammaEps)⁻¹ ^ 2) ^
            (outerIterBound alg K cf cg ch cviol delta deltaLow + 1) - 1) /
          (((alg.gamma * gammaEps)⁻¹ ^ 2) - 1))) := rfl

end Definitions

/-! ### 2. Mutual Exclusivity, Residual Implication, and Logarithm Helpers -/

namespace NLP

/-- The approximate KKT stopping condition (i) and approximate feasibility-stationarity stopping
condition (ii) are mutually exclusive. -/
theorem not_isApproxKKTTol_and_isApproxFeasStatTol {n m l : ℕ} (P : NLP n m l)
    (x : EuclideanSpace ℝ (Fin n)) (μ : EuclideanSpace ℝ (Fin m)) (lam : EuclideanSpace ℝ (Fin l))
    (epsilon delta deltaLow : ℝ) :
    ¬ (P.IsApproxKKTTol x μ lam epsilon delta ∧ P.IsApproxFeasStatTol x delta deltaLow) := by
  rintro ⟨⟨-, -, hg, hh, -⟩, ⟨-, hgt⟩⟩
  linarith [max_le hg hh]

end NLP

section Helpers

private lemma pow_le_of_ceil_log_div_le {a b : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) {N : ℕ} (hN : Nat.ceil (Real.log b / Real.log a) ≤ N) :
    a ^ N ≤ b := by
  rcases le_or_gt b 1 with hb1 | hb1
  · have hlog_a : Real.log a < 0 := Real.log_neg ha ha1
    have hlog_b : Real.log b ≤ 0 := Real.log_nonpos hb.le hb1
    have hratio_nn : 0 ≤ Real.log b / Real.log a := div_nonneg_of_nonpos hlog_b hlog_a.le
    have hceil_le : Real.log b / Real.log a ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 hN)
    have hmul : (N : ℝ) * Real.log a ≤ Real.log b := by
      have h1 := mul_le_mul_of_nonpos_right hceil_le hlog_a.le
      rwa [div_mul_cancel₀ _ hlog_a.ne] at h1
    have hexp := Real.exp_le_exp.2 hmul
    rw [Real.exp_log hb, mul_comm, ← Real.rpow_def_of_pos ha, Real.rpow_natCast] at hexp
    exact hexp
  · exact (pow_le_one₀ ha.le ha1.le).trans hb1.le

private lemma continuousLinearMap_norm_nonneg_of_bound {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {L : E →L[ℝ] F} {c : ℝ}
    (hc : ‖L‖ ≤ c) : 0 ≤ c :=
  (norm_nonneg L).trans hc

end Helpers

namespace ElasticALM

/-- At any differentiable iteration `k` with `0 < υ_k`, approximate subproblem stationarity
`‖∇_x L^a_{υ_k}(x^k, μ̂^k, λ̂^k)‖ ≤ ε_k ≤ ε`, and `V_k ≤ δ`, the primal-dual iterate
`(x^k, μ^k, λ^k)` satisfies the `(ε, δ)`-KKT stopping condition. -/
theorem residual_le_imp_isApproxKKTTol {n m l : ℕ} (alg : ElasticALM n m l) {k : ℕ}
    (hu : 0 < alg.upsilon k)
    (hf : DifferentiableAt ℝ alg.prob.f (alg.x k))
    (hg : DifferentiableAt ℝ alg.prob.g (alg.x k))
    (hh : DifferentiableAt ℝ alg.prob.h (alg.x k))
    {eps_k epsilon delta : ℝ}
    (hsub : alg.prob.IsApproxStationary (alg.upsilon k) (alg.muHat k) (alg.lamHat k) eps_k
      (alg.x k))
    (heps : eps_k ≤ epsilon) (hres : alg.residual k ≤ delta) :
    alg.prob.IsApproxKKTTol (alg.x k) (alg.mu k) (alg.lam k) epsilon delta := by
  have hres_nn : 0 ≤ alg.residual k := by
    rw [ElasticALM.residual_def]
    exact le_max_of_le_right (norm_nonneg _)
  have hdelta_nn : 0 ≤ delta := hres_nn.trans hres
  refine ⟨fun i ↦ alg.mu_nonneg hu i, ?_, ?_, ?_, fun i hgi ↦ ?_⟩
  · rw [NLP.isApproxStationary_iff] at hsub
    rw [alg.gradient_lagrangian_eq_gradient_augLag hu hf hg hh]
    exact hsub.trans heps
  · rw [pi_norm_le_iff_of_nonneg hdelta_nn]
    intro i
    have hi_apply : (WithLp.ofLp (coordMax 0 (alg.prob.g (alg.x k)))) i =
        max 0 (alg.prob.g (alg.x k) i) := rfl
    rw [hi_apply, Real.norm_eq_abs]
    rcases le_total (alg.prob.g (alg.x k) i) 0 with hle | hge
    · rw [max_eq_left hle, abs_zero]; exact hdelta_nn
    · rw [max_eq_right hge, abs_of_nonneg hge]
      have hpa := PiLp.norm_apply_le
        (coordMax (alg.prob.g (alg.x k)) (-(alg.upsilon k • alg.muHat k))) i
      have hcoord : alg.prob.g (alg.x k) i ≤
          ‖coordMax (alg.prob.g (alg.x k)) (-(alg.upsilon k • alg.muHat k))‖ := by
        calc alg.prob.g (alg.x k) i ≤
              max (alg.prob.g (alg.x k) i) (-(alg.upsilon k * alg.muHat k i)) := le_max_left _ _
          _ ≤ |max (alg.prob.g (alg.x k) i) (-(alg.upsilon k * alg.muHat k i))| := le_abs_self _
          _ ≤ ‖coordMax (alg.prob.g (alg.x k)) (-(alg.upsilon k • alg.muHat k))‖ := by
              simpa [coordMax_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
                Real.norm_eq_abs] using hpa
      have hres' : ‖coordMax (alg.prob.g (alg.x k)) (-(alg.upsilon k • alg.muHat k))‖ ≤
          alg.residual k := by
        rw [alg.residual_eq_max_norm_coordMax k]; exact le_max_left _ _
      exact hcoord.trans (hres'.trans hres)
  · have h1 : ‖WithLp.ofLp (alg.prob.h (alg.x k))‖ ≤ ‖alg.prob.h (alg.x k)‖ :=
      norm_ofLp_le_norm _
    have h2 : ‖alg.prob.h (alg.x k)‖ ≤ alg.residual k := by
      rw [ElasticALM.residual_def]; exact le_max_right _ _
    exact h1.trans (h2.trans hres)
  · have hpa := PiLp.norm_apply_le
      (coordMax (alg.prob.g (alg.x k)) (-(alg.upsilon k • alg.muHat k))) i
    have hres' : ‖coordMax (alg.prob.g (alg.x k)) (-(alg.upsilon k • alg.muHat k))‖ ≤ delta := by
      calc ‖coordMax (alg.prob.g (alg.x k)) (-(alg.upsilon k • alg.muHat k))‖
          ≤ alg.residual k := by rw [alg.residual_eq_max_norm_coordMax k]; exact le_max_left _ _
        _ ≤ delta := hres
    have habs : |max (alg.prob.g (alg.x k) i) (-(alg.upsilon k * alg.muHat k i))| ≤ delta := by
      simpa [coordMax_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs]
        using hpa.trans hres'
    have hge_neg : -delta ≤ max (alg.prob.g (alg.x k) i) (-(alg.upsilon k * alg.muHat k i)) :=
      (abs_le.1 habs).1
    have hgt : alg.prob.g (alg.x k) i < -(alg.upsilon k * alg.muHat k i) := by
      by_contra hnot
      rw [max_eq_left (not_lt.1 hnot)] at hge_neg
      linarith
    have hscaled : (alg.upsilon k • alg.mu k) i = 0 := by
      rw [alg.upsilon_smul_mu_eq hu, coordMax_apply, PiLp.zero_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      exact max_eq_left (by linarith)
    rw [PiLp.smul_apply, smul_eq_mul] at hscaled
    exact (mul_eq_zero.1 hscaled).resolve_left hu.ne'

/-! ### 3. Outer and Total Iteration Complexity Theorems -/

namespace IsElasticALM
section Complexity
variable {n m l : ℕ} {alg : ElasticALM n m l}

private lemma norm_gradient_pertFeasMeas_le_of_penUpdates (h : alg.IsElasticALM)
    (hf : Differentiable ℝ alg.prob.f) (hg : Differentiable ℝ alg.prob.g)
    (hh : Differentiable ℝ alg.prob.h)
    {eps : ℕ → ℝ} {epsilon delta deltaLow cf cg ch : ℝ}
    (hdeltaLow : 0 < deltaLow) (hcf : 0 < cf)
    (heps_k : ∀ k, alg.prob.IsApproxStationary (alg.upsilon k) (alg.muHat k) (alg.lamHat k)
      (eps k) (alg.x k))
    (hbdf : ∀ k, ‖gradient alg.prob.f (alg.x k)‖ ≤ cf)
    {k : ℕ} (hk_eps : eps k ≤ min epsilon (deltaLow / 4))
    (hk_upd : penUpdatesBound alg cf cg ch delta deltaLow ≤ alg.updateCount k) :
    ‖gradient (alg.prob.pertFeasMeas (alg.upsilon k) (alg.muHat k) (alg.lamHat k))
      (alg.x k)‖ ≤ deltaLow / 2 := by
  have hγ_pos : 0 < alg.gamma := h.2.2.2.2.2.2.1.1
  have hγ_lt : alg.gamma < 1 := h.2.2.2.2.2.2.1.2
  have hu_le : alg.upsilon k ≤ min 1 (deltaLow / (4 * cf)) := by
    have hterm2 : Nat.ceil (Real.log (min 1 (deltaLow / (4 * cf)) / alg.upsilon0) /
        Real.log alg.gamma) ≤ alg.updateCount k :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hk_upd
    have hmin_pos : 0 < min 1 (deltaLow / (4 * cf)) :=
      lt_min one_pos (div_pos hdeltaLow (mul_pos (by norm_num) hcf))
    have hpow := pow_le_of_ceil_log_div_le hγ_pos hγ_lt (div_pos hmin_pos h.1) hterm2
    rw [h.upsilon_eq_pow_mul k]
    calc alg.gamma ^ alg.updateCount k * alg.upsilon0
        ≤ (min 1 (deltaLow / (4 * cf)) / alg.upsilon0) * alg.upsilon0 :=
          mul_le_mul_of_nonneg_right hpow h.1.le
      _ = min 1 (deltaLow / (4 * cf)) := div_mul_cancel₀ _ h.1.ne'
  have hu_le_one : alg.upsilon k ≤ 1 := hu_le.trans (min_le_left _ _)
  have hu_le_cf : alg.upsilon k ≤ deltaLow / (4 * cf) := hu_le.trans (min_le_right _ _)
  have hsub_k := heps_k k
  rw [NLP.isApproxStationary_iff, alg.prob.gradient_augLag_eq_pertFeasMeas (alg.upsilon k)
    (alg.muHat k) (alg.lamHat k) (hf (alg.x k)) (hg (alg.x k)) (hh (alg.x k))] at hsub_k
  have hvec : alg.upsilon k • gradient alg.prob.f (alg.x k) +
      gradient (alg.prob.pertFeasMeas (alg.upsilon k) (alg.muHat k) (alg.lamHat k))
        (alg.x k) =
      alg.upsilon k • (gradient alg.prob.f (alg.x k) +
        (alg.upsilon k)⁻¹ • gradient (alg.prob.pertFeasMeas (alg.upsilon k) (alg.muHat k)
          (alg.lamHat k)) (alg.x k)) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ (h.upsilon_pos k).ne', one_smul]
  have hsum_le : ‖alg.upsilon k • gradient alg.prob.f (alg.x k) +
      gradient (alg.prob.pertFeasMeas (alg.upsilon k) (alg.muHat k) (alg.lamHat k))
        (alg.x k)‖ ≤ deltaLow / 4 := by
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (h.upsilon_pos k)]
    calc alg.upsilon k * ‖gradient alg.prob.f (alg.x k) +
          (alg.upsilon k)⁻¹ • gradient (alg.prob.pertFeasMeas (alg.upsilon k) (alg.muHat k)
            (alg.lamHat k)) (alg.x k)‖
        ≤ 1 * eps k := mul_le_mul hu_le_one hsub_k (norm_nonneg _) zero_le_one
      _ = eps k := one_mul _
      _ ≤ deltaLow / 4 := hk_eps.trans (min_le_right _ _)
  have htri : ‖gradient (alg.prob.pertFeasMeas (alg.upsilon k) (alg.muHat k)
      (alg.lamHat k)) (alg.x k)‖ ≤
      ‖alg.upsilon k • gradient alg.prob.f (alg.x k) +
        gradient (alg.prob.pertFeasMeas (alg.upsilon k) (alg.muHat k) (alg.lamHat k))
          (alg.x k)‖ +
      ‖alg.upsilon k • gradient alg.prob.f (alg.x k)‖ := by
    calc ‖gradient (alg.prob.pertFeasMeas (alg.upsilon k) (alg.muHat k) (alg.lamHat k))
          (alg.x k)‖
        = ‖(alg.upsilon k • gradient alg.prob.f (alg.x k) +
            gradient (alg.prob.pertFeasMeas (alg.upsilon k) (alg.muHat k) (alg.lamHat k))
              (alg.x k)) - alg.upsilon k • gradient alg.prob.f (alg.x k)‖ := by
            congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  have hcf_term : ‖alg.upsilon k • gradient alg.prob.f (alg.x k)‖ ≤ deltaLow / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (h.upsilon_pos k)]
    calc alg.upsilon k * ‖gradient alg.prob.f (alg.x k)‖
        ≤ (deltaLow / (4 * cf)) * cf := mul_le_mul hu_le_cf (hbdf k) (norm_nonneg _)
          (div_nonneg hdeltaLow.le (mul_nonneg (by norm_num) hcf.le))
      _ = deltaLow / 4 := by field_simp [hcf.ne']
  linarith

private lemma norm_gradient_pertFeasMeas_sub_feasMeas_le_of_penUpdates (h : alg.IsElasticALM)
    (hg : Differentiable ℝ alg.prob.g) (hh : Differentiable ℝ alg.prob.h)
    {delta deltaLow cf cg ch : ℝ} (hdeltaLow : 0 < deltaLow)
    (hbdg : ∀ k, ‖fderiv ℝ alg.prob.g (alg.x k)‖ ≤ cg)
    (hbdh : ∀ k, ‖fderiv ℝ alg.prob.h (alg.x k)‖ ≤ ch)
    {k : ℕ} (hk_upd : penUpdatesBound alg cf cg ch delta deltaLow ≤ alg.updateCount k) :
    ‖gradient (alg.prob.pertFeasMeas (alg.upsilon k) (alg.muHat k) (alg.lamHat k)) (alg.x k) -
      gradient alg.prob.feasMeas (alg.x k)‖ ≤ deltaLow / 2 := by
  have hcg_nn : 0 ≤ cg := continuousLinearMap_norm_nonneg_of_bound (hbdg 0)
  have hch_nn : 0 ≤ ch := continuousLinearMap_norm_nonneg_of_bound (hbdh 0)
  have hextG_nn : 0 ≤ setExtent alg.safeG := setExtent_nonneg h.2.1 h.2.2.1
  have hextH_nn : 0 ≤ setExtent alg.safeH := setExtent_nonneg h.2.2.2.1 h.2.2.2.2.1
  have hrho0 : alg.rho 0 = 1 := h.2.2.2.2.2.2.2.2.2.1
  rw [alg.prob.gradient_pertFeasMeas (alg.upsilon k) (alg.muHat k) (alg.lamHat k)
      (hg (alg.x k)) (hh (alg.x k)),
    alg.prob.gradient_feasMeas (hg (alg.x k)) (hh (alg.x k))]
  have hrew : ((fderiv ℝ alg.prob.g (alg.x k)).adjoint
        (coordMax 0 (alg.prob.g (alg.x k) + alg.upsilon k • alg.muHat k)) +
      (fderiv ℝ alg.prob.h (alg.x k)).adjoint (alg.prob.h (alg.x k) +
        alg.upsilon k • alg.lamHat k)) -
      ((fderiv ℝ alg.prob.g (alg.x k)).adjoint (coordMax 0 (alg.prob.g (alg.x k))) +
        (fderiv ℝ alg.prob.h (alg.x k)).adjoint (alg.prob.h (alg.x k))) =
      (fderiv ℝ alg.prob.g (alg.x k)).adjoint
        (coordMax 0 (alg.prob.g (alg.x k) + alg.upsilon k • alg.muHat k) -
          coordMax 0 (alg.prob.g (alg.x k))) +
      (fderiv ℝ alg.prob.h (alg.x k)).adjoint (alg.upsilon k • alg.lamHat k) := by
    rw [map_sub, map_add]; abel
  rw [hrew]
  have hg_bnd : ‖(fderiv ℝ alg.prob.g (alg.x k)).adjoint
      (coordMax 0 (alg.prob.g (alg.x k) + alg.upsilon k • alg.muHat k) -
        coordMax 0 (alg.prob.g (alg.x k)))‖ ≤ cg * ‖alg.upsilon k • alg.muHat k‖ := by
    have h1 := norm_adjoint_le (fderiv ℝ alg.prob.g (alg.x k))
      (coordMax 0 (alg.prob.g (alg.x k) + alg.upsilon k • alg.muHat k) -
        coordMax 0 (alg.prob.g (alg.x k)))
    have h2 := norm_coordMax_zero_sub_le (alg.prob.g (alg.x k) + alg.upsilon k • alg.muHat k)
      (alg.prob.g (alg.x k))
    rw [add_sub_cancel_left] at h2
    exact h1.trans (mul_le_mul (hbdg k) h2 (norm_nonneg _) hcg_nn)
  have hh_bnd : ‖(fderiv ℝ alg.prob.h (alg.x k)).adjoint (alg.upsilon k • alg.lamHat k)‖ ≤
      ch * ‖alg.upsilon k • alg.lamHat k‖ :=
    (norm_adjoint_le _ _).trans (mul_le_mul_of_nonneg_right (hbdh k) (norm_nonneg _))
  let cD := cg * setExtent alg.safeG + ch * setExtent alg.safeH
  have hcD_nn : 0 ≤ cD := add_nonneg (mul_nonneg hcg_nn hextG_nn) (mul_nonneg hch_nn hextH_nn)
  have hμ_bnd : ‖alg.upsilon k • alg.muHat k‖ ≤
      alg.eta ^ alg.updateCount k * alg.upsilon0 * alg.rho 0 * setExtent alg.safeG := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (h.upsilon_pos k)]
    calc alg.upsilon k * ‖alg.muHat k‖
        ≤ alg.upsilon k * (alg.rho k * setExtent alg.safeG) :=
          mul_le_mul_of_nonneg_left (h.norm_muHat_le k) (h.upsilon_pos k).le
      _ = alg.eta ^ alg.updateCount k * alg.upsilon0 * alg.rho 0 * setExtent alg.safeG := by
          rw [← mul_assoc, h.upsilon_mul_rho_eq k]
  have hlam_bnd : ‖alg.upsilon k • alg.lamHat k‖ ≤
      alg.eta ^ alg.updateCount k * alg.upsilon0 * alg.rho 0 * setExtent alg.safeH := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (h.upsilon_pos k)]
    calc alg.upsilon k * ‖alg.lamHat k‖
        ≤ alg.upsilon k * (alg.rho k * setExtent alg.safeH) :=
          mul_le_mul_of_nonneg_left (h.norm_lamHat_le k) (h.upsilon_pos k).le
      _ = alg.eta ^ alg.updateCount k * alg.upsilon0 * alg.rho 0 * setExtent alg.safeH := by
          rw [← mul_assoc, h.upsilon_mul_rho_eq k]
  have hsum_bnd : cg * ‖alg.upsilon k • alg.muHat k‖ + ch * ‖alg.upsilon k • alg.lamHat k‖ ≤
      cD * (alg.eta ^ alg.updateCount k * alg.upsilon0 * alg.rho 0) := by
    calc cg * ‖alg.upsilon k • alg.muHat k‖ + ch * ‖alg.upsilon k • alg.lamHat k‖
        ≤ cg * (alg.eta ^ alg.updateCount k * alg.upsilon0 * alg.rho 0 * setExtent alg.safeG) +
          ch * (alg.eta ^ alg.updateCount k * alg.upsilon0 * alg.rho 0 * setExtent alg.safeH) :=
          add_le_add (mul_le_mul_of_nonneg_left hμ_bnd hcg_nn)
            (mul_le_mul_of_nonneg_left hlam_bnd hch_nn)
      _ = cD * (alg.eta ^ alg.updateCount k * alg.upsilon0 * alg.rho 0) := by
          simp only [cD]; ring
  have hcD_term : cD * (alg.eta ^ alg.updateCount k * alg.upsilon0 * alg.rho 0) ≤
      deltaLow / 2 := by
    rcases hcD_nn.eq_or_lt with hcD_zero | hcD_pos
    · rw [← hcD_zero, zero_mul]
      exact div_nonneg hdeltaLow.le (by norm_num)
    · have hterm1 : Nat.ceil (Real.log (deltaLow / (2 * cD * alg.upsilon0 * alg.rho 0)) /
          Real.log alg.eta) ≤ alg.updateCount k :=
        ((le_max_left _ _).trans (le_max_left _ _)).trans hk_upd
      have hden_pos : 0 < 2 * cD * alg.upsilon0 * alg.rho 0 := by
        rw [hrho0, mul_one]
        exact mul_pos (mul_pos zero_lt_two hcD_pos) h.1
      have hpow := pow_le_of_ceil_log_div_le h.eta_pos h.eta_lt_one
        (div_pos hdeltaLow hden_pos) hterm1
      calc cD * (alg.eta ^ alg.updateCount k * alg.upsilon0 * alg.rho 0)
          ≤ cD * ((deltaLow / (2 * cD * alg.upsilon0 * alg.rho 0)) *
              alg.upsilon0 * alg.rho 0) := by
            refine mul_le_mul_of_nonneg_left ?_ hcD_pos.le
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpow h.1.le) (by rw [hrho0]; norm_num)
        _ = deltaLow / 2 := by
            have hne : 2 * cD * alg.upsilon0 * alg.rho 0 ≠ 0 := hden_pos.ne'
            field_simp [hne, hcD_pos.ne', h.1.ne', hrho0]
  exact (norm_add_le _ _).trans ((add_le_add hg_bnd hh_bnd).trans (hsum_bnd.trans hcD_term))

private lemma stopping_of_ge_innerTol_of_penUpdates (h : alg.IsElasticALM)
    (hf : Differentiable ℝ alg.prob.f) (hg : Differentiable ℝ alg.prob.g)
    (hh : Differentiable ℝ alg.prob.h)
    {eps : ℕ → ℝ} {epsilon delta deltaLow cf cg ch : ℝ}
    (hdelta : 0 < delta) (hdeltaLow : 0 < deltaLow) (hcf : 0 < cf)
    (heps_k : ∀ k, alg.prob.IsApproxStationary (alg.upsilon k) (alg.muHat k) (alg.lamHat k)
      (eps k) (alg.x k))
    (hbdf : ∀ k, ‖gradient alg.prob.f (alg.x k)‖ ≤ cf)
    (hbdg : ∀ k, ‖fderiv ℝ alg.prob.g (alg.x k)‖ ≤ cg)
    (hbdh : ∀ k, ‖fderiv ℝ alg.prob.h (alg.x k)‖ ≤ ch)
    {k : ℕ} (hk_eps : eps k ≤ min epsilon (deltaLow / 4))
    (hk_upd : penUpdatesBound alg cf cg ch delta deltaLow ≤ alg.updateCount k) :
    alg.prob.IsApproxKKTTol (alg.x k) (alg.mu k) (alg.lam k) epsilon delta ∨
      alg.prob.IsApproxFeasStatTol (alg.x k) delta deltaLow := by
  have hextG_nn : 0 ≤ setExtent alg.safeG := setExtent_nonneg h.2.1 h.2.2.1
  have hrho0 : alg.rho 0 = 1 := h.2.2.2.2.2.2.2.2.2.1
  have hpert_norm := h.norm_gradient_pertFeasMeas_le_of_penUpdates hf hg hh hdeltaLow hcf
    heps_k hbdf hk_eps hk_upd
  have hdiff_norm := h.norm_gradient_pertFeasMeas_sub_feasMeas_le_of_penUpdates hg hh hdeltaLow
    hbdg hbdh hk_upd
  have hfeas_grad : ‖gradient alg.prob.feasMeas (alg.x k)‖ ≤ deltaLow := by
    calc ‖gradient alg.prob.feasMeas (alg.x k)‖
        = ‖gradient (alg.prob.pertFeasMeas (alg.upsilon k) (alg.muHat k) (alg.lamHat k))
              (alg.x k) -
            (gradient (alg.prob.pertFeasMeas (alg.upsilon k) (alg.muHat k) (alg.lamHat k))
              (alg.x k) - gradient alg.prob.feasMeas (alg.x k))‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
      _ ≤ deltaLow / 2 + deltaLow / 2 := add_le_add hpert_norm hdiff_norm
      _ = deltaLow := by ring
  by_cases hgt : delta < max ‖WithLp.ofLp (coordMax 0 (alg.prob.g (alg.x k)))‖
      ‖WithLp.ofLp (alg.prob.h (alg.x k))‖
  · exact Or.inr ⟨hfeas_grad, hgt⟩
  · left
    have hmax_le : max ‖WithLp.ofLp (coordMax 0 (alg.prob.g (alg.x k)))‖
        ‖WithLp.ofLp (alg.prob.h (alg.x k))‖ ≤ delta := not_lt.1 hgt
    have hg_le : ‖WithLp.ofLp (coordMax 0 (alg.prob.g (alg.x k)))‖ ≤ delta :=
      (le_max_left _ _).trans hmax_le
    have hh_le : ‖WithLp.ofLp (alg.prob.h (alg.x k))‖ ≤ delta :=
      (le_max_right _ _).trans hmax_le
    have hext_bnd : alg.upsilon k * alg.rho k * setExtent alg.safeG ≤ delta := by
      rcases hextG_nn.eq_or_lt with hext_zero | hext_pos
      · rw [← hext_zero, mul_zero]; exact hdelta.le
      · have hterm3 : Nat.ceil (Real.log (delta / (setExtent alg.safeG * alg.upsilon0 *
            alg.rho 0)) / Real.log alg.eta) ≤ alg.updateCount k :=
          (le_max_right _ _).trans hk_upd
        have hden_pos : 0 < setExtent alg.safeG * alg.upsilon0 * alg.rho 0 := by
          rw [hrho0, mul_one]; exact mul_pos hext_pos h.1
        have hpow := pow_le_of_ceil_log_div_le h.eta_pos h.eta_lt_one
          (div_pos hdelta hden_pos) hterm3
        rw [h.upsilon_mul_rho_eq k]
        calc alg.eta ^ alg.updateCount k * alg.upsilon0 * alg.rho 0 * setExtent alg.safeG
            ≤ (delta / (setExtent alg.safeG * alg.upsilon0 * alg.rho 0)) *
                alg.upsilon0 * alg.rho 0 * setExtent alg.safeG := by
              refine mul_le_mul_of_nonneg_right ?_ hext_pos.le
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hpow h.1.le) (by rw [hrho0]; norm_num)
          _ = delta := by
              have hne : setExtent alg.safeG * alg.upsilon0 * alg.rho 0 ≠ 0 := hden_pos.ne'
              have hu0 : alg.upsilon0 ≠ 0 := h.1.ne'
              field_simp [hne, hu0, hrho0]
    refine ⟨fun i ↦ alg.mu_nonneg (h.upsilon_pos k) i, ?_, hg_le, hh_le, fun i hgi ↦ ?_⟩
    · have hsub_k := heps_k k
      rw [NLP.isApproxStationary_iff] at hsub_k
      rw [alg.gradient_lagrangian_eq_gradient_augLag (h.upsilon_pos k) (hf (alg.x k))
        (hg (alg.x k)) (hh (alg.x k))]
      exact hsub_k.trans (hk_eps.trans (min_le_left _ _))
    · have hum_le : alg.upsilon k * alg.muHat k i ≤ delta := by
        have h1 : alg.upsilon k * alg.muHat k i ≤ alg.upsilon k * ‖alg.muHat k‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (h.upsilon_pos k).le
          have hpa := PiLp.norm_apply_le (alg.muHat k) i
          rw [Real.norm_eq_abs] at hpa
          exact (le_abs_self _).trans hpa
        exact h1.trans ((mul_le_mul_of_nonneg_left (h.norm_muHat_le k)
          (h.upsilon_pos k).le).trans (by rwa [← mul_assoc]))
      have hscaled : (alg.upsilon k • alg.mu k) i = 0 := by
        rw [alg.upsilon_smul_mu_eq (h.upsilon_pos k), coordMax_apply, PiLp.zero_apply,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact max_eq_left (by linarith)
      rw [PiLp.smul_apply, smul_eq_mul] at hscaled
      exact (mul_eq_zero.1 hscaled).resolve_left (h.upsilon_pos k).ne'

private lemma residual_add_sub_one_le_pow_mul_of_eq (h : alg.IsElasticALM)
    {t : ℕ} (ht : 1 ≤ t) {m : ℕ}
    (hsame : alg.updateCount (t + m) = alg.updateCount t) :
    alg.residual (t + m - 1) ≤ alg.tau ^ m * alg.residual (t - 1) := by
  have hdec : ∀ j ≤ m, alg.residual (t + j - 1) ≤ alg.tau ^ j * alg.residual (t - 1) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj_le : j ≤ m := Nat.le_of_succ_le hj
      have hupd_eq : alg.updateCount (t + j + 1) = alg.updateCount (t + j) := by
        have h1 := alg.updateCount_monotone (by omega : t ≤ t + j)
        have h2 := alg.updateCount_monotone (by omega : t + j ≤ t + j + 1)
        have h3 := alg.updateCount_monotone (by omega : t + j + 1 ≤ t + m)
        omega
      have hstep : alg.residual (t + j) ≤ alg.tau * alg.residual (t + j - 1) := by
        by_cases hc : t + j = 0 ∨ alg.residual (t + j) ≤ alg.tau * alg.residual (t + j - 1)
        · rcases hc with h0 | hle
          · omega
          · exact hle
        · rw [alg.updateCount_succ_of_gt hc] at hupd_eq
          omega
      have heq_idx : t + (j + 1) - 1 = t + j := by omega
      rw [heq_idx]
      calc alg.residual (t + j)
          ≤ alg.tau * alg.residual (t + j - 1) := hstep
        _ ≤ alg.tau * (alg.tau ^ j * alg.residual (t - 1)) :=
            mul_le_mul_of_nonneg_left (ih hj_le) h.2.2.2.2.2.1.1.le
        _ = alg.tau ^ (j + 1) * alg.residual (t - 1) := by rw [pow_succ']; ring
  exact hdec m le_rfl

/-- For an elastically safeguarded ALM sequence with differentiable `f, g, h`, positive bounds
`δ, δ_low, c_f, c_viol > 0`, nonnegative derivative bounds `c_g, c_h ≥ 0`, residual bound
`V_k ≤ c_viol`, and `ε_k ≤ min{ε, δ_low / 4}` for `k ≥ K`, within at most
`outerIterBound alg K cf cg ch cviol delta deltaLow` outer iterations there exists an iterate
`k` satisfying either the `(ε, δ)`-KKT condition or the `(δ, δ_low)`-feasibility-stationarity
condition, and these two conditions are mutually exclusive. -/
theorem complexity_outer (h : alg.IsElasticALM)
    (hf : Differentiable ℝ alg.prob.f) (hg : Differentiable ℝ alg.prob.g)
    (hh : Differentiable ℝ alg.prob.h)
    {K : ℕ} {eps : ℕ → ℝ} {epsilon delta deltaLow cf cg ch cviol : ℝ}
    (hdelta : 0 < delta) (hdeltaLow : 0 < deltaLow) (hcf : 0 < cf) (hcviol : 0 < cviol)
    (hK : ∀ k ≥ K, eps k ≤ min epsilon (deltaLow / 4))
    (hsub : ∀ k, alg.prob.IsApproxStationary (alg.upsilon k) (alg.muHat k) (alg.lamHat k)
      (eps k) (alg.x k))
    (hbdf : ∀ k, ‖gradient alg.prob.f (alg.x k)‖ ≤ cf)
    (hbdg : ∀ k, ‖fderiv ℝ alg.prob.g (alg.x k)‖ ≤ cg)
    (hbdh : ∀ k, ‖fderiv ℝ alg.prob.h (alg.x k)‖ ≤ ch)
    (hbdv : ∀ k, alg.residual k ≤ cviol) :
    ∃ k ≤ outerIterBound alg K cf cg ch cviol delta deltaLow,
      (alg.prob.IsApproxKKTTol (alg.x k) (alg.mu k) (alg.lam k) epsilon delta ∨
        alg.prob.IsApproxFeasStatTol (alg.x k) delta deltaLow) ∧
      ¬ (alg.prob.IsApproxKKTTol (alg.x k) (alg.mu k) (alg.lam k) epsilon delta ∧
        alg.prob.IsApproxFeasStatTol (alg.x k) delta deltaLow) := by
  let Nupd := penUpdatesBound alg cf cg ch delta deltaLow
  let M := Nat.ceil (Real.log (delta / cviol) / Real.log alg.tau)
  let k0 := max K 1
  let Nout := outerIterBound alg K cf cg ch cviol delta deltaLow
  have hNout_eq : Nout = k0 + Nupd * M := rfl
  rcases le_or_gt cviol delta with hcv_le | hcv_gt
  · have hk_le : K ≤ Nout := (le_max_left K 1).trans (Nat.le_add_right k0 _)
    have hKKT := alg.residual_le_imp_isApproxKKTTol (h.upsilon_pos K) (hf (alg.x K))
      (hg (alg.x K)) (hh (alg.x K)) (hsub K) ((hK K le_rfl).trans (min_le_left _ _))
      ((hbdv K).trans hcv_le)
    exact ⟨K, hk_le, Or.inl hKKT,
      alg.prob.not_isApproxKKTTol_and_isApproxFeasStatTol _ _ _ _ _ _⟩
  · by_cases hex : ∃ k, k0 ≤ k ∧ k ≤ Nout ∧ alg.residual k ≤ delta
    · rcases hex with ⟨k, hk0, hkN, hres_k⟩
      have hKKT := alg.residual_le_imp_isApproxKKTTol (h.upsilon_pos k) (hf (alg.x k))
        (hg (alg.x k)) (hh (alg.x k)) (hsub k)
        ((hK k ((le_max_left K 1).trans hk0)).trans (min_le_left _ _)) hres_k
      exact ⟨k, hkN, Or.inl hKKT,
        alg.prob.not_isApproxKKTTol_and_isApproxFeasStatTol _ _ _ _ _ _⟩
    · push Not at hex
      have hM_pos : 1 ≤ M := by
        have hτ_pos : 0 < alg.tau := h.2.2.2.2.2.1.1
        have hτ_lt : alg.tau < 1 := h.2.2.2.2.2.1.2
        have hdiv_lt : delta / cviol < 1 := (div_lt_one hcviol).2 hcv_gt
        have hnum_neg : Real.log (delta / cviol) < 0 :=
          Real.log_neg (div_pos hdelta hcviol) hdiv_lt
        have hden_neg : Real.log alg.tau < 0 := Real.log_neg hτ_pos hτ_lt
        exact Nat.ceil_pos.2 (div_pos_of_neg_of_neg hnum_neg hden_neg)
      have hpow_M : alg.tau ^ M * cviol ≤ delta := by
        have hτ_pos : 0 < alg.tau := h.2.2.2.2.2.1.1
        have hτ_lt : alg.tau < 1 := h.2.2.2.2.2.1.2
        have hpow := pow_le_of_ceil_log_div_le hτ_pos hτ_lt (div_pos hdelta hcviol) le_rfl
        calc alg.tau ^ M * cviol ≤ (delta / cviol) * cviol :=
              mul_le_mul_of_nonneg_right hpow hcviol.le
          _ = delta := div_mul_cancel₀ _ hcviol.ne'
      have hupd_ind : ∀ r : ℕ, r ≤ Nupd → r ≤ alg.updateCount (k0 + r * M) := by
        intro r hr
        induction r with
        | zero => exact Nat.zero_le _
        | succ r ih =>
          have ihr := ih (Nat.le_of_succ_le hr)
          have hlt : alg.updateCount (k0 + r * M) < alg.updateCount (k0 + (r + 1) * M) := by
            by_contra hnot
            have hle1 := Nat.le_of_not_lt hnot
            have hle2 := alg.updateCount_monotone
              (Nat.add_le_add_left (Nat.mul_le_mul_right M (Nat.le_succ r)) k0)
            have heq : alg.updateCount (k0 + r * M + M) = alg.updateCount (k0 + r * M) := by
              rw [show k0 + r * M + M = k0 + (r + 1) * M by ring]
              exact le_antisymm hle1 hle2
            have hres_le := h.residual_add_sub_one_le_pow_mul_of_eq
              (by omega : 1 ≤ k0 + r * M) heq
            have hres_delta : alg.residual (k0 + r * M + M - 1) ≤ delta := by
              calc alg.residual (k0 + r * M + M - 1)
                  ≤ alg.tau ^ M * alg.residual (k0 + r * M - 1) := hres_le
                _ ≤ alg.tau ^ M * cviol :=
                    mul_le_mul_of_nonneg_left (hbdv _) (pow_nonneg h.2.2.2.2.2.1.1.le M)
                _ ≤ delta := hpow_M
            have hk_ge : k0 ≤ k0 + r * M + M - 1 := by omega
            have hk_le : k0 + r * M + M - 1 ≤ Nout := by
              have hmul_le : r * M + M ≤ Nupd * M := by
                simpa [Nat.succ_mul] using Nat.mul_le_mul_right M hr
              rw [hNout_eq]
              omega
            exact absurd (hex _ hk_ge hk_le) (not_lt.2 hres_delta)
          omega
      have hupd_N : Nupd ≤ alg.updateCount Nout := by
        rw [hNout_eq]
        exact hupd_ind Nupd le_rfl
      have hstop := h.stopping_of_ge_innerTol_of_penUpdates hf hg hh hdelta hdeltaLow hcf hsub
        hbdf hbdg hbdh (hK Nout ((le_max_left K 1).trans (Nat.le_add_right k0 _))) hupd_N
      exact ⟨Nout, le_rfl, hstop,
        alg.prob.not_isApproxKKTTol_and_isApproxFeasStatTol _ _ _ _ _ _⟩

/-- For an elastically safeguarded ALM sequence with differentiable `f, g, h`,
`ε, δ, δ_low, c_f, c_viol, c_in, ε₀ > 0`, `γ_ε ∈ (0, 1)`, `ε_k = max{min{ε, δ_low/4}, γ_ε^k ε₀}`,
nonnegative derivative bounds `c_g, c_h ≥ 0`, residual bound `V_k ≤ c_viol`, and inner complexity
bound `innerSteps k ≤ c_in / (υ_k ε_k)²`, setting `K = innerTolIndex eps0 gammaEps epsilon deltaLow`
yields `ε_k ≤ min{ε, δ_low/4}` for all `k ≥ K` and a mutually exclusive stopping iterate
`k ≤ N_out` whose cumulative inner iteration count is at most `totalIterBound`. -/
theorem total_count_iterations (h : alg.IsElasticALM)
    (hf : Differentiable ℝ alg.prob.f) (hg : Differentiable ℝ alg.prob.g)
    (hh : Differentiable ℝ alg.prob.h)
    {eps : ℕ → ℝ} {innerSteps : ℕ → ℕ}
    {epsilon delta deltaLow cf cg ch cviol cin eps0 gammaEps : ℝ}
    (heps_pos : 0 < epsilon) (hdelta : 0 < delta) (hdeltaLow : 0 < deltaLow)
    (hcf : 0 < cf) (hcviol : 0 < cviol) (hcin : 0 < cin)
    (heps0 : 0 < eps0) (hgammaEps : gammaEps ∈ Set.Ioo 0 1)
    (heps_seq : ∀ k, eps k = max (min epsilon (deltaLow / 4)) (gammaEps ^ k * eps0))
    (hsub : ∀ k, alg.prob.IsApproxStationary (alg.upsilon k) (alg.muHat k) (alg.lamHat k)
      (eps k) (alg.x k))
    (hinner : ∀ k, (innerSteps k : ℝ) ≤ innerIterBound cin (alg.upsilon k) (eps k))
    (hbdf : ∀ k, ‖gradient alg.prob.f (alg.x k)‖ ≤ cf)
    (hbdg : ∀ k, ‖fderiv ℝ alg.prob.g (alg.x k)‖ ≤ cg)
    (hbdh : ∀ k, ‖fderiv ℝ alg.prob.h (alg.x k)‖ ≤ ch)
    (hbdv : ∀ k, alg.residual k ≤ cviol) :
    let K := innerTolIndex eps0 gammaEps epsilon deltaLow
    (∀ k ≥ K, eps k ≤ min epsilon (deltaLow / 4)) ∧
    ∃ k ≤ outerIterBound alg K cf cg ch cviol delta deltaLow,
      (alg.prob.IsApproxKKTTol (alg.x k) (alg.mu k) (alg.lam k) epsilon delta ∨
        alg.prob.IsApproxFeasStatTol (alg.x k) delta deltaLow) ∧
      ¬ (alg.prob.IsApproxKKTTol (alg.x k) (alg.mu k) (alg.lam k) epsilon delta ∧
        alg.prob.IsApproxFeasStatTol (alg.x k) delta deltaLow) ∧
      ∑ j ∈ Finset.range (k + 1), innerSteps j ≤
        totalIterBound alg K cf cg ch cviol delta deltaLow cin eps0 gammaEps := by
  intro K
  have hmin_pos : 0 < min epsilon (deltaLow / 4) :=
    lt_min heps_pos (div_pos hdeltaLow (by norm_num))
  have hK : ∀ k ≥ K, eps k ≤ min epsilon (deltaLow / 4) := fun k hk ↦ by
    have hpow := pow_le_of_ceil_log_div_le hgammaEps.1 hgammaEps.2 (div_pos hmin_pos heps0) hk
    have hterm : gammaEps ^ k * eps0 ≤ min epsilon (deltaLow / 4) := by
      calc gammaEps ^ k * eps0 ≤ (min epsilon (deltaLow / 4) / eps0) * eps0 :=
            mul_le_mul_of_nonneg_right hpow heps0.le
        _ = min epsilon (deltaLow / 4) := div_mul_cancel₀ _ heps0.ne'
    rw [heps_seq k]
    exact max_le le_rfl hterm
  obtain ⟨k, hk_le, hstop, hmut⟩ :=
    h.complexity_outer hf hg hh hdelta hdeltaLow hcf hcviol hK hsub hbdf hbdg hbdh hbdv
  refine ⟨hK, k, hk_le, hstop, hmut, ?_⟩
  let N := outerIterBound alg K cf cg ch cviol delta deltaLow
  let theta := (alg.gamma * gammaEps)⁻¹ ^ 2
  have hγ_pos : 0 < alg.gamma := h.2.2.2.2.2.2.1.1
  have hγ_lt : alg.gamma < 1 := h.2.2.2.2.2.2.1.2
  have hgg_pos : 0 < alg.gamma * gammaEps := mul_pos hγ_pos hgammaEps.1
  have hgg_lt : alg.gamma * gammaEps < 1 := by
    calc alg.gamma * gammaEps < 1 * gammaEps := mul_lt_mul_of_pos_right hγ_lt hgammaEps.1
      _ < 1 * 1 := mul_lt_mul_of_pos_left hgammaEps.2 zero_lt_one
      _ = 1 := one_mul 1
  have hθ_gt : 1 < theta := by
    have hinv_gt : 1 < (alg.gamma * gammaEps)⁻¹ := one_lt_inv₀ hgg_pos |>.2 hgg_lt
    exact one_lt_pow₀ hinv_gt two_ne_zero
  have hθ_ne : theta ≠ 1 := hθ_gt.ne'
  have hterm_le : ∀ j : ℕ, (innerSteps j : ℝ) ≤ (cin / (alg.upsilon0 * eps0) ^ 2) * theta ^ j :=
    fun j ↦ by
      have hu_ge : alg.upsilon0 * alg.gamma ^ j ≤ alg.upsilon j := h.upsilon_ge_pow_mul j
      have he_ge : gammaEps ^ j * eps0 ≤ eps j := by
        rw [heps_seq j]; exact le_max_right _ _
      have hu_pos_j : 0 < alg.upsilon0 * alg.gamma ^ j := mul_pos h.1 (pow_pos hγ_pos j)
      have he_pos_j : 0 < gammaEps ^ j * eps0 := mul_pos (pow_pos hgammaEps.1 j) heps0
      have hprod_le :
          (alg.upsilon0 * eps0) * (alg.gamma * gammaEps) ^ j ≤ alg.upsilon j * eps j := by
        have h1 := mul_le_mul hu_ge he_ge he_pos_j.le (h.upsilon_pos j).le
        have h2 : (alg.upsilon0 * alg.gamma ^ j) * (gammaEps ^ j * eps0) =
            (alg.upsilon0 * eps0) * (alg.gamma * gammaEps) ^ j := by
          rw [mul_pow]; ring
        rwa [h2] at h1
      have hprod_pos : 0 < (alg.upsilon0 * eps0) * (alg.gamma * gammaEps) ^ j :=
        mul_pos (mul_pos h.1 heps0) (pow_pos hgg_pos j)
      have hsq_le : ((alg.upsilon0 * eps0) * (alg.gamma * gammaEps) ^ j) ^ 2 ≤
          (alg.upsilon j * eps j) ^ 2 :=
        (sq_le_sq₀ hprod_pos.le (mul_nonneg (h.upsilon_pos j).le (he_pos_j.le.trans he_ge))).2
          hprod_le
      have hinv_le : innerIterBound cin (alg.upsilon j) (eps j) ≤
          (cin / (alg.upsilon0 * eps0) ^ 2) * theta ^ j := by
        rw [innerIterBound_def]
        have hdiv : cin / (alg.upsilon j * eps j) ^ 2 ≤
            cin / ((alg.upsilon0 * eps0) * (alg.gamma * gammaEps) ^ j) ^ 2 :=
          div_le_div_of_nonneg_left hcin.le (sq_pos_of_pos hprod_pos) hsq_le
        have heq_rhs : cin / ((alg.upsilon0 * eps0) * (alg.gamma * gammaEps) ^ j) ^ 2 =
            (cin / (alg.upsilon0 * eps0) ^ 2) * theta ^ j := by
          simp only [theta, inv_pow, ← pow_mul]
          rw [mul_pow, ← pow_mul, mul_comm j 2]
          have hne1 : alg.upsilon0 * eps0 ≠ 0 := (mul_pos h.1 heps0).ne'
          have hne2 : alg.gamma * gammaEps ≠ 0 := hgg_pos.ne'
          field_simp [hne1, hne2]
        rwa [heq_rhs] at hdiv
      exact (hinner j).trans hinv_le
  have hsum_le : ((∑ j ∈ Finset.range (k + 1), innerSteps j : ℕ) : ℝ) ≤
      (cin / (alg.upsilon0 * eps0) ^ 2) * ((theta ^ (N + 1) - 1) / (theta - 1)) := by
    rw [Nat.cast_sum]
    calc ∑ j ∈ Finset.range (k + 1), (innerSteps j : ℝ)
        ≤ ∑ j ∈ Finset.range (k + 1), (cin / (alg.upsilon0 * eps0) ^ 2) * theta ^ j :=
          Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ ≤ ∑ j ∈ Finset.range (N + 1), (cin / (alg.upsilon0 * eps0) ^ 2) * theta ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hk_le))
            fun j _ _ ↦ mul_nonneg (div_nonneg hcin.le (sq_nonneg _))
              (pow_nonneg (by positivity) j)
      _ = (cin / (alg.upsilon0 * eps0) ^ 2) * ∑ j ∈ Finset.range (N + 1), theta ^ j := by
          rw [← Finset.mul_sum]
      _ = (cin / (alg.upsilon0 * eps0) ^ 2) * ((theta ^ (N + 1) - 1) / (theta - 1)) := by
          rw [geom_sum_eq hθ_ne (N + 1)]
  change ∑ j ∈ Finset.range (k + 1), innerSteps j ≤
    Nat.ceil ((cin / (alg.upsilon0 * eps0) ^ 2) * ((theta ^ (N + 1) - 1) / (theta - 1)))
  exact Nat.cast_le.1 (hsum_le.trans (Nat.le_ceil _))

end Complexity
end IsElasticALM
end ElasticALM

/-! ### 4. Concrete Intended-Domain `EuclideanSpace ℝ (Fin 2)` Witness -/

section NonVacuity

private noncomputable def toLp1CLMComp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) : E →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin 1 ↦ L)

private lemma toLp1CLMComp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (x : E) (i : Fin 1) : toLp1CLMComp L x i = L x := rfl

/-- Joint intended-domain witness on `EuclideanSpace ℝ (Fin 2)` satisfying all hypotheses of
both the outer and total inner iteration complexity theorems. -/
theorem exists_complexity_witness_fin2 :
    ∃ (alg : ElasticALM 2 1 1) (eps : ℕ → ℝ) (innerSteps : ℕ → ℕ)
      (epsilon delta deltaLow cf cg ch cviol cin eps0 gammaEps : ℝ),
      alg.IsElasticALM ∧
      Differentiable ℝ alg.prob.f ∧
      Differentiable ℝ alg.prob.g ∧
      Differentiable ℝ alg.prob.h ∧
      0 < epsilon ∧ 0 < delta ∧ 0 < deltaLow ∧ 0 < cf ∧ 0 < cviol ∧ 0 < cin ∧
      0 < eps0 ∧ gammaEps ∈ Set.Ioo 0 1 ∧
      (∀ k, eps k = max (min epsilon (deltaLow / 4)) (gammaEps ^ k * eps0)) ∧
      (∀ k, alg.prob.IsApproxStationary (alg.upsilon k) (alg.muHat k) (alg.lamHat k)
        (eps k) (alg.x k)) ∧
      (∀ k, (innerSteps k : ℝ) ≤ innerIterBound cin (alg.upsilon k) (eps k)) ∧
      (∀ k, ‖gradient alg.prob.f (alg.x k)‖ ≤ cf) ∧
      (∀ k, ‖fderiv ℝ alg.prob.g (alg.x k)‖ ≤ cg) ∧
      (∀ k, ‖fderiv ℝ alg.prob.h (alg.x k)‖ ≤ ch) ∧
      (∀ k, alg.residual k ≤ cviol) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let P : NLP 2 1 1 :=
    { f := fun x ↦ x 0 + x 1
      g := fun x ↦ WithLp.toLp 2 (fun _ ↦ -(x 0))
      h := fun x ↦ WithLp.toLp 2 (fun _ ↦ x 1) }
  let xBar : EuclideanSpace ℝ (Fin 2) := 0
  let μ0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let lam0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ -1)
  let boxG : Set (EuclideanSpace ℝ (Fin 1)) :=
    boxSet (WithLp.toLp 2 (fun _ ↦ 0)) (WithLp.toLp 2 (fun _ ↦ 2))
  let boxH : Set (EuclideanSpace ℝ (Fin 1)) :=
    boxSet (WithLp.toLp 2 (fun _ ↦ -2)) (WithLp.toLp 2 (fun _ ↦ 2))
  let alg : ElasticALM 2 1 1 :=
    { prob := P
      upsilon0 := 1
      safeG := boxG
      safeH := boxH
      tau := 1 / 2
      gamma := 1 / 4
      eta := 3 / 8
      x := fun _ ↦ xBar
      muHat := fun _ ↦ μ0
      lamHat := fun _ ↦ lam0
      upsilon := fun _ ↦ 1
      rho := fun _ ↦ 1 }
  have hcomp_box : ∀ a b : ℝ, a ≤ b →
      IsCompact (boxSet (WithLp.toLp 2 (fun _ : Fin 1 ↦ a))
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ b))) := fun a b _ ↦ by
    have heq : boxSet (WithLp.toLp 2 (fun _ : Fin 1 ↦ a))
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ b)) =
        (EuclideanSpace.equiv (Fin 1) ℝ).symm '' Set.pi Set.univ (fun _ ↦ Set.Icc a b) := by
      ext v
      simp only [mem_boxSet_iff, Set.mem_image, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
        forall_true_left]
      constructor
      · intro hv; exact ⟨WithLp.ofLp v, fun i ↦ hv i, rfl⟩
      · rintro ⟨w, hw, rfl⟩ i; exact hw i
    rw [heq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous
  have hf_diff : Differentiable ℝ P.f := p0.differentiable.add p1.differentiable
  have hg_eq : P.g = toLp1CLMComp (-p0) := by ext x i; simp [P, toLp1CLMComp_apply, p0]
  have hh_eq : P.h = toLp1CLMComp p1 := by ext x i; simp [P, toLp1CLMComp_apply, p1]
  have hg_diff : Differentiable ℝ P.g := by
    rw [hg_eq]; exact (toLp1CLMComp (-p0)).differentiable
  have hh_diff : Differentiable ℝ P.h := by
    rw [hh_eq]; exact (toLp1CLMComp p1).differentiable
  have hAlg : alg.IsElasticALM := by
    refine ⟨one_pos, ⟨μ0, fun i ↦ by fin_cases i; norm_num [μ0]⟩, hcomp_box 0 2 (by norm_num),
      ⟨lam0, fun i ↦ by fin_cases i; norm_num [lam0]⟩, hcomp_box (-2) 2 (by norm_num),
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, ?_⟩,
      rfl, rfl, fun k ↦ ⟨⟨μ0, fun i ↦ by fin_cases i; norm_num [μ0], one_smul _ _⟩,
        ⟨lam0, fun i ↦ by fin_cases i; norm_num [lam0], one_smul _ _⟩⟩, fun k ↦ ?_⟩
    · dsimp only [alg]
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    · have hres0 : alg.residual k = 0 := by
        rw [alg.residual_eq_max_norm_coordMax k]
        dsimp only [alg]
        have h1 : coordMax (P.g xBar) (-((1 : ℝ) • μ0)) = 0 := by
          ext i; simp [P, xBar, μ0]
        have h2 : P.h xBar = 0 := by ext i; simp [P, xBar]
        rw [h1, h2, norm_zero, max_self]
      by_cases hk0 : k = 0
      · simp [hk0, alg]
      · have hle : alg.residual k ≤ alg.tau * alg.residual (k - 1) := by
          rw [hres0]; rw [ElasticALM.residual_def]
          exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (le_max_of_le_right (norm_nonneg _))
        rw [ite_eq_left (Or.inr hle)]
        exact ⟨rfl, rfl⟩
  let eps : ℕ → ℝ := fun k ↦ max (min (1 : ℝ) ((1 : ℝ) / 4)) ((1 / 2 : ℝ) ^ k * 1)
  have hsub : ∀ k, alg.prob.IsApproxStationary (alg.upsilon k) (alg.muHat k) (alg.lamHat k)
      (eps k) (alg.x k) := fun k ↦ by
    rw [NLP.isApproxStationary_iff]
    dsimp only [alg]
    rw [P.gradient_augLag one_pos μ0 lam0 (hf_diff xBar) (hg_diff xBar) (hh_diff xBar)]
    have hg_arg : coordMax 0 (μ0 + (1 : ℝ)⁻¹ • P.g xBar) = μ0 := by
      ext i; simp [P, xBar, μ0]
    have hh_arg : lam0 + (1 : ℝ)⁻¹ • P.h xBar = lam0 := by
      ext i; simp [P, xBar, lam0]
    have hgrad_sum : gradient P.f xBar + (fderiv ℝ P.g xBar).adjoint μ0 +
        (fderiv ℝ P.h xBar).adjoint lam0 = 0 := by
      apply ext_inner_right ℝ; intro w
      rw [inner_zero_left, inner_add_left, inner_add_left,
        ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
      have hfd_f : HasGradientAt P.f (WithLp.toLp 2 ![1, 1]) xBar := by
        rw [hasGradientAt_iff_hasFDerivAt]
        have hsum : HasFDerivAt P.f (p0 + p1) xBar := p0.hasFDerivAt.add p1.hasFDerivAt
        convert hsum using 1
        ext v
        simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, p0, p1]
      have hg_fd : fderiv ℝ P.g xBar = toLp1CLMComp (-p0) := by
        rw [hg_eq]; exact (toLp1CLMComp (-p0)).hasFDerivAt.fderiv
      have hh_fd : fderiv ℝ P.h xBar = toLp1CLMComp p1 := by
        rw [hh_eq]; exact (toLp1CLMComp p1).hasFDerivAt.fderiv
      rw [hfd_f.gradient, hg_fd, hh_fd]
      simp [PiLp.inner_apply, Fin.sum_univ_two, toLp1CLMComp_apply, p0, p1, μ0, lam0]
    rw [hg_arg, hh_arg, hgrad_sum, norm_zero]
    exact le_max_of_le_left (le_min (by norm_num) (by norm_num))
  have hbdf : ∀ k, ‖gradient alg.prob.f (alg.x k)‖ ≤ (2 : ℝ) := fun k ↦ by
    have hfd_f : HasGradientAt P.f (WithLp.toLp 2 ![1, 1]) (alg.x k) := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hsum : HasFDerivAt P.f (p0 + p1) (alg.x k) := p0.hasFDerivAt.add p1.hasFDerivAt
      convert hsum using 1
      ext v
      simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, p0, p1]
    change ‖gradient P.f (alg.x k)‖ ≤ 2
    rw [hfd_f.gradient]
    have hsq : ‖(WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; norm_num [Fin.sum_univ_two]
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using
      Real.sqrt_le_sqrt hsq
  have hbdg : ∀ k, ‖fderiv ℝ alg.prob.g (alg.x k)‖ ≤ (2 : ℝ) := fun k ↦ by
    change ‖fderiv ℝ P.g (alg.x k)‖ ≤ 2
    rw [hg_eq, (toLp1CLMComp (-p0)).hasFDerivAt.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ ?_
    have hsq : ‖toLp1CLMComp (-p0) w‖ = |w 0| := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      simp [toLp1CLMComp_apply, p0, Real.sqrt_sq_eq_abs]
    rw [hsq]
    have hpa := PiLp.norm_apply_le w 0
    rw [Real.norm_eq_abs] at hpa
    linarith [norm_nonneg w]
  have hbdh : ∀ k, ‖fderiv ℝ alg.prob.h (alg.x k)‖ ≤ (2 : ℝ) := fun k ↦ by
    change ‖fderiv ℝ P.h (alg.x k)‖ ≤ 2
    rw [hh_eq, (toLp1CLMComp p1).hasFDerivAt.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ ?_
    have hsq : ‖toLp1CLMComp p1 w‖ = |w 1| := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      simp [toLp1CLMComp_apply, p1, Real.sqrt_sq_eq_abs]
    rw [hsq]
    have hpa := PiLp.norm_apply_le w 1
    rw [Real.norm_eq_abs] at hpa
    linarith [norm_nonneg w]
  have hbdv : ∀ k, alg.residual k ≤ (1 : ℝ) := fun k ↦ by
    rw [alg.residual_eq_max_norm_coordMax k]
    dsimp only [alg]
    have h1 : coordMax (P.g xBar) (-((1 : ℝ) • μ0)) = 0 := by ext i; simp [P, xBar, μ0]
    have h2 : P.h xBar = 0 := by ext i; simp [P, xBar]
    rw [h1, h2, norm_zero, max_self]
    exact zero_le_one
  refine ⟨alg, eps, fun _ ↦ 0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1 / 2, hAlg, hf_diff, hg_diff,
    hh_diff, one_pos, one_pos, one_pos, by norm_num, one_pos, one_pos, one_pos,
    ⟨by norm_num, by norm_num⟩, fun _ ↦ rfl, hsub, fun k ↦ ?_, hbdf, hbdg, hbdh, hbdv⟩
  rw [innerIterBound_def, Nat.cast_zero]
  positivity

end NonVacuity

end Papers.arxiv_2607_02697
