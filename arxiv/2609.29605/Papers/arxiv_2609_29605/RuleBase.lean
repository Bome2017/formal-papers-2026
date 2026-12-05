module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puyu Zeng, "A summation rule for the
   four-coupling beta function of four-dimensional nonplanar Euclidean scalar $φ^{4}$ theory
   under factorial coefficient bounds, and a domain on which the summed beta function is well
   defined", arXiv:2609.29605 (v1), https://arxiv.org/abs/2609.29605. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2609_29605.Elementary
public import Papers.arxiv_2609_29605.Prelim
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cut Borel--Laplace Summation Rule and Incomplete Gamma Identities (`arXiv:2609.29605v1`)

Formalization of Section 4 of Puyu Zeng, *"A summation rule for the four-coupling beta function of
four-dimensional nonplanar Euclidean scalar $\varphi^{4}$ theory under factorial coefficient bounds,
and a domain on which the summed beta function is well defined"* (`arXiv:2609.29605v1`), under
standard Lean axioms:

- **Scale-covariant real-analytic gauge and cut height**: `gaugePoly`, `gauge` ($\nu_k$),
  `cutHeight` ($T(\mathbf{c})$), homogeneity (`gauge_smul`, `cutHeight_smul`), real-analyticity off
  the origin (`gauge_analyticOnNhd`), and norm comparisons (`norm_le_gauge`,
  `gauge_le_four_rpow_mul_norm`, `gauge_le_l2Norm`, `gauge_le_l1Norm`, `cutHeight_ge_thetaK_div`).
- **Incomplete gamma ratios and Poisson tail weights**: canonical `TauCeti.regularizedGamma`
  ($P(p, T)$) and `Real.regularizedUpperGamma` ($Q(p, T)$), `poissonTailWeight`, integral and
  Poisson bridges (`regularizedGamma_nat_eq_integral`, `regularizedGamma_nat_eq_poissonMeasure`),
  and upper bounds (`regularizedGamma_nat_le_min`, `regularizedUpperGamma_nat_le`).
- **Cut Borel--Laplace summation rule**: `borelIntegrand`, `summationRule`, quadratic bound
  `abs_summationRule_le`, Poisson-averaged series representations `hasSum_summationRule` and
  `summationRule_eq_poisson_expectation`, $\mathbb{R}$-linearity (`summationRule_add`,
  `summationRule_smul`, `summationRuleLinearMap`), and non-regularity on `singleMonomialBeta`.
-/

@[expose] public section

open Filter Finset MeasureTheory Metric Topology
open scoped ContDiff ENNReal Interval NNReal

namespace Papers.arxiv_2609_29605

/-! ### Section 4: The Summation Rule -/

section GaugeAndRule

/-- The even-power sum polynomial $P_k(\mathbf{c}) = \sum_{i=0}^{3} c_i^{2k}$ on
$\mathbb{R}^4$. -/
def gaugePoly (k : ℕ) (c : Fin 4 → ℝ) : ℝ := ∑ i : Fin 4, c i ^ (2 * k)

/-- Definitional unfolding of `gaugePoly`. -/
theorem gaugePoly_def (k : ℕ) (c : Fin 4 → ℝ) :
    gaugePoly k c = ∑ i : Fin 4, c i ^ (2 * k) := rfl

/-- Evaluation of `gaugePoly k` at the origin $0 \in \mathbb{R}^4$ for $k \ge 1$. -/
@[simp, grind =]
theorem gaugePoly_zero {k : ℕ} (hk : 1 ≤ k) : gaugePoly k 0 = 0 := by
  have hne : 2 * k ≠ 0 := by omega
  simp [gaugePoly_def, hne]

/-- Nonnegativity of `gaugePoly k c` for $k \in \mathbb{N}$ and $\mathbf{c} \in \mathbb{R}^4$. -/
theorem gaugePoly_nonneg (k : ℕ) (c : Fin 4 → ℝ) : 0 ≤ gaugePoly k c := by
  rw [gaugePoly_def]
  exact Finset.sum_nonneg fun i _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg (c i)) k

/-- Strict positivity of `gaugePoly k c` for $k \ge 1$ and $\mathbf{c} \neq 0$. -/
theorem gaugePoly_pos {k : ℕ} (_hk : 1 ≤ k) {c : Fin 4 → ℝ} (hc : c ≠ 0) : 0 < gaugePoly k c := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
  rw [gaugePoly_def]
  refine Finset.sum_pos' (fun j _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg (c j)) k)
    ⟨i, Finset.mem_univ i, ?_⟩
  rw [pow_mul]
  exact pow_pos (sq_pos_iff.mpr hi) k

/-- Vanishing characterization `gaugePoly k c = 0 ↔ c = 0` for $k \ge 1$. -/
theorem gaugePoly_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) (c : Fin 4 → ℝ) :
    gaugePoly k c = 0 ↔ c = 0 :=
  ⟨fun h ↦ by by_contra hc; exact (gaugePoly_pos hk hc).ne' h, fun h ↦ h ▸ gaugePoly_zero hk⟩

/-- The $\ell^{2k}$ gauge $\nu_k(\mathbf{c}) = \left(\sum_{i=0}^{3} c_i^{2k}\right)^{1/(2k)}$ on
$\mathbb{R}^4$. -/
noncomputable def gauge (k : ℕ) (c : Fin 4 → ℝ) : ℝ :=
  (gaugePoly k c) ^ ((1 : ℝ) / (2 * (k : ℝ)))

/-- Definitional unfolding of `gauge`. -/
theorem gauge_def (k : ℕ) (c : Fin 4 → ℝ) :
    gauge k c = (gaugePoly k c) ^ ((1 : ℝ) / (2 * (k : ℝ))) := rfl

/-- Evaluation of `gauge k` at the origin $0 \in \mathbb{R}^4$ for $k \ge 1$. -/
@[simp, grind =]
theorem gauge_zero {k : ℕ} (hk : 1 ≤ k) : gauge k 0 = 0 := by
  rw [gauge_def, gaugePoly_zero hk, Real.zero_rpow]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  positivity

/-- Nonnegativity of `gauge k c` on $\mathbb{R}^4$. -/
theorem gauge_nonneg (k : ℕ) (c : Fin 4 → ℝ) : 0 ≤ gauge k c :=
  Real.rpow_nonneg (gaugePoly_nonneg k c) _

/-- Strict positivity of `gauge k c` for $k \ge 1$ and $\mathbf{c} \neq 0$. -/
theorem gauge_pos {k : ℕ} (hk : 1 ≤ k) {c : Fin 4 → ℝ} (hc : c ≠ 0) : 0 < gauge k c :=
  Real.rpow_pos_of_pos (gaugePoly_pos hk hc) _

/-- Nonzeroness of `gauge k c` for $k \ge 1$ and $\mathbf{c} \neq 0$. -/
theorem gauge_ne_zero {k : ℕ} (hk : 1 ≤ k) {c : Fin 4 → ℝ} (hc : c ≠ 0) : gauge k c ≠ 0 :=
  (gauge_pos hk hc).ne'

/-- Vanishing characterization `gauge k c = 0 ↔ c = 0` for $k \ge 1$. -/
theorem gauge_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) (c : Fin 4 → ℝ) : gauge k c = 0 ↔ c = 0 :=
  ⟨fun h ↦ by by_contra hc; exact (gauge_pos hk hc).ne' h, fun h ↦ h ▸ gauge_zero hk⟩

/-- Real analyticity of `gaugePoly k` on all of $\mathbb{R}^4$. -/
theorem gaugePoly_analyticOnNhd (k : ℕ) : AnalyticOnNhd ℝ (gaugePoly k) Set.univ := by
  have hcd : ContDiff ℝ ω (gaugePoly k) := by
    rw [show gaugePoly k = fun c : Fin 4 → ℝ ↦ ∑ i : Fin 4, c i ^ (2 * k) from
      funext (gaugePoly_def k)]
    exact ContDiff.sum fun i _ ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).contDiff.pow (2 * k)
  exact hcd.analyticOnNhd

/-- Global continuity of `gauge k` on $\mathbb{R}^4$ for $k \ge 1$. -/
theorem continuous_gauge {k : ℕ} (_hk : 1 ≤ k) : Continuous (gauge k) := by
  rw [show gauge k = fun c : Fin 4 → ℝ ↦ (gaugePoly k c) ^ ((1 : ℝ) / (2 * (k : ℝ))) from
    funext (gauge_def k)]
  exact (gaugePoly_analyticOnNhd k).continuous.rpow_const fun _ ↦ Or.inr (by positivity)

/-- For $k = 1$, `gauge 1` coincides with the Euclidean norm `l2Norm`. -/
theorem gauge_one_eq_l2Norm (c : Fin 4 → ℝ) : gauge 1 c = l2Norm c := by
  rw [gauge_def, gaugePoly_def, l2Norm_def, Real.sqrt_eq_rpow]; simp

private lemma rpow_two_mul_inv {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    (x ^ (2 * k)) ^ ((1 : ℝ) / (2 * (k : ℝ))) = x := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [← Real.rpow_natCast x (2 * k), ← Real.rpow_mul hx]
  have hexp : ((2 * k : ℕ) : ℝ) * ((1 : ℝ) / (2 * (k : ℝ))) = 1 := by
    push_cast; field_simp [hk_pos.ne']
  rw [hexp, Real.rpow_one]

/-- Positive homogeneity of degree $1$ for `gauge`:
$\nu_k(s \mathbf{c}) = |s| \nu_k(\mathbf{c})$ for all $s \in \mathbb{R}$. -/
theorem gauge_smul {k : ℕ} (hk : 1 ≤ k) (s : ℝ) (c : Fin 4 → ℝ) :
    gauge k (s • c) = |s| * gauge k c := by
  rw [gauge_def, gauge_def, gaugePoly_def, gaugePoly_def]
  have hpoly : (∑ i : Fin 4, (s • c) i ^ (2 * k)) =
      |s| ^ (2 * k) * ∑ i : Fin 4, c i ^ (2 * k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [pow_mul, pow_mul, ← sq_abs s, ← pow_mul]
  rw [hpoly, Real.mul_rpow (pow_nonneg (abs_nonneg s) _)
    (by simpa [gaugePoly_def] using gaugePoly_nonneg k c), rpow_two_mul_inv (abs_nonneg s) hk]

/-- Positive homogeneity $\nu_k(s \mathbf{c}) = s \nu_k(\mathbf{c})$ for $s \ge 0$. -/
theorem gauge_pos_smul {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : 0 ≤ s) (c : Fin 4 → ℝ) :
    gauge k (s • c) = s * gauge k c := by rw [gauge_smul hk s c, abs_of_nonneg hs]

/-- Real analyticity of `gauge k` on $\mathbb{R}^4 \setminus \{0\}$ for $k \ge 1$. -/
theorem gauge_analyticOnNhd {k : ℕ} (hk : 1 ≤ k) :
    AnalyticOnNhd ℝ (gauge k) {c : Fin 4 → ℝ | c ≠ 0} := by
  intro c hc
  have hrpow : AnalyticAt ℝ (fun x : ℝ ↦ x ^ ((1 : ℝ) / (2 * (k : ℝ)))) (gaugePoly k c) :=
    (Real.contDiffAt_rpow_const_of_ne (n := ω) (gaugePoly_pos hk hc).ne').analyticAt
  exact (hrpow.comp (gaugePoly_analyticOnNhd k c (Set.mem_univ c))).congr
    (Filter.Eventually.of_forall fun y ↦ (gauge_def k y).symm)

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `gauge k` on $\mathbb{R}^4 \setminus \{0\}$ for $k \ge 1$. -/
theorem gauge_contDiffOn {k : ℕ} (hk : 1 ≤ k) :
    ContDiffOn ℝ ⊤ (gauge k) {c : Fin 4 → ℝ | c ≠ 0} :=
  (gauge_analyticOnNhd hk).contDiffOn (isOpen_ne : IsOpen {c : Fin 4 → ℝ | c ≠ 0}).uniqueDiffOn

/-- Smoothness ($C^\infty$) of `gauge k` on $\mathbb{R}^4 \setminus \{0\}$ for $k \ge 1$. -/
theorem gauge_smoothOn {k : ℕ} (hk : 1 ≤ k) :
    ContDiffOn ℝ (⊤ : ℕ∞) (gauge k) {c : Fin 4 → ℝ | c ≠ 0} :=
  (gauge_contDiffOn hk).of_le le_top

/-- Lower norm comparison $\|\mathbf{c}\|_\infty \le \nu_k(\mathbf{c})$ for $k \ge 1$. -/
theorem norm_le_gauge {k : ℕ} (hk : 1 ≤ k) (c : Fin 4 → ℝ) : ‖c‖ ≤ gauge k c := by
  rw [pi_norm_le_iff_of_nonneg (gauge_nonneg k c)]
  intro i
  rw [gauge_def, gaugePoly_def, Real.norm_eq_abs]
  have hle : |c i| ^ (2 * k) ≤ ∑ j : Fin 4, c j ^ (2 * k) := by
    have hci : |c i| ^ (2 * k) = c i ^ (2 * k) := by rw [pow_mul, sq_abs, ← pow_mul]
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ c j ^ (2 * k) := fun j _ ↦ by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg (c j)) k
    rw [hci]
    exact Finset.single_le_sum hnn (Finset.mem_univ i)
  have hrpow := Real.rpow_le_rpow (pow_nonneg (abs_nonneg (c i)) _) hle
    (by positivity : (0 : ℝ) ≤ 1 / (2 * (k : ℝ)))
  rwa [rpow_two_mul_inv (abs_nonneg (c i)) hk] at hrpow

/-- Upper norm comparison $\nu_k(\mathbf{c}) \le 4^{1/(2k)} \|\mathbf{c}\|_\infty$ for
$k \ge 1$. -/
theorem gauge_le_four_rpow_mul_norm {k : ℕ} (hk : 1 ≤ k) (c : Fin 4 → ℝ) :
    gauge k c ≤ (4 : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ))) * ‖c‖ := by
  rw [gauge_def, gaugePoly_def]
  have hsum : (∑ i : Fin 4, c i ^ (2 * k)) ≤ 4 * ‖c‖ ^ (2 * k) := by
    calc
      ∑ i : Fin 4, c i ^ (2 * k)
          = ∑ i : Fin 4, |c i| ^ (2 * k) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [pow_mul, pow_mul, sq_abs]
      _ ≤ ∑ _i : Fin 4, ‖c‖ ^ (2 * k) :=
            Finset.sum_le_sum fun i _ ↦
              pow_le_pow_left₀ (abs_nonneg (c i)) (norm_le_pi_norm c i) (2 * k)
      _ = 4 * ‖c‖ ^ (2 * k) := by simp
  have hrpow := Real.rpow_le_rpow (by simpa [gaugePoly_def] using gaugePoly_nonneg k c)
    hsum (by positivity : (0 : ℝ) ≤ 1 / (2 * (k : ℝ)))
  rw [Real.mul_rpow (by norm_num) (pow_nonneg (norm_nonneg c) _),
    rpow_two_mul_inv (norm_nonneg c) hk] at hrpow
  exact hrpow

/-- Norm comparison $\nu_k(\mathbf{c}) \le \|\mathbf{c}\|_2$ for $k \ge 1$. -/
theorem gauge_le_l2Norm {k : ℕ} (hk : 1 ≤ k) (c : Fin 4 → ℝ) : gauge k c ≤ l2Norm c := by
  rw [gauge_def, gaugePoly_def]
  set S : ℝ := ∑ i : Fin 4, c i ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg (c i)
  have hpoly : (∑ i : Fin 4, c i ^ (2 * k)) ≤ l2Norm c ^ (2 * k) := by
    calc
      ∑ i : Fin 4, c i ^ (2 * k)
          = ∑ i : Fin 4, c i ^ 2 * (c i ^ 2) ^ (k - 1) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [← pow_succ', show k - 1 + 1 = k by omega, ← pow_mul, mul_comm]
      _ ≤ ∑ i : Fin 4, c i ^ 2 * S ^ (k - 1) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (sq_nonneg (c i))
                (Finset.single_le_sum (fun j _ ↦ sq_nonneg (c j)) (Finset.mem_univ i)) _)
              (sq_nonneg (c i))
      _ = S * S ^ (k - 1) := by rw [← Finset.sum_mul]
      _ = S ^ k := by rw [← pow_succ', show k - 1 + 1 = k by omega]
      _ = l2Norm c ^ (2 * k) := by rw [l2Norm_def, pow_mul, Real.sq_sqrt hS_nn]
  have hrpow := Real.rpow_le_rpow (by simpa [gaugePoly_def] using gaugePoly_nonneg k c)
    hpoly (by positivity : (0 : ℝ) ≤ 1 / (2 * (k : ℝ)))
  rwa [rpow_two_mul_inv (l2Norm_nonneg c) hk] at hrpow

/-- Norm comparison $\nu_k(\mathbf{c}) \le \|\mathbf{c}\|_1$ for $k \ge 1$. -/
theorem gauge_le_l1Norm {k : ℕ} (hk : 1 ≤ k) (c : Fin 4 → ℝ) : gauge k c ≤ l1Norm c :=
  (gauge_le_l2Norm hk c).trans (l2Norm_le_l1Norm c)

/-- The cut height $T(\mathbf{c}) = \frac{\vartheta}{C \, \nu_k(\mathbf{c})}$ (totalized to $0$ at
$\mathbf{c} = 0$). -/
noncomputable def cutHeight (C : ℝ) (k : ℕ) (θ : ℝ) (c : Fin 4 → ℝ) : ℝ :=
  θ / (C * gauge k c)

/-- Definitional unfolding of `cutHeight`. -/
theorem cutHeight_def (C : ℝ) (k : ℕ) (θ : ℝ) (c : Fin 4 → ℝ) :
    cutHeight C k θ c = θ / (C * gauge k c) := rfl

/-- Evaluation of `cutHeight` at the origin $0 \in \mathbb{R}^4$ for $k \ge 1$. -/
@[simp, grind =]
theorem cutHeight_zero (C : ℝ) {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) : cutHeight C k θ 0 = 0 := by
  simp [cutHeight_def, hk]

/-- Strict positivity of `cutHeight C k θ c` for $C > 0$, $k \ge 1$, $\vartheta > 0$, and
$\mathbf{c} \neq 0$. -/
theorem cutHeight_pos {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ : 0 < θ)
    {c : Fin 4 → ℝ} (hc : c ≠ 0) : 0 < cutHeight C k θ c :=
  div_pos hθ (mul_pos hC (gauge_pos hk hc))

/-- Nonnegativity of `cutHeight C k θ c` for $C \ge 0$ and $\vartheta \ge 0$. -/
theorem cutHeight_nonneg {C : ℝ} (hC : 0 ≤ C) (k : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (c : Fin 4 → ℝ) :
    0 ≤ cutHeight C k θ c :=
  div_nonneg hθ (mul_nonneg hC (gauge_nonneg k c))

/-- Scaling law $T(s \mathbf{c}) = T(\mathbf{c}) / |s|$ for `cutHeight`. -/
theorem cutHeight_smul (C : ℝ) {k : ℕ} (hk : 1 ≤ k) (θ s : ℝ) (c : Fin 4 → ℝ) :
    cutHeight C k θ (s • c) = cutHeight C k θ c / |s| := by
  rw [cutHeight_def, cutHeight_def, gauge_smul hk s c]; ring

/-- Lower bound $T(\mathbf{c}) \ge \frac{\vartheta \, 4^{-1/(2k)}}{C \|\mathbf{c}\|_\infty}$ for
$\mathbf{c} \neq 0$. -/
theorem cutHeight_ge_thetaK_div {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ : 0 < θ)
    {c : Fin 4 → ℝ} (hc : c ≠ 0) :
    θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) / (C * ‖c‖) ≤ cutHeight C k θ c := by
  rw [cutHeight_def]
  have hden_pos : 0 < C * gauge k c := mul_pos hC (gauge_pos hk hc)
  have hden_le : C * gauge k c ≤ C * ((4 : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ))) * ‖c‖) :=
    mul_le_mul_of_nonneg_left (gauge_le_four_rpow_mul_norm hk c) hC.le
  have hrpow : ((4 : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ))))⁻¹ =
      (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) := by
    rw [neg_div, Real.rpow_neg (by norm_num)]
  calc
    θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) / (C * ‖c‖)
        = θ / (C * ((4 : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ))) * ‖c‖)) := by rw [← hrpow]; ring
    _ ≤ θ / (C * gauge k c) := div_le_div_of_nonneg_left hθ.le hden_pos hden_le

/-- Lower bound $T(\mathbf{c}) \ge \frac{\vartheta_k}{C \|\mathbf{c}\|_\infty}$ in terms of
`AdmissibleParams.thetaK`. -/
theorem cutHeight_ge_admissible_thetaK_div {C : ℝ} (hC : 0 < C) (p : AdmissibleParams)
    {c : Fin 4 → ℝ} (hc : c ≠ 0) :
    p.thetaK / (C * ‖c‖) ≤ cutHeight C p.k p.θ c := by
  rw [AdmissibleParams.thetaK_def]; exact cutHeight_ge_thetaK_div hC p.hk p.hθ₀ hc

/-- Upper bound $C \|\mathbf{c}\|_\infty T(\mathbf{c}) \le \vartheta$ for $\mathbf{c} \neq 0$. -/
theorem mul_norm_mul_cutHeight_le_of_ne_zero {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ : 0 ≤ θ) {c : Fin 4 → ℝ} (hc : c ≠ 0) :
    C * ‖c‖ * cutHeight C k θ c ≤ θ := by
  rw [cutHeight_def]
  have hden_pos : 0 < C * gauge k c := mul_pos hC (gauge_pos hk hc)
  calc
    C * ‖c‖ * (θ / (C * gauge k c))
        ≤ C * gauge k c * (θ / (C * gauge k c)) := by gcongr; exact norm_le_gauge hk c
    _ = θ := mul_div_cancel₀ θ hden_pos.ne'

/-- Global upper bound $C \|\mathbf{c}\|_\infty T(\mathbf{c}) \le \vartheta$ for all
$\mathbf{c} \in \mathbb{R}^4$. -/
theorem mul_norm_mul_cutHeight_le {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ : 0 ≤ θ) (c : Fin 4 → ℝ) :
    C * ‖c‖ * cutHeight C k θ c ≤ θ := by
  by_cases hc : c = 0
  · subst hc; simp [hθ]
  · exact mul_norm_mul_cutHeight_le_of_ne_zero hC hk hθ hc

/-! ### Real Slice of the Borel Transform and Cut Borel--Laplace Integrand -/

/-- Conversion of real scalar multiplication along `ofRealPi` to complex scalar
multiplication. -/
theorem ofRealPi_smul {d : ℕ} (t : ℝ) (c : Fin d → ℝ) :
    ofRealPi (t • c) = (t : ℂ) • ofRealPi c := by ext i; simp [ofRealPi_apply]

/-- On the real slice `ofRealPi x`, `borelTransform β (ofRealPi x)` is the complexification of the
real Borel series $\sum_{p \ge 2} \frac{b_p(x)}{(p-1)!}$. -/
theorem borelTransform_ofRealPi (β : MultiIndex 4 → ℝ) (x : Fin 4 → ℝ) :
    borelTransform β (ofRealPi x) =
      ((∑' p : {p : ℕ // 2 ≤ p},
        homogPartReal β p.1 x / ((p.1 - 1).factorial : ℝ) : ℝ) : ℂ) := by
  rw [borelTransform_def]
  let f : {p : ℕ // 2 ≤ p} → ℝ :=
    fun p ↦ homogPartReal β p.1 x / ((p.1 - 1).factorial : ℝ)
  have hterm : (fun p : {p : ℕ // 2 ≤ p} ↦
      homogPart β p.1 (ofRealPi x) / ((p.1 - 1).factorial : ℂ)) = fun p ↦ (f p : ℂ) := by
    ext p; simp [f, homogPart_ofRealPi]
  rw [hterm]
  by_cases hs : Summable f
  · exact (Complex.ofRealCLM.hasSum hs.hasSum).tsum_eq
  · have hns : ¬ Summable (fun p ↦ (f p : ℂ)) := fun hsc ↦
      hs ((Complex.reCLM.summable hsc).congr fun p ↦ by simp)
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hns, Complex.ofReal_zero]

/-- Real part of `borelTransform β (ofRealPi x)`. -/
@[simp, grind =]
theorem borelTransform_ofRealPi_re (β : MultiIndex 4 → ℝ) (x : Fin 4 → ℝ) :
    (borelTransform β (ofRealPi x)).re =
      ∑' p : {p : ℕ // 2 ≤ p}, homogPartReal β p.1 x / ((p.1 - 1).factorial : ℝ) := by
  rw [borelTransform_ofRealPi, Complex.ofReal_re]

/-- Vanishing of the imaginary part of `borelTransform β (ofRealPi x)`. -/
@[simp, grind =]
theorem borelTransform_ofRealPi_im (β : MultiIndex 4 → ℝ) (x : Fin 4 → ℝ) :
    (borelTransform β (ofRealPi x)).im = 0 := by
  rw [borelTransform_ofRealPi, Complex.ofReal_im]

/-- Real summability of the Borel series on $\|x\|_\infty < 1/C$. -/
theorem borelTransform_real_summable {C : ℝ} (hC : 0 < C) {β : MultiIndex 4 → ℝ}
    (hβ : IsAdmissibleCoeff C β) {x : Fin 4 → ℝ} (hx : ‖x‖ < 1 / C) :
    Summable (fun p : {p : ℕ // 2 ≤ p} ↦
      homogPartReal β p.1 x / ((p.1 - 1).factorial : ℝ)) := by
  have hx_poly : ofRealPi x ∈ polydisc C := by rwa [mem_polydisc_iff, norm_ofRealPi]
  refine (Complex.reCLM.summable (borelTransform_summable hC hβ hx_poly)).congr fun p ↦ ?_
  simp [homogPart_ofRealPi]

/-- The integrand $\tau \mapsto e^{-\tau} \widehat{B}(\tau \mathbf{c}) / \tau$ of the cut
Borel--Laplace transform (totalized to $0$ at $\tau = 0$). -/
noncomputable def borelIntegrand (β : MultiIndex 4 → ℝ) (c : Fin 4 → ℝ) (τ : ℝ) : ℝ :=
  Real.exp (-τ) * (borelTransform β (ofRealPi (τ • c))).re / τ

/-- Definitional unfolding of `borelIntegrand`. -/
theorem borelIntegrand_def (β : MultiIndex 4 → ℝ) (c : Fin 4 → ℝ) (τ : ℝ) :
    borelIntegrand β c τ = Real.exp (-τ) * (borelTransform β (ofRealPi (τ • c))).re / τ := rfl

/-- Evaluation of `borelIntegrand β c` at $\tau = 0$. -/
@[simp, grind =]
theorem borelIntegrand_zero_right (β : MultiIndex 4 → ℝ) (c : Fin 4 → ℝ) :
    borelIntegrand β c 0 = 0 := by simp [borelIntegrand_def]

/-- Evaluation of `borelIntegrand β` at $\mathbf{c} = 0$. -/
@[simp, grind =]
theorem borelIntegrand_zero_left (β : MultiIndex 4 → ℝ) (τ : ℝ) :
    borelIntegrand β 0 τ = 0 := by simp [borelIntegrand_def]

/-- Evaluation of `borelIntegrand` for the zero coefficient family. -/
@[simp, grind =]
theorem borelIntegrand_zero_coeff (c : Fin 4 → ℝ) (τ : ℝ) :
    borelIntegrand 0 c τ = 0 := by
  have hb : ∀ z, borelTransform 0 z = 0 := fun z ↦ by
    rw [borelTransform_def]; simp [homogPart_zero_coeff]
  simp [borelIntegrand_def, hb]

/-- Termwise series representation of `borelIntegrand β c τ` for all $\tau \in \mathbb{R}$. -/
theorem borelIntegrand_eq_tsum (β : MultiIndex 4 → ℝ) (c : Fin 4 → ℝ) (τ : ℝ) :
    borelIntegrand β c τ = ∑' p : {p : ℕ // 2 ≤ p},
      Real.exp (-τ) * τ ^ (p.1 - 1) * homogPartReal β p.1 c / ((p.1 - 1).factorial : ℝ) := by
  by_cases hτ : τ = 0
  · subst hτ
    have hz : (fun p : {p : ℕ // 2 ≤ p} ↦
        Real.exp (-0) * (0 : ℝ) ^ (p.1 - 1) * homogPartReal β p.1 c /
          ((p.1 - 1).factorial : ℝ)) = fun _ ↦ 0 := funext fun p ↦ by
      have hp := p.2; simp [zero_pow (by omega : p.1 - 1 ≠ 0)]
    rw [borelIntegrand_zero_right, hz, tsum_zero]
  · rw [borelIntegrand_def, borelTransform_ofRealPi_re, ← tsum_mul_left, ← tsum_div_const]
    refine tsum_congr fun p ↦ ?_
    have hp := p.2
    have hpow : τ ^ p.1 = τ * τ ^ (p.1 - 1) := by
      conv_lhs => rw [show p.1 = (p.1 - 1) + 1 by omega, pow_succ']
    rw [homogPartReal_smul, hpow]; field_simp [hτ]

/-- The cut Borel--Laplace summation rule
$\mathcal{S} B(\mathbf{c}) = \int_0^{T(\mathbf{c})} e^{-\tau} \widehat{B}(\tau \mathbf{c})
\frac{d\tau}{\tau}$ for $\mathbf{c} \neq 0$, and $\mathcal{S} B(0) = 0$. -/
noncomputable def summationRule (C : ℝ) (k : ℕ) (θ : ℝ) (β : MultiIndex 4 → ℝ)
    (c : Fin 4 → ℝ) : ℝ :=
  if c = 0 then 0 else ∫ τ in (0 : ℝ)..cutHeight C k θ c, borelIntegrand β c τ

/-- Definitional unfolding of `summationRule`. -/
theorem summationRule_def (C : ℝ) (k : ℕ) (θ : ℝ) (β : MultiIndex 4 → ℝ) (c : Fin 4 → ℝ) :
    summationRule C k θ β c =
      if c = 0 then 0 else ∫ τ in (0 : ℝ)..cutHeight C k θ c, borelIntegrand β c τ := rfl

/-- Evaluation of `summationRule` at the origin $0 \in \mathbb{R}^4$. -/
@[simp, grind =]
theorem summationRule_zero (C : ℝ) (k : ℕ) (θ : ℝ) (β : MultiIndex 4 → ℝ) :
    summationRule C k θ β 0 = 0 := by simp [summationRule_def]

/-- Evaluation of `summationRule` for the zero coefficient family. -/
@[simp, grind =]
theorem summationRule_zero_coeff (C : ℝ) (k : ℕ) (θ : ℝ) (c : Fin 4 → ℝ) :
    summationRule C k θ 0 c = 0 := by rw [summationRule_def]; split_ifs <;> simp

/-- Uniform integral expression for `summationRule` on all of $\mathbb{R}^4$ for $k \ge 1$. -/
theorem summationRule_eq_integral (C : ℝ) {k : ℕ} (hk : 1 ≤ k) (θ : ℝ)
    (β : MultiIndex 4 → ℝ) (c : Fin 4 → ℝ) :
    summationRule C k θ β c = ∫ τ in (0 : ℝ)..cutHeight C k θ c, borelIntegrand β c τ := by
  rw [summationRule_def]
  split_ifs with hc
  · subst hc; rw [cutHeight_zero C hk θ, intervalIntegral.integral_same]
  · rfl

end GaugeAndRule

/-! ### Incomplete Gamma Ratios and Poisson Tail Weights -/

section IncompleteGamma

/-- Poisson tail weight $P(p, T(\mathbf{c}))$ extended to $\mathbf{c} = 0$ by the convention
$T(0) = +\infty$, $P(p, +\infty) = 1$. -/
noncomputable def poissonTailWeight (C : ℝ) (k : ℕ) (θ : ℝ) (c : Fin 4 → ℝ) (p : ℕ) : ℝ :=
  if c = 0 then 1 else TauCeti.regularizedGamma (p : ℝ) (cutHeight C k θ c)

/-- Definitional unfolding of `poissonTailWeight`. -/
theorem poissonTailWeight_def (C : ℝ) (k : ℕ) (θ : ℝ) (c : Fin 4 → ℝ) (p : ℕ) :
    poissonTailWeight C k θ c p =
      if c = 0 then 1 else TauCeti.regularizedGamma (p : ℝ) (cutHeight C k θ c) := rfl

/-- Evaluation of `poissonTailWeight` at $\mathbf{c} = 0$. -/
@[simp, grind =]
theorem poissonTailWeight_zero (C : ℝ) (k : ℕ) (θ : ℝ) (p : ℕ) :
    poissonTailWeight C k θ 0 p = 1 := by simp [poissonTailWeight_def]

/-- Evaluation of `poissonTailWeight` at $\mathbf{c} \neq 0$. -/
@[simp, grind =]
theorem poissonTailWeight_of_ne_zero (C : ℝ) (k : ℕ) (θ : ℝ) {c : Fin 4 → ℝ} (hc : c ≠ 0)
    (p : ℕ) :
    poissonTailWeight C k θ c p = TauCeti.regularizedGamma (p : ℝ) (cutHeight C k θ c) := by
  simp [poissonTailWeight_def, hc]

/-- Integral representation of `TauCeti.regularizedGamma (p : ℝ) T` for $p \ge 1$ and $T \ge 0$:
$P(p, T) = \frac{1}{(p-1)!} \int_0^T e^{-\tau} \tau^{p-1} \, d\tau$. -/
theorem regularizedGamma_nat_eq_integral {p : ℕ} (hp : 1 ≤ p) {T : ℝ} (hT : 0 ≤ T) :
    TauCeti.regularizedGamma (p : ℝ) T =
      (∫ τ in (0 : ℝ)..T, Real.exp (-τ) * τ ^ (p - 1)) / ((p - 1).factorial : ℝ) := by
  rw [TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral hT]
  have hgam : Real.Gamma (p : ℝ) = ((p - 1).factorial : ℝ) := by
    have hp_eq : (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub hp, Nat.cast_one]; ring
    rw [hp_eq, Real.Gamma_nat_eq_factorial (p - 1)]
  have hint : (∫ τ in (0 : ℝ)..T, τ ^ ((p : ℝ) - 1) * Real.exp (-τ)) =
      ∫ τ in (0 : ℝ)..T, Real.exp (-τ) * τ ^ (p - 1) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have hp1 : (p : ℝ) - 1 = ((p - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hp, Nat.cast_one]
    rw [hp1, Real.rpow_natCast, mul_comm]
  rw [hgam, hint]

/-- Probabilistic representation $Q(p, T) = \Pr[\mathrm{Poi}(T) \le p - 1]$ for $p \ge 1$ and
$T > 0$. -/
theorem regularizedUpperGamma_nat_eq_poissonMeasure {p : ℕ} (hp : 1 ≤ p) {T : ℝ} (hT : 0 < T) :
    Real.regularizedUpperGamma (p : ℝ) T =
      (ProbabilityTheory.poissonMeasure (Real.toNNReal T) (Set.Iio p)).toReal := by
  let r : ℝ≥0 := Real.toNNReal T
  have hr : (r : ℝ) = T := Real.coe_toNNReal T hT.le
  have hunion : (Set.Iio p : Set ℕ) = ⋃ i ∈ Finset.range p, ({i} : Set ℕ) := by ext x; simp
  rw [hunion,
    MeasureTheory.measure_biUnion_finset (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij)
      (fun i _ ↦ MeasurableSet.singleton i),
    ENNReal.toReal_sum (fun i _ ↦ MeasureTheory.measure_ne_top _ _),
    Real.regularizedUpperGamma_natCast (by omega : p ≠ 0) hT.le, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsing := ProbabilityTheory.poissonMeasure_real_singleton r j
  rw [MeasureTheory.measureReal_def, hr] at hsing
  rw [← mul_div_assoc, ← hsing]

/-- Probabilistic representation $P(p, T) = \Pr[\mathrm{Poi}(T) \ge p]$ for $p \ge 1$ and
$T > 0$. -/
theorem regularizedGamma_nat_eq_poissonMeasure {p : ℕ} (hp : 1 ≤ p) {T : ℝ} (hT : 0 < T) :
    TauCeti.regularizedGamma (p : ℝ) T =
      (ProbabilityTheory.poissonMeasure (Real.toNNReal T) (Set.Ici p)).toReal := by
  let r : ℝ≥0 := Real.toNNReal T
  have hprob : ProbabilityTheory.poissonMeasure r (Set.Ici p) =
      1 - ProbabilityTheory.poissonMeasure r (Set.Iio p) := by
    rw [← @Set.compl_Iio ℕ _ p]; exact MeasureTheory.prob_compl_eq_one_sub measurableSet_Iio
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  rw [hprob, ENNReal.toReal_sub_of_le MeasureTheory.prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one, ← regularizedUpperGamma_nat_eq_poissonMeasure hp hT,
    Real.regularizedUpperGamma_eq_one_sub hp_pos T]
  ring

/-- Lemma `lem:gamma(b)`: $P(p, T) \le \min\{1, T^p / p!\}$ for $p \ge 1$ and $T > 0$. -/
theorem regularizedGamma_nat_le_min {p : ℕ} (hp : 1 ≤ p) {T : ℝ} (hT : 0 < T) :
    TauCeti.regularizedGamma (p : ℝ) T ≤ min 1 (T ^ p / (p.factorial : ℝ)) := by
  refine le_min (TauCeti.regularizedGamma_lt_one (p : ℝ) T).le ?_
  rw [regularizedGamma_nat_eq_integral hp hT.le]
  have hint_le : (∫ τ in (0 : ℝ)..T, Real.exp (-τ) * τ ^ (p - 1)) ≤
      ∫ τ in (0 : ℝ)..T, τ ^ (p - 1) :=
    intervalIntegral.integral_mono_on hT.le
      (((Real.continuous_exp.comp continuous_neg).mul
        (continuous_pow (p - 1))).intervalIntegrable 0 T)
      ((continuous_pow (p - 1)).intervalIntegrable 0 T) fun τ hτ ↦
        mul_le_of_le_one_left (pow_nonneg hτ.1 _) (Real.exp_le_one_iff.mpr (by linarith [hτ.1]))
  have hp_cast : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by
    rw [Nat.cast_sub hp, Nat.cast_one]; ring
  have hpow_int : (∫ τ in (0 : ℝ)..T, τ ^ (p - 1)) = T ^ p / (p : ℝ) := by
    rw [integral_pow, show p - 1 + 1 = p by omega, zero_pow (by omega), sub_zero, hp_cast]
  have hfac : (p.factorial : ℝ) = (p : ℝ) * ((p - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm
  have hfac_pos : (0 : ℝ) < ((p - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  calc
    (∫ τ in (0 : ℝ)..T, Real.exp (-τ) * τ ^ (p - 1)) / ((p - 1).factorial : ℝ)
        ≤ (T ^ p / (p : ℝ)) / ((p - 1).factorial : ℝ) :=
          div_le_div_of_nonneg_right (hint_le.trans_eq hpow_int) hfac_pos.le
    _ = T ^ p / (p.factorial : ℝ) := by rw [hfac, div_div, mul_comm (p : ℝ)]

private lemma pow_div_factorial_mono {T : ℝ} (hT : 0 ≤ T) :
    ∀ {a b : ℕ}, a ≤ b → (b : ℝ) ≤ T →
      T ^ a / (a.factorial : ℝ) ≤ T ^ b / (b.factorial : ℝ) := by
  intro a b hab
  induction hab with
  | refl => intro _; exact le_rfl
  | @step m _ ih =>
    intro hmT
    have hm1 : (m : ℝ) ≤ T := (Nat.cast_le.mpr (Nat.le_succ m)).trans hmT
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ m
    refine (ih hm1).trans ?_
    rw [hfac, pow_succ, div_le_div_iff₀ hfac_pos (mul_pos hm1_pos hfac_pos)]
    calc
      T ^ m * (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ))
          = (((m + 1 : ℕ) : ℝ) * T ^ m) * (m.factorial : ℝ) := by ring
      _ ≤ (T * T ^ m) * (m.factorial : ℝ) := by gcongr
      _ = T ^ m * T * (m.factorial : ℝ) := by ring

/-- Lemma `lem:gamma(c)`: for $p \ge 1$ and $T \ge p - 1$ ($T > 0$),
$Q(p, T) \le \frac{p \, T^{p-1} e^{-T}}{(p-1)!}$. -/
theorem regularizedUpperGamma_nat_le {p : ℕ} (hp : 1 ≤ p) {T : ℝ} (hTp : (p : ℝ) - 1 ≤ T)
    (hT : 0 < T) :
    Real.regularizedUpperGamma (p : ℝ) T ≤
      (p : ℝ) * T ^ (p - 1) * Real.exp (-T) / ((p - 1).factorial : ℝ) := by
  rw [Real.regularizedUpperGamma_natCast (by omega : p ≠ 0) hT.le]
  have hp1_le : ((p - 1 : ℕ) : ℝ) ≤ T := by rw [Nat.cast_sub hp, Nat.cast_one]; exact hTp
  have hsum : (∑ j ∈ Finset.range p, T ^ j / (j.factorial : ℝ)) ≤
      (p : ℝ) * (T ^ (p - 1) / ((p - 1).factorial : ℝ)) := by
    calc
      ∑ j ∈ Finset.range p, T ^ j / (j.factorial : ℝ)
          ≤ ∑ _j ∈ Finset.range p, T ^ (p - 1) / ((p - 1).factorial : ℝ) :=
            Finset.sum_le_sum fun j hj ↦
              pow_div_factorial_mono hT.le (Nat.le_pred_of_lt (Finset.mem_range.mp hj)) hp1_le
      _ = (p : ℝ) * (T ^ (p - 1) / ((p - 1).factorial : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc
    Real.exp (-T) * ∑ j ∈ Finset.range p, T ^ j / (j.factorial : ℝ)
        ≤ Real.exp (-T) * ((p : ℝ) * (T ^ (p - 1) / ((p - 1).factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum (Real.exp_pos (-T)).le
    _ = (p : ℝ) * T ^ (p - 1) * Real.exp (-T) / ((p - 1).factorial : ℝ) := by ring

end IncompleteGamma

end Papers.arxiv_2609_29605
