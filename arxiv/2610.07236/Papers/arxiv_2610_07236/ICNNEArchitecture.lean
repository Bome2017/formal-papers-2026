module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo G. de Diego, Georg Stadler,
   "Well-posed by Design: Learning Constitutive Laws from Velocity Data using Convex Neural
   Network Potentials", arXiv:2610.07236 (v1), https://arxiv.org/abs/2610.07236v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07236.FrameIndifference
public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.Optimization.InputConvexNetwork.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structure-Preserving Even Input-Convex Neural Networks (ICNNE) and Regularizations

Formalization of Sections 3 and 4 (`sec:computational_framework`, `sec:numerics`) of
arXiv:2610.07236v1:
- Softplus `ICNN` on `Optimization.Ficnn` and `Real.softplus`: convexity, $C^\infty$ smoothness,
  global Lipschitz continuity, linear growth (ruling out $r > 1$), and concrete witnesses.
- Even-in-$\beta$ `symmetrizeBeta` and `ICNNE`: $\beta$-evenness, convexity/smoothness, null
  $\beta$-derivative at $0$, monotonicity on $\beta \ge 0$, origin penalty, scaling, and misfit.
- Squared second invariant: Fréchet derivative and shear-thickening restriction ($\partial_\gamma
  \eta \ge 0$).
- Regularized second invariant $\beta_\varepsilon$: positivity, $O(\varepsilon)$ bounds,
  convexity, $C^\infty$ smoothness, and orthogonal invariance.

## Main declarations
- `Papers.arxiv_2610_07236.ICNN`, `ICNN.eval`, `ICNN.eval2`, `symmetrizeBeta`, `ICNNE.eval`
- `Papers.arxiv_2610_07236.originAlphaPenalty`, `originGradPenalty`, `scaledPotential`,
  `snapshotMisfitLoss`, `canonicalCoerciveICNN`, `icnn5x5Example`
- `Papers.arxiv_2610_07236.squaredInvariantStress`, `squaredInvariantShearVisc`,
  `frobInnerCLM`, `hasFDerivAt_squaredInvariant`, `monotoneOn_squaredInvariantShearVisc`
- `Papers.arxiv_2610_07236.betaReg`, `convexOn_betaReg`, `contDiff_betaReg`

## Source correspondence
- `main.tex` (`arXiv:2610.07236v1`): `sec:computational_framework`
  (`eq:minimization`, `subsec:structure_preserving_architecture`, `eq:null_derivative_evenness`,
  `eq:penalty`, `tab:architectures`, `subsubsec:beta_squared_form`,
  `eq:viscous_stresses_j_alternative`, `subsec:numerical_implementation`), `sec:numerics`
  (`eq:loss`).
-/

public section
noncomputable section
namespace Papers.arxiv_2610_07236
open Matrix Elasticity Optimization Filter
open scoped Matrix.Norms.Frobenius InnerProductSpace NNReal Topology

/-! ### 1. Softplus Analytical Properties and Input-Convex Neural Networks (`ICNN`) -/
theorem contDiff_softplus {n : WithTop ℕ∞} : ContDiff ℝ n Real.softplus := by
  rw [show Real.softplus = fun x : ℝ ↦ Real.log (1 + Real.exp x) from funext Real.softplus_def]
  exact (contDiff_const.add Real.contDiff_exp).log fun x ↦ by linarith [Real.exp_pos x]
theorem softplus_le_max_add_log_two (x : ℝ) : Real.softplus x ≤ max x 0 + Real.log 2 := by
  rw [← Real.exp_le_exp, Real.exp_softplus, Real.exp_add, Real.exp_log (by norm_num)]
  have h0 : (1 : ℝ) ≤ Real.exp (max x 0) := by simp
  linarith [Real.exp_le_exp.mpr (le_max_left x 0)]
theorem softplus_le_abs_add_log_two (x : ℝ) : Real.softplus x ≤ |x| + Real.log 2 := by
  linarith [softplus_le_max_add_log_two x, max_le (le_abs_self x) (abs_nonneg x)]
theorem abs_lt_softplus_add_softplus_neg (x : ℝ) :
    |x| < Real.softplus x + Real.softplus (-x) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith [Real.lt_softplus x, Real.softplus_pos (-x)]
  · rw [abs_of_neg hx]; linarith [Real.lt_softplus (-x), Real.softplus_pos x]
theorem softplus_add_softplus_neg_le (x : ℝ) :
    Real.softplus x + Real.softplus (-x) ≤ |x| + 2 * Real.log 2 := by
  have h1 := softplus_le_max_add_log_two x; have h2 := softplus_le_max_add_log_two (-x)
  rcases le_or_gt 0 x with hx | hx
  · rw [max_eq_left hx] at h1; rw [max_eq_right (by linarith)] at h2
    rw [abs_of_nonneg hx]; linarith
  · rw [max_eq_right hx.le] at h1; rw [max_eq_left (by linarith)] at h2
    rw [abs_of_neg hx]; linarith
/-- Scalar softplus input-convex neural network on `Optimization.Ficnn` with nonnegative
pass-through weights. -/
abbrev ICNN {k : ℕ} (d_in : ℕ) (width : Fin (k + 1) → ℕ) :=
  {net : Ficnn d_in 1 width // net.IsNonnegWeights}
/-- Evaluation of a scalar softplus `ICNN` on `x : Fin d_in → ℝ`. -/
def ICNN.eval {k d_in : ℕ} {width : Fin (k + 1) → ℕ} (net : ICNN d_in width)
    (x : Fin d_in → ℝ) : ℝ := net.1.evalScalar Real.softplus x
theorem ICNN.eval_def {k d_in : ℕ} {width : Fin (k + 1) → ℕ} (net : ICNN d_in width) :
    ICNN.eval net = net.1.evalScalar Real.softplus := by rfl
@[simp, grind =] theorem ICNN.eval_apply {k d_in : ℕ} {width : Fin (k + 1) → ℕ}
    (net : ICNN d_in width) (x : Fin d_in → ℝ) :
    ICNN.eval net x = net.1.evalScalar Real.softplus x := by rfl
/-- Evaluation of a two-input softplus `ICNN` on the invariant pair `(α, β)`. -/
def ICNN.eval2 {k : ℕ} {width : Fin (k + 1) → ℕ} (net : ICNN 2 width) (p : ℝ × ℝ) : ℝ :=
  ICNN.eval net ![p.1, p.2]
theorem ICNN.eval2_def {k : ℕ} {width : Fin (k + 1) → ℕ} (net : ICNN 2 width) :
    ICNN.eval2 net = fun p ↦ ICNN.eval net ![p.1, p.2] := by rfl
@[simp, grind =] theorem ICNN.eval2_apply {k : ℕ} {width : Fin (k + 1) → ℕ}
    (net : ICNN 2 width) (p : ℝ × ℝ) : ICNN.eval2 net p = ICNN.eval net ![p.1, p.2] := by rfl
private def pairToFin2LM : (ℝ × ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun p := ![p.1, p.2]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
private lemma contDiff_pairToFin2 {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) := by
  rw [contDiff_pi]; intro i; fin_cases i
  · simpa using contDiff_fst
  · simpa using contDiff_snd
theorem convexOn_icnn_eval {k d_in : ℕ} {width : Fin (k + 1) → ℕ} (net : ICNN d_in width) :
    ConvexOn ℝ Set.univ (ICNN.eval net) := by
  rw [ICNN.eval_def]
  exact net.1.convexOn_evalScalar net.2 Real.convexOn_softplus Real.strictMono_softplus.monotone
theorem convexOn_icnn_eval2 {k : ℕ} {width : Fin (k + 1) → ℕ} (net : ICNN 2 width) :
    ConvexOn ℝ Set.univ (ICNN.eval2 net) := by
  simpa [ICNN.eval2_def, Function.comp_def, pairToFin2LM] using
    (convexOn_icnn_eval net).comp_linearMap pairToFin2LM
private lemma contDiff_affine_step {m p d_in : ℕ} {n : WithTop ℕ∞}
    (W : Matrix (Fin m) (Fin p) ℝ) (S : Matrix (Fin m) (Fin d_in) ℝ) (b : Fin m → ℝ)
    {h : (Fin d_in → ℝ) → Fin p → ℝ} (hh : ∀ j, ContDiff ℝ n (fun x ↦ h x j)) (i : Fin m) :
    ContDiff ℝ n (fun x : Fin d_in → ℝ ↦ (W *ᵥ h x + S *ᵥ x + b) i) := by
  simp only [Pi.add_apply, Matrix.mulVec_apply, Matrix.row_apply, dotProduct]
  exact ((ContDiff.sum fun j _ ↦ contDiff_const.mul (hh j)).add (ContDiff.sum fun r _ ↦
    contDiff_const.mul (contDiff_apply ℝ (fun _ ↦ ℝ) r))).add contDiff_const
private lemma contDiff_ficnn_evalHidden {k d_in nOut : ℕ} {width : Fin (k + 1) → ℕ}
    {n : WithTop ℕ∞} (net : Ficnn d_in nOut width) (l : Fin (k + 1)) (i : Fin (width l)) :
    ContDiff ℝ n (fun x : Fin d_in → ℝ ↦ net.evalHidden Real.softplus x l i) := by
  induction l using Fin.induction with
  | zero =>
    rw [show (fun x ↦ net.evalHidden Real.softplus x 0 i) =
        Real.softplus ∘ fun x ↦ ((0 : Matrix (Fin (width 0)) (Fin 0) ℝ) *ᵥ Fin.elim0 +
          net.firstSkip *ᵥ x + net.firstBias) i by ext x; simp [Ficnn.evalHidden_zero]]
    exact contDiff_softplus.comp
      (contDiff_affine_step 0 net.firstSkip net.firstBias (fun j ↦ j.elim0) i)
  | succ l ih =>
    rw [show (fun x ↦ net.evalHidden Real.softplus x l.succ i) = Real.softplus ∘ fun x ↦
        (net.interWeight l *ᵥ net.evalHidden Real.softplus x l.castSucc +
          net.interSkip l *ᵥ x + net.interBias l) i by ext x; simp [Ficnn.evalHidden_succ]]
    exact contDiff_softplus.comp
      (contDiff_affine_step (net.interWeight l) (net.interSkip l) (net.interBias l) ih i)
theorem contDiff_icnn_eval {k d_in : ℕ} {width : Fin (k + 1) → ℕ} {n : WithTop ℕ∞}
    (net : ICNN d_in width) : ContDiff ℝ n (ICNN.eval net) := by
  rw [show ICNN.eval net = fun x ↦ (net.1.outWeight *ᵥ net.1.evalHidden Real.softplus x
      (Fin.last k) + net.1.outSkip *ᵥ x + net.1.outBias) 0 by
    ext x; rw [ICNN.eval_apply, Ficnn.evalScalar_def, Ficnn.eval_apply]]
  exact contDiff_affine_step net.1.outWeight net.1.outSkip net.1.outBias
    (contDiff_ficnn_evalHidden net.1 (Fin.last k)) 0
theorem contDiff_icnn_eval2 {k : ℕ} {width : Fin (k + 1) → ℕ} {n : WithTop ℕ∞}
    (net : ICNN 2 width) : ContDiff ℝ n (ICNN.eval2 net) := by
  rw [ICNN.eval2_def]; exact (contDiff_icnn_eval net).comp contDiff_pairToFin2
theorem differentiable_icnn_eval {k d_in : ℕ} {width : Fin (k + 1) → ℕ}
    (net : ICNN d_in width) : Differentiable ℝ (ICNN.eval net) :=
  (contDiff_icnn_eval (n := 1) net).differentiable (by simp)
theorem differentiable_icnn_eval2 {k : ℕ} {width : Fin (k + 1) → ℕ}
    (net : ICNN 2 width) : Differentiable ℝ (ICNN.eval2 net) :=
  (contDiff_icnn_eval2 (n := 1) net).differentiable (by simp)
private lemma abs_mulVec_sub_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u v : Fin n → ℝ) {K : Fin n → ℝ} {d : ℝ} (huv : ∀ j, |u j - v j| ≤ K j * d) (i : Fin m) :
    |(M *ᵥ u) i - (M *ᵥ v) i| ≤ (∑ j, |M i j| * K j) * d := by
  simp only [Matrix.mulVec_apply, Matrix.row_apply, dotProduct, ← Finset.sum_sub_distrib,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [← mul_sub, abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (huv j) (abs_nonneg _)
private lemma abs_affine_sub_le {m n d_in : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (S : Matrix (Fin m) (Fin d_in) ℝ) (b : Fin m → ℝ) (h₁ h₂ : Fin n → ℝ) (x y : Fin d_in → ℝ)
    {K : Fin n → ℝ} (hh : ∀ j, |h₁ j - h₂ j| ≤ K j * ‖x - y‖) (i : Fin m) :
    |((W *ᵥ h₁) i + (S *ᵥ x) i + b i) - ((W *ᵥ h₂) i + (S *ᵥ y) i + b i)| ≤
      ((∑ j, |W i j| * K j) + ∑ r, |S i r| * 1) * ‖x - y‖ := by
  have hx (r : Fin d_in) : |x r - y r| ≤ 1 * ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) r
  have h1 := abs_mulVec_sub_le W h₁ h₂ hh i; have h2 := abs_mulVec_sub_le S x y hx i
  rw [show ((W *ᵥ h₁) i + (S *ᵥ x) i + b i) - ((W *ᵥ h₂) i + (S *ᵥ y) i + b i) =
      ((W *ᵥ h₁) i - (W *ᵥ h₂) i) + ((S *ᵥ x) i - (S *ᵥ y) i) by ring]
  linarith [abs_add_le ((W *ᵥ h₁) i - (W *ᵥ h₂) i) ((S *ᵥ x) i - (S *ᵥ y) i)]
private lemma exists_lip_ficnn_evalHidden {k d_in nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Ficnn d_in nOut width) (l : Fin (k + 1)) (i : Fin (width l)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : Fin d_in → ℝ,
      |net.evalHidden Real.softplus x l i - net.evalHidden Real.softplus y l i| ≤
        K * ‖x - y‖ := by
  induction l using Fin.induction with
  | zero =>
    refine ⟨∑ r, |net.firstSkip i r| * 1, Finset.sum_nonneg fun _ _ ↦ by positivity, fun x y ↦ ?_⟩
    simp only [Ficnn.evalHidden_zero, Pi.add_apply]
    refine (Real.abs_softplus_sub_le _ _).trans ?_; rw [add_sub_add_right_eq_sub]
    exact abs_mulVec_sub_le net.firstSkip x y
      (fun r ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) r) i
  | succ l ih =>
    choose K hK_nonneg hK using ih
    refine ⟨(∑ j, |net.interWeight l i j| * K j) + ∑ r, |net.interSkip l i r| * 1,
      add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (hK_nonneg j))
        (Finset.sum_nonneg fun _ _ ↦ by positivity), fun x y ↦ ?_⟩
    simp only [Ficnn.evalHidden_succ, Pi.add_apply]
    exact (Real.abs_softplus_sub_le _ _).trans (abs_affine_sub_le (net.interWeight l)
      (net.interSkip l) (net.interBias l) _ _ x y (fun j ↦ hK j x y) i)
theorem exists_lipschitzWith_icnn_eval {k d_in : ℕ} {width : Fin (k + 1) → ℕ}
    (net : ICNN d_in width) : ∃ L : ℝ≥0, LipschitzWith L (ICNN.eval net) := by
  choose K hK_nonneg hK using exists_lip_ficnn_evalHidden net.1 (Fin.last k)
  let M : ℝ := (∑ j, |net.1.outWeight 0 j| * K j) + ∑ r, |net.1.outSkip 0 r| * 1
  have hM : 0 ≤ M := add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _)
    (hK_nonneg j)) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  refine ⟨⟨M, hM⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  change |ICNN.eval net x - ICNN.eval net y| ≤ M * dist x y
  rw [dist_eq_norm, ICNN.eval_apply, ICNN.eval_apply, Ficnn.evalScalar_def, Ficnn.evalScalar_def,
    Ficnn.eval_apply, Ficnn.eval_apply]
  exact abs_affine_sub_le net.1.outWeight net.1.outSkip net.1.outBias _ _ x y (fun j ↦ hK j x y) 0
theorem exists_lipschitzWith_icnn_eval2 {k : ℕ} {width : Fin (k + 1) → ℕ}
    (net : ICNN 2 width) : ∃ L : ℝ≥0, LipschitzWith L (ICNN.eval2 net) := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_icnn_eval net
  have hpair : LipschitzWith 1 (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg (p - q))).mpr fun i ↦ ?_
    fin_cases i
    · simpa using norm_fst_le (p - q)
    · simpa using norm_snd_le (p - q)
  rw [ICNN.eval2_def]; exact ⟨L * 1, hL.comp hpair⟩
theorem exists_linear_growth_icnn_eval2 {k : ℕ} {width : Fin (k + 1) → ℕ} (net : ICNN 2 width) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ p : ℝ × ℝ, |ICNN.eval2 net p| ≤ C₀ + C₁ * ‖p‖ := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_icnn_eval2 net
  refine ⟨|ICNN.eval2 net 0|, L, L.2, fun p ↦ ?_⟩
  have hdist := hL.dist_le_mul p 0; rw [Real.dist_eq, dist_zero_right] at hdist
  linarith [abs_sub_abs_le_abs_sub (ICNN.eval2 net p) (ICNN.eval2 net 0)]
theorem not_superlinear_coercive_icnn_eval2 {k : ℕ} {width : Fin (k + 1) → ℕ}
    (net : ICNN 2 width) {r c : ℝ} (hr : 1 < r) (hc : 0 < c) (d : ℝ) :
    ¬ ∀ p : ℝ × ℝ, c * ‖p‖ ^ r - d ≤ ICNN.eval2 net p := by
  intro hcoerc; obtain ⟨C₀, C₁, _, hlin⟩ := exists_linear_growth_icnn_eval2 net
  have hev1 : ∀ᶠ t : ℝ in atTop, C₁ + 1 < c * t ^ (r - 1) :=
    (Tendsto.const_mul_atTop hc (tendsto_rpow_atTop (sub_pos.mpr hr))).eventually_gt_atTop _
  have hev2 : ∀ᶠ t : ℝ in atTop, (C₀ + d) / t + C₁ < C₁ + 1 :=
    ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds).eventually
      (gt_mem_nhds (by linarith))
  obtain ⟨t, ht_pos, ht1, ht2⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hev1.and hev2)).exists
  have hnorm : ‖((t, (0 : ℝ)) : ℝ × ℝ)‖ = t := by
    simp [Prod.norm_def, abs_of_pos ht_pos, le_of_lt ht_pos]
  have hle : c * t ^ r - d ≤ C₀ + C₁ * t := by
    have h1 := hcoerc (t, 0); have h2 := (le_abs_self _).trans (hlin (t, 0))
    rw [hnorm] at h1 h2; linarith
  have hpow : t ^ r = t ^ (r - 1) * t := by rw [← Real.rpow_add_one ht_pos.ne']; ring_nf
  have hmul : (c * t ^ (r - 1)) * t ≤ ((C₀ + d) / t + C₁) * t := by
    rw [add_mul, div_mul_cancel₀ _ ht_pos.ne']; rw [hpow] at hle; linarith
  linarith [le_of_mul_le_mul_right hmul ht_pos]

/-! ### 2. Even-in-$\beta$ Symmetrization (`ICNNE`), Monotonicity, and Origin Penalty -/
/-- Reflection-averaging operator $(\mathcal{S}_\beta g)(\alpha, \beta) :=
\frac{1}{2}(g(\alpha, \beta) + g(\alpha, -\beta))$. -/
def symmetrizeBeta (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * (g (p.1, p.2) + g (p.1, -p.2))
theorem symmetrizeBeta_def (g : ℝ × ℝ → ℝ) :
    symmetrizeBeta g = fun p ↦ (1 / 2 : ℝ) * (g (p.1, p.2) + g (p.1, -p.2)) := by rfl
theorem symmetrizeBeta_apply (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    symmetrizeBeta g p = (1 / 2 : ℝ) * (g (p.1, p.2) + g (p.1, -p.2)) := by rfl
/-- Evaluation of the Even Input-Convex Neural Network (`ICNNE`) potential. -/
def ICNNE.eval {k : ℕ} {width : Fin (k + 1) → ℕ} (net : ICNN 2 width) (p : ℝ × ℝ) : ℝ :=
  symmetrizeBeta (ICNN.eval2 net) p
theorem ICNNE.eval_def {k : ℕ} {width : Fin (k + 1) → ℕ} (net : ICNN 2 width) :
    ICNNE.eval net = symmetrizeBeta (ICNN.eval2 net) := by rfl
theorem ICNNE.eval_apply {k : ℕ} {width : Fin (k + 1) → ℕ} (net : ICNN 2 width) (p : ℝ × ℝ) :
    ICNNE.eval net p = symmetrizeBeta (ICNN.eval2 net) p := by rfl
@[simp, grind =] theorem symmetrizeBeta_neg_snd (g : ℝ × ℝ → ℝ) (α β : ℝ) :
    symmetrizeBeta g (α, -β) = symmetrizeBeta g (α, β) := by
  simp only [symmetrizeBeta_apply, neg_neg]; ring
theorem symmetrizeBeta_eq_self {g : ℝ × ℝ → ℝ} (heven : ∀ α β : ℝ, g (α, -β) = g (α, β)) :
    symmetrizeBeta g = g := by ext ⟨α, β⟩; simp only [symmetrizeBeta_apply, heven α β]; ring
@[simp, grind =] theorem symmetrizeBeta_idem (g : ℝ × ℝ → ℝ) :
    symmetrizeBeta (symmetrizeBeta g) = symmetrizeBeta g :=
  symmetrizeBeta_eq_self (symmetrizeBeta_neg_snd g)
@[simp, grind =] theorem icnne_eval_neg_snd {k : ℕ} {width : Fin (k + 1) → ℕ}
    (net : ICNN 2 width) (α β : ℝ) : ICNNE.eval net (α, -β) = ICNNE.eval net (α, β) := by
  rw [ICNNE.eval_apply, ICNNE.eval_apply, symmetrizeBeta_neg_snd]
private def reflectBetaCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))
@[simp] private lemma reflectBetaCLM_apply (p : ℝ × ℝ) : reflectBetaCLM p = (p.1, -p.2) := rfl
theorem convexOn_symmetrizeBeta {g : ℝ × ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    ConvexOn ℝ Set.univ (symmetrizeBeta g) := by
  have hrefl : ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ g (p.1, -p.2)) := by
    simpa [Function.comp_def] using hg.comp_linearMap reflectBetaCLM.toLinearMap
  simpa [symmetrizeBeta_def, smul_eq_mul] using
    (hg.add hrefl).smul (by positivity : (0 : ℝ) ≤ 1 / 2)
theorem contDiff_symmetrizeBeta {n : WithTop ℕ∞} {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (symmetrizeBeta g) := by
  rw [symmetrizeBeta_def]; exact contDiff_const.mul (hg.add (hg.comp reflectBetaCLM.contDiff))
theorem differentiableAt_symmetrizeBeta_zero {g : ℝ × ℝ → ℝ} {α : ℝ}
    (hg : DifferentiableAt ℝ g (α, 0)) : DifferentiableAt ℝ (symmetrizeBeta g) (α, 0) := by
  rw [symmetrizeBeta_def]
  have hg' : DifferentiableAt ℝ g (reflectBetaCLM (α, 0)) := by
    rwa [show reflectBetaCLM (α, 0) = (α, 0) by ext <;> simp]
  exact (hg.add (hg'.comp (α, 0) reflectBetaCLM.differentiableAt)).const_mul (1 / 2 : ℝ)
theorem differentiable_symmetrizeBeta {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) :
    Differentiable ℝ (symmetrizeBeta g) := by
  rw [symmetrizeBeta_def]; exact fun p ↦
    ((hg p).add ((hg (reflectBetaCLM p)).comp p reflectBetaCLM.differentiableAt)).const_mul _
theorem hasDerivAt_symmetrizeBeta_snd_zero {g : ℝ × ℝ → ℝ} {α : ℝ}
    (hg : DifferentiableAt ℝ (fun b ↦ g (α, b)) 0) :
    HasDerivAt (fun b ↦ symmetrizeBeta g (α, b)) 0 0 := by
  have hd := hg.hasDerivAt
  have hd0 : HasDerivAt (fun b ↦ g (α, b)) (deriv (fun b ↦ g (α, b)) 0) (-0) := by rwa [neg_zero]
  have hsum := (hd.add (hd0.comp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg)).const_mul (1 / 2 : ℝ)
  rwa [show (1 / 2 : ℝ) * (deriv (fun b ↦ g (α, b)) 0 +
      deriv (fun b ↦ g (α, b)) 0 * (-1)) = 0 by ring] at hsum
theorem deriv_symmetrizeBeta_snd_zero {g : ℝ × ℝ → ℝ} {α : ℝ}
    (hg : DifferentiableAt ℝ (fun b ↦ g (α, b)) 0) :
    deriv (fun b ↦ symmetrizeBeta g (α, b)) 0 = 0 :=
  (hasDerivAt_symmetrizeBeta_snd_zero hg).deriv
theorem monotone_deriv_symmetrizeBeta_snd {g : ℝ × ℝ → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g) (α : ℝ) :
    Monotone (fun b ↦ deriv (fun β ↦ symmetrizeBeta g (α, β)) b) := by
  let φ : ℝ → ℝ := fun β ↦ symmetrizeBeta g (α, β)
  have hφ_conv : ConvexOn ℝ Set.univ φ := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have hpt : ((a • (α, x) + b • (α, y) : ℝ × ℝ)) = (α, a * x + b * y) := by
      ext; · dsimp; linear_combination α * hab
      · simp [smul_eq_mul]
    have h := (convexOn_symmetrizeBeta hg_conv).2 (Set.mem_univ (α, x))
      (Set.mem_univ (α, y)) ha hb hab; rwa [hpt] at h⟩
  have hφ_diff : ∀ b ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ φ b := fun b _ ↦
    (differentiable_symmetrizeBeta hg_diff (α, b)).comp b
      ((differentiableAt_const α).prodMk differentiableAt_id)
  exact fun x y hxy ↦ (hφ_conv.monotoneOn_deriv hφ_diff) (Set.mem_univ x) (Set.mem_univ y) hxy
theorem deriv_symmetrizeBeta_snd_nonneg {g : ℝ × ℝ → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g) (α : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ deriv (fun b ↦ symmetrizeBeta g (α, b)) β := by
  have h0 : deriv (fun b ↦ symmetrizeBeta g (α, b)) 0 = 0 := deriv_symmetrizeBeta_snd_zero
    ((hg_diff (α, 0)).comp 0 ((differentiableAt_const α).prodMk differentiableAt_id))
  exact h0 ▸ monotone_deriv_symmetrizeBeta_snd hg_conv hg_diff α hβ
theorem monotoneOn_symmetrizeBeta_snd {g : ℝ × ℝ → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g) (α : ℝ) :
    MonotoneOn (fun b ↦ symmetrizeBeta g (α, b)) (Set.Ici 0) := by
  have hφ_diff : Differentiable ℝ (fun b ↦ symmetrizeBeta g (α, b)) := fun b ↦
    (differentiable_symmetrizeBeta hg_diff (α, b)).comp b
      ((differentiableAt_const α).prodMk differentiableAt_id)
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hφ_diff.continuous.continuousOn
    hφ_diff.differentiableOn fun b hb ↦ ?_
  rw [interior_Ici] at hb; exact deriv_symmetrizeBeta_snd_nonneg hg_conv hg_diff α hb.le
theorem icnne_eval_properties {k : ℕ} {width : Fin (k + 1) → ℕ} (net : ICNN 2 width) :
    ConvexOn ℝ Set.univ (ICNNE.eval net) ∧ ContDiff ℝ (⊤ : ℕ∞) (ICNNE.eval net) ∧
      (∃ C₀ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ p : ℝ × ℝ, |ICNNE.eval net p| ≤ C₀ + C₁ * ‖p‖) ∧
      (∀ α : ℝ, HasDerivAt (fun b ↦ ICNNE.eval net (α, b)) 0 0) ∧
      (∀ α : ℝ, MonotoneOn (fun b ↦ ICNNE.eval net (α, b)) (Set.Ici 0)) := by
  rw [ICNNE.eval_def]; obtain ⟨C₀, C₁, hC₁, hlin⟩ := exists_linear_growth_icnn_eval2 net
  refine ⟨convexOn_symmetrizeBeta (convexOn_icnn_eval2 net),
    contDiff_symmetrizeBeta (contDiff_icnn_eval2 net), ⟨C₀, C₁, hC₁, fun p ↦ ?_⟩,
    fun α ↦ hasDerivAt_symmetrizeBeta_snd_zero ((differentiable_icnn_eval2 net (α, 0)).comp 0
      ((differentiableAt_const α).prodMk differentiableAt_id)),
    monotoneOn_symmetrizeBeta_snd (convexOn_icnn_eval2 net) (differentiable_icnn_eval2 net)⟩
  rw [symmetrizeBeta_apply, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  have h1 := hlin p; have h2 := hlin (p.1, -p.2)
  rw [show ‖(p.1, -p.2)‖ = ‖p‖ by simp [Prod.norm_def]] at h2
  linarith [abs_add_le (ICNN.eval2 net (p.1, p.2)) (ICNN.eval2 net (p.1, -p.2))]
theorem deriv_snd_zero_of_bounded_shearViscosity {j η : ℝ × ℝ → ℝ} {α M : ℝ}
    (hbdd : ∀ᶠ β in 𝓝[>] (0 : ℝ), |η (α, β)| ≤ M)
    (hrel : ∀ᶠ β in 𝓝[>] (0 : ℝ), deriv (fun b ↦ j (α, b)) β = 4 * η (α, β) * β)
    (hcont : ContinuousAt (fun β ↦ deriv (fun b ↦ j (α, b)) β) 0) :
    Tendsto (fun β ↦ η (α, β) * β) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      deriv (fun b ↦ j (α, b)) 0 = 0 := by
  have hlim_prod : Tendsto (fun β : ℝ ↦ η (α, β) * β) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun β : ℝ ↦ max M 0 * β) ?_ ?_
    · filter_upwards [hbdd, self_mem_nhdsWithin] with β hβ hβ_pos
      rw [Set.mem_Ioi] at hβ_pos; rw [Real.norm_eq_abs, abs_mul, abs_of_pos hβ_pos]
      exact mul_le_mul_of_nonneg_right (hβ.trans (le_max_left M 0)) hβ_pos.le
    · simpa [mul_zero] using
        (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)).const_mul (max M 0)
  have hlim1 : Tendsto (fun β ↦ deriv (fun b ↦ j (α, b)) β) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (by simpa using hlim_prod.const_mul 4 :
      Tendsto (fun β ↦ 4 * (η (α, β) * β)) (𝓝[>] (0 : ℝ)) (𝓝 0)).congr'
      (by filter_upwards [hrel] with β hβ; linarith)
  exact ⟨hlim_prod, tendsto_nhds_unique (tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto) hlim1⟩
/-- Origin $\alpha$-derivative penalty $\Pi(\theta) := \lambda_p |\partial_\alpha j(0, 0)|^2$. -/
def originAlphaPenalty (lamP : ℝ) (j : ℝ × ℝ → ℝ) : ℝ :=
  lamP * (deriv (fun α ↦ j (α, 0)) 0) ^ 2
theorem originAlphaPenalty_def (lamP : ℝ) (j : ℝ × ℝ → ℝ) :
    originAlphaPenalty lamP j = lamP * (deriv (fun α ↦ j (α, 0)) 0) ^ 2 := by rfl
/-- Full origin gradient penalty $\frac{\lambda_p}{2} |\nabla_\iota j(0, 0)|^2$. -/
def originGradPenalty (lamP : ℝ) (j : ℝ × ℝ → ℝ) : ℝ :=
  (lamP / 2) * ((deriv (fun α ↦ j (α, 0)) 0) ^ 2 + (deriv (fun β ↦ j (0, β)) 0) ^ 2)
theorem originGradPenalty_def (lamP : ℝ) (j : ℝ × ℝ → ℝ) :
    originGradPenalty lamP j =
      (lamP / 2) * ((deriv (fun α ↦ j (α, 0)) 0) ^ 2 + (deriv (fun β ↦ j (0, β)) 0) ^ 2) := by rfl
theorem originGradPenalty_symmetrizeBeta (lamP : ℝ) {g : ℝ × ℝ → ℝ}
    (hg : DifferentiableAt ℝ (fun b ↦ g (0, b)) 0) :
    originGradPenalty (2 * lamP) (symmetrizeBeta g) =
      originAlphaPenalty lamP (symmetrizeBeta g) := by
  rw [originGradPenalty_def, originAlphaPenalty_def, deriv_symmetrizeBeta_snd_zero hg]; ring
theorem originAlphaPenalty_symmetrizeBeta_eq_zero_iff {lamP : ℝ} (hlam : 0 < lamP)
    {g : ℝ × ℝ → ℝ} (hg : DifferentiableAt ℝ g (0, 0)) :
    originAlphaPenalty lamP (symmetrizeBeta g) = 0 ↔
      fderiv ℝ (symmetrizeBeta g) (0, 0) = 0 := by
  let j := symmetrizeBeta g
  have hj : DifferentiableAt ℝ j (0, 0) := differentiableAt_symmetrizeBeta_zero hg
  have hd_α : HasDerivAt (fun a ↦ j (a, 0)) ((fderiv ℝ j (0, 0)) (1, 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun a : ℝ ↦ (a, (0 : ℝ))) 0 hj.hasFDerivAt
      (hasFDerivAt_prodMk_left (0 : ℝ) (0 : ℝ)).hasDerivAt
  have hd_β : HasDerivAt (fun b ↦ j (0, b)) ((fderiv ℝ j (0, 0)) (0, 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun b : ℝ ↦ ((0 : ℝ), b)) 0 hj.hasFDerivAt
      (hasFDerivAt_prodMk_right (0 : ℝ) (0 : ℝ)).hasDerivAt
  have hβ0 : (fderiv ℝ j (0, 0)) (0, 1) = 0 := hd_β.deriv.symm.trans
    (deriv_symmetrizeBeta_snd_zero (hg.comp 0 ((differentiableAt_const 0).prodMk
      differentiableAt_id)))
  rw [originAlphaPenalty_def, mul_eq_zero, or_iff_right hlam.ne', sq_eq_zero_iff]
  change deriv (fun α ↦ j (α, 0)) 0 = 0 ↔ fderiv ℝ j (0, 0) = 0; rw [hd_α.deriv]
  refine ⟨fun hα0 ↦ ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_, fun hf0 ↦ by simp [hf0]⟩
  rw [show ((u, v) : ℝ × ℝ) = u • (1, 0) + v • (0, 1) by ext <;> simp,
    map_add, map_smul, map_smul, hα0, hβ0]; simp
/-- Concentration-scaled sea-ice dissipation potential
$j^{\mathrm{scaled}}(\alpha, \beta, A) := \exp(\xi(A))\,j(\alpha, \beta, A)$. -/
def scaledPotential (ξ : ℝ → ℝ) (j : ℝ × ℝ × ℝ → ℝ) (α β A : ℝ) : ℝ :=
  Real.exp (ξ A) * j (α, β, A)
theorem scaledPotential_def (ξ : ℝ → ℝ) (j : ℝ × ℝ × ℝ → ℝ) (α β A : ℝ) :
    scaledPotential ξ j α β A = Real.exp (ξ A) * j (α, β, A) := by rfl
theorem scaledPotential_preserves_structure (ξ : ℝ → ℝ) (j : ℝ × ℝ × ℝ → ℝ) (A : ℝ)
    (hconv : ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ j (p.1, p.2, A)))
    (heven : ∀ α β : ℝ, j (α, -β, A) = j (α, β, A))
    (hmono : ∀ α : ℝ, MonotoneOn (fun β ↦ j (α, β, A)) (Set.Ici 0))
    (hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ j (p.1, p.2, A)) (0, 0)) :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ scaledPotential ξ j p.1 p.2 A) ∧
      (∀ α β : ℝ, scaledPotential ξ j α (-β) A = scaledPotential ξ j α β A) ∧
      (∀ α : ℝ, MonotoneOn (fun β ↦ scaledPotential ξ j α β A) (Set.Ici 0)) ∧
      (fderiv ℝ (fun p : ℝ × ℝ ↦ scaledPotential ξ j p.1 p.2 A) (0, 0) = 0 ↔
        fderiv ℝ (fun p : ℝ × ℝ ↦ j (p.1, p.2, A)) (0, 0) = 0) := by
  have hexp : 0 < Real.exp (ξ A) := Real.exp_pos (ξ A)
  refine ⟨by simpa [scaledPotential_def, smul_eq_mul] using hconv.smul hexp.le,
    fun α β ↦ by simp [scaledPotential_def, heven α β],
    fun α x hx y hy hxy ↦ mul_le_mul_of_nonneg_left (hmono α hx hy hxy) hexp.le, ?_⟩
  rw [show (fun p : ℝ × ℝ ↦ scaledPotential ξ j p.1 p.2 A) =
      fun p ↦ Real.exp (ξ A) * j (p.1, p.2, A) from funext fun _ ↦ scaledPotential_def ..,
    fderiv_const_mul hdiff, smul_eq_zero, or_iff_right hexp.ne']
/-- Squared $\ell^2$ observation-point seminorm on velocity fields. -/
def obsPointSqNorm {N_o : ℕ} (v : Fin N_o → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ k : Fin N_o, ‖v k‖ ^ 2
theorem obsPointSqNorm_def {N_o : ℕ} (v : Fin N_o → EuclideanSpace ℝ (Fin 2)) :
    obsPointSqNorm v = ∑ k : Fin N_o, ‖v k‖ ^ 2 := by rfl
/-- Discrete velocity-snapshot PDE-constrained misfit objective. -/
def snapshotMisfitLoss {N N_o : ℕ} (weights : Fin N → ℝ)
    (uSim uData : Fin N → Fin N_o → EuclideanSpace ℝ (Fin 2)) (penalty : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin N, weights i * obsPointSqNorm (fun k ↦ uSim i k - uData i k)) + penalty
theorem snapshotMisfitLoss_def {N N_o : ℕ} (weights : Fin N → ℝ)
    (uSim uData : Fin N → Fin N_o → EuclideanSpace ℝ (Fin 2)) (penalty : ℝ) :
    snapshotMisfitLoss weights uSim uData penalty =
      (1 / 2 : ℝ) * (∑ i : Fin N, weights i * obsPointSqNorm (fun k ↦ uSim i k - uData i k)) +
        penalty := by rfl
theorem snapshotMisfitLoss_eq_zero_iff {N N_o : ℕ} {weights : Fin N → ℝ}
    (hw : ∀ i, 0 < weights i) (uSim uData : Fin N → Fin N_o → EuclideanSpace ℝ (Fin 2))
    {penalty : ℝ} (hp : 0 ≤ penalty) :
    0 ≤ snapshotMisfitLoss weights uSim uData penalty ∧
      (snapshotMisfitLoss weights uSim uData penalty = 0 ↔
        (∀ i k, uSim i k = uData i k) ∧ penalty = 0) := by
  have hterm (i : Fin N) : 0 ≤ weights i * obsPointSqNorm (fun k ↦ uSim i k - uData i k) :=
    mul_nonneg (hw i).le (by
      rw [obsPointSqNorm_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsum : 0 ≤ (1 / 2 : ℝ) * ∑ i, weights i * obsPointSqNorm (fun k ↦ uSim i k - uData i k) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ hterm i)
  rw [snapshotMisfitLoss_def]; refine ⟨add_nonneg hsum hp, ⟨fun h0 ↦ ?_, ?_⟩⟩
  · have hs0 : ∑ i, weights i * obsPointSqNorm (fun k ↦ uSim i k - uData i k) = 0 := by linarith
    refine ⟨fun i k ↦ ?_, by linarith⟩
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm j).mp hs0 i (Finset.mem_univ i)
    rw [mul_eq_zero, or_iff_right (hw i).ne', obsPointSqNorm_def,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hi
    simpa [sq_eq_zero_iff, sub_eq_zero] using hi k (Finset.mem_univ k)
  · rintro ⟨hu, rfl⟩; simp [obsPointSqNorm_def, hu]

/-! ### 3. Concrete Coercive Softplus `ICNN` and Two-Layer `(5, 5)` Witnesses -/
/-- Explicit single-hidden-layer softplus `ICNN` of width `(4)` with two-sided linear growth. -/
def canonicalCoerciveICNN : ICNN 2 (fun _ : Fin 1 ↦ 4) :=
  ⟨{ firstSkip := Matrix.of fun (i : Fin 4) (r : Fin 2) ↦
       match i.1, r.1 with
       | 0, 0 => 1 | 1, 0 => -1 | 2, 1 => 1 | 3, 1 => -1 | _, _ => 0
     firstBias := 0, interWeight := fun l ↦ l.elim0, interSkip := fun l ↦ l.elim0
     interBias := fun l ↦ l.elim0, outWeight := Matrix.of fun _ _ ↦ 1, outSkip := 0
     outBias := 0 },
   (Ficnn.isNonnegWeights_iff _).mpr ⟨fun l ↦ l.elim0, fun _ _ ↦ by dsimp; norm_num⟩⟩
/-- Explicit two-hidden-layer `(5, 5)` softplus `ICNN` witness. -/
def icnn5x5Example : ICNN 2 (fun _ : Fin 2 ↦ 5) :=
  ⟨{ firstSkip := Matrix.of fun (i : Fin 5) (r : Fin 2) ↦ if i.1 = r.1 then 1 else 0
     firstBias := 0, interWeight := fun _ ↦ Matrix.of fun _ _ ↦ (1 / 5 : ℝ)
     interSkip := fun _ ↦ 0, interBias := fun _ ↦ 0, outWeight := Matrix.of fun _ _ ↦ 1
     outSkip := 0, outBias := 0 },
   (Ficnn.isNonnegWeights_iff _).mpr ⟨fun _ _ _ ↦ by dsimp; norm_num,
     fun _ _ ↦ by dsimp; norm_num⟩⟩
theorem canonicalCoerciveICNN_spec :
    (∀ α β : ℝ, ICNNE.eval canonicalCoerciveICNN (α, β) =
      Real.softplus α + Real.softplus (-α) + Real.softplus β + Real.softplus (-β)) ∧
    fderiv ℝ (ICNNE.eval canonicalCoerciveICNN) (0, 0) = 0 ∧
    (∀ p : ℝ × ℝ, ‖p‖ < ICNNE.eval canonicalCoerciveICNN p ∧
      ICNNE.eval canonicalCoerciveICNN p ≤ |p.1| + |p.2| + 4 * Real.log 2) := by
  have heval2 (α β : ℝ) : ICNN.eval2 canonicalCoerciveICNN (α, β) =
      Real.softplus α + Real.softplus (-α) + Real.softplus β + Real.softplus (-β) := by
    rw [ICNN.eval2_apply, ICNN.eval_apply, Ficnn.evalScalar_def, Ficnn.eval_apply,
      show (Fin.last 0 : Fin 1) = 0 from rfl, Ficnn.evalHidden_zero]
    dsimp [canonicalCoerciveICNN]
    simp only [add_zero, Matrix.mulVec_apply, Matrix.row_apply, dotProduct, Matrix.of_apply,
      Matrix.zero_apply, one_mul, Fin.sum_univ_four, Fin.sum_univ_two, Fin.val_zero,
      Fin.val_one, Fin.val_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show ((3 : Fin 4) : ℕ) = 3 from rfl]; simp
  have hicnne (α β : ℝ) : ICNNE.eval canonicalCoerciveICNN (α, β) =
      Real.softplus α + Real.softplus (-α) + Real.softplus β + Real.softplus (-β) := by
    rw [ICNNE.eval_apply, symmetrizeBeta_apply, heval2, heval2, neg_neg]; ring
  refine ⟨hicnne, ?_, fun p ↦ ⟨?_, ?_⟩⟩
  · rw [ICNNE.eval_def, ← originAlphaPenalty_symmetrizeBeta_eq_zero_iff zero_lt_one
      (differentiable_icnn_eval2 canonicalCoerciveICNN (0, 0)), originAlphaPenalty_def]
    have hfun : (fun α ↦ symmetrizeBeta (ICNN.eval2 canonicalCoerciveICNN) (α, 0)) =
        ((Real.softplus + Real.softplus ∘ Neg.neg) + fun _ ↦ 2 * Real.softplus 0) := by
      ext α; have h := hicnne α 0; rw [ICNNE.eval_apply, neg_zero] at h
      simp only [Pi.add_apply, Function.comp_apply]; linarith
    have hd0 : HasDerivAt Real.softplus (Real.exp 0 / (1 + Real.exp 0)) (-0) := by
      simpa using Real.hasDerivAt_softplus 0
    have hd := ((Real.hasDerivAt_softplus 0).add
      (hd0.comp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg)).add
      (hasDerivAt_const (0 : ℝ) (2 * Real.softplus 0))
    rw [hfun, hd.deriv]; ring
  · rw [hicnne p.1 p.2]; have hnorm : ‖p‖ ≤ |p.1| + |p.2| := max_le
      (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
    linarith [abs_lt_softplus_add_softplus_neg p.1, abs_lt_softplus_add_softplus_neg p.2]
  · rw [hicnne p.1 p.2]
    linarith [softplus_add_softplus_neg_le p.1, softplus_add_softplus_neg_le p.2]

/-! ### 4. Squared Second Invariant Formulation and Shear-Thickening Restriction -/
/-- Continuous linear functional `H ↦ ⟪M, H⟫_ℝ` on $2 \times 2$ real matrices under Frobenius
norm. -/
def frobInnerCLM (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun H ↦ ⟪M, H⟫_ℝ, map_add' := fun x y ↦ inner_add_right M x y
      map_smul' := fun c x ↦ by
        simp only [frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two, Matrix.smul_apply,
          smul_eq_mul, RingHom.id_apply]; ring }
    ‖M‖ (fun H ↦ by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm M H)
@[simp, grind =] theorem frobInnerCLM_apply (M H : Matrix (Fin 2) (Fin 2) ℝ) :
    frobInnerCLM M H = ⟪M, H⟫_ℝ := by rfl
private def matEntryCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  frobInnerCLM (Matrix.of fun r s ↦ if r = i ∧ s = j then 1 else 0)
@[simp] private lemma matEntryCLM_apply (i j : Fin 2) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    matEntryCLM i j B = B i j := by
  dsimp [matEntryCLM]; rw [frobInnerCLM_apply, frobenius_real_inner_eq_sum_mul]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, Matrix.of_apply]
private def devEntryCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  matEntryCLM i j - ((1 / 2 : ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) •
    (matEntryCLM 0 0 + matEntryCLM 1 1)
private lemma devEntryCLM_apply (i j : Fin 2) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    devEntryCLM i j B = deviatoric B i j := by
  simp only [devEntryCLM, sub_apply, smul_apply, add_apply, matEntryCLM_apply, smul_eq_mul,
    deviatoric_apply, trace_fin_two, show (Fintype.card (Fin 2) : ℝ)⁻¹ = 1 / 2 by norm_num]; ring
/-- Viscous stress tensor under the squared second invariant $\gamma = \beta(\mathbf{A})^2$. -/
def squaredInvariantStress (jSq : ℝ × ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  deriv (fun α ↦ jSq (α, betaInv A ^ 2)) (alphaInv A) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    deriv (fun γ ↦ jSq (alphaInv A, γ)) (betaInv A ^ 2) • deviatoric A
theorem squaredInvariantStress_def (jSq : ℝ × ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    squaredInvariantStress jSq A =
      deriv (fun α ↦ jSq (α, betaInv A ^ 2)) (alphaInv A) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        deriv (fun γ ↦ jSq (alphaInv A, γ)) (betaInv A ^ 2) • deviatoric A := by rfl
/-- Effective shear viscosity $\eta_{\mathrm{sq}}(\alpha, \gamma) := \frac{1}{2}\partial_\gamma
j_{\mathrm{sq}}(\alpha, \gamma)$ in the squared-invariant model. -/
def squaredInvariantShearVisc (jSq : ℝ × ℝ → ℝ) (α γ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * deriv (fun s ↦ jSq (α, s)) γ
theorem squaredInvariantShearVisc_def (jSq : ℝ × ℝ → ℝ) (α γ : ℝ) :
    squaredInvariantShearVisc jSq α γ = (1 / 2 : ℝ) * deriv (fun s ↦ jSq (α, s)) γ := by rfl
theorem isRotationallyInvariant_squaredInvariantStress (jSq : ℝ × ℝ → ℝ) :
    IsRotationallyInvariant (squaredInvariantStress jSq) := by
  rw [isRotationallyInvariant_iff]; refine ⟨fun A hA ↦ ?_, fun Q hQ A _ ↦ ?_⟩
  · rw [squaredInvariantStress_def]; exact (isSymm_one.smul _).add ((isSymm_deviatoric hA).smul _)
  · have hQQ : Q * Qᵀ = 1 := by
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff.mp hQ
    rw [squaredInvariantStress_def, squaredInvariantStress_def, alphaInv_conj_orthogonal hQ,
      betaInv_conj_orthogonal hQ, deviatoric_conj_orthogonal hQ]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hQQ]
theorem squaredInvariantStress_eq_viscosityStress (jSq : ℝ × ℝ → ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ)
    (h0 : alphaInv A = 0 → deriv (fun α ↦ jSq (α, betaInv A ^ 2)) 0 = 0) :
    squaredInvariantStress jSq A = viscosityStress
      (fun p ↦ deriv (fun α ↦ jSq (α, p.2 ^ 2)) p.1 / p.1)
      (fun p ↦ squaredInvariantShearVisc jSq p.1 (p.2 ^ 2)) A := by
  rw [squaredInvariantStress_def, viscosityStress_def, squaredInvariantShearVisc_def]
  have h1 : deriv (fun α ↦ jSq (α, betaInv A ^ 2)) (alphaInv A) / alphaInv A * alphaInv A =
      deriv (fun α ↦ jSq (α, betaInv A ^ 2)) (alphaInv A) := by
    by_cases hα : alphaInv A = 0; · simp [hα, h0 hα]
    · exact div_mul_cancel₀ _ hα
  rw [show 2 * ((1 / 2 : ℝ) * deriv (fun s ↦ jSq (alphaInv A, s)) (betaInv A ^ 2)) =
      deriv (fun s ↦ jSq (alphaInv A, s)) (betaInv A ^ 2) by ring, h1, add_comm]
private lemma hasFDerivAt_betaInv_sq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    HasFDerivAt (fun B : Matrix (Fin 2) (Fin 2) ℝ ↦ betaInv B ^ 2)
      (frobInnerCLM (deviatoric A)) A := by
  have hfn : (fun B : Matrix (Fin 2) (Fin 2) ℝ ↦ betaInv B ^ 2) = fun B ↦
      (1 / 2 : ℝ) * (((devEntryCLM 0 0 B ^ 2 + devEntryCLM 0 1 B ^ 2) +
        devEntryCLM 1 0 B ^ 2) + devEntryCLM 1 1 B ^ 2) := by
    ext B; rw [betaInv_sq, ← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_two, devEntryCLM_apply, sq]; ring
  have hd (i j : Fin 2) := (devEntryCLM i j).hasFDerivAt (x := A) |>.pow 2
  have hd_sum := ((((hd 0 0).fun_add (hd 0 1)).fun_add (hd 1 0)).fun_add (hd 1 1)).const_mul
    (1 / 2 : ℝ)
  have hclm : frobInnerCLM (deviatoric A) =
      (1 / 2 : ℝ) • (((((2 • devEntryCLM 0 0 A ^ (2 - 1)) • devEntryCLM 0 0 +
        (2 • devEntryCLM 0 1 A ^ (2 - 1)) • devEntryCLM 0 1) +
        (2 • devEntryCLM 1 0 A ^ (2 - 1)) • devEntryCLM 1 0) +
        (2 • devEntryCLM 1 1 A ^ (2 - 1)) • devEntryCLM 1 1)) := by
    refine ContinuousLinearMap.ext fun H ↦ ?_
    rw [frobInnerCLM_apply, frobenius_inner_deviatoric_left, frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_two, smul_apply, add_apply, devEntryCLM_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  rw [hfn, hclm]; exact hd_sum
theorem hasFDerivAt_squaredInvariant {jSq : ℝ × ℝ → ℝ} {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hj : DifferentiableAt ℝ jSq (alphaInv A, betaInv A ^ 2)) :
    HasFDerivAt (fun B : Matrix (Fin 2) (Fin 2) ℝ ↦ jSq (alphaInv B, betaInv B ^ 2))
      (frobInnerCLM (squaredInvariantStress jSq A)) A := by
  have hα_eq : alphaInv = ⇑(frobInnerCLM (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    ext H; rw [frobInnerCLM_apply, frobenius_real_inner_eq_sum_mul, alphaInv_def]
    simp only [Fin.sum_univ_two, Matrix.one_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      trace_fin_two]; ring
  have hα_fderiv : HasFDerivAt alphaInv (frobInnerCLM 1) A := by
    rw [hα_eq]; exact (frobInnerCLM (1 : Matrix (Fin 2) (Fin 2) ℝ)).hasFDerivAt
  let invMap : Matrix (Fin 2) (Fin 2) ℝ → ℝ × ℝ := fun B ↦ (alphaInv B, betaInv B ^ 2)
  have hcomp := hj.hasFDerivAt.comp A (hα_fderiv.prodMk (hasFDerivAt_betaInv_sq A))
  have hd1 : HasDerivAt (fun α ↦ jSq (α, betaInv A ^ 2))
      ((fderiv ℝ jSq (alphaInv A, betaInv A ^ 2)) (1, 0)) (alphaInv A) :=
    HasFDerivAt.comp_hasDerivAt (f := fun α : ℝ ↦ (α, betaInv A ^ 2)) (alphaInv A)
      hj.hasFDerivAt (hasFDerivAt_prodMk_left (alphaInv A) (betaInv A ^ 2)).hasDerivAt
  have hd2 : HasDerivAt (fun γ ↦ jSq (alphaInv A, γ))
      ((fderiv ℝ jSq (alphaInv A, betaInv A ^ 2)) (0, 1)) (betaInv A ^ 2) :=
    HasFDerivAt.comp_hasDerivAt (f := fun γ : ℝ ↦ (alphaInv A, γ)) (betaInv A ^ 2)
      hj.hasFDerivAt (hasFDerivAt_prodMk_right (alphaInv A) (betaInv A ^ 2)).hasDerivAt
  have hclm : frobInnerCLM (squaredInvariantStress jSq A) =
      (fderiv ℝ jSq (invMap A)).comp ((frobInnerCLM 1).prod (frobInnerCLM (deviatoric A))) := by
    refine ContinuousLinearMap.ext fun H ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, frobInnerCLM_apply,
      frobInnerCLM_apply, frobInnerCLM_apply, squaredInvariantStress_def, inner_add_left,
      hd1.deriv, hd2.deriv]
    have hsmul (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) : ⟪c • M, H⟫_ℝ = c * ⟪M, H⟫_ℝ := by
      simp only [frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two, Matrix.smul_apply,
        smul_eq_mul]; ring
    rw [hsmul, hsmul, show ((⟪(1 : Matrix (Fin 2) (Fin 2) ℝ), H⟫_ℝ, ⟪deviatoric A, H⟫_ℝ) :
        ℝ × ℝ) = ⟪(1 : Matrix (Fin 2) (Fin 2) ℝ), H⟫_ℝ • (1, 0) + ⟪deviatoric A, H⟫_ℝ • (0, 1) by
      ext <;> simp, map_add, map_smul, map_smul]; dsimp [invMap]; simp [mul_comm]
  rw [hclm]; exact hcomp
theorem monotoneOn_squaredInvariantShearVisc {jSq : ℝ × ℝ → ℝ} {α : ℝ}
    (hconv : ConvexOn ℝ (Set.Ici 0) (fun γ ↦ jSq (α, γ)))
    (hdiff : ∀ γ ∈ Set.Ici (0 : ℝ), DifferentiableAt ℝ (fun s ↦ jSq (α, s)) γ) :
    MonotoneOn (squaredInvariantShearVisc jSq α) (Set.Ici 0) ∧
      (∀ γ : ℝ, 0 < γ → DifferentiableAt ℝ (deriv (fun s ↦ jSq (α, s))) γ →
        deriv (squaredInvariantShearVisc jSq α) γ =
          (1 / 2 : ℝ) * deriv (deriv (fun s ↦ jSq (α, s))) γ ∧
        0 ≤ deriv (squaredInvariantShearVisc jSq α) γ) ∧
      ¬ ∃ β₁ β₂ : ℝ, 0 ≤ β₁ ∧ β₁ < β₂ ∧
        squaredInvariantShearVisc jSq α (β₂ ^ 2) <
          squaredInvariantShearVisc jSq α (β₁ ^ 2) := by
  have hmono_d : MonotoneOn (deriv (fun s ↦ jSq (α, s))) (Set.Ici 0) :=
    hconv.monotoneOn_deriv hdiff
  have hmono_η : MonotoneOn (squaredInvariantShearVisc jSq α) (Set.Ici 0) :=
    fun x hx y hy hxy ↦ by
      rw [squaredInvariantShearVisc_def, squaredInvariantShearVisc_def]
      exact mul_le_mul_of_nonneg_left (hmono_d hx hy hxy) (by positivity)
  refine ⟨hmono_η, fun γ hγ hd2 ↦ ?_, ?_⟩
  · have heq : deriv (squaredInvariantShearVisc jSq α) γ =
        (1 / 2 : ℝ) * deriv (deriv (fun s ↦ jSq (α, s))) γ := by
      rw [funext (squaredInvariantShearVisc_def jSq α)]
      exact (hd2.hasDerivAt.const_mul (1 / 2 : ℝ)).deriv
    refine ⟨heq, heq.symm ▸ mul_nonneg (by positivity) ?_⟩
    refine ge_of_tendsto hd2.hasDerivAt.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Set.mem_Ioi] at ht; rw [smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht.le)
      (sub_nonneg.mpr (hmono_d (Set.mem_Ici.mpr hγ.le) (Set.mem_Ici.mpr (by linarith))
        (by linarith)))
  · rintro ⟨β₁, β₂, _, _, hstrict⟩
    linarith [hmono_η (Set.mem_Ici.mpr (sq_nonneg β₁)) (Set.mem_Ici.mpr (sq_nonneg β₂))
      (by nlinarith : β₁ ^ 2 ≤ β₂ ^ 2)]

/-! ### 5. Regularized Second Invariant $\beta_\varepsilon$ -/

/-- Regularized second invariant $\beta_\varepsilon(\mathbf{A}) :=
\sqrt{\frac{1}{2}\mathrm{dev}\,\mathbf{A} : \mathrm{dev}\,\mathbf{A} + \varepsilon^2}$. -/
def betaReg (ε : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.sqrt (matHalfFrobNormSq (deviatoric A) + ε ^ 2)
theorem betaReg_def (ε : ℝ) :
    betaReg ε = fun A ↦ Real.sqrt (matHalfFrobNormSq (deviatoric A) + ε ^ 2) := by rfl
theorem betaReg_apply (ε : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    betaReg ε A = Real.sqrt (matHalfFrobNormSq (deviatoric A) + ε ^ 2) := by rfl
theorem betaReg_eq_sqrt_betaInv_sq_add_sq (ε : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    betaReg ε A = Real.sqrt (betaInv A ^ 2 + ε ^ 2) := by
  rw [betaReg_apply, betaInv_def, matHalfFrobNorm_sq]
@[simp, grind =] theorem betaReg_zero_left (A : Matrix (Fin 2) (Fin 2) ℝ) :
    betaReg 0 A = betaInv A := by
  rw [betaReg_eq_sqrt_betaInv_sq_add_sq, sq (0 : ℝ), mul_zero, add_zero,
    Real.sqrt_sq (betaInv_nonneg A)]
@[simp, grind =] theorem betaReg_zero_right (ε : ℝ) : betaReg ε 0 = |ε| := by
  rw [betaReg_eq_sqrt_betaInv_sq_add_sq, betaInv_zero, sq (0 : ℝ), mul_zero, zero_add,
    Real.sqrt_sq_eq_abs]
theorem abs_le_betaReg (ε : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) : |ε| ≤ betaReg ε A := by
  rw [betaReg_eq_sqrt_betaInv_sq_add_sq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (betaInv A)])
theorem le_betaReg_of_nonneg {ε : ℝ} (hε : 0 ≤ ε) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ε ≤ betaReg ε A := by simpa [abs_of_nonneg hε] using abs_le_betaReg ε A
theorem betaReg_pos {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin 2) (Fin 2) ℝ) : 0 < betaReg ε A :=
  hε.trans_le (le_betaReg_of_nonneg hε.le A)
theorem betaInv_le_betaReg (ε : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    betaInv A ≤ betaReg ε A := by
  rw [betaReg_eq_sqrt_betaInv_sq_add_sq]; exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
theorem betaReg_le_betaInv_add_abs (ε : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    betaReg ε A ≤ betaInv A + |ε| := by
  rw [betaReg_eq_sqrt_betaInv_sq_add_sq]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (betaInv_nonneg A) (abs_nonneg ε), ?_⟩
  have hprod := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (betaInv_nonneg A))
    (abs_nonneg ε)
  calc betaInv A ^ 2 + ε ^ 2 = betaInv A ^ 2 + |ε| ^ 2 := by rw [sq_abs]
    _ ≤ (betaInv A + |ε|) ^ 2 := by linarith
theorem convexOn_betaReg (ε : ℝ) : ConvexOn ℝ Set.univ (betaReg ε) := by
  refine ⟨convex_univ, fun A _ B _ a b ha hb hab ↦ ?_⟩
  let u := betaInv A; let v := betaInv B; let Su := betaReg ε A; let Sv := betaReg ε B
  have hSu : 0 ≤ Su := by dsimp only [Su]; rw [betaReg_apply]; exact Real.sqrt_nonneg _
  have hSv : 0 ≤ Sv := by dsimp only [Sv]; rw [betaReg_apply]; exact Real.sqrt_nonneg _
  have hSu_sq : Su ^ 2 = u ^ 2 + ε ^ 2 := by
    dsimp only [Su, u]; rw [betaReg_eq_sqrt_betaInv_sq_add_sq, Real.sq_sqrt (by positivity)]
  have hSv_sq : Sv ^ 2 = v ^ 2 + ε ^ 2 := by
    dsimp only [Sv, v]; rw [betaReg_eq_sqrt_betaInv_sq_add_sq, Real.sq_sqrt (by positivity)]
  have hcs : u * v + ε ^ 2 ≤ Su * Sv := by
    have hcs_sq : (u * v + ε ^ 2) ^ 2 ≤ (Su * Sv) ^ 2 := by
      rw [mul_pow, hSu_sq, hSv_sq]; nlinarith [sq_nonneg (ε * (u - v))]
    nlinarith [mul_nonneg hSu hSv, mul_nonneg (betaInv_nonneg A) (betaInv_nonneg B), sq_nonneg ε]
  have hβ : betaInv (a • A + b • B) ≤ a * u + b * v :=
    convexOn_betaInv.2 (Set.mem_univ A) (Set.mem_univ B) ha hb hab
  rw [betaReg_eq_sqrt_betaInv_sq_add_sq]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (mul_nonneg ha hSu) (mul_nonneg hb hSv), ?_⟩
  have hβ_sq : betaInv (a • A + b • B) ^ 2 ≤ (a * u + b * v) ^ 2 := by
    nlinarith [betaInv_nonneg (a • A + b • B)]
  calc betaInv (a • A + b • B) ^ 2 + ε ^ 2
      ≤ (a * u + b * v) ^ 2 + (a + b) ^ 2 * ε ^ 2 := by rw [hab]; linarith
    _ = a ^ 2 * (u ^ 2 + ε ^ 2) + b ^ 2 * (v ^ 2 + ε ^ 2) + 2 * a * b * (u * v + ε ^ 2) := by ring
    _ ≤ a ^ 2 * Su ^ 2 + b ^ 2 * Sv ^ 2 + 2 * a * b * (Su * Sv) := by
          rw [← hSu_sq, ← hSv_sq]; nlinarith [mul_nonneg ha hb]
    _ = (a * Su + b * Sv) ^ 2 := by ring
theorem contDiff_betaReg {ε : ℝ} (hε : ε ≠ 0) {n : WithTop ℕ∞} : ContDiff ℝ n (betaReg ε) := by
  have heq : betaReg ε = fun A : Matrix (Fin 2) (Fin 2) ℝ ↦
      Real.sqrt ((1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2, (devEntryCLM i j A) ^ 2 + ε ^ 2) := by
    ext A; rw [betaReg_apply, matHalfFrobNormSq_def, ← real_inner_self_eq_norm_sq,
      frobenius_real_inner_eq_sum_mul]; simp only [devEntryCLM_apply, sq]
  rw [heq]
  refine ((contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (devEntryCLM i j).contDiff.pow 2)).add contDiff_const).sqrt fun A ↦ ?_
  exact ne_of_gt (add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero hε))
@[simp, grind =] theorem betaReg_conj_orthogonal {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (ε : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    betaReg ε (Q * A * Qᵀ) = betaReg ε A := by
  rw [betaReg_eq_sqrt_betaInv_sq_add_sq, betaReg_eq_sqrt_betaInv_sq_add_sq,
    betaInv_conj_orthogonal hQ]

end Papers.arxiv_2610_07236
