module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rintaro Okahara, Kei Kobayashi, "Three
   Homoscedastic Gaussian Components Have at Most Four Modes", arXiv:2610.15369,
   https://arxiv.org/abs/2610.15369. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15369.InverseBranches
public import Papers.arxiv_2610_15369.WhiteningGeometry

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Variational Free-Energy Reduction and Extrema Correspondence

Finite-state Gibbs variational reduction from isotropic three-component Gaussian mixture modes on
$\mathbb{R}^d$ to constrained local minima on the open two-simplex $\mathcal{P}$ for Rintaro
Okahara and Kei Kobayashi, *Three Homoscedastic Gaussian Components Have at Most Four Modes*
(`arXiv:2610.15369`, `Four_Modes_arXiv_HTMLfix.tex`):

* **Simplex, reduced free energy, posterior probabilities, and Gibbs variational identity**:
  `openSimplex3`, `barMu`, `klDiv3`, `jointEnergy`, `freeEnergy`, `separableFreeEnergy`, profile
  and separable identities, `posteriorProb`, and the exact Gibbs decomposition of
  $-\log((2\pi)^{d/2} f(x))$.
* **Correspondence of stationary points and local extrema (Lemma 7)**: `IsSimplexStationary`,
  Lagrange multiplier characterization, fixed-point equations $p = p(\bar{\mu}(p))$ and
  $x = \bar{\mu}(p(x))$, `stationaryFreeEnergyEquiv`, degeneracy-free equivalence between simplex
  local minima of `freeEnergy` and Euclidean modes of `homoscedasticThreeMixture 1 μ w`, and
  `modesFreeEnergyEquiv`.

## Main declarations

* `Papers.arxiv_2610_15369.openSimplex3`, `Papers.arxiv_2610_15369.barMu`,
  `Papers.arxiv_2610_15369.klDiv3`,
  `Papers.arxiv_2610_15369.jointEnergy`, `Papers.arxiv_2610_15369.freeEnergy`,
  `Papers.arxiv_2610_15369.separableFreeEnergy`, `Papers.arxiv_2610_15369.posteriorProb`,
  `Papers.arxiv_2610_15369.jointEnergy_eq_freeEnergy_add`,
  `Papers.arxiv_2610_15369.freeEnergy_eq_pairwise`,
  `Papers.arxiv_2610_15369.freeEnergy_eq_separableFreeEnergy`,
  `Papers.arxiv_2610_15369.neg_log_mul_homoscedasticThreeMixture_one_eq_jointEnergy`,
  `Papers.arxiv_2610_15369.neg_log_mul_homoscedasticThreeMixture_one_le_jointEnergy`,
  `Papers.arxiv_2610_15369.jointEnergy_eq_neg_log_mul_homoscedasticThreeMixture_one_iff`.
* `Papers.arxiv_2610_15369.IsSimplexStationary`,
  `Papers.arxiv_2610_15369.isSimplexStationary_separableFreeEnergy_iff`,
  `Papers.arxiv_2610_15369.isSimplexStationary_freeEnergy_iff_separableFreeEnergy`,
  `Papers.arxiv_2610_15369.isSimplexStationary_freeEnergy_iff`,
  `Papers.arxiv_2610_15369.fderiv_homoscedasticThreeMixture_one_eq_zero_iff`,
  `Papers.arxiv_2610_15369.stationaryFreeEnergyEquiv`,
  `Papers.arxiv_2610_15369.isLocalMinOn_freeEnergy_openSimplex3_iff_isLocalMax`,
  `Papers.arxiv_2610_15369.eventually_freeEnergy_lt_iff_eventually_homoscedasticThreeMixture_lt`,
  `Papers.arxiv_2610_15369.isLocalMinOn_freeEnergy_openSimplex3_iff_separableFreeEnergy`,
  `Papers.arxiv_2610_15369.modesFreeEnergyEquiv`,
  `Papers.arxiv_2610_15369.modes_homoscedasticThreeMixture_one_finite_iff_freeEnergy`,
  `Papers.arxiv_2610_15369.ncard_modes_homoscedasticThreeMixture_one_eq_freeEnergy`.

## Source correspondence

* Section 2 `\label{eq:profiled-potential}`,
  `\label{eq:stationary}` (lines 178–289) and Appendix A `\label{app:reduction}`,
  `\label{eq:appendix-variational}` (lines 991–1059): `openSimplex3`, `barMu`, `klDiv3`,
  `jointEnergy`, `freeEnergy`, `separableFreeEnergy`, `posteriorProb`, and the Gibbs variational
  identities.
* Appendix A `\label{lem:appendix-extrema}` (lines 1021–1096): `IsSimplexStationary`,
  `stationaryFreeEnergyEquiv`, `isLocalMinOn_freeEnergy_openSimplex3_iff_isLocalMax`,
  `modesFreeEnergyEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped ContDiff RealInnerProductSpace Topology

open ProbabilityTheory

namespace Papers.arxiv_2610_15369

/-! ### 1. Open Simplex, Variational Free Energy, Posterior, and Gibbs Identity -/

/-- Open two-simplex $\mathcal{P} = \{ p \in (0, \infty)^3 : \sum_{i=0}^2 p_i = 1 \}$. -/
def openSimplex3 : Set (Fin 3 → ℝ) := { p | (∀ i, 0 < p i) ∧ ∑ i, p i = 1 }
theorem openSimplex3_def : openSimplex3 = { p | (∀ i, 0 < p i) ∧ ∑ i, p i = 1 } := rfl
@[simp, grind =] theorem mem_openSimplex3_iff {p : Fin 3 → ℝ} :
    p ∈ openSimplex3 ↔ (∀ i, 0 < p i) ∧ ∑ i, p i = 1 := Iff.rfl
/-- Every coordinate of a point in `openSimplex3` is strictly less than $1$. -/
theorem lt_one_of_mem_openSimplex3 {p : Fin 3 → ℝ} (hp : p ∈ openSimplex3) (i : Fin 3) :
    p i < 1 := by
  have hsum := hp.2; rw [Fin.sum_univ_three] at hsum
  have h0 := hp.1 0; have h1 := hp.1 1; have h2 := hp.1 2
  fin_cases i <;> dsimp <;> linarith

/-- Barycenter $\bar{\mu}(p) = \sum_{i=0}^2 p_i \mu_i$ of three Euclidean component means. -/
noncomputable def barMu {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (p : Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin d) := ∑ i : Fin 3, p i • μ i
theorem barMu_def {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    barMu μ = fun p ↦ ∑ i : Fin 3, p i • μ i := rfl
@[simp, grind =] theorem barMu_apply {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d))
    (p : Fin 3 → ℝ) : barMu μ p = ∑ i : Fin 3, p i • μ i := rfl
private noncomputable def barMuCLM {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin 3, (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight (μ i)
private lemma barMuCLM_apply {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (p : Fin 3 → ℝ) :
    barMuCLM μ p = barMu μ p := by simp [barMuCLM]
/-- Continuity of the barycenter map `p ↦ barMu μ p`. -/
@[fun_prop] theorem continuous_barMu {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    Continuous (barMu μ) := by
  simpa only [funext (barMuCLM_apply μ)] using (barMuCLM μ).continuous

/-- Three-state relative entropy $D_{\mathrm{KL}}(p \Vert w) = \sum_{i=0}^2 p_i \log(p_i / w_i)$. -/
noncomputable def klDiv3 (p w : Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, p i * Real.log (p i / w i)
theorem klDiv3_def (p w : Fin 3 → ℝ) :
    klDiv3 p w = ∑ i : Fin 3, p i * Real.log (p i / w i) := rfl
@[simp, grind =] theorem klDiv3_self (p : Fin 3 → ℝ) : klDiv3 p p = 0 := by
  rw [klDiv3_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases eq_or_ne (p i) 0 with h | h <;> simp [h]
private lemma klDiv3_eq_sum_branchPsi {p w : Fin 3 → ℝ} (hp : p ∈ openSimplex3)
    (hw : w ∈ openSimplex3) : klDiv3 p w = ∑ i : Fin 3, p i * branchPsi (w i / p i) := by
  have hterm : ∀ i : Fin 3, p i * Real.log (p i / w i) =
      p i * branchPsi (w i / p i) + p i - w i := fun i ↦ by
    have hpi : p i ≠ 0 := (hp.1 i).ne'; have hwi : w i ≠ 0 := (hw.1 i).ne'
    rw [branchPsi_def, Real.log_div hpi hwi, Real.log_div hwi hpi]
    linear_combination -mul_div_cancel₀ (w i) hpi
  rw [klDiv3_def, Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hp.2, hw.2]; ring
/-- Nonnegativity $D_{\mathrm{KL}}(p \Vert w) \ge 0$ on `openSimplex3`. -/
theorem klDiv3_nonneg {p w : Fin 3 → ℝ} (hp : p ∈ openSimplex3) (hw : w ∈ openSimplex3) :
    0 ≤ klDiv3 p w := by
  rw [klDiv3_eq_sum_branchPsi hp hw]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hp.1 i).le (branchPsi_nonneg (div_pos (hw.1 i) (hp.1 i)))
/-- Equality case $D_{\mathrm{KL}}(p \Vert w) = 0 \iff p = w$ on `openSimplex3`. -/
theorem klDiv3_eq_zero_iff {p w : Fin 3 → ℝ} (hp : p ∈ openSimplex3) (hw : w ∈ openSimplex3) :
    klDiv3 p w = 0 ↔ p = w := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ klDiv3_self p⟩
  rw [klDiv3_eq_sum_branchPsi hp hw, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
    mul_nonneg (hp.1 i).le (branchPsi_nonneg (div_pos (hw.1 i) (hp.1 i))))] at h
  ext i
  rcases mul_eq_zero.mp (h i (Finset.mem_univ i)) with hpi | hpsi
  · exact ((hp.1 i).ne' hpi).elim
  · exact ((div_eq_one_iff_eq (hp.1 i).ne').mp
      ((branchPsi_eq_zero_iff (div_pos (hw.1 i) (hp.1 i))).mp hpsi)).symm

/-- Joint variational energy
$\mathcal{E}(x, p) = D_{\mathrm{KL}}(p \Vert w) + \frac{1}{2} \sum_{i=0}^2 p_i \|x - \mu_i\|^2$. -/
noncomputable def jointEnergy {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (p : Fin 3 → ℝ) : ℝ :=
  klDiv3 p w + (1 / 2) * ∑ i : Fin 3, p i * ‖x - μ i‖ ^ 2
theorem jointEnergy_def {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (p : Fin 3 → ℝ) :
    jointEnergy μ w x p = klDiv3 p w + (1 / 2) * ∑ i : Fin 3, p i * ‖x - μ i‖ ^ 2 := rfl
/-- Profiled reduced free energy
$F(p) = D_{\mathrm{KL}}(p \Vert w) + \frac{1}{2} (\sum_i p_i \|\mu_i\|^2 - \|\bar{\mu}(p)\|^2)$. -/
noncomputable def freeEnergy {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ)
    (p : Fin 3 → ℝ) : ℝ :=
  klDiv3 p w + (1 / 2) * (∑ i : Fin 3, p i * ‖μ i‖ ^ 2 - ‖barMu μ p‖ ^ 2)
theorem freeEnergy_def {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ)
    (p : Fin 3 → ℝ) :
    freeEnergy μ w p =
      klDiv3 p w + (1 / 2) * (∑ i : Fin 3, p i * ‖μ i‖ ^ 2 - ‖barMu μ p‖ ^ 2) := rfl
/-- Separable reduced free energy
$F_a(p) = \sum_{i=0}^2 \left(p_i \log(p_i / w_i) + \frac{a_i}{2} p_i (1 - p_i)\right)$. -/
noncomputable def separableFreeEnergy (a w p : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, (p i * Real.log (p i / w i) + a i / 2 * p i * (1 - p i))
theorem separableFreeEnergy_def (a w p : Fin 3 → ℝ) :
    separableFreeEnergy a w p =
      ∑ i : Fin 3, (p i * Real.log (p i / w i) + a i / 2 * p i * (1 - p i)) := rfl

/-- Completing the square in $x$ for weights summing to $1$:
$\mathcal{E}(x, p) = F(p) + \frac{1}{2} \|x - \bar{\mu}(p)\|^2$. -/
theorem jointEnergy_eq_freeEnergy_add {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d))
    (w : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin d)) {p : Fin 3 → ℝ} (hp : ∑ i, p i = 1) :
    jointEnergy μ w x p = freeEnergy μ w p + (1 / 2) * ‖x - barMu μ p‖ ^ 2 := by
  have hexp : ∀ i : Fin 3, p i * ‖x - μ i‖ ^ 2 =
      p i * ‖x‖ ^ 2 - 2 * ⟪x, p i • μ i⟫ + p i * ‖μ i‖ ^ 2 := fun i ↦ by
    rw [norm_sub_pow_two_real, real_inner_smul_right]; ring
  have hsum : ∑ i : Fin 3, p i * ‖x - μ i‖ ^ 2 =
      ‖x‖ ^ 2 - 2 * ⟪x, barMu μ p⟫ + ∑ i : Fin 3, p i * ‖μ i‖ ^ 2 := by
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← inner_sum, hp, one_mul, barMu_apply]
  rw [jointEnergy_def, freeEnergy_def, hsum, norm_sub_pow_two_real x (barMu μ p)]; ring
/-- Pairwise squared-distance form
$F(p) = D_{\mathrm{KL}}(p \Vert w) + \frac{1}{4} \sum_{i,j} p_i p_j \|\mu_i - \mu_j\|^2$
when $\sum_i p_i = 1$. -/
theorem freeEnergy_eq_pairwise {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d))
    (w : Fin 3 → ℝ) {p : Fin 3 → ℝ} (hp : ∑ i, p i = 1) :
    freeEnergy μ w p = klDiv3 p w + (1 / 4) * ∑ i, ∑ j, p i * p j * ‖μ i - μ j‖ ^ 2 := by
  rw [freeEnergy_def, barMu_apply, sum_mul_norm_sq_sub_norm_sum_smul_sq_eq_half_sum μ hp]; ring
/-- Separable vertex-coefficient form
$F(p) = \sum_i (p_i \log(p_i / w_i) + \frac{a_i}{2} p_i (1 - p_i))$ when $\sum_i p_i = 1$. -/
theorem freeEnergy_eq_separableFreeEnergy {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d))
    (w : Fin 3 → ℝ) {p : Fin 3 → ℝ} (hp : ∑ i, p i = 1) :
    freeEnergy μ w p = separableFreeEnergy (vertexCoeff μ) w p := by
  rw [freeEnergy_def, separableFreeEnergy_def, klDiv3_def, barMu_apply,
    sum_mul_norm_sq_sub_norm_sum_smul_sq_eq_vertexCoeff μ hp, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Posterior responsibility vector
$p_i(x) = w_i e^{-\|x - \mu_i\|^2 / 2} / \sum_j w_j e^{-\|x - \mu_j\|^2 / 2}$ at
$x \in \mathbb{R}^d$. -/
noncomputable def posteriorProb {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin 3) : ℝ :=
  (w i * Real.exp (-‖x - μ i‖ ^ 2 / 2)) / ∑ j : Fin 3, w j * Real.exp (-‖x - μ j‖ ^ 2 / 2)
theorem posteriorProb_def {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin 3) :
    posteriorProb μ w x i =
      (w i * Real.exp (-‖x - μ i‖ ^ 2 / 2)) /
        ∑ j : Fin 3, w j * Real.exp (-‖x - μ j‖ ^ 2 / 2) := rfl
private lemma sum_weight_exp_pos {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) {w : Fin 3 → ℝ}
    (hw : ∀ i, 0 < w i) (x : EuclideanSpace ℝ (Fin d)) :
    0 < ∑ j : Fin 3, w j * Real.exp (-‖x - μ j‖ ^ 2 / 2) :=
  Finset.sum_pos (fun j _ ↦ mul_pos (hw j) (Real.exp_pos _)) Finset.univ_nonempty
private lemma two_pi_rpow_mul_homoscedasticThreeMixture_one {d : ℕ}
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (2 * Real.pi) ^ ((d : ℝ) / 2) * homoscedasticThreeMixture 1 μ w x =
      ∑ j : Fin 3, w j * Real.exp (-‖x - μ j‖ ^ 2 / 2) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [homoscedasticThreeMixture_one_apply, ← mul_assoc, ← Real.rpow_add h2pi,
    show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
/-- For positive weights $w_i > 0$, `posteriorProb μ w x` lies in `openSimplex3`. -/
theorem posteriorProb_mem_openSimplex3 {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d))
    {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) (x : EuclideanSpace ℝ (Fin d)) :
    posteriorProb μ w x ∈ openSimplex3 := by
  have hZ := sum_weight_exp_pos μ hw x
  refine ⟨fun i ↦ div_pos (mul_pos (hw i) (Real.exp_pos _)) hZ, ?_⟩
  simp_rw [posteriorProb_def, ← Finset.sum_div]; exact div_self hZ.ne'
/-- Smoothness (`ContDiff ℝ ⊤`) of the posterior map `x ↦ posteriorProb μ w x` for $w_i > 0$. -/
theorem contDiff_posteriorProb {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d))
    {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) : ContDiff ℝ ⊤ (posteriorProb μ w) := by
  rw [contDiff_pi]; intro i
  have hnum : ∀ j : Fin 3, ContDiff ℝ ⊤
      (fun x : EuclideanSpace ℝ (Fin d) ↦ w j * Real.exp (-‖x - μ j‖ ^ 2 / 2)) := fun j ↦
    contDiff_const.mul (Real.contDiff_exp.comp
      (((contDiff_id.sub contDiff_const).norm_sq ℝ).neg.div_const 2))
  exact (hnum i).div (ContDiff.sum fun j _ ↦ hnum j) fun x ↦ (sum_weight_exp_pos μ hw x).ne'
/-- Continuity of the posterior map `x ↦ posteriorProb μ w x` for $w_i > 0$. -/
@[fun_prop] theorem continuous_posteriorProb {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d))
    {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) : Continuous (posteriorProb μ w) :=
  (contDiff_posteriorProb μ hw).continuous
/-- Exact Gibbs variational decomposition: for $p \in \mathcal{P}$ and $w_i > 0$,
$\mathcal{E}(x, p) = -\log((2\pi)^{d/2} f(x)) + D_{\mathrm{KL}}(p \Vert p(x))$. -/
theorem jointEnergy_eq_neg_log_add_klDiv3 {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d))
    {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) (x : EuclideanSpace ℝ (Fin d)) {p : Fin 3 → ℝ}
    (hp : p ∈ openSimplex3) :
    jointEnergy μ w x p =
      -Real.log ((2 * Real.pi) ^ ((d : ℝ) / 2) * homoscedasticThreeMixture 1 μ w x) +
        klDiv3 p (posteriorProb μ w x) := by
  set Z := ∑ j : Fin 3, w j * Real.exp (-‖x - μ j‖ ^ 2 / 2)
  have hZ : 0 < Z := sum_weight_exp_pos μ hw x
  have hq : posteriorProb μ w x ∈ openSimplex3 := posteriorProb_mem_openSimplex3 μ hw x
  have hterm : ∀ i : Fin 3, p i * Real.log (p i / posteriorProb μ w x i) =
      p i * Real.log (p i / w i) + (1 / 2) * (p i * ‖x - μ i‖ ^ 2) + p i * Real.log Z := fun i ↦ by
    have hnum : 0 < w i * Real.exp (-‖x - μ i‖ ^ 2 / 2) := mul_pos (hw i) (Real.exp_pos _)
    rw [Real.log_div (hp.1 i).ne' (hq.1 i).ne', posteriorProb_def, Real.log_div hnum.ne' hZ.ne',
      Real.log_mul (hw i).ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_div (hp.1 i).ne' (hw i).ne']; ring
  rw [two_pi_rpow_mul_homoscedasticThreeMixture_one, klDiv3_def,
    Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, hp.2, one_mul, ← klDiv3_def, ← jointEnergy_def]; ring
/-- **Gibbs variational minimum value**: for $w_i > 0$,
$-\log((2\pi)^{d/2} f(x)) = \mathcal{E}(x, p(x))$. -/
theorem neg_log_mul_homoscedasticThreeMixture_one_eq_jointEnergy {d : ℕ}
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (x : EuclideanSpace ℝ (Fin d)) :
    -Real.log ((2 * Real.pi) ^ ((d : ℝ) / 2) * homoscedasticThreeMixture 1 μ w x) =
      jointEnergy μ w x (posteriorProb μ w x) := by
  rw [jointEnergy_eq_neg_log_add_klDiv3 μ hw x (posteriorProb_mem_openSimplex3 μ hw x),
    klDiv3_self, add_zero]
/-- **Gibbs variational inequality**: for $w_i > 0$ and every $p \in \mathcal{P}$,
$-\log((2\pi)^{d/2} f(x)) \le \mathcal{E}(x, p)$. -/
theorem neg_log_mul_homoscedasticThreeMixture_one_le_jointEnergy {d : ℕ}
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (x : EuclideanSpace ℝ (Fin d)) {p : Fin 3 → ℝ} (hp : p ∈ openSimplex3) :
    -Real.log ((2 * Real.pi) ^ ((d : ℝ) / 2) * homoscedasticThreeMixture 1 μ w x) ≤
      jointEnergy μ w x p := by
  rw [jointEnergy_eq_neg_log_add_klDiv3 μ hw x hp]
  linarith [klDiv3_nonneg hp (posteriorProb_mem_openSimplex3 μ hw x)]
/-- **Gibbs variational equality characterization**: for $w_i > 0$ and $p \in \mathcal{P}$,
$\mathcal{E}(x, p) = -\log((2\pi)^{d/2} f(x))$ if and only if $p = p(x)$. -/
theorem jointEnergy_eq_neg_log_mul_homoscedasticThreeMixture_one_iff {d : ℕ}
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (x : EuclideanSpace ℝ (Fin d)) {p : Fin 3 → ℝ} (hp : p ∈ openSimplex3) :
    jointEnergy μ w x p =
      -Real.log ((2 * Real.pi) ^ ((d : ℝ) / 2) * homoscedasticThreeMixture 1 μ w x) ↔
      p = posteriorProb μ w x := by
  rw [jointEnergy_eq_neg_log_add_klDiv3 μ hw x hp]
  have hkl : ∀ a b : ℝ, -a + b = -a ↔ b = 0 := fun a b ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hkl, klDiv3_eq_zero_iff hp (posteriorProb_mem_openSimplex3 μ hw x)]

/-! ### 2. Correspondence of Stationary Points and Local Extrema -/

/-- Constrained stationarity of $G : (\mathrm{Fin}\,3 \to \mathbb{R}) \to \mathbb{R}$ on
`openSimplex3`: $p \in \mathcal{P}$ and $DG(p)[v] = 0$ whenever $\sum_{i=0}^2 v_i = 0$. -/
def IsSimplexStationary (G : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) : Prop :=
  p ∈ openSimplex3 ∧ ∀ v : Fin 3 → ℝ, (∑ i, v i = 0) → fderiv ℝ G p v = 0
theorem isSimplexStationary_def (G : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) :
    IsSimplexStationary G p =
      (p ∈ openSimplex3 ∧ ∀ v : Fin 3 → ℝ, (∑ i, v i = 0) → fderiv ℝ G p v = 0) := rfl
@[grind =] theorem isSimplexStationary_iff {G : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ} :
    IsSimplexStationary G p ↔
      p ∈ openSimplex3 ∧ ∀ v : Fin 3 → ℝ, (∑ i, v i = 0) → fderiv ℝ G p v = 0 := Iff.rfl

private lemma hasDerivAt_mul_log_div {t w₀ : ℝ} (ht : 0 < t) (hw : 0 < w₀) :
    HasDerivAt (fun s : ℝ ↦ s * Real.log (s / w₀)) (Real.log (t / w₀) + 1) t := by
  have hdlog : HasDerivAt (fun s : ℝ ↦ Real.log (s / w₀)) t⁻¹ t :=
    ((Real.hasDerivAt_log ht.ne').sub_const (Real.log w₀)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ Real.log_div hs.ne' hw.ne')
  exact ((hasDerivAt_id t).fun_mul hdlog).congr_deriv (by
    dsimp; rw [one_mul, mul_inv_cancel₀ ht.ne'])
private lemma projCLM_hasFDerivAt (i : Fin 3) (p : Fin 3 → ℝ) :
    HasFDerivAt (fun q : Fin 3 → ℝ ↦ q i)
      (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ) p :=
  (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt
private lemma hasFDerivAt_comp_proj {f : ℝ → ℝ} {f' : ℝ} (i : Fin 3) (p : Fin 3 → ℝ)
    (hf : HasDerivAt f f' (p i)) :
    HasFDerivAt (fun q : Fin 3 → ℝ ↦ f (q i))
      (f' • (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)) p :=
  (hf.hasFDerivAt.comp p (projCLM_hasFDerivAt i p)).congr_fderiv (by ext v; simp [mul_comm])
private lemma differentiableAt_klDiv3 {p : Fin 3 → ℝ} (hp : ∀ i, 0 < p i) (w : Fin 3 → ℝ) :
    DifferentiableAt ℝ (fun q ↦ klDiv3 q w) p := by
  rw [funext fun q ↦ klDiv3_def q w]; refine DifferentiableAt.fun_sum fun i _ ↦ ?_
  rcases eq_or_ne (w i) 0 with hw0 | hw0
  · simp [hw0]
  · have hproj := (projCLM_hasFDerivAt i p).differentiableAt
    have hdlog : HasDerivAt (fun s : ℝ ↦ Real.log (s / w i)) (p i)⁻¹ (p i) :=
      ((Real.hasDerivAt_log (hp i).ne').sub_const (Real.log (w i))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds (hp i)) fun s (hs : 0 < s) ↦
          Real.log_div hs.ne' hw0)
    exact hproj.mul (hasFDerivAt_comp_proj i p hdlog).differentiableAt
private lemma differentiableAt_freeEnergy {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d))
    (w : Fin 3 → ℝ) {p : Fin 3 → ℝ} (hp : ∀ i, 0 < p i) :
    DifferentiableAt ℝ (freeEnergy μ w) p := by
  rw [funext (freeEnergy_def μ w)]
  have h1 : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ ∑ i : Fin 3, q i * ‖μ i‖ ^ 2) p :=
    DifferentiableAt.fun_sum fun i _ ↦
      ((projCLM_hasFDerivAt i p).differentiableAt).mul_const (‖μ i‖ ^ 2)
  have h2 : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ ‖barMu μ q‖ ^ 2) p := by
    rw [show (fun q : Fin 3 → ℝ ↦ ‖barMu μ q‖ ^ 2) = fun q ↦ ‖barMuCLM μ q‖ ^ 2 from
      funext fun q ↦ by rw [barMuCLM_apply]]
    exact (barMuCLM μ).differentiableAt.norm_sq ℝ
  exact (differentiableAt_klDiv3 hp w).add ((h1.sub h2).const_mul (1 / 2))
private lemma differentiableAt_separableFreeEnergy (a w : Fin 3 → ℝ) {p : Fin 3 → ℝ}
    (hp : ∀ i, 0 < p i) : DifferentiableAt ℝ (separableFreeEnergy a w) p := by
  rw [funext (separableFreeEnergy_def a w)]
  rw [show (fun q : Fin 3 → ℝ ↦
      ∑ i : Fin 3, (q i * Real.log (q i / w i) + a i / 2 * q i * (1 - q i))) =
      fun q ↦ klDiv3 q w + ∑ i : Fin 3, a i / 2 * q i * (1 - q i) from
    funext fun q ↦ by rw [klDiv3_def, ← Finset.sum_add_distrib]]
  refine (differentiableAt_klDiv3 hp w).add (DifferentiableAt.fun_sum fun i _ ↦ ?_)
  have hproj := (projCLM_hasFDerivAt i p).differentiableAt
  exact ((differentiableAt_const (a i / 2)).mul hproj).mul ((differentiableAt_const 1).sub hproj)
private lemma hasFDerivAt_separableFreeEnergy {a w p : Fin 3 → ℝ} (hp : ∀ i, 0 < p i)
    (hw : ∀ i, 0 < w i) :
    HasFDerivAt (separableFreeEnergy a w)
      (∑ i : Fin 3, (Real.log (p i / w i) + 1 - a i * p i + a i / 2) •
        (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)) p := by
  rw [funext (separableFreeEnergy_def a w)]; refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  have hq : HasDerivAt (fun s : ℝ ↦ a i / 2 * s - a i / 2 * s ^ 2) (a i / 2 - a i * p i) (p i) :=
    (((hasDerivAt_id (p i)).const_mul (a i / 2)).fun_sub
      (((hasDerivAt_pow 2 (p i))).const_mul (a i / 2))).congr_deriv (by ring)
  have hd : HasDerivAt (fun s : ℝ ↦ s * Real.log (s / w i) + a i / 2 * s * (1 - s))
      (Real.log (p i / w i) + 1 - a i * p i + a i / 2) (p i) :=
    ((hasDerivAt_mul_log_div (hp i) (hw i)).add
      (hq.congr_of_eventuallyEq (.of_forall fun s ↦ by ring))).congr_deriv (by ring)
  exact hasFDerivAt_comp_proj i p hd
private lemma exists_const_iff_forall_sum_mul_eq_zero (u : Fin 3 → ℝ) :
    (∀ v : Fin 3 → ℝ, (∑ i, v i = 0) → ∑ i, u i * v i = 0) ↔ ∃ lam : ℝ, ∀ i, u i = lam := by
  refine ⟨fun h ↦ ⟨u 2, fun i ↦ ?_⟩, fun ⟨lam, hlam⟩ v hv ↦ ?_⟩
  · have h0 := h ![1, 0, -1] (by rw [Fin.sum_univ_three]; norm_num)
    have h1 := h ![0, 1, -1] (by rw [Fin.sum_univ_three]; norm_num)
    rw [Fin.sum_univ_three] at h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0 h1
    fin_cases i <;> dsimp <;> linarith
  · simp_rw [hlam, ← Finset.mul_sum, hv, mul_zero]

/-- **Lagrange multiplier characterization**: for $w_i > 0$, `p` is constrained-stationary for
`separableFreeEnergy a w` on `openSimplex3` iff $p \in \mathcal{P}$ and all three expressions
$\log(p_i / w_i) - a_i p_i + a_i / 2$ equal a common multiplier $\lambda$. -/
theorem isSimplexStationary_separableFreeEnergy_iff {a w p : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) :
    IsSimplexStationary (separableFreeEnergy a w) p ↔
      p ∈ openSimplex3 ∧
        ∃ lam : ℝ, ∀ i : Fin 3, Real.log (p i / w i) - a i * p i + a i / 2 = lam := by
  refine ⟨fun ⟨hp, hstat⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, lam, hlam⟩ ↦ ⟨hp, fun v hv ↦ ?_⟩⟩
  · rw [← exists_const_iff_forall_sum_mul_eq_zero]; intro v hv; have hv0 := hstat v hv
    rw [(hasFDerivAt_separableFreeEnergy hp.1 hw).fderiv] at hv0
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] at hv0
    have hsplit : ∑ i : Fin 3, (Real.log (p i / w i) + 1 - a i * p i + a i / 2) * v i =
        ∑ i : Fin 3, (Real.log (p i / w i) - a i * p i + a i / 2) * v i + ∑ i : Fin 3, v i := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  · rw [(hasFDerivAt_separableFreeEnergy hp.1 hw).fderiv]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hcongr : ∀ i : Fin 3, (Real.log (p i / w i) + 1 - a i * p i + a i / 2) * v i =
        (lam + 1) * v i := fun i ↦ by rw [← hlam i]; ring
    simp_rw [hcongr, ← Finset.mul_sum, hv, mul_zero]

private lemma fderiv_eq_on_tangent_of_eq_on_sum_one {G₁ G₂ : (Fin 3 → ℝ) → ℝ} {p v : Fin 3 → ℝ}
    (hG₁ : DifferentiableAt ℝ G₁ p) (hG₂ : DifferentiableAt ℝ G₂ p)
    (heq : ∀ q : Fin 3 → ℝ, (∑ i, q i = 1) → G₁ q = G₂ q)
    (hp : ∑ i, p i = 1) (hv : ∑ i, v i = 0) : fderiv ℝ G₁ p v = fderiv ℝ G₂ p v := by
  have hp0 : p + (0 : ℝ) • v = p := by simp
  have hγ : HasDerivAt (fun t : ℝ ↦ p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hd₁ := (show HasFDerivAt G₁ (fderiv ℝ G₁ p) (p + (0 : ℝ) • v) by
    simpa only [hp0] using hG₁.hasFDerivAt).comp_hasDerivAt 0 hγ
  have hd₂ := (show HasFDerivAt G₂ (fderiv ℝ G₂ p) (p + (0 : ℝ) • v) by
    simpa only [hp0] using hG₂.hasFDerivAt).comp_hasDerivAt 0 hγ
  have hfun : (G₁ ∘ fun t : ℝ ↦ p + t • v) = (G₂ ∘ fun t : ℝ ↦ p + t • v) := funext fun t ↦
    heq _ (by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hp, hv])
  exact hd₁.unique (hfun ▸ hd₂)
/-- Constrained stationarity of `freeEnergy μ w` on `openSimplex3` coincides with constrained
stationarity of `separableFreeEnergy (vertexCoeff μ) w`. -/
theorem isSimplexStationary_freeEnergy_iff_separableFreeEnergy {d : ℕ}
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w p : Fin 3 → ℝ) :
    IsSimplexStationary (freeEnergy μ w) p ↔
      IsSimplexStationary (separableFreeEnergy (vertexCoeff μ) w) p := by
  refine ⟨fun ⟨hp, hstat⟩ ↦ ⟨hp, fun v hv ↦ ?_⟩, fun ⟨hp, hstat⟩ ↦ ⟨hp, fun v hv ↦ ?_⟩⟩
  · rw [← fderiv_eq_on_tangent_of_eq_on_sum_one (differentiableAt_freeEnergy μ w hp.1)
      (differentiableAt_separableFreeEnergy (vertexCoeff μ) w hp.1)
      (fun _ hq ↦ freeEnergy_eq_separableFreeEnergy μ w hq) hp.2 hv]; exact hstat v hv
  · rw [fderiv_eq_on_tangent_of_eq_on_sum_one (differentiableAt_freeEnergy μ w hp.1)
      (differentiableAt_separableFreeEnergy (vertexCoeff μ) w hp.1)
      (fun _ hq ↦ freeEnergy_eq_separableFreeEnergy μ w hq) hp.2 hv]; exact hstat v hv

private lemma hasFDerivAt_freeEnergy {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d))
    {w p : Fin 3 → ℝ} (hp : ∀ i, 0 < p i) (hw : ∀ i, 0 < w i) :
    HasFDerivAt (freeEnergy μ w)
      (∑ i : Fin 3,
        (Real.log (p i / w i) + 1 + (1 / 2) * ‖μ i‖ ^ 2 - ⟪barMu μ p, μ i⟫) •
          (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)) p := by
  rw [funext (freeEnergy_def μ w)]
  have hkl : HasFDerivAt (fun q ↦ klDiv3 q w)
      (∑ i : Fin 3, (Real.log (p i / w i) + 1) •
        (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)) p := by
    rw [funext fun q ↦ klDiv3_def q w]
    exact HasFDerivAt.fun_sum fun i _ ↦
      hasFDerivAt_comp_proj i p (hasDerivAt_mul_log_div (hp i) (hw i))
  have hlin : HasFDerivAt (fun q : Fin 3 → ℝ ↦ ∑ i : Fin 3, q i * ‖μ i‖ ^ 2)
      (∑ i : Fin 3, ‖μ i‖ ^ 2 • (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)) p :=
    HasFDerivAt.fun_sum fun i _ ↦ by
      simpa [mul_comm] using (projCLM_hasFDerivAt i p).mul_const (‖μ i‖ ^ 2)
  have hbar : HasFDerivAt (fun q : Fin 3 → ℝ ↦ ‖barMu μ q‖ ^ 2)
      (2 • (innerSL ℝ (barMu μ p)).comp (barMuCLM μ)) p := by
    rw [show (fun q : Fin 3 → ℝ ↦ ‖barMu μ q‖ ^ 2) = fun q ↦ ‖barMuCLM μ q‖ ^ 2 from
      funext fun q ↦ by rw [barMuCLM_apply], ← barMuCLM_apply μ p]
    exact ((barMuCLM μ).hasFDerivAt (x := p)).norm_sq
  refine (hkl.add ((hlin.sub hbar).const_mul (1 / 2))).congr_fderiv ?_; ext v
  simp only [add_apply, smul_apply, sub_apply, sum_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, barMuCLM_apply, barMu_apply, inner_sum,
    real_inner_smul_right, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [mul_sub, Finset.mul_sum, ← mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
/-- **Mean-shift fixed-point characterization**: for $w_i > 0$, `p` is constrained-stationary for
`freeEnergy μ w` on `openSimplex3` if and only if $p \in \mathcal{P}$ and
$\mathrm{posteriorProb}\,\mu\,w\,(\bar{\mu}(p)) = p$. -/
theorem isSimplexStationary_freeEnergy_iff {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d))
    {w p : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) :
    IsSimplexStationary (freeEnergy μ w) p ↔
      p ∈ openSimplex3 ∧ posteriorProb μ w (barMu μ p) = p := by
  refine ⟨fun ⟨hp, hstat⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hfp⟩ ↦ ⟨hp, fun v hv ↦ ?_⟩⟩
  · have hsum0 : ∀ v : Fin 3 → ℝ, (∑ i, v i = 0) →
        ∑ i, (Real.log (p i / w i) + (1 / 2) * ‖μ i‖ ^ 2 - ⟪barMu μ p, μ i⟫) * v i = 0 := by
      intro v hv; have hv0 := hstat v hv
      rw [(hasFDerivAt_freeEnergy μ hp.1 hw).fderiv] at hv0
      simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] at hv0
      have hsplit : ∑ i : Fin 3,
          (Real.log (p i / w i) + 1 + (1 / 2) * ‖μ i‖ ^ 2 - ⟪barMu μ p, μ i⟫) * v i =
          ∑ i : Fin 3, (Real.log (p i / w i) + (1 / 2) * ‖μ i‖ ^ 2 - ⟪barMu μ p, μ i⟫) * v i +
            ∑ i : Fin 3, v i := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    obtain ⟨c, hc⟩ := (exists_const_iff_forall_sum_mul_eq_zero _).mp hsum0
    set x := barMu μ p; let C : ℝ := c + (1 / 2) * ‖x‖ ^ 2
    have hlog : ∀ i : Fin 3, Real.log (p i / w i) = -‖x - μ i‖ ^ 2 / 2 + C := fun i ↦ by
      have hi := hc i; have hnsq := norm_sub_pow_two_real x (μ i); dsimp only [C]; linarith
    have hp_eq : ∀ i : Fin 3, p i = w i * Real.exp (-‖x - μ i‖ ^ 2 / 2) * Real.exp C := fun i ↦ by
      have hexp := congrArg Real.exp (hlog i)
      rw [Real.exp_log (div_pos (hp.1 i) (hw i)), Real.exp_add, div_eq_iff (hw i).ne'] at hexp
      linarith
    have hZ : (∑ j : Fin 3, w j * Real.exp (-‖x - μ j‖ ^ 2 / 2)) * Real.exp C = 1 := by
      rw [Finset.sum_mul, ← Finset.sum_congr rfl fun j _ ↦ hp_eq j, hp.2]
    ext i; rw [posteriorProb_def, div_eq_iff (sum_weight_exp_pos μ hw x).ne', hp_eq i]
    linear_combination -(w i * Real.exp (-‖x - μ i‖ ^ 2 / 2)) * hZ
  · rw [(hasFDerivAt_freeEnergy μ hp.1 hw).fderiv]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    set x := barMu μ p; set Z := ∑ j : Fin 3, w j * Real.exp (-‖x - μ j‖ ^ 2 / 2)
    have hZ : 0 < Z := sum_weight_exp_pos μ hw x
    have hterm : ∀ i : Fin 3,
        Real.log (p i / w i) + 1 + (1 / 2) * ‖μ i‖ ^ 2 - ⟪x, μ i⟫ =
          1 - Real.log Z - (1 / 2) * ‖x‖ ^ 2 := fun i ↦ by
      have hpi : p i = w i * Real.exp (-‖x - μ i‖ ^ 2 / 2) / Z := by rw [← hfp, posteriorProb_def]
      have hpdiv : p i / w i = Real.exp (-‖x - μ i‖ ^ 2 / 2) / Z := by
        rw [hpi]; field_simp [(hw i).ne', hZ.ne']
      rw [hpdiv, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
      linarith [norm_sub_pow_two_real x (μ i)]
    simp_rw [show ∀ i : Fin 3,
        (Real.log (p i / w i) + 1 + (1 / 2) * ‖μ i‖ ^ 2 - ⟪x, μ i⟫) * v i =
          (1 - Real.log Z - (1 / 2) * ‖x‖ ^ 2) * v i from fun i ↦ by rw [hterm i],
      ← Finset.mul_sum, hv, mul_zero]

private lemma hasFDerivAt_homoscedasticThreeMixture_one {d : ℕ}
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (homoscedasticThreeMixture 1 μ w)
      (homoscedasticThreeMixture 1 μ w x • innerSL ℝ (barMu μ (posteriorProb μ w x) - x)) x := by
  have hf1 := homoscedasticThreeMixture_one_apply μ w x
  rw [funext (homoscedasticThreeMixture_one_apply μ w)]
  have hsum : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin 3, w i * Real.exp (-‖y - μ i‖ ^ 2 / 2))
      (∑ i : Fin 3, (w i * Real.exp (-‖x - μ i‖ ^ 2 / 2)) • (-innerSL ℝ (x - μ i))) x := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hnsq := ((hasFDerivAt_id x).sub_const (μ i)).norm_sq
    have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ -‖y - μ i‖ ^ 2 / 2)
        (-innerSL ℝ (x - μ i)) x := by
      refine ((hnsq.const_mul (-1 / 2 : ℝ)).congr_of_eventuallyEq
        (.of_forall fun y ↦ by dsimp; ring)).congr_fderiv ?_
      ext v; simp [nsmul_eq_mul]; ring
    refine (((Real.hasDerivAt_exp (-‖x - μ i‖ ^ 2 / 2)).hasFDerivAt.comp x harg).const_mul
      (w i)).congr_fderiv ?_
    ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, neg_apply, innerSL_apply_apply,
      smul_eq_mul, ContinuousLinearMap.toSpanSingleton_apply]; ring
  refine (hsum.const_mul ((2 * Real.pi) ^ (-(d : ℝ) / 2))).congr_fderiv ?_; ext v
  let Z : ℝ := ∑ j : Fin 3, w j * Real.exp (-‖x - μ j‖ ^ 2 / 2)
  have hZ : Z ≠ 0 := (sum_weight_exp_pos μ hw x).ne'
  have hterm : ∀ i : Fin 3, w i * Real.exp (-‖x - μ i‖ ^ 2 / 2) * -⟪x - μ i, v⟫ =
      Z * (posteriorProb μ w x i * ⟪μ i, v⟫ - posteriorProb μ w x i * ⟪x, v⟫) := fun i ↦ by
    have hwi : w i * Real.exp (-‖x - μ i‖ ^ 2 / 2) = Z * posteriorProb μ w x i := by
      rw [posteriorProb_def]; exact (mul_div_cancel₀ _ hZ).symm
    rw [hwi, inner_sub_left]; ring
  have hlhs : ∑ i : Fin 3, w i * Real.exp (-‖x - μ i‖ ^ 2 / 2) * -⟪x - μ i, v⟫ =
      Z * ⟪barMu μ (posteriorProb μ w x) - x, v⟫ := by
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum, Finset.sum_sub_distrib,
      barMu_apply, inner_sub_left, sum_inner]
    simp_rw [real_inner_smul_left]
    rw [← Finset.sum_mul, (posteriorProb_mem_openSimplex3 μ hw x).2, one_mul]
  change (2 * Real.pi) ^ (-(d : ℝ) / 2) *
      ∑ i : Fin 3, w i * Real.exp (-‖x - μ i‖ ^ 2 / 2) * -⟪x - μ i, v⟫ =
    ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Z) * ⟪barMu μ (posteriorProb μ w x) - x, v⟫
  rw [hlhs]; ring
/-- **Gaussian mean-shift fixed-point equation**: for $w_i > 0$, $x$ is a critical point of
`homoscedasticThreeMixture 1 μ w` if and only if $\bar{\mu}(p(x)) = x$. -/
theorem fderiv_homoscedasticThreeMixture_one_eq_zero_iff {d : ℕ}
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (homoscedasticThreeMixture 1 μ w) x = 0 ↔
      barMu μ (posteriorProb μ w x) = x := by
  rw [(hasFDerivAt_homoscedasticThreeMixture_one μ hw x).fderiv, smul_eq_zero,
    or_iff_right (homoscedasticThreeMixture_pos Matrix.PosDef.one μ hw x).ne']
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, sub_self, map_zero]⟩
  have hv := DFunLike.congr_fun h (barMu μ (posteriorProb μ w x) - x)
  simp only [innerSL_apply_apply, zero_apply, real_inner_self_eq_norm_sq] at hv
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hv))

/-- **Stationary-point bijection**: `p ↦ barMu μ p` and `x ↦ posteriorProb μ w x` establish a
bijection between constrained stationary points of `freeEnergy μ w` on `openSimplex3` and critical
points of `homoscedasticThreeMixture 1 μ w` on $\mathbb{R}^d$. -/
noncomputable def stationaryFreeEnergyEquiv {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d))
    {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) :
    { p // IsSimplexStationary (freeEnergy μ w) p } ≃
      { x // fderiv ℝ (homoscedasticThreeMixture 1 μ w) x = 0 } where
  toFun p := ⟨barMu μ p.1, (fderiv_homoscedasticThreeMixture_one_eq_zero_iff μ hw _).mpr <| by
    rw [((isSimplexStationary_freeEnergy_iff μ hw).mp p.2).2]⟩
  invFun x := ⟨posteriorProb μ w x.1, (isSimplexStationary_freeEnergy_iff μ hw).mpr
    ⟨posteriorProb_mem_openSimplex3 μ hw x.1, by
      rw [(fderiv_homoscedasticThreeMixture_one_eq_zero_iff μ hw x.1).mp x.2]⟩⟩
  left_inv p := Subtype.ext (((isSimplexStationary_freeEnergy_iff μ hw).mp p.2).2)
  right_inv x := Subtype.ext ((fderiv_homoscedasticThreeMixture_one_eq_zero_iff μ hw x.1).mp x.2)
@[simp] theorem stationaryFreeEnergyEquiv_apply {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d))
    {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) (p : { p // IsSimplexStationary (freeEnergy μ w) p }) :
    (stationaryFreeEnergyEquiv μ hw p : EuclideanSpace ℝ (Fin d)) = barMu μ p.1 := rfl
@[simp] theorem stationaryFreeEnergyEquiv_symm_apply {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d))
    {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (x : { x // fderiv ℝ (homoscedasticThreeMixture 1 μ w) x = 0 }) :
    ((stationaryFreeEnergyEquiv μ hw).symm x : Fin 3 → ℝ) = posteriorProb μ w x.1 := rfl

/-- Every local minimum of a differentiable functional $G$ on `openSimplex3` is
constrained-stationary. -/
theorem isSimplexStationary_of_isLocalMinOn {G : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ}
    (hmin : IsLocalMinOn G openSimplex3 p) (hp : p ∈ openSimplex3) (hG : DifferentiableAt ℝ G p) :
    IsSimplexStationary G p := by
  refine ⟨hp, fun v hv ↦ ?_⟩
  let γ : ℝ → Fin 3 → ℝ := fun t ↦ p + t • v
  have hγ0 : γ 0 = p := by simp [γ]
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_mem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ openSimplex3 := by
    have hpos : ∀ i : Fin 3, ∀ᶠ t in 𝓝 (0 : ℝ), 0 < γ t i := fun i ↦
      ((continuous_apply i).comp hγ_cont).continuousAt.eventually_mem
        (Ioi_mem_nhds (by simpa [γ] using hp.1 i))
    filter_upwards [Filter.eventually_all.mpr hpos] with t ht
    exact ⟨ht, by simp [γ, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hv]⟩
  have hloc : IsLocalMin (G ∘ γ) 0 := by
    have hev := (tendsto_nhdsWithin_iff.mpr ⟨hγ0 ▸ hγ_cont.tendsto 0, hγ_mem⟩).eventually hmin
    simpa only [IsLocalMin, IsMinFilter, Function.comp_apply, hγ0] using hev
  have hγ_der : HasDerivAt γ v 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hG' : HasFDerivAt G (fderiv ℝ G p) (γ 0) := by simpa only [hγ0] using hG.hasFDerivAt
  have hcomp : HasDerivAt (G ∘ γ) (fderiv ℝ G p v) 0 := hG'.comp_hasDerivAt 0 hγ_der
  rw [← hcomp.deriv]; exact hloc.deriv_eq_zero
/-- Every local minimum of `freeEnergy μ w` on `openSimplex3` satisfies `IsSimplexStationary`. -/
theorem isSimplexStationary_freeEnergy_of_isLocalMinOn {d : ℕ}
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ) {p : Fin 3 → ℝ}
    (hp : p ∈ openSimplex3) (hmin : IsLocalMinOn (freeEnergy μ w) openSimplex3 p) :
    IsSimplexStationary (freeEnergy μ w) p :=
  isSimplexStationary_of_isLocalMinOn hmin hp (differentiableAt_freeEnergy μ w hp.1)
/-- Every mode of `homoscedasticThreeMixture S μ w` has vanishing Fréchet derivative. -/
theorem fderiv_homoscedasticThreeMixture_eq_zero_of_mem_modes {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w : Fin 3 → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ modes (homoscedasticThreeMixture S μ w)) :
    fderiv ℝ (homoscedasticThreeMixture S μ w) x = 0 :=
  (mem_modes_iff.mp hx).fderiv_eq_zero

private lemma homoscedasticThreeMixture_one_le_iff_neg_log {d : ℕ}
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (x y : EuclideanSpace ℝ (Fin d)) :
    homoscedasticThreeMixture 1 μ w y ≤ homoscedasticThreeMixture 1 μ w x ↔
      -Real.log ((2 * Real.pi) ^ ((d : ℝ) / 2) * homoscedasticThreeMixture 1 μ w x) ≤
        -Real.log ((2 * Real.pi) ^ ((d : ℝ) / 2) * homoscedasticThreeMixture 1 μ w y) := by
  have hc : 0 < (2 * Real.pi) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  rw [neg_le_neg_iff, Real.log_le_log_iff
    (mul_pos hc (homoscedasticThreeMixture_pos Matrix.PosDef.one μ hw y))
    (mul_pos hc (homoscedasticThreeMixture_pos Matrix.PosDef.one μ hw x)),
    mul_le_mul_iff_right₀ hc]
private lemma homoscedasticThreeMixture_one_lt_iff_neg_log {d : ℕ}
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (x y : EuclideanSpace ℝ (Fin d)) :
    homoscedasticThreeMixture 1 μ w y < homoscedasticThreeMixture 1 μ w x ↔
      -Real.log ((2 * Real.pi) ^ ((d : ℝ) / 2) * homoscedasticThreeMixture 1 μ w x) <
        -Real.log ((2 * Real.pi) ^ ((d : ℝ) / 2) * homoscedasticThreeMixture 1 μ w y) := by
  have hc : 0 < (2 * Real.pi) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  rw [neg_lt_neg_iff, Real.log_lt_log_iff
    (mul_pos hc (homoscedasticThreeMixture_pos Matrix.PosDef.one μ hw y))
    (mul_pos hc (homoscedasticThreeMixture_pos Matrix.PosDef.one μ hw x)),
    mul_lt_mul_iff_right₀ hc]

/-- **Degeneracy-free correspondence of local extrema**: at any constrained-stationary point `p`
of `freeEnergy μ w` ($w_i > 0$), `p` is a local minimum on `openSimplex3` if and only if
`barMu μ p` is a local maximum of `homoscedasticThreeMixture 1 μ w`. -/
theorem isLocalMinOn_freeEnergy_openSimplex3_iff_isLocalMax {d : ℕ}
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) {w p : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (hp : IsSimplexStationary (freeEnergy μ w) p) :
    IsLocalMinOn (freeEnergy μ w) openSimplex3 p ↔
      IsLocalMax (homoscedasticThreeMixture 1 μ w) (barMu μ p) := by
  obtain ⟨hpmem, hfp⟩ := (isSimplexStationary_freeEnergy_iff μ hw).mp hp
  set x := barMu μ p
  have hval : -Real.log ((2 * Real.pi) ^ ((d : ℝ) / 2) * homoscedasticThreeMixture 1 μ w x) =
      freeEnergy μ w p := by
    rw [neg_log_mul_homoscedasticThreeMixture_one_eq_jointEnergy μ hw x, hfp,
      jointEnergy_eq_freeEnergy_add μ w x hpmem.2, sub_self, norm_zero]; ring
  refine ⟨fun hmin ↦ ?_, fun hmax ↦ ?_⟩
  · have hpt : Tendsto (posteriorProb μ w) (𝓝 x) (𝓝[openSimplex3] p) :=
      tendsto_nhdsWithin_iff.mpr ⟨hfp ▸ (continuous_posteriorProb μ hw).tendsto x,
        .of_forall (posteriorProb_mem_openSimplex3 μ hw)⟩
    filter_upwards [hpt.eventually hmin] with y hy
    rw [homoscedasticThreeMixture_one_le_iff_neg_log μ hw x y, hval,
      neg_log_mul_homoscedasticThreeMixture_one_eq_jointEnergy μ hw y,
      jointEnergy_eq_freeEnergy_add μ w y (posteriorProb_mem_openSimplex3 μ hw y).2]
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖y - barMu μ (posteriorProb μ w y)‖ ^ 2 := by positivity
    linarith
  · have hbt : Tendsto (barMu μ) (𝓝[openSimplex3] p) (𝓝 x) :=
      ((continuous_barMu μ).tendsto p).mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hbt.eventually hmax] with q hq hmaxq
    rw [homoscedasticThreeMixture_one_le_iff_neg_log μ hw x (barMu μ q), hval] at hmaxq
    have hje : jointEnergy μ w (barMu μ q) q = freeEnergy μ w q := by
      rw [jointEnergy_eq_freeEnergy_add μ w (barMu μ q) hq.2, sub_self, norm_zero]; ring
    linarith [neg_log_mul_homoscedasticThreeMixture_one_le_jointEnergy μ hw (barMu μ q) hq]

/-- **Strict local-extrema correspondence**: at any constrained-stationary point `p` of
`freeEnergy μ w` ($w_i > 0$), `p` is a strict local minimum on `openSimplex3` iff `barMu μ p` is a
strict local maximum of `homoscedasticThreeMixture 1 μ w`. -/
theorem eventually_freeEnergy_lt_iff_eventually_homoscedasticThreeMixture_lt {d : ℕ}
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) {w p : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (hp : IsSimplexStationary (freeEnergy μ w) p) :
    (∀ᶠ q in 𝓝[openSimplex3 \ {p}] p, freeEnergy μ w p < freeEnergy μ w q) ↔
      ∀ᶠ y in 𝓝[≠] (barMu μ p),
        homoscedasticThreeMixture 1 μ w y < homoscedasticThreeMixture 1 μ w (barMu μ p) := by
  obtain ⟨hpmem, hfp⟩ := (isSimplexStationary_freeEnergy_iff μ hw).mp hp
  set x := barMu μ p
  have hval : -Real.log ((2 * Real.pi) ^ ((d : ℝ) / 2) * homoscedasticThreeMixture 1 μ w x) =
      freeEnergy μ w p := by
    rw [neg_log_mul_homoscedasticThreeMixture_one_eq_jointEnergy μ hw x, hfp,
      jointEnergy_eq_freeEnergy_add μ w x hpmem.2, sub_self, norm_zero]; ring
  refine ⟨fun hstrict ↦ ?_, fun hstrict ↦ ?_⟩
  · rw [eventually_nhdsWithin_iff] at hstrict ⊢
    filter_upwards [(hfp ▸ (continuous_posteriorProb μ hw).tendsto x).eventually hstrict]
      with y hy hyx
    rw [homoscedasticThreeMixture_one_lt_iff_neg_log μ hw x y, hval,
      neg_log_mul_homoscedasticThreeMixture_one_eq_jointEnergy μ hw y,
      jointEnergy_eq_freeEnergy_add μ w y (posteriorProb_mem_openSimplex3 μ hw y).2]
    by_cases hqp : posteriorProb μ w y = p
    · rw [hqp]
      linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (sq_pos_of_pos (norm_sub_pos_iff.mpr hyx))]
    · have hnn : 0 ≤ (1 / 2 : ℝ) * ‖y - barMu μ (posteriorProb μ w y)‖ ^ 2 := by positivity
      linarith [hy ⟨posteriorProb_mem_openSimplex3 μ hw y, hqp⟩]
  · rw [eventually_nhdsWithin_iff] at hstrict ⊢
    filter_upwards [((continuous_barMu μ).tendsto p).eventually hstrict] with q hq ⟨hqmem, hqp⟩
    have hje : jointEnergy μ w (barMu μ q) q = freeEnergy μ w q := by
      rw [jointEnergy_eq_freeEnergy_add μ w (barMu μ q) hqmem.2, sub_self, norm_zero]; ring
    by_cases hyx : barMu μ q = x
    · rw [hyx] at hje
      have hne : jointEnergy μ w x q ≠
          -Real.log ((2 * Real.pi) ^ ((d : ℝ) / 2) * homoscedasticThreeMixture 1 μ w x) :=
        mt (jointEnergy_eq_neg_log_mul_homoscedasticThreeMixture_one_iff μ hw x hqmem).mp
          (by rwa [hfp])
      linarith [lt_of_le_of_ne
        (neg_log_mul_homoscedasticThreeMixture_one_le_jointEnergy μ hw x hqmem) hne.symm]
    · have hlt := (homoscedasticThreeMixture_one_lt_iff_neg_log μ hw x (barMu μ q)).mp (hq hyx)
      linarith [neg_log_mul_homoscedasticThreeMixture_one_le_jointEnergy μ hw (barMu μ q) hqmem]

/-- Local minimality of `freeEnergy μ w` on `openSimplex3` coincides with local minimality of
`separableFreeEnergy (vertexCoeff μ) w` on `openSimplex3`. -/
theorem isLocalMinOn_freeEnergy_openSimplex3_iff_separableFreeEnergy {d : ℕ}
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) (w p : Fin 3 → ℝ) :
    IsLocalMinOn (freeEnergy μ w) openSimplex3 p ↔
      IsLocalMinOn (separableFreeEnergy (vertexCoeff μ) w) openSimplex3 p := by
  simp only [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  by_cases hp : ∑ i, p i = 1
  · refine ⟨fun h ↦ h.mono fun q hq hqmem ↦ ?_, fun h ↦ h.mono fun q hq hqmem ↦ ?_⟩
    · rw [← freeEnergy_eq_separableFreeEnergy μ w hp,
        ← freeEnergy_eq_separableFreeEnergy μ w hqmem.2]; exact hq hqmem
    · rw [freeEnergy_eq_separableFreeEnergy μ w hp,
        freeEnergy_eq_separableFreeEnergy μ w hqmem.2]; exact hq hqmem
  · have hcsum : Continuous (fun q : Fin 3 → ℝ ↦ ∑ i, q i) := by
      rw [funext fun q : Fin 3 → ℝ ↦ Fin.sum_univ_three q]
      exact ((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2)
    have hev : ∀ᶠ q in 𝓝 p, ∑ i, q i ≠ 1 := (hcsum.tendsto p).eventually_ne hp
    exact ⟨fun _ ↦ hev.mono fun q hq hqmem ↦ (hq hqmem.2).elim,
      fun _ ↦ hev.mono fun q hq hqmem ↦ (hq hqmem.2).elim⟩

/-- **Mode bijection**: modes of `homoscedasticThreeMixture 1 μ w` correspond bijectively to local
minima of `freeEnergy μ w` on `openSimplex3` via `x ↦ posteriorProb μ w x` and `p ↦ barMu μ p`. -/
noncomputable def modesFreeEnergyEquiv {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d))
    {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) :
    modes (homoscedasticThreeMixture 1 μ w) ≃
      { p // p ∈ openSimplex3 ∧ IsLocalMinOn (freeEnergy μ w) openSimplex3 p } where
  toFun x := ⟨posteriorProb μ w x.1, posteriorProb_mem_openSimplex3 μ hw x.1, by
    have hbx : barMu μ (posteriorProb μ w x.1) = x.1 :=
      (fderiv_homoscedasticThreeMixture_one_eq_zero_iff μ hw x.1).mp
        (fderiv_homoscedasticThreeMixture_eq_zero_of_mem_modes 1 μ w x.2)
    have hstat := (isSimplexStationary_freeEnergy_iff μ hw).mpr
      ⟨posteriorProb_mem_openSimplex3 μ hw x.1, by rw [hbx]⟩
    exact (isLocalMinOn_freeEnergy_openSimplex3_iff_isLocalMax μ hw hstat).mpr
      (hbx.symm ▸ mem_modes_iff.mp x.2)⟩
  invFun p := ⟨barMu μ p.1, mem_modes_iff.mpr <|
    (isLocalMinOn_freeEnergy_openSimplex3_iff_isLocalMax μ hw
      (isSimplexStationary_freeEnergy_of_isLocalMinOn μ w p.2.1 p.2.2)).mp p.2.2⟩
  left_inv x := Subtype.ext <| (fderiv_homoscedasticThreeMixture_one_eq_zero_iff μ hw x.1).mp
    (fderiv_homoscedasticThreeMixture_eq_zero_of_mem_modes 1 μ w x.2)
  right_inv p := Subtype.ext <| ((isSimplexStationary_freeEnergy_iff μ hw).mp
    (isSimplexStationary_freeEnergy_of_isLocalMinOn μ w p.2.1 p.2.2)).2
@[simp] theorem modesFreeEnergyEquiv_apply {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d))
    {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) (x : modes (homoscedasticThreeMixture 1 μ w)) :
    (modesFreeEnergyEquiv μ hw x : Fin 3 → ℝ) = posteriorProb μ w x.1 := rfl
@[simp] theorem modesFreeEnergyEquiv_symm_apply {d : ℕ} (μ : Fin 3 → EuclideanSpace ℝ (Fin d))
    {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (p : { p // p ∈ openSimplex3 ∧ IsLocalMinOn (freeEnergy μ w) openSimplex3 p }) :
    ((modesFreeEnergyEquiv μ hw).symm p : EuclideanSpace ℝ (Fin d)) = barMu μ p.1 := rfl
/-- Finiteness of `modes (homoscedasticThreeMixture 1 μ w)` is equivalent to finiteness of the set
of local minima of `freeEnergy μ w` on `openSimplex3`. -/
theorem modes_homoscedasticThreeMixture_one_finite_iff_freeEnergy {d : ℕ}
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) :
    (modes (homoscedasticThreeMixture 1 μ w)).Finite ↔
      { p ∈ openSimplex3 | IsLocalMinOn (freeEnergy μ w) openSimplex3 p }.Finite := by
  rw [← Set.finite_coe_iff, ← Set.finite_coe_iff]; exact (modesFreeEnergyEquiv μ hw).finite_iff
/-- Exact equality of `Set.ncard` between `modes (homoscedasticThreeMixture 1 μ w)` and local
minima of `freeEnergy μ w` on `openSimplex3`. -/
theorem ncard_modes_homoscedasticThreeMixture_one_eq_freeEnergy {d : ℕ}
    (μ : Fin 3 → EuclideanSpace ℝ (Fin d)) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) :
    (modes (homoscedasticThreeMixture 1 μ w)).ncard =
      { p ∈ openSimplex3 | IsLocalMinOn (freeEnergy μ w) openSimplex3 p }.ncard := by
  rw [Set.ncard_def, Set.ncard_def]; exact Nat.card_congr (modesFreeEnergyEquiv μ hw)

end Papers.arxiv_2610_15369
