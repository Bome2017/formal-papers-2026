module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmine Noory, "Cusp Bifurcation in
   Conceptual Thermohaline Circulation Model", arXiv:2602.11542 (v2),
   https://arxiv.org/abs/2602.11542. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2602_11542.Defs

import PaperLib.Analysis.Bifurcation.Cusp
import PaperLib.Analysis.Bifurcation.ScalarNormalForm
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2602_11542.DepressedCubic
import Papers.arxiv_2602_11542.Reformulation

/-!
# Symmetric Pitchfork Slice, Bistable Mode Separation, and Physical Model Witnesses

Formalizes the cusp symmetry slice $P = P_{\mathrm{sym}}(\theta)$, the supercritical pitchfork
bifurcation at $\theta_{\mathrm{cusp}} = \sqrt{3/\beta}$ and its global classification, strict
mode separation in the bistable pleat (Figure 6), and joint non-vacuity witnesses for physical
scalings and global fast-slow $\mathcal{O}(\alpha^{-1})$ convergence in Jasmine Noory,
*Cusp Bifurcation in Conceptual Thermohaline Circulation Model* (`arXiv:2602.11542v2`), verified
under standard Lean axioms.

Main declarations: `symmetricFoldFlux` (`_def`, `_apply`, `_neg`, `_eq_midpoint`, `_cuspTheta`,
`depressedConstCoeff_symmetricFoldFlux`, `depressedSalinityField_symmetricFoldFlux`),
`depressedSalinityField_symmetricFoldFlux_pitchfork`, `symmetricFoldFlux_global_pitchfork`,
`bistable_stable_roots_sign_separation`, `stommelCessi_scaling_physical_witness`, and
`exists_fastSlow_salinity_convergence_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_11542

open Filter Set
open scoped Topology

/-! ### Cusp symmetry slice and supercritical pitchfork bifurcation -/

/-- Symmetry-slice freshwater flux
$P_{\mathrm{sym}}(\theta) = \frac{2\theta}{3\lambda} + \frac{2\beta\theta^3}{27\lambda}$ bisecting
the fold curves $P_-(\theta)$ and $P_+(\theta)$ so that
$h(\theta, P_{\mathrm{sym}}(\theta)) = 0$. -/
def symmetricFoldFlux (β lam θ : ℝ) : ℝ :=
  2 * θ / (3 * lam) + 2 * β * θ ^ 3 / (27 * lam)

lemma symmetricFoldFlux_def (β lam θ : ℝ) :
    symmetricFoldFlux β lam θ = 2 * θ / (3 * lam) + 2 * β * θ ^ 3 / (27 * lam) := by rfl

@[simp, grind =]
lemma symmetricFoldFlux_apply (β lam θ : ℝ) :
    symmetricFoldFlux β lam θ = 2 * θ / (3 * lam) + 2 * β * θ ^ 3 / (27 * lam) := by rfl

/-- Odd symmetry $P_{\mathrm{sym}}(-\theta) = -P_{\mathrm{sym}}(\theta)$ of `symmetricFoldFlux`. -/
lemma symmetricFoldFlux_neg (β lam θ : ℝ) :
    symmetricFoldFlux β lam (-θ) = -symmetricFoldFlux β lam θ := by
  simp only [symmetricFoldFlux_apply]; ring

/-- Along the bifurcation pleat, `symmetricFoldFlux` is the exact midpoint between
`lowerFoldFlux` and `upperFoldFlux`. -/
lemma symmetricFoldFlux_eq_midpoint (β lam θ : ℝ) :
    symmetricFoldFlux β lam θ = (lowerFoldFlux β lam θ + upperFoldFlux β lam θ) / 2 := by
  simp only [symmetricFoldFlux_apply, lowerFoldFlux_apply, upperFoldFlux_apply]; ring

/-- Evaluation of `symmetricFoldFlux` at $\theta_{\mathrm{cusp}}$ yields `cuspFlux` when
$\beta > 0$ and $\lambda \neq 0$. -/
lemma symmetricFoldFlux_cuspTheta {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0) :
    symmetricFoldFlux β lam (cuspTheta β) = cuspFlux β lam :=
  (cuspFlux_eq_sum hβ hlam).symm

/-- Along $P = \mathrm{symmetricFoldFlux}(\beta, \lambda, \theta)$, the depressed constant
coefficient $h(\theta, P)$ vanishes identically. -/
lemma depressedConstCoeff_symmetricFoldFlux (β lam θ : ℝ) :
    depressedConstCoeff β lam θ (symmetricFoldFlux β lam θ) = 0 := by
  simp only [depressedConstCoeff_apply, symmetricFoldFlux_apply]; ring

/-- Along $P = \mathrm{symmetricFoldFlux}(\beta, \lambda, \theta)$, `depressedSalinityField`
reduces to the pure odd cubic $\dot s = r(\theta) s - \beta \lambda^2 s^3$. -/
lemma depressedSalinityField_symmetricFoldFlux (β lam θ s : ℝ) :
    depressedSalinityField β lam θ (symmetricFoldFlux β lam θ) s =
      depressedLinearCoeff β θ * s - β * lam ^ 2 * s ^ 3 := by
  rw [depressedSalinityField_apply, depressedConstCoeff_symmetricFoldFlux, zero_add]

/-- **Supercritical pitchfork bifurcation along the cusp symmetry slice:** for $\beta > 0$ and
$\lambda \neq 0$, restricting `depressedSalinityField` to $P = \mathrm{symmetricFoldFlux}(\beta,
\lambda, \theta)$ undergoes a supercritical pitchfork bifurcation at $\theta_c = \sqrt{3 / \beta}$
with branch curvature $3 \lambda^2 / \theta_c > 0$. -/
theorem depressedSalinityField_symmetricFoldFlux_pitchfork {β lam : ℝ} (hβ : 0 < β)
    (hlam : lam ≠ 0) :
    let f : ℝ × ℝ → ℝ := fun q ↦ depressedSalinityField β lam q.1 (symmetricFoldFlux β lam q.1) q.2
    let θc : ℝ := cuspTheta β
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ θCurve : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) θCurve (Ioo (-ε) ε) ∧ θCurve 0 = θc ∧
        deriv θCurve 0 = 0 ∧ deriv (deriv θCurve) 0 = 3 * lam ^ 2 / θc ∧
        0 < deriv (deriv θCurve) 0 ∧
        (∀ s ∈ Ioo (-ε) ε, s ≠ 0 → θc < θCurve s) ∧
        (∀ θ ∈ Ioc (θc - η) θc, {s ∈ Ioo (-ε) ε | f (θ, s) = 0} = {0}) ∧
        (∃ η₀ ∈ Ioo 0 η, ∀ θ ∈ Ioo θc (θc + η₀),
          ∃ s₁ ∈ Ioo (-ε) 0, ∃ s₂ ∈ Ioo 0 ε,
            s₁ = -s₂ ∧ {s ∈ Ioo (-ε) ε | f (θ, s) = 0} = {0, s₁, s₂}) := by
  intro f θc
  have hf_eq : f = fun q : ℝ × ℝ ↦ (β * q.1 ^ 2 / 3 - 1) * q.2 - β * lam ^ 2 * q.2 ^ 3 := by
    ext q; dsimp only [f]; rw [depressedSalinityField_symmetricFoldFlux, depressedLinearCoeff_apply]
  have hf_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) + 1 : ℕ∞) f univ := by rw [hf_eq]; fun_prop
  have hf0 : ∀ θ, (θ, (0 : ℝ)) ∈ univ → f (θ, 0) = 0 := fun θ _ ↦ by
    dsimp only [f]; rw [depressedSalinityField_symmetricFoldFlux]; ring
  have hd1 : ∀ θ s, deriv (fun u ↦ f (θ, u)) s =
      depressedLinearCoeff β θ - 3 * β * lam ^ 2 * s ^ 2 := fun θ s ↦
    deriv_depressedSalinityField β lam θ (symmetricFoldFlux β lam θ) s
  have hdu0 : deriv (fun u ↦ f (θc, u)) 0 = 0 := by
    rw [hd1, depressedLinearCoeff_cuspTheta hβ]; ring
  have htrans_val : deriv (fun θ ↦ deriv (fun u ↦ f (θ, u)) 0) θc = 2 / 3 * β * θc := by
    have hfun : (fun θ ↦ deriv (fun u ↦ f (θ, u)) 0) = fun θ ↦ β * θ ^ 2 / 3 - 1 := by
      ext θ; rw [hd1, depressedLinearCoeff_apply]; ring
    rw [hfun]
    exact (((((hasDerivAt_pow 2 θc).const_mul β).div_const 3).sub_const 1).congr_deriv
      (by ring)).deriv
  have hθc_pos : 0 < θc := by
    dsimp only [θc]; rw [cuspTheta_def]; exact Real.sqrt_pos.mpr (by positivity)
  have htrans : deriv (fun θ ↦ deriv (fun u ↦ f (θ, u)) 0) θc ≠ 0 := by
    rw [htrans_val]; exact mul_ne_zero (mul_ne_zero (by norm_num) hβ.ne') hθc_pos.ne'
  have huu0 : deriv (deriv (fun u ↦ f (θc, u))) 0 = 0 := by
    change deriv (deriv (depressedSalinityField β lam θc (symmetricFoldFlux β lam θc))) 0 = 0
    rw [deriv_deriv_depressedSalinityField]; ring
  have hd3_val : iteratedDeriv 3 (fun u ↦ f (θc, u)) 0 = -6 * β * lam ^ 2 := by
    have hfun2 : deriv (deriv (fun u ↦ f (θc, u))) = fun s : ℝ ↦ -6 * β * lam ^ 2 * s := by
      ext s; exact deriv_deriv_depressedSalinityField β lam θc (symmetricFoldFlux β lam θc) s
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hfun2]
    exact (((hasDerivAt_id (0 : ℝ)).const_mul (-6 * β * lam ^ 2)).congr_deriv (by ring)).deriv
  have hcurv_eq : -iteratedDeriv 3 (fun u ↦ f (θc, u)) 0 /
      (3 * deriv (fun θ ↦ deriv (fun u ↦ f (θ, u)) 0) θc) = 3 * lam ^ 2 / θc := by
    rw [hd3_val, htrans_val]; field_simp; ring
  have hpitch : 0 < -iteratedDeriv 3 (fun u ↦ f (θc, u)) 0 /
      (3 * deriv (fun θ ↦ deriv (fun u ↦ f (θ, u)) 0) θc) := by rw [hcurv_eq]; positivity
  obtain ⟨ε, hε, η, hη, -, θCurve, hθC, hθC0, hdθ1, hdθ2, hdθ2_pos, hgt, hleft,
      ⟨η₀, hη₀, hright⟩⟩ :=
    Bifurcation.exists_pitchfork_supercritical isOpen_univ (mem_univ (θc, (0 : ℝ))) le_top
      hf_smooth hf0 hdu0 htrans huu0 hpitch
  rw [hcurv_eq] at hdθ2
  refine ⟨ε, hε, η, hη, θCurve, hθC, hθC0, hdθ1, hdθ2, hdθ2_pos, hgt, hleft,
    ⟨η₀, hη₀, fun θ hθ ↦ ?_⟩⟩
  obtain ⟨s₁, hs₁, s₂, hs₂, hroots⟩ := hright θ hθ
  have hodd : ∀ s ∈ Ioo (-ε) ε, f (θ, -s) = -f (θ, s) := fun s _ ↦ by
    dsimp only [f]
    rw [depressedSalinityField_symmetricFoldFlux, depressedSalinityField_symmetricFoldFlux]; ring
  exact ⟨s₁, hs₁, s₂, hs₂, Bifurcation.pitchfork_roots_neg_eq_of_odd hodd hroots, hroots⟩

/-- **Global pitchfork classification along `P = symmetricFoldFlux β lam θ`:** for $\beta > 0$
and $\lambda \neq 0$,
- for $|\theta| \le \theta_{\mathrm{cusp}}$, the unique equilibrium is $s = 0$
  ($\Delta S = \frac{2\theta}{3\lambda}$), linearly stable when $|\theta| < \theta_{\mathrm{cusp}}$;
- for $|\theta| > \theta_{\mathrm{cusp}}$ (in particular $\theta > \theta_{\mathrm{cusp}}$),
  with $s_0 = \sqrt{r(\theta) / (\beta \lambda^2)} > 0$, the equilibrium set is $\{-s_0, 0, s_0\}$
  with linearly stable outer modes $\pm s_0$ and unstable center $0$. -/
theorem symmetricFoldFlux_global_pitchfork {β lam : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0) :
    (∀ θ : ℝ, |θ| ≤ cuspTheta β →
      {s : ℝ | depressedSalinityField β lam θ (symmetricFoldFlux β lam θ) s = 0} = {0} ∧
      {S : ℝ | salinityField β lam θ (symmetricFoldFlux β lam θ) S = 0} = {2 * θ / (3 * lam)} ∧
      (|θ| < cuspTheta β →
        deriv (depressedSalinityField β lam θ (symmetricFoldFlux β lam θ)) 0 < 0)) ∧
    (∀ θ : ℝ, cuspTheta β < |θ| →
      let s₀ : ℝ := Real.sqrt (depressedLinearCoeff β θ / (β * lam ^ 2))
      0 < s₀ ∧
      {s : ℝ | depressedSalinityField β lam θ (symmetricFoldFlux β lam θ) s = 0} = {-s₀, 0, s₀} ∧
      deriv (depressedSalinityField β lam θ (symmetricFoldFlux β lam θ)) (-s₀) < 0 ∧
      0 < deriv (depressedSalinityField β lam θ (symmetricFoldFlux β lam θ)) 0 ∧
      deriv (depressedSalinityField β lam θ (symmetricFoldFlux β lam θ)) s₀ < 0) := by
  have hc : 0 < β * lam ^ 2 := mul_pos hβ (sq_pos_of_ne_zero hlam)
  refine ⟨fun θ hθ ↦ ?_, fun θ hθ ↦ ?_⟩
  · have hr_le : depressedLinearCoeff β θ ≤ 0 := by
      rw [← not_lt, depressedLinearCoeff_pos_iff hβ θ]; exact not_lt.mpr hθ
    have hset_s :
        {s : ℝ | depressedSalinityField β lam θ (symmetricFoldFlux β lam θ) s = 0} = {0} := by
      ext s
      simp only [mem_ofPred_eq, mem_singleton_iff, depressedSalinityField_symmetricFoldFlux]
      refine ⟨fun hs ↦ ?_, by rintro rfl; ring⟩
      have hfac : s * (β * lam ^ 2 * s ^ 2 - depressedLinearCoeff β θ) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with rfl | hpos_fac
      · rfl
      · by_cases hs0 : s = 0
        · exact hs0
        · exfalso; nlinarith [mul_pos hc (sq_pos_of_ne_zero hs0)]
    have hset_S :
        {S : ℝ | salinityField β lam θ (symmetricFoldFlux β lam θ) S = 0} =
          {2 * θ / (3 * lam)} := by
      ext S
      simp only [mem_ofPred_eq, mem_singleton_iff,
        salinityField_eq_zero_iff_depressed hlam β θ (symmetricFoldFlux β lam θ) S]
      have hmem : depressedSalinityField β lam θ (symmetricFoldFlux β lam θ)
          (tschirnhausCoord lam θ S) = 0 ↔ tschirnhausCoord lam θ S = 0 := by
        simpa only [mem_ofPred_eq, mem_singleton_iff] using
          Set.ext_iff.mp hset_s (tschirnhausCoord lam θ S)
      rw [hmem, tschirnhausCoord_apply, sub_eq_zero]
    refine ⟨hset_s, hset_S, fun hlt ↦ ?_⟩
    rw [deriv_depressedSalinityField, show depressedLinearCoeff β θ - 3 * β * lam ^ 2 * 0 ^ 2 =
      depressedLinearCoeff β θ by ring]
    exact (depressedLinearCoeff_lt_zero_iff hβ θ).mpr hlt
  · intro s₀
    have hr : 0 < depressedLinearCoeff β θ := (depressedLinearCoeff_pos_iff hβ θ).mpr hθ
    have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr (div_pos hr hc)
    have hcs₀_sq : β * lam ^ 2 * s₀ ^ 2 = depressedLinearCoeff β θ := by
      rw [Real.sq_sqrt (div_pos hr hc).le]; field_simp
    have hset_s :
        {s : ℝ | depressedSalinityField β lam θ (symmetricFoldFlux β lam θ) s = 0} =
          {-s₀, 0, s₀} := by
      ext s
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff,
        depressedSalinityField_symmetricFoldFlux]
      have hfac : depressedLinearCoeff β θ * s - β * lam ^ 2 * s ^ 3 =
          -(β * lam ^ 2) * s * (s - s₀) * (s + s₀) := by
        calc depressedLinearCoeff β θ * s - β * lam ^ 2 * s ^ 3 =
              (β * lam ^ 2 * s₀ ^ 2) * s - β * lam ^ 2 * s ^ 3 := by rw [hcs₀_sq]
          _ = -(β * lam ^ 2) * s * (s - s₀) * (s + s₀) := by ring
      rw [hfac, mul_eq_zero, mul_eq_zero, mul_eq_zero, neg_eq_zero, or_iff_right hc.ne',
        sub_eq_zero, add_eq_zero_iff_eq_neg]
      tauto
    refine ⟨hs₀_pos, hset_s, ?_, ?_, ?_⟩
    · rw [deriv_depressedSalinityField,
        show depressedLinearCoeff β θ - 3 * β * lam ^ 2 * (-s₀) ^ 2 =
          depressedLinearCoeff β θ - 3 * (β * lam ^ 2 * s₀ ^ 2) by ring, hcs₀_sq]; linarith
    · rw [deriv_depressedSalinityField,
        show depressedLinearCoeff β θ - 3 * β * lam ^ 2 * 0 ^ 2 =
          depressedLinearCoeff β θ by ring]; exact hr
    · rw [deriv_depressedSalinityField,
        show depressedLinearCoeff β θ - 3 * β * lam ^ 2 * s₀ ^ 2 =
          depressedLinearCoeff β θ - 3 * (β * lam ^ 2 * s₀ ^ 2) by ring, hcs₀_sq]; linarith

/-- **Bistable mode separation (Figure 6):** in the bistable regime
$\Delta(\theta, P) > 0$ ($\beta > 0$, $\lambda \neq 0$), one has $r(\theta) > 0$ and the three
ordered equilibria $s_1 < s_2 < s_3$ of `depressedSalinityField` satisfy
$s_1 < -\sqrt{r(\theta)/(3\beta\lambda^2)} < s_2 < \sqrt{r(\theta)/(3\beta\lambda^2)} < s_3$,
so $s_1 < 0 < s_3$ separates the thermally-dominated and salinity-dominated stable modes. -/
theorem bistable_stable_roots_sign_separation {β lam θ P : ℝ} (hβ : 0 < β) (hlam : lam ≠ 0)
    (hΔ : 0 < salinityDiscriminant β lam θ P) :
    let m : ℝ := Real.sqrt (depressedLinearCoeff β θ / (3 * β * lam ^ 2))
    0 < depressedLinearCoeff β θ ∧ 0 < m ∧
      ∃ s₁ s₂ s₃ : ℝ, s₁ < s₂ ∧ s₂ < s₃ ∧
        {s : ℝ | depressedSalinityField β lam θ P s = 0} = {s₁, s₂, s₃} ∧
        deriv (depressedSalinityField β lam θ P) s₁ < 0 ∧
        0 < deriv (depressedSalinityField β lam θ P) s₂ ∧
        deriv (depressedSalinityField β lam θ P) s₃ < 0 ∧
        s₁ < -m ∧ s₂ ∈ Set.Ioo (-m) m ∧ m < s₃ ∧ s₁ < 0 ∧ 0 < s₃ := by
  intro m
  have hc : 0 < β * lam ^ 2 := mul_pos hβ (sq_pos_of_ne_zero hlam)
  have hr : 0 < depressedLinearCoeff β θ := by
    by_contra hr_le; push Not at hr_le
    have hcube : (depressedLinearCoeff β θ / (β * lam ^ 2)) ^ 3 ≤ 0 :=
      Odd.pow_nonpos (by decide) (div_nonpos_of_nonpos_of_nonneg hr_le hc.le)
    have hsq : 0 ≤ (depressedConstCoeff β lam θ P / (β * lam ^ 2)) ^ 2 := sq_nonneg _
    rw [salinityDiscriminant_apply] at hΔ; linarith
  have hm_pos : 0 < m := Real.sqrt_pos.mpr (by positivity)
  have h3c_m2 : 3 * β * lam ^ 2 * m ^ 2 = depressedLinearCoeff β θ := by
    rw [Real.sq_sqrt (by positivity)]; field_simp
  obtain ⟨s₁, s₂, s₃, hs₁₂, hs₂₃, hset, hd₁, hd₂, hd₃⟩ :=
    exists_three_depressedSalinityField_eq_zero_of_discriminant_pos hβ hlam hΔ
  have hd₂_lt : s₂ ^ 2 < m ^ 2 := by rw [deriv_depressedSalinityField, ← h3c_m2] at hd₂; nlinarith
  have hm_s₂ : -m < s₂ ∧ s₂ < m := abs_lt.mp ((sq_lt_sq.mp hd₂_lt).trans_eq (abs_of_pos hm_pos))
  have hm_lt_s₁_sq : m ^ 2 < s₁ ^ 2 := by
    rw [deriv_depressedSalinityField, ← h3c_m2] at hd₁; nlinarith
  have hs₁_lt : s₁ < -m := by nlinarith [show 0 < m - s₁ by linarith]
  have hm_lt_s₃_sq : m ^ 2 < s₃ ^ 2 := by
    rw [deriv_depressedSalinityField, ← h3c_m2] at hd₃; nlinarith
  have hs₃_gt : m < s₃ := by nlinarith [show 0 < m + s₃ by linarith]
  exact ⟨hr, hm_pos, s₁, s₂, s₃, hs₁₂, hs₂₃, hset, hd₁, hd₂, hd₃,
    hs₁_lt, hm_s₂, hs₃_gt, by linarith, by linarith⟩

/-! ### Joint non-vacuity witnesses -/

/-- Explicit joint non-vacuity witness of positive dimensional physical box-model parameters
satisfying all non-zero and scaling hypotheses of `stommelCessi_hasDerivAt_iff_cessi2D`,
`cessi2D_hasDerivAt_iff_reformulated2D`, and `new_stommel_formulation_iff`, and matching
$\lambda = 9/2$, $\beta = 31/2000$, and $P = 489/100$. -/
theorem stommelCessi_scaling_physical_witness :
    let tr : ℝ := 1 / 10; let td : ℝ := 100; let M : ℝ := 100; let V : ℝ := 100
    let q : ℝ := 31 / 2000; let αT : ℝ := 1; let αS : ℝ := 9 / 2; let S0 : ℝ := 1
    let H : ℝ := 100; let θ : ℝ := 20; let Fval : ℝ := 489 / 100
    let μ : ℝ := Real.sqrt (31 / 5); let p : ℝ := 4401 / 4000
    (0 < tr ∧ 0 < td ∧ 0 < M ∧ 0 < V ∧ 0 < q ∧ 0 < αT ∧ 0 < αS ∧ 0 < S0 ∧ 0 < H ∧
      0 < θ ∧ 0 < Fval ∧ 0 < μ ∧ 0 < p) ∧
    μ ^ 2 = q * td * (αT * θ) ^ 2 / M ∧ μ ^ 2 = q * td * (αT * θ) ^ 2 / V ∧
    p = αS * S0 * td / (αT * θ * H) * Fval ∧
    halineContractionRatio αS αT = 9 / 2 ∧ advectiveCoeff q td αT V = 31 / 2000 ∧
    dimensionalFluxParam S0 td H Fval = 489 / 100 ∧
    (∀ ΔT ΔS : ℝ → ℝ, ∀ t' : ℝ,
      HasDerivAt (fun t ↦ (ΔT t, ΔS t))
        (stommelCessiField tr td M q αS αT S0 H θ Fval (ΔT (td * t'), ΔS (td * t')))
        (td * t') ↔
      HasDerivAt (fun τ ↦ (ΔT (td * τ) / θ, αS * ΔS (td * τ) / (αT * θ)))
        (cessi2DField (td / tr) μ p
          (ΔT (td * t') / θ, αS * ΔS (td * t') / (αT * θ))) t') ∧
    (∀ x y : ℝ → ℝ, ∀ t' : ℝ,
      HasDerivAt (fun τ ↦ (x τ, y τ)) (cessi2DField (td / tr) μ p (x t', y t')) t' ↔
      HasDerivAt (fun τ ↦ (θ * x τ, αT * θ / αS * y τ))
        (reformulated2DField (td / tr) (advectiveCoeff q td αT V)
          (halineContractionRatio αS αT) θ (dimensionalFluxParam S0 td H Fval)
          (θ * x t', αT * θ / αS * y t')) t') ∧
    (∀ ΔS dΔS : ℝ,
      αS / (αT * θ) * dΔS = cessi1DField μ p (αS * ΔS / (αT * θ)) ↔
      dΔS = salinityField (advectiveCoeff q td αT V) (halineContractionRatio αS αT) θ
        (dimensionalFluxParam S0 td H Fval) ΔS) := by
  intro tr td M V q αT αS S0 H θ Fval μ p
  have hμ_sq : μ ^ 2 = 31 / 5 := Real.sq_sqrt (by norm_num)
  have hμM : μ ^ 2 = q * td * (αT * θ) ^ 2 / M := by rw [hμ_sq]; norm_num [q, td, αT, θ, M]
  have hμV : μ ^ 2 = q * td * (αT * θ) ^ 2 / V := by rw [hμ_sq]; norm_num [q, td, αT, θ, V]
  have hp : p = αS * S0 * td / (αT * θ * H) * Fval := by
    norm_num [p, αS, S0, td, αT, θ, H, Fval]
  refine ⟨⟨by norm_num [tr], by norm_num [td], by norm_num [M], by norm_num [V],
      by norm_num [q], by norm_num [αT], by norm_num [αS], by norm_num [S0],
      by norm_num [H], by norm_num [θ], by norm_num [Fval], Real.sqrt_pos.mpr (by norm_num),
      by norm_num [p]⟩,
    hμM, hμV, hp,
    by simp only [halineContractionRatio_apply, αS, αT]; norm_num,
    by simp only [advectiveCoeff_apply, q, td, αT, V]; norm_num,
    by simp only [dimensionalFluxParam_apply, S0, td, H, Fval]; norm_num,
    fun ΔT ΔS t' ↦ stommelCessi_hasDerivAt_iff_cessi2D (by norm_num [td]) (by norm_num [tr])
      (by norm_num [M]) (by norm_num [H]) (by norm_num [θ]) (by norm_num [αT])
      (by norm_num [αS]) hμM hp ΔT ΔS t',
    fun x y t' ↦ cessi2D_hasDerivAt_iff_reformulated2D (by norm_num [θ]) (by norm_num [αT])
      (by norm_num [αS]) (by norm_num [V]) (by norm_num [H]) hμV hp x y t',
    fun ΔS dΔS ↦ new_stommel_formulation_iff (by norm_num [θ]) (by norm_num [αT])
      (by norm_num [αS]) (by norm_num [V]) (by norm_num [H]) hμV hp ΔS dΔS⟩

/-- Joint global forward well-posedness and fast-slow convergence witness: for $\beta \ge 0$,
parameters $(\lambda, \theta, P)$, initial condition $(T_0, S_0)$, and horizon $T \ge 0$, there
exist global forward solutions $u_\alpha$ of `reformulated2DField` and $S_{\mathrm{red}}$ of
`salinityField` on $[0, \infty)$ with $C \ge 0$ giving uniform $\mathcal{O}(\alpha^{-1})$
convergence on $[0, T]$. -/
theorem exists_fastSlow_salinity_convergence_witness {β : ℝ} (hβ : 0 ≤ β)
    (lam θ P T₀ S₀ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ (u : ℝ → ℝ → ℝ × ℝ) (S_red : ℝ → ℝ) (C : ℝ),
      0 ≤ C ∧ S_red 0 = S₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        |S_red t| ≤ max |S₀| |P| ∧ HasDerivAt S_red (salinityField β lam θ P (S_red t)) t) ∧
      (∀ α ≥ 0, u α 0 = (T₀, S₀) ∧
        ∀ t ∈ Ici (0 : ℝ),
          |(u α t).1| ≤ max |T₀| |θ| ∧ |(u α t).2| ≤ max |S₀| |P| ∧
          HasDerivAt (u α) (reformulated2DField α β lam θ P (u α t)) t) ∧
      (∀ α ≥ 1, ∀ t ∈ Icc 0 T, |(u α t).2 - S_red t| ≤ C / α) ∧
      TendstoUniformlyOn (fun α t ↦ (u α t).2) S_red atTop (Icc 0 T) ∧
      Tendsto (fun α ↦ sSup ((fun t ↦ |(u α t).2 - S_red t|) '' Icc 0 T)) atTop (𝓝 0) := by
  classical
  obtain ⟨S_red, hS0, hS_all, -⟩ := existsUnique_globalForward_salinityField hβ lam θ P S₀
  let u : ℝ → ℝ → ℝ × ℝ := fun α ↦
    if hα : 0 ≤ α then
      (existsUnique_globalForward_reformulated2DField hα hβ lam θ P (T₀, S₀)).choose
    else fun _ ↦ (T₀, S₀)
  have hu_all : ∀ α ≥ 0, u α 0 = (T₀, S₀) ∧
      ∀ t ∈ Ici (0 : ℝ),
        |(u α t).1| ≤ max |T₀| |θ| ∧ |(u α t).2| ≤ max |S₀| |P| ∧
        HasDerivAt (u α) (reformulated2DField α β lam θ P (u α t)) t := fun α hα ↦ by
    dsimp only [u]; split_ifs with hα'
    · have hspec :=
        (existsUnique_globalForward_reformulated2DField hα' hβ lam θ P (T₀, S₀)).choose_spec
      exact ⟨hspec.1, hspec.2.1⟩
    · exact absurd hα hα'
  obtain ⟨C, hC, hbound⟩ := fastSlow_salinity_error_le_div_alpha hβ lam θ P T₀ S₀ hT
  have hu0_ge1 : ∀ α ≥ 1, u α 0 = (T₀, S₀) := fun α hα ↦ (hu_all α (zero_le_one.trans hα)).1
  have hu_Icc : ∀ α ≥ 1, ∀ t ∈ Icc 0 T,
      HasDerivAt (u α) (reformulated2DField α β lam θ P (u α t)) t := fun α hα t ht ↦
    ((hu_all α (zero_le_one.trans hα)).2 t ht.1).2.2
  have hS_Icc : ∀ t ∈ Icc 0 T, HasDerivAt S_red (salinityField β lam θ P (S_red t)) t :=
    fun t ht ↦ (hS_all t ht.1).2
  refine ⟨u, S_red, C, hC, hS0, hS_all, hu_all,
    fun α hα t ht ↦ (hbound α hα (u α) S_red (hu0_ge1 α hα) hS0 (hu_Icc α hα) hS_Icc t ht).2,
    tendsto_fastSlow_salinity_error_zero hβ lam θ P T₀ S₀ hT hu0_ge1 hS0 hu_Icc hS_Icc,
    tendsto_sSup_fastSlow_salinity_error_zero hβ lam θ P T₀ S₀ hT hu0_ge1 hS0 hu_Icc hS_Icc⟩

end Papers.arxiv_2602_11542

end

end
