module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elodie Maignant, Tim Conrad, Christoph von
   Tycowicz, "VeloTree: Inferring single-cell trajectories from RNA velocity fields with
   varifold distances", arXiv:2604.02380 (v1), https://arxiv.org/abs/2604.02380. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Regular Curves, Oriented Varifolds, and Varifold Distances

This module formalizes regular smooth curves in real inner product spaces, arc-length and
unit-tangent kinematics, unit-speed arc-length reparameterization, oriented varifold functionals
and reproducing-kernel inner products with tensor-product Gaussian kernels, squared varifold
distances, diffeomorphism stability, and Nadaraya--Watson smoothed velocity fields.

## Main declarations

- `Papers.arxiv_2604_02380.RegularCurve`, `RegularCurve.velocity`, `RegularCurve.speed`,
  `RegularCurve.unitTangent`, `RegularCurve.arcLength`, `RegularCurve.subcurve`,
  `RegularCurve.pushforward`, `RegularCurve.IsUnitSpeed`,
  `RegularCurve.IsUnitSpeed.exists_chord_ge`.
- `Papers.arxiv_2604_02380.orientedVarifoldEval`, `varifoldKernel`, `varifoldInner`,
  `varifoldDistSq`, `varifoldDist`, `varifoldInner_le_mul_arcLength`,
  `varifoldDistSq_diffeo_stability`.
- `Papers.arxiv_2604_02380.nadarayaWatsonVelocity`, `dissimilarityMatrix`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2604.02380v1`):
- Section 2.1: oriented varifold $\mu_\gamma$, additivity under curve
  concatenation, tensor-product Gaussian kernel $k_{\sigma_x, \sigma_t}$, varifold inner product
  $\langle \mu_{\gamma_1}, \mu_{\gamma_2} \rangle_{W^\ast}$, squared varifold distance
  $d_{W^\ast}(\gamma_1, \gamma_2)^2$, and diffeomorphism continuity.
- Section 3: Nadaraya--Watson kernel-smoothed RNA velocity field and
  pairwise squared-varifold dissimilarity matrix $\Delta_{ij} = d_{W^\ast}(\gamma_i, \gamma_j)^2$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_02380

open Filter MeasureTheory Set
open scoped NNReal Topology

section RegularCurves

/-- A regular $C^2$ curve $\gamma : [a, b] \to E$ on a non-degenerate closed interval $[a, b]$
($a < b$) with everywhere non-vanishing derivative along $[a, b]$. -/
structure RegularCurve (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- Left endpoint of the parameter interval. -/
  a : ℝ
  /-- Right endpoint of the parameter interval. -/
  b : ℝ
  /-- Non-degeneracy of the parameter interval ($a < b$). -/
  hab : a < b
  /-- Underlying ambient curve map $\mathbb{R} \to E$. -/
  toFun : ℝ → E
  /-- $C^2$ smoothness of $\gamma$ on $[a, b]$. -/
  contDiffOn : ContDiffOn ℝ 2 toFun (Icc a b)
  /-- Regularity (non-vanishing velocity) at every point of $[a, b]$. -/
  regular : ∀ t ∈ Icc a b, derivWithin toFun (Icc a b) t ≠ 0

namespace RegularCurve

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γ : RegularCurve E}

instance instCoeFun : CoeFun (RegularCurve E) (fun _ ↦ ℝ → E) := ⟨RegularCurve.toFun⟩

@[simp] lemma coe_mk (a b : ℝ) (hab : a < b) (f : ℝ → E) (hc : ContDiffOn ℝ 2 f (Icc a b))
    (hr : ∀ t ∈ Icc a b, derivWithin f (Icc a b) t ≠ 0) :
    ((⟨a, b, hab, f, hc, hr⟩ : RegularCurve E) : ℝ → E) = f := rfl

/-- Starting point $\gamma(a)$ of a regular curve. -/
def startPt (γ : RegularCurve E) : E := γ γ.a

/-- Ending point $\gamma(b)$ of a regular curve. -/
def endPt (γ : RegularCurve E) : E := γ γ.b

lemma startPt_def (γ : RegularCurve E) : γ.startPt = γ γ.a := rfl
lemma endPt_def (γ : RegularCurve E) : γ.endPt = γ γ.b := rfl

/-- Velocity vector $\dot\gamma(t)$ computed within $[a, b]$. -/
noncomputable def velocity (γ : RegularCurve E) (t : ℝ) : E :=
  derivWithin γ (Icc γ.a γ.b) t

/-- Speed $\|\dot\gamma(t)\|$ along $[a, b]$. -/
noncomputable def speed (γ : RegularCurve E) (t : ℝ) : ℝ :=
  ‖γ.velocity t‖

/-- Unit oriented tangent vector $\vec{t}_\gamma(t) = \|\dot\gamma(t)\|^{-1} \dot\gamma(t)$. -/
noncomputable def unitTangent (γ : RegularCurve E) (t : ℝ) : E :=
  (γ.speed t)⁻¹ • γ.velocity t

/-- Arc length $\ell(\gamma) = \int_a^b \|\dot\gamma(t)\|\, dt$. -/
noncomputable def arcLength (γ : RegularCurve E) : ℝ :=
  ∫ t in γ.a..γ.b, γ.speed t

lemma velocity_def (γ : RegularCurve E) (t : ℝ) :
    γ.velocity t = derivWithin γ (Icc γ.a γ.b) t := rfl

lemma speed_def (γ : RegularCurve E) (t : ℝ) : γ.speed t = ‖γ.velocity t‖ := rfl

lemma unitTangent_def (γ : RegularCurve E) (t : ℝ) :
    γ.unitTangent t = (γ.speed t)⁻¹ • γ.velocity t := rfl

lemma arcLength_def (γ : RegularCurve E) :
    γ.arcLength = ∫ t in γ.a..γ.b, γ.speed t := rfl

lemma speed_nonneg (γ : RegularCurve E) (t : ℝ) : 0 ≤ γ.speed t := norm_nonneg _

lemma speed_pos (γ : RegularCurve E) {t : ℝ} (ht : t ∈ Icc γ.a γ.b) : 0 < γ.speed t :=
  norm_pos_iff.mpr (γ.regular t ht)

lemma norm_unitTangent (γ : RegularCurve E) {t : ℝ} (ht : t ∈ Icc γ.a γ.b) :
    ‖γ.unitTangent t‖ = 1 := by
  have hpos : 0 < γ.speed t := γ.speed_pos ht
  rw [unitTangent_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), ← speed_def,
    inv_mul_cancel₀ hpos.ne']

lemma speed_smul_unitTangent (γ : RegularCurve E) {t : ℝ} (ht : t ∈ Icc γ.a γ.b) :
    γ.speed t • γ.unitTangent t = γ.velocity t := by
  rw [unitTangent_def, smul_smul, mul_inv_cancel₀ (γ.speed_pos ht).ne', one_smul]

lemma uniqueDiffOn (γ : RegularCurve E) : UniqueDiffOn ℝ (Icc γ.a γ.b) :=
  uniqueDiffOn_Icc γ.hab

lemma differentiableOn (γ : RegularCurve E) : DifferentiableOn ℝ γ (Icc γ.a γ.b) :=
  γ.contDiffOn.differentiableOn (by decide : (2 : WithTop ℕ∞) ≠ 0)

lemma continuousOn (γ : RegularCurve E) : ContinuousOn γ (Icc γ.a γ.b) :=
  γ.differentiableOn.continuousOn

lemma hasDerivWithinAt_velocity (γ : RegularCurve E) {t : ℝ} (ht : t ∈ Icc γ.a γ.b) :
    HasDerivWithinAt γ (γ.velocity t) (Icc γ.a γ.b) t :=
  (γ.differentiableOn t ht).hasDerivWithinAt

lemma contDiffOn_velocity (γ : RegularCurve E) : ContDiffOn ℝ 1 γ.velocity (Icc γ.a γ.b) :=
  γ.contDiffOn.derivWithin γ.uniqueDiffOn (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)

lemma differentiableOn_velocity (γ : RegularCurve E) :
    DifferentiableOn ℝ γ.velocity (Icc γ.a γ.b) :=
  γ.contDiffOn_velocity.differentiableOn (by decide : (1 : WithTop ℕ∞) ≠ 0)

lemma continuousOn_velocity (γ : RegularCurve E) : ContinuousOn γ.velocity (Icc γ.a γ.b) :=
  γ.differentiableOn_velocity.continuousOn

lemma contDiffOn_speed (γ : RegularCurve E) : ContDiffOn ℝ 1 γ.speed (Icc γ.a γ.b) :=
  γ.contDiffOn_velocity.norm ℝ γ.regular

lemma continuousOn_speed (γ : RegularCurve E) : ContinuousOn γ.speed (Icc γ.a γ.b) :=
  γ.continuousOn_velocity.norm

lemma continuousOn_unitTangent (γ : RegularCurve E) :
    ContinuousOn γ.unitTangent (Icc γ.a γ.b) :=
  (γ.continuousOn_speed.inv₀ fun _ ht ↦ (γ.speed_pos ht).ne').smul γ.continuousOn_velocity

lemma intervalIntegrable_speed (γ : RegularCurve E) :
    IntervalIntegrable γ.speed volume γ.a γ.b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le γ.hab.le]
  exact γ.continuousOn_speed.integrableOn_Icc

lemma arcLength_pos (γ : RegularCurve E) : 0 < γ.arcLength :=
  intervalIntegral.integral_pos γ.hab γ.continuousOn_speed (fun _ _ ↦ γ.speed_nonneg _)
    ⟨γ.b, right_mem_Icc.mpr γ.hab.le, γ.speed_pos (right_mem_Icc.mpr γ.hab.le)⟩

/-- Positive speed lower bound on `[a, b]` by compactness. -/
lemma exists_speed_ge (γ : RegularCurve E) :
    ∃ m > 0, ∀ t ∈ Icc γ.a γ.b, m ≤ γ.speed t := by
  have hne : (Icc γ.a γ.b).Nonempty := nonempty_Icc.mpr γ.hab.le
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne γ.continuousOn_speed
  exact ⟨γ.speed t₀, γ.speed_pos ht₀, fun t ht ↦ hmin ht⟩

/-- Velocity is Lipschitz on `[a, b]`. -/
lemma exists_lipschitzOnWith_velocity (γ : RegularCurve E) :
    ∃ K : ℝ≥0, LipschitzOnWith K γ.velocity (Icc γ.a γ.b) := by
  have hdiff : DifferentiableOn ℝ γ.velocity (Icc γ.a γ.b) := γ.differentiableOn_velocity
  have hcont : ContinuousOn (fun t ↦ derivWithin γ.velocity (Icc γ.a γ.b) t) (Icc γ.a γ.b) :=
    (γ.contDiffOn_velocity.derivWithin γ.uniqueDiffOn
      (by decide : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let K : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
  refine ⟨K, (convex_Icc γ.a γ.b).lipschitzOnWith_of_nnNorm_derivWithin_le hdiff fun t ht ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact (hM t ht).trans (le_max_left M 0)

/-- The unit oriented tangent vector $t \mapsto \vec{t}_\gamma(t)$ is Lipschitz on `[a, b]`. -/
lemma exists_lipschitzOnWith_unitTangent (γ : RegularCurve E) :
    ∃ K : ℝ≥0, LipschitzOnWith K γ.unitTangent (Icc γ.a γ.b) := by
  obtain ⟨m, hm, hspeed⟩ := γ.exists_speed_ge
  obtain ⟨Kv, hKv⟩ := γ.exists_lipschitzOnWith_velocity
  let c : ℝ≥0 := ⟨2 / m, by positivity⟩
  have hlip : LipschitzOnWith (c * Kv) γ.unitTangent (Icc γ.a γ.b) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    rw [dist_eq_norm, dist_eq_norm, unitTangent_def, unitTangent_def]
    have hs_pos : 0 < γ.speed s := lt_of_lt_of_le hm (hspeed s hs)
    have ht_pos : 0 < γ.speed t := lt_of_lt_of_le hm (hspeed t ht)
    have hsplit : (γ.speed s)⁻¹ • γ.velocity s - (γ.speed t)⁻¹ • γ.velocity t =
        ((γ.speed s)⁻¹ - (γ.speed t)⁻¹) • γ.velocity s +
          (γ.speed t)⁻¹ • (γ.velocity s - γ.velocity t) := by
      rw [sub_smul, smul_sub]; abel
    have hinv : |(γ.speed s)⁻¹ - (γ.speed t)⁻¹| * ‖γ.velocity s‖ ≤
        m⁻¹ * ‖γ.velocity s - γ.velocity t‖ := by
      rw [inv_sub_inv hs_pos.ne' ht_pos.ne', abs_div, abs_mul, abs_of_pos hs_pos, abs_of_pos ht_pos,
        ← speed_def]
      calc
        |γ.speed t - γ.speed s| / (γ.speed s * γ.speed t) * γ.speed s
          = |γ.speed t - γ.speed s| / γ.speed t := by field_simp [hs_pos.ne', ht_pos.ne']
        _ ≤ ‖γ.velocity s - γ.velocity t‖ / m := by
          rw [abs_sub_comm, speed_def, speed_def]
          exact div_le_div₀ (norm_nonneg _) (abs_norm_sub_norm_le _ _) hm (hspeed t ht)
        _ = m⁻¹ * ‖γ.velocity s - γ.velocity t‖ := div_eq_inv_mul _ _
    have hterm2 : ‖(γ.speed t)⁻¹ • (γ.velocity s - γ.velocity t)‖ ≤
        m⁻¹ * ‖γ.velocity s - γ.velocity t‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hm (hspeed t ht)) (norm_nonneg _)
    calc
      ‖(γ.speed s)⁻¹ • γ.velocity s - (γ.speed t)⁻¹ • γ.velocity t‖
        ≤ ‖((γ.speed s)⁻¹ - (γ.speed t)⁻¹) • γ.velocity s‖ +
            ‖(γ.speed t)⁻¹ • (γ.velocity s - γ.velocity t)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ = |(γ.speed s)⁻¹ - (γ.speed t)⁻¹| * ‖γ.velocity s‖ +
            ‖(γ.speed t)⁻¹ • (γ.velocity s - γ.velocity t)‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ m⁻¹ * ‖γ.velocity s - γ.velocity t‖ + m⁻¹ * ‖γ.velocity s - γ.velocity t‖ :=
          add_le_add hinv hterm2
      _ = (2 / m) * ‖γ.velocity s - γ.velocity t‖ := by ring
      _ ≤ (2 / m) * (Kv * ‖s - t‖) := by
          have hv := hKv.dist_le_mul s hs t ht
          rw [dist_eq_norm, dist_eq_norm] at hv
          exact mul_le_mul_of_nonneg_left hv (by positivity)
      _ = ↑(c * Kv) * ‖s - t‖ := by
          rw [NNReal.coe_mul]; exact (mul_assoc (2 / m) (Kv : ℝ) ‖s - t‖).symm
  exact ⟨c * Kv, hlip⟩

/-- Restriction of a regular curve $\gamma : [a, b] \to E$ to a subinterval
$[c_1, c_2] \subseteq [a, b]$ with $c_1 < c_2$. -/
noncomputable def subcurve (γ : RegularCurve E) {c₁ c₂ : ℝ} (hc₁ : γ.a ≤ c₁) (hc : c₁ < c₂)
    (hc₂ : c₂ ≤ γ.b) : RegularCurve E where
  a := c₁
  b := c₂
  hab := hc
  toFun := γ.toFun
  contDiffOn := γ.contDiffOn.mono (Icc_subset_Icc hc₁ hc₂)
  regular t ht := by
    have hsub : Icc c₁ c₂ ⊆ Icc γ.a γ.b := Icc_subset_Icc hc₁ hc₂
    rw [derivWithin_subset hsub (uniqueDiffOn_Icc hc t ht) (γ.differentiableOn t (hsub ht))]
    exact γ.regular t (hsub ht)

@[simp] lemma subcurve_a (γ : RegularCurve E) {c₁ c₂ : ℝ} (hc₁ : γ.a ≤ c₁) (hc : c₁ < c₂)
    (hc₂ : c₂ ≤ γ.b) :
    (γ.subcurve hc₁ hc hc₂).a = c₁ := rfl

@[simp] lemma subcurve_b (γ : RegularCurve E) {c₁ c₂ : ℝ} (hc₁ : γ.a ≤ c₁) (hc : c₁ < c₂)
    (hc₂ : c₂ ≤ γ.b) :
    (γ.subcurve hc₁ hc hc₂).b = c₂ := rfl

@[simp] lemma subcurve_apply (γ : RegularCurve E) {c₁ c₂ : ℝ} (hc₁ : γ.a ≤ c₁) (hc : c₁ < c₂)
    (hc₂ : c₂ ≤ γ.b) (t : ℝ) :
    (γ.subcurve hc₁ hc hc₂) t = γ t := rfl

lemma velocity_subcurve (γ : RegularCurve E) {c₁ c₂ t : ℝ} (hc₁ : γ.a ≤ c₁) (hc : c₁ < c₂)
    (hc₂ : c₂ ≤ γ.b) (ht : t ∈ Icc c₁ c₂) :
    (γ.subcurve hc₁ hc hc₂).velocity t = γ.velocity t := by
  have hsub : Icc c₁ c₂ ⊆ Icc γ.a γ.b := Icc_subset_Icc hc₁ hc₂
  exact derivWithin_subset hsub (uniqueDiffOn_Icc hc t ht) (γ.differentiableOn t (hsub ht))

lemma speed_subcurve (γ : RegularCurve E) {c₁ c₂ t : ℝ} (hc₁ : γ.a ≤ c₁) (hc : c₁ < c₂)
    (hc₂ : c₂ ≤ γ.b) (ht : t ∈ Icc c₁ c₂) :
    (γ.subcurve hc₁ hc hc₂).speed t = γ.speed t := by
  rw [speed_def, speed_def, γ.velocity_subcurve hc₁ hc hc₂ ht]

lemma unitTangent_subcurve (γ : RegularCurve E) {c₁ c₂ t : ℝ} (hc₁ : γ.a ≤ c₁) (hc : c₁ < c₂)
    (hc₂ : c₂ ≤ γ.b) (ht : t ∈ Icc c₁ c₂) :
    (γ.subcurve hc₁ hc hc₂).unitTangent t = γ.unitTangent t := by
  rw [unitTangent_def, unitTangent_def, γ.speed_subcurve hc₁ hc hc₂ ht,
    γ.velocity_subcurve hc₁ hc hc₂ ht]

lemma arcLength_subcurve_add (γ : RegularCurve E) {c : ℝ} (hac : γ.a < c) (hcb : c < γ.b) :
    (γ.subcurve le_rfl hac hcb.le).arcLength + (γ.subcurve hac.le hcb le_rfl).arcLength =
      γ.arcLength := by
  have h1 : (γ.subcurve le_rfl hac hcb.le).arcLength = ∫ t in γ.a..c, γ.speed t :=
    intervalIntegral.integral_congr fun t ht ↦ by
      dsimp only [subcurve] at ht; rw [uIcc_of_le hac.le] at ht
      exact γ.speed_subcurve le_rfl hac hcb.le ht
  have h2 : (γ.subcurve hac.le hcb le_rfl).arcLength = ∫ t in c..γ.b, γ.speed t :=
    intervalIntegral.integral_congr fun t ht ↦ by
      dsimp only [subcurve] at ht; rw [uIcc_of_le hcb.le] at ht
      exact γ.speed_subcurve hac.le hcb le_rfl ht
  rw [h1, h2, intervalIntegral.integral_add_adjacent_intervals
    (γ.intervalIntegrable_speed.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le hac.le hcb.le)))
    (γ.intervalIntegrable_speed.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le hac.le hcb.le))),
    arcLength_def]

/-- A regular curve is unit-speed parametrized if it is defined on $[0, L]$ with speed $1$. -/
def IsUnitSpeed (γ : RegularCurve E) : Prop :=
  γ.a = 0 ∧ ∀ s ∈ Icc 0 γ.b, γ.speed s = 1

lemma IsUnitSpeed.arcLength_eq (h : γ.IsUnitSpeed) : γ.arcLength = γ.b := by
  rw [arcLength_def, h.1]
  have hcongr : ∫ t in (0 : ℝ)..γ.b, γ.speed t = ∫ _ in (0 : ℝ)..γ.b, (1 : ℝ) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le (h.1 ▸ γ.hab.le)] at ht; exact h.2 t ht
  rw [hcongr]; simp

lemma IsUnitSpeed.unitTangent_eq_velocity (h : γ.IsUnitSpeed) {s : ℝ} (hs : s ∈ Icc 0 γ.b) :
    γ.unitTangent s = γ.velocity s := by
  rw [unitTangent_def, h.2 s hs, inv_one, one_smul]

lemma IsUnitSpeed.dist_le (h : γ.IsUnitSpeed) {s u : ℝ}
    (hs : s ∈ Icc 0 γ.b) (hu : u ∈ Icc 0 γ.b) :
    ‖γ s - γ u‖ ≤ |s - u| := by
  have hs' : s ∈ Icc γ.a γ.b := h.1 ▸ hs
  have hu' : u ∈ Icc γ.a γ.b := h.1 ▸ hu
  have hbound : ∀ t ∈ Icc γ.a γ.b, ‖γ.velocity t‖ ≤ (1 : ℝ≥0) := fun t ht ↦ by
    rw [← speed_def, NNReal.coe_one, h.2 t (h.1 ▸ ht)]
  have hlip := (convex_Icc γ.a γ.b).lipschitzOnWith_of_nnNorm_derivWithin_le
    γ.differentiableOn (fun t ht ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hbound t ht)
  simpa [dist_eq_norm] using hlip.dist_le_mul s hs' u hu'

/-- Infinitesimal chord-arc equivalence $\|x - y\| \sim \ell(\gamma_{x, y})$ for a unit-speed
regular curve: for any $\delta > 0$, there exists $r > 0$ such that $|u - s| \le r$ implies
$(1 - \delta) |u - s| \le \|\gamma(u) - \gamma(s)\|$. -/
lemma IsUnitSpeed.exists_chord_ge (h : γ.IsUnitSpeed) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ s ∈ Icc 0 γ.b, ∀ u ∈ Icc 0 γ.b, |u - s| ≤ r →
      (1 - δ) * |u - s| ≤ ‖γ u - γ s‖ := by
  obtain ⟨K, hK⟩ := γ.exists_lipschitzOnWith_velocity
  by_cases hK0 : (K : ℝ) = 0
  · refine ⟨1, zero_lt_one, fun s hs u hu _ ↦ ?_⟩
    have hs' : s ∈ Icc γ.a γ.b := h.1 ▸ hs
    have hu' : u ∈ Icc γ.a γ.b := h.1 ▸ hu
    have hvel_const : ∀ t ∈ Icc γ.a γ.b, γ.velocity t = γ.velocity s := fun t ht ↦ by
      have hd := hK.dist_le_mul t ht s hs'
      rw [hK0, zero_mul, dist_le_zero] at hd
      exact hd
    have hdiff : ∀ t ∈ Icc γ.a γ.b,
        HasDerivWithinAt (fun x ↦ γ x - (x - s) • γ.velocity s) 0 (Icc γ.a γ.b) t := fun t ht ↦ by
      have h1 := γ.hasDerivWithinAt_velocity ht
      have h2 : HasDerivWithinAt (fun x : ℝ ↦ (x - s) • γ.velocity s)
          ((1 : ℝ) • γ.velocity s) (Icc γ.a γ.b) t :=
        ((hasDerivWithinAt_id t (Icc γ.a γ.b)).sub_const s).smul_const (γ.velocity s)
      simpa [hvel_const t ht] using h1.fun_sub h2
    have hzero := (convex_Icc γ.a γ.b).norm_image_sub_le_of_norm_hasDerivWithin_le
      hdiff (fun _ _ ↦ le_rfl) hu' hs'
    simp only [norm_zero, zero_mul, norm_le_zero_iff] at hzero
    rw [sub_self, zero_smul, sub_zero, sub_eq_zero] at hzero
    rw [hzero, sub_sub_cancel, norm_smul, Real.norm_eq_abs, ← speed_def, h.2 s hs, mul_one]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  · have hKpos : 0 < (K : ℝ) := lt_of_le_of_ne K.coe_nonneg (Ne.symm hK0)
    refine ⟨δ / K, div_pos hδ hKpos, fun s hs u hu hsu ↦ ?_⟩
    have hs' : s ∈ Icc γ.a γ.b := h.1 ▸ hs
    have hu' : u ∈ Icc γ.a γ.b := h.1 ▸ hu
    have hdiff : ∀ t ∈ Icc γ.a γ.b,
        HasDerivWithinAt (fun x ↦ γ x - (x - s) • γ.velocity s)
          (γ.velocity t - γ.velocity s) (Icc γ.a γ.b) t := fun t ht ↦ by
      have h1 := γ.hasDerivWithinAt_velocity ht
      have h2 : HasDerivWithinAt (fun x : ℝ ↦ (x - s) • γ.velocity s)
          ((1 : ℝ) • γ.velocity s) (Icc γ.a γ.b) t :=
        ((hasDerivWithinAt_id t (Icc γ.a γ.b)).sub_const s).smul_const (γ.velocity s)
      simpa using h1.fun_sub h2
    have hseg_sub : segment ℝ s u ⊆ Icc γ.a γ.b :=
      (convex_Icc γ.a γ.b).segment_subset hs' hu'
    have hbound : ∀ t ∈ segment ℝ s u,
        ‖γ.velocity t - γ.velocity s‖ ≤ (K : ℝ) * |u - s| := fun t ht ↦ by
      have hts : |t - s| ≤ |u - s| := by
        rw [segment_eq_Icc'] at ht
        rcases le_total s u with hle | hle
        · have ht' : t ∈ Icc s u := by
            rw [min_eq_left hle, max_eq_right hle] at ht; exact ht
          rw [abs_of_nonneg (sub_nonneg.mpr ht'.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [ht'.2]
        · have ht' : t ∈ Icc u s := by
            rw [min_eq_right hle, max_eq_left hle] at ht; exact ht
          rw [abs_of_nonpos (sub_nonpos.mpr ht'.2), abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith [ht'.1]
      have hd := hK.dist_le_mul t (hseg_sub ht) s hs'
      rw [dist_eq_norm, Real.dist_eq] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left hts K.coe_nonneg)
    have hmv := (convex_segment s u).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hdiff t (hseg_sub ht)).mono hseg_sub) hbound (left_mem_segment ℝ s u)
      (right_mem_segment ℝ s u)
    simp only [sub_self, zero_smul, sub_zero] at hmv
    rw [Real.norm_eq_abs] at hmv
    have hlin : ‖(u - s) • γ.velocity s‖ = |u - s| := by
      rw [norm_smul, Real.norm_eq_abs, ← speed_def, h.2 s hs, mul_one]
    have htri : |u - s| ≤ ‖γ u - γ s‖ + ‖γ u - (u - s) • γ.velocity s - γ s‖ := by
      rw [← hlin]
      calc
        ‖(u - s) • γ.velocity s‖ =
            ‖(γ u - γ s) - (γ u - (u - s) • γ.velocity s - γ s)‖ := by congr 1; abel
        _ ≤ ‖γ u - γ s‖ + ‖γ u - (u - s) • γ.velocity s - γ s‖ := norm_sub_le _ _
    have hKu : (K : ℝ) * |u - s| ≤ δ :=
      (mul_le_mul_of_nonneg_left hsu K.coe_nonneg).trans (by rw [mul_div_cancel₀ _ hKpos.ne'])
    have hquad : (K : ℝ) * |u - s| * |u - s| ≤ δ * |u - s| :=
      mul_le_mul_of_nonneg_right hKu (abs_nonneg _)
    nlinarith

/-- Pushforward $\phi \circ \gamma$ of a regular $C^2$ curve $\gamma : [a, b] \to E$ along a
$C^2$ map $\phi : E \to E$ whose differential $d\phi(\gamma(t))$ does not annihilate
$\dot\gamma(t)$ on $[a, b]$ (Section 2.1, Equation (7)). -/
noncomputable def pushforward (γ : RegularCurve E) (ϕ : E → E)
    (hϕ : ContDiff ℝ 2 ϕ)
    (hreg : ∀ t ∈ Icc γ.a γ.b, fderiv ℝ ϕ (γ t) (γ.velocity t) ≠ 0) :
    RegularCurve E where
  a := γ.a
  b := γ.b
  hab := γ.hab
  toFun := ϕ ∘ γ
  contDiffOn := ContDiff.comp_contDiffOn hϕ γ.contDiffOn
  regular t ht := by
    have hf : HasFDerivAt ϕ (fderiv ℝ ϕ (γ t)) (γ t) :=
      (hϕ.differentiable (by decide)).differentiableAt.hasFDerivAt
    have hg : HasDerivWithinAt γ (γ.velocity t) (Icc γ.a γ.b) t :=
      (γ.differentiableOn t ht).hasDerivWithinAt
    have hcomp : HasDerivWithinAt (ϕ ∘ γ) (fderiv ℝ ϕ (γ t) (γ.velocity t)) (Icc γ.a γ.b) t :=
      hf.comp_hasDerivWithinAt t hg
    rw [hcomp.derivWithin (uniqueDiffOn_Icc γ.hab t ht)]
    exact hreg t ht

@[simp] lemma pushforward_a (γ : RegularCurve E) (ϕ : E → E)
    (hϕ : ContDiff ℝ 2 ϕ)
    (hreg : ∀ t ∈ Icc γ.a γ.b, fderiv ℝ ϕ (γ t) (γ.velocity t) ≠ 0) :
    (γ.pushforward ϕ hϕ hreg).a = γ.a := rfl

@[simp] lemma pushforward_b (γ : RegularCurve E) (ϕ : E → E)
    (hϕ : ContDiff ℝ 2 ϕ)
    (hreg : ∀ t ∈ Icc γ.a γ.b, fderiv ℝ ϕ (γ t) (γ.velocity t) ≠ 0) :
    (γ.pushforward ϕ hϕ hreg).b = γ.b := rfl

@[simp] lemma pushforward_apply (γ : RegularCurve E) (ϕ : E → E)
    (hϕ : ContDiff ℝ 2 ϕ)
    (hreg : ∀ t ∈ Icc γ.a γ.b, fderiv ℝ ϕ (γ t) (γ.velocity t) ≠ 0) (t : ℝ) :
    (γ.pushforward ϕ hϕ hreg) t = ϕ (γ t) := rfl

lemma pushforward_velocity (γ : RegularCurve E) (ϕ : E → E)
    (hϕ : ContDiff ℝ 2 ϕ)
    (hreg : ∀ t ∈ Icc γ.a γ.b, fderiv ℝ ϕ (γ t) (γ.velocity t) ≠ 0)
    {t : ℝ} (ht : t ∈ Icc γ.a γ.b) :
    (γ.pushforward ϕ hϕ hreg).velocity t = fderiv ℝ ϕ (γ t) (γ.velocity t) := by
  have hf : HasFDerivAt ϕ (fderiv ℝ ϕ (γ t)) (γ t) :=
    (hϕ.differentiable (by decide)).differentiableAt.hasFDerivAt
  have hg : HasDerivWithinAt γ (γ.velocity t) (Icc γ.a γ.b) t :=
    (γ.differentiableOn t ht).hasDerivWithinAt
  have hcomp : HasDerivWithinAt (ϕ ∘ γ) (fderiv ℝ ϕ (γ t) (γ.velocity t)) (Icc γ.a γ.b) t :=
    hf.comp_hasDerivWithinAt t hg
  rw [velocity_def]
  exact hcomp.derivWithin (uniqueDiffOn_Icc γ.hab t ht)

end RegularCurve

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section VarifoldFormulas

/-- Oriented varifold evaluation $\mu_\gamma(\omega) = \int_\gamma \omega(x, \vec{t}(x))\, d\ell(x)$
for a test function $\omega : E \times E \to \mathbb{R}$ (Section 2.1, Equation (1)). -/
noncomputable def orientedVarifoldEval (γ : RegularCurve E) (ω : E → E → ℝ) : ℝ :=
  ∫ t in γ.a..γ.b, ω (γ t) (γ.unitTangent t) * γ.speed t

lemma orientedVarifoldEval_def (γ : RegularCurve E) (ω : E → E → ℝ) :
    orientedVarifoldEval γ ω = ∫ t in γ.a..γ.b, ω (γ t) (γ.unitTangent t) * γ.speed t := rfl

/-- Additivity of oriented varifold evaluation under curve subdivision
$\gamma = \gamma_1 \cup \gamma_2$
(Section 2.1, $\mu_{\gamma_1 \cup \gamma_2} = \mu_{\gamma_1} + \mu_{\gamma_2}$). -/
theorem orientedVarifoldEval_subcurve_add (γ : RegularCurve E) {c : ℝ}
    (hac : γ.a < c) (hcb : c < γ.b) {ω : E → E → ℝ}
    (hω : ContinuousOn (fun p : E × E ↦ ω p.1 p.2) (univ : Set (E × E))) :
    orientedVarifoldEval (γ.subcurve le_rfl hac hcb.le) ω +
      orientedVarifoldEval (γ.subcurve hac.le hcb le_rfl) ω =
      orientedVarifoldEval γ ω := by
  have hcont : ContinuousOn (fun t ↦ ω (γ t) (γ.unitTangent t) * γ.speed t) (Icc γ.a γ.b) :=
    (hω.comp (γ.continuousOn.prodMk γ.continuousOn_unitTangent) (fun _ _ ↦ mem_univ _)).mul
      γ.continuousOn_speed
  have hint : IntervalIntegrable (fun t ↦ ω (γ t) (γ.unitTangent t) * γ.speed t) volume γ.a γ.b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le γ.hab.le).mpr hcont.integrableOn_Icc
  have h1 : orientedVarifoldEval (γ.subcurve le_rfl hac hcb.le) ω =
      ∫ t in γ.a..c, ω (γ t) (γ.unitTangent t) * γ.speed t :=
    intervalIntegral.integral_congr fun t ht ↦ by
      dsimp only [RegularCurve.subcurve] at ht; rw [uIcc_of_le hac.le] at ht
      rw [γ.unitTangent_subcurve le_rfl hac hcb.le ht, γ.speed_subcurve le_rfl hac hcb.le ht]; rfl
  have h2 : orientedVarifoldEval (γ.subcurve hac.le hcb le_rfl) ω =
      ∫ t in c..γ.b, ω (γ t) (γ.unitTangent t) * γ.speed t :=
    intervalIntegral.integral_congr fun t ht ↦ by
      dsimp only [RegularCurve.subcurve] at ht; rw [uIcc_of_le hcb.le] at ht
      rw [γ.unitTangent_subcurve hac.le hcb le_rfl ht, γ.speed_subcurve hac.le hcb le_rfl ht]; rfl
  rw [h1, h2, intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le hac.le hcb.le)))
    (hint.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le hac.le hcb.le))),
    orientedVarifoldEval_def]

end VarifoldFormulas

end RegularCurves

section VarifoldKernel

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Tensor-product Gaussian kernel on $E \times E$ with spatial bandwidth $\sigma_x$ and angular
bandwidth $\sigma_t$:
$k((x_1, t_1), (x_2, t_2)) = k_{\sigma_x}(x_1, x_2) k_{\sigma_t}(t_1, t_2)
= \exp(-\|x_1 - x_2\|^2 / \sigma_x^2) \exp(-\|t_1 - t_2\|^2 / \sigma_t^2)$
(Section 2.1). -/
noncomputable def varifoldKernel (σ_x σ_t : ℝ) (x₁ t₁ x₂ t₂ : E) : ℝ :=
  RadialBasis.gaussianKernel (σ_x⁻¹ ^ 2) x₁ x₂ *
    RadialBasis.gaussianKernel (σ_t⁻¹ ^ 2) t₁ t₂

lemma varifoldKernel_def (σ_x σ_t : ℝ) (x₁ t₁ x₂ t₂ : E) :
    varifoldKernel σ_x σ_t x₁ t₁ x₂ t₂ =
      Real.exp (-‖x₁ - x₂‖ ^ 2 / σ_x ^ 2) * Real.exp (-‖t₁ - t₂‖ ^ 2 / σ_t ^ 2) := by
  simp only [varifoldKernel, RadialBasis.gaussianKernel_def]
  ring_nf

lemma varifoldKernel_pos (σ_x σ_t : ℝ) (x₁ t₁ x₂ t₂ : E) :
    0 < varifoldKernel σ_x σ_t x₁ t₁ x₂ t₂ := by
  rw [varifoldKernel_def]; positivity

lemma varifoldKernel_le_one (σ_x σ_t : ℝ) (x₁ t₁ x₂ t₂ : E) :
    varifoldKernel σ_x σ_t x₁ t₁ x₂ t₂ ≤ 1 := by
  rw [varifoldKernel_def]
  have hx : Real.exp (-‖x₁ - x₂‖ ^ 2 / σ_x ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _))
  have ht : Real.exp (-‖t₁ - t₂‖ ^ 2 / σ_t ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _))
  nlinarith [Real.exp_pos (-‖x₁ - x₂‖ ^ 2 / σ_x ^ 2), Real.exp_pos (-‖t₁ - t₂‖ ^ 2 / σ_t ^ 2)]

lemma varifoldKernel_symm (σ_x σ_t : ℝ) (x₁ t₁ x₂ t₂ : E) :
    varifoldKernel σ_x σ_t x₁ t₁ x₂ t₂ = varifoldKernel σ_x σ_t x₂ t₂ x₁ t₁ := by
  simp only [varifoldKernel, RadialBasis.gaussianKernel_symm]

end VarifoldKernel

section VarifoldInnerDist

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Oriented varifold inner product $\langle \mu_{\gamma_1}, \mu_{\gamma_2} \rangle_{W^\ast}$
induced by the tensor-product Gaussian kernel (Section 2.1, Equations (4)--(5)). -/
noncomputable def varifoldInner (σ_x σ_t : ℝ) (γ₁ γ₂ : RegularCurve E) : ℝ :=
  ∫ s in γ₁.a..γ₁.b, ∫ u in γ₂.a..γ₂.b,
    varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u) *
      γ₂.speed u * γ₁.speed s

/-- Squared oriented varifold distance
$d_{W^\ast}(\gamma_1, \gamma_2)^2 = \|\mu_{\gamma_1} - \mu_{\gamma_2}\|_{W^\ast}^2
= \langle \mu_{\gamma_1}, \mu_{\gamma_1} \rangle_{W^\ast}
+ \langle \mu_{\gamma_2}, \mu_{\gamma_2} \rangle_{W^\ast}
- 2 \langle \mu_{\gamma_1}, \mu_{\gamma_2} \rangle_{W^\ast}$
(Section 2.1, Equation (6), and Section 3, Equation (9)). -/
noncomputable def varifoldDistSq (σ_x σ_t : ℝ) (γ₁ γ₂ : RegularCurve E) : ℝ :=
  varifoldInner σ_x σ_t γ₁ γ₁ + varifoldInner σ_x σ_t γ₂ γ₂ -
    2 * varifoldInner σ_x σ_t γ₁ γ₂

/-- Oriented varifold distance $d_{W^\ast}(\gamma_1, \gamma_2)$ (Section 2.1, Equation (6)). -/
noncomputable def varifoldDist (σ_x σ_t : ℝ) (γ₁ γ₂ : RegularCurve E) : ℝ :=
  Real.sqrt (varifoldDistSq σ_x σ_t γ₁ γ₂)

lemma varifoldInner_def (σ_x σ_t : ℝ) (γ₁ γ₂ : RegularCurve E) :
    varifoldInner σ_x σ_t γ₁ γ₂ =
      ∫ s in γ₁.a..γ₁.b, ∫ u in γ₂.a..γ₂.b,
        varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u) *
          γ₂.speed u * γ₁.speed s := rfl

lemma varifoldDistSq_def (σ_x σ_t : ℝ) (γ₁ γ₂ : RegularCurve E) :
    varifoldDistSq σ_x σ_t γ₁ γ₂ =
      varifoldInner σ_x σ_t γ₁ γ₁ + varifoldInner σ_x σ_t γ₂ γ₂ -
        2 * varifoldInner σ_x σ_t γ₁ γ₂ := rfl

@[simp] lemma varifoldDistSq_self (σ_x σ_t : ℝ) (γ : RegularCurve E) :
    varifoldDistSq σ_x σ_t γ γ = 0 := by
  rw [varifoldDistSq_def]; ring

lemma varifoldInner_nonneg (σ_x σ_t : ℝ) (γ₁ γ₂ : RegularCurve E) :
    0 ≤ varifoldInner σ_x σ_t γ₁ γ₂ := by
  rw [varifoldInner_def]
  refine intervalIntegral.integral_nonneg γ₁.hab.le fun s _ ↦ ?_
  refine intervalIntegral.integral_nonneg γ₂.hab.le fun u _ ↦ ?_
  have hk := (varifoldKernel_pos σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u)).le
  exact mul_nonneg (mul_nonneg hk (γ₂.speed_nonneg u)) (γ₁.speed_nonneg s)

private lemma continuousOn_integrand_right (σ_x σ_t : ℝ) (γ₁ γ₂ : RegularCurve E) (s : ℝ) :
    ContinuousOn (fun u ↦
      varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u) *
        γ₂.speed u * γ₁.speed s) (Icc γ₂.a γ₂.b) := by
  have hk : ContinuousOn (fun u ↦
      varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u))
      (Icc γ₂.a γ₂.b) := by
    simp only [varifoldKernel_def]
    exact (Real.continuous_exp.comp_continuousOn
        (((continuousOn_const.sub γ₂.continuousOn).norm.pow 2).neg.div_const _)).mul
      (Real.continuous_exp.comp_continuousOn
        (((continuousOn_const.sub γ₂.continuousOn_unitTangent).norm.pow 2).neg.div_const _))
  exact (hk.mul γ₂.continuousOn_speed).mul continuousOn_const

private lemma continuousOn_integrand_left (σ_x σ_t : ℝ) (γ₁ γ₂ : RegularCurve E) (u : ℝ) :
    ContinuousOn (fun s ↦
      varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u) *
        γ₂.speed u * γ₁.speed s) (Icc γ₁.a γ₁.b) := by
  have hk : ContinuousOn (fun s ↦
      varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u))
      (Icc γ₁.a γ₁.b) := by
    simp only [varifoldKernel_def]
    exact (Real.continuous_exp.comp_continuousOn
        (((γ₁.continuousOn.sub continuousOn_const).norm.pow 2).neg.div_const _)).mul
      (Real.continuous_exp.comp_continuousOn
        (((γ₁.continuousOn_unitTangent.sub continuousOn_const).norm.pow 2).neg.div_const _))
  exact (hk.mul continuousOn_const).mul γ₁.continuousOn_speed

private lemma continuousOn_inner_right (σ_x σ_t : ℝ) (γ₁ γ₂ : RegularCurve E) :
    ContinuousOn (fun s ↦ ∫ u in γ₂.a..γ₂.b,
      varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u) *
        γ₂.speed u * γ₁.speed s) (Icc γ₁.a γ₁.b) := by
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn γ₁.continuousOn_speed
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn γ₂.continuousOn_speed
  let C : ℝ := max M₁ 0 * max M₂ 0
  rw [continuousOn_iff_continuous_domRestrict]
  have hrewrite : (Icc γ₁.a γ₁.b).domRestrict (fun s ↦ ∫ u in γ₂.a..γ₂.b,
      varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u) *
        γ₂.speed u * γ₁.speed s) =
      fun s : Icc γ₁.a γ₁.b ↦ ∫ u in Ioc γ₂.a γ₂.b,
        varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u) *
          γ₂.speed u * γ₁.speed s := by
    ext s; exact intervalIntegral.integral_of_le γ₂.hab.le
  rw [hrewrite]
  refine continuous_of_dominated (bound := fun _ ↦ C) ?_ ?_ (integrableOn_const (by simp)) ?_
  · intro s
    exact ((continuousOn_integrand_right σ_x σ_t γ₁ γ₂ s).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · intro s
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu' : u ∈ Icc γ₂.a γ₂.b := Ioc_subset_Icc_self hu
    have hk0 := (varifoldKernel_pos σ_x σ_t (γ₁ s) (γ₁.unitTangent s)
      (γ₂ u) (γ₂.unitTangent u)).le
    have hk1 := varifoldKernel_le_one σ_x σ_t (γ₁ s) (γ₁.unitTangent s)
      (γ₂ u) (γ₂.unitTangent u)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hk0 (γ₂.speed_nonneg u))
      (γ₁.speed_nonneg s))]
    have h1 : γ₁.speed s ≤ max M₁ 0 := by
      have hb := hM₁ s s.2; rw [Real.norm_of_nonneg (γ₁.speed_nonneg _)] at hb
      exact hb.trans (le_max_left _ _)
    have h2 : γ₂.speed u ≤ max M₂ 0 := by
      have hb := hM₂ u hu'; rw [Real.norm_of_nonneg (γ₂.speed_nonneg _)] at hb
      exact hb.trans (le_max_left _ _)
    calc
      varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u) *
          γ₂.speed u * γ₁.speed s
        ≤ 1 * γ₂.speed u * γ₁.speed s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk1 (γ₂.speed_nonneg u))
            (γ₁.speed_nonneg s)
      _ = γ₁.speed s * γ₂.speed u := by ring
      _ ≤ max M₁ 0 * max M₂ 0 :=
          mul_le_mul h1 h2 (γ₂.speed_nonneg u) (le_max_right M₁ 0)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (continuousOn_integrand_left σ_x σ_t γ₁ γ₂ u).domRestrict

/-- Upper bound
$\langle \mu_{\gamma_1}, \mu_{\gamma_2} \rangle_{W^\ast} \le \ell(\gamma_1)\ell(\gamma_2)$. -/
theorem varifoldInner_le_mul_arcLength (σ_x σ_t : ℝ) (γ₁ γ₂ : RegularCurve E) :
    varifoldInner σ_x σ_t γ₁ γ₂ ≤ γ₁.arcLength * γ₂.arcLength := by
  rw [varifoldInner_def, RegularCurve.arcLength_def, RegularCurve.arcLength_def]
  have hinner : ∀ s : ℝ,
      (∫ u in γ₂.a..γ₂.b,
        varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u) *
          γ₂.speed u * γ₁.speed s) ≤
      (∫ u in γ₂.a..γ₂.b, γ₂.speed u) * γ₁.speed s := by
    intro s
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on γ₂.hab.le ?_
      (γ₂.intervalIntegrable_speed.mul_const _) fun u _ ↦ ?_
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le γ₂.hab.le]
      exact (continuousOn_integrand_right σ_x σ_t γ₁ γ₂ s).integrableOn_Icc
    · have hk := varifoldKernel_le_one σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u)
      have hsp2 := γ₂.speed_nonneg u
      have hsp1 := γ₁.speed_nonneg s
      calc
        varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u) *
            γ₂.speed u * γ₁.speed s
          ≤ 1 * γ₂.speed u * γ₁.speed s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hsp2) hsp1
        _ = γ₂.speed u * γ₁.speed s := by ring
  have hout :
      (∫ s in γ₁.a..γ₁.b, ∫ u in γ₂.a..γ₂.b,
        varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u) *
          γ₂.speed u * γ₁.speed s) ≤
      ∫ s in γ₁.a..γ₁.b, (∫ u in γ₂.a..γ₂.b, γ₂.speed u) * γ₁.speed s := by
    refine intervalIntegral.integral_mono_on γ₁.hab.le ?_
      (γ₁.intervalIntegrable_speed.const_mul _) fun s _ ↦ hinner s
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le γ₁.hab.le]
    exact (continuousOn_inner_right σ_x σ_t γ₁ γ₂).integrableOn_Icc
  calc
    varifoldInner σ_x σ_t γ₁ γ₂ ≤
        ∫ s in γ₁.a..γ₁.b, (∫ u in γ₂.a..γ₂.b, γ₂.speed u) * γ₁.speed s := hout
    _ = (∫ u in γ₂.a..γ₂.b, γ₂.speed u) * ∫ s in γ₁.a..γ₁.b, γ₁.speed s :=
        intervalIntegral.integral_const_mul _ _
    _ = γ₁.arcLength * γ₂.arcLength := mul_comm _ _

/-- Symmetry of the oriented varifold inner product:
$\langle \mu_{\gamma_1}, \mu_{\gamma_2} \rangle_{W^\ast} =
\langle \mu_{\gamma_2}, \mu_{\gamma_1} \rangle_{W^\ast}$. -/
theorem varifoldInner_symm (σ_x σ_t : ℝ) (γ₁ γ₂ : RegularCurve E) :
    varifoldInner σ_x σ_t γ₁ γ₂ = varifoldInner σ_x σ_t γ₂ γ₁ := by
  rw [varifoldInner_def, varifoldInner_def, intervalIntegral.integral_of_le γ₁.hab.le,
    intervalIntegral.integral_of_le γ₂.hab.le]
  simp_rw [intervalIntegral.integral_of_le γ₂.hab.le, intervalIntegral.integral_of_le γ₁.hab.le]
  have hint : Integrable
      (Function.uncurry fun s u ↦
        varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u) *
          γ₂.speed u * γ₁.speed s)
      ((volume.restrict (Ioc γ₁.a γ₁.b)).prod (volume.restrict (Ioc γ₂.a γ₂.b))) := by
    have hcomp : IsCompact (Icc γ₁.a γ₁.b ×ˢ Icc γ₂.a γ₂.b) := isCompact_Icc.prod isCompact_Icc
    have hcont : ContinuousOn
        (Function.uncurry fun s u ↦
          varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u) *
            γ₂.speed u * γ₁.speed s)
        (Icc γ₁.a γ₁.b ×ˢ Icc γ₂.a γ₂.b) := by
      have hk : ContinuousOn (fun p : ℝ × ℝ ↦
          varifoldKernel σ_x σ_t (γ₁ p.1) (γ₁.unitTangent p.1) (γ₂ p.2) (γ₂.unitTangent p.2))
          (Icc γ₁.a γ₁.b ×ˢ Icc γ₂.a γ₂.b) := by
        simp only [varifoldKernel_def]
        exact (Real.continuous_exp.comp_continuousOn
            ((((γ₁.continuousOn.comp continuousOn_fst (fun _ h ↦ (mem_prod.mp h).1)).sub
              (γ₂.continuousOn.comp continuousOn_snd
                (fun _ h ↦ (mem_prod.mp h).2))).norm.pow 2).neg.div_const _)).mul
          (Real.continuous_exp.comp_continuousOn
            ((((γ₁.continuousOn_unitTangent.comp continuousOn_fst
                (fun _ h ↦ (mem_prod.mp h).1)).sub
              (γ₂.continuousOn_unitTangent.comp continuousOn_snd
                (fun _ h ↦ (mem_prod.mp h).2))).norm.pow 2).neg.div_const _))
      exact (hk.mul (γ₂.continuousOn_speed.comp continuousOn_snd (fun _ h ↦ (mem_prod.mp h).2))).mul
        (γ₁.continuousOn_speed.comp continuousOn_fst (fun _ h ↦ (mem_prod.mp h).1))
    rw [Measure.prod_restrict]
    exact (hcont.integrableOn_compact hcomp).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [MeasureTheory.integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  rw [varifoldKernel_symm]; ring

/-- Symmetry of the squared oriented varifold distance:
$d_{W^\ast}(\gamma_1, \gamma_2)^2 = d_{W^\ast}(\gamma_2, \gamma_1)^2$. -/
theorem varifoldDistSq_symm (σ_x σ_t : ℝ) (γ₁ γ₂ : RegularCurve E) :
    varifoldDistSq σ_x σ_t γ₁ γ₂ = varifoldDistSq σ_x σ_t γ₂ γ₁ := by
  rw [varifoldDistSq_def, varifoldDistSq_def, varifoldInner_symm σ_x σ_t γ₁ γ₂]; ring

/-- Additivity of the oriented varifold inner product under left curve subdivision. -/
theorem varifoldInner_subcurve_add_left (σ_x σ_t : ℝ) (γ₁ γ₂ : RegularCurve E) {c : ℝ}
    (hac : γ₁.a < c) (hcb : c < γ₁.b) :
    varifoldInner σ_x σ_t (γ₁.subcurve le_rfl hac hcb.le) γ₂ +
      varifoldInner σ_x σ_t (γ₁.subcurve hac.le hcb le_rfl) γ₂ =
      varifoldInner σ_x σ_t γ₁ γ₂ := by
  let F : ℝ → ℝ := fun s ↦ ∫ u in γ₂.a..γ₂.b,
    varifoldKernel σ_x σ_t (γ₁ s) (γ₁.unitTangent s) (γ₂ u) (γ₂.unitTangent u) *
      γ₂.speed u * γ₁.speed s
  have hF_int : IntervalIntegrable F volume γ₁.a γ₁.b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le γ₁.hab.le).mpr
      (continuousOn_inner_right σ_x σ_t γ₁ γ₂).integrableOn_Icc
  have h1 : varifoldInner σ_x σ_t (γ₁.subcurve le_rfl hac hcb.le) γ₂ = ∫ s in γ₁.a..c, F s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      dsimp only [RegularCurve.subcurve] at hs; rw [uIcc_of_le hac.le] at hs
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [γ₁.unitTangent_subcurve le_rfl hac hcb.le hs, γ₁.speed_subcurve le_rfl hac hcb.le hs]
      rfl
  have h2 : varifoldInner σ_x σ_t (γ₁.subcurve hac.le hcb le_rfl) γ₂ = ∫ s in c..γ₁.b, F s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      dsimp only [RegularCurve.subcurve] at hs; rw [uIcc_of_le hcb.le] at hs
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [γ₁.unitTangent_subcurve hac.le hcb le_rfl hs, γ₁.speed_subcurve hac.le hcb le_rfl hs]
      rfl
  rw [h1, h2, intervalIntegral.integral_add_adjacent_intervals
    (hF_int.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le hac.le hcb.le)))
    (hF_int.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le hac.le hcb.le))),
    varifoldInner_def]

/-- Additivity of the oriented varifold inner product under right curve subdivision. -/
theorem varifoldInner_subcurve_add_right (σ_x σ_t : ℝ) (γ₁ γ₂ : RegularCurve E) {c : ℝ}
    (hac : γ₂.a < c) (hcb : c < γ₂.b) :
    varifoldInner σ_x σ_t γ₁ (γ₂.subcurve le_rfl hac hcb.le) +
      varifoldInner σ_x σ_t γ₁ (γ₂.subcurve hac.le hcb le_rfl) =
      varifoldInner σ_x σ_t γ₁ γ₂ := by
  rw [varifoldInner_symm σ_x σ_t γ₁ _, varifoldInner_symm σ_x σ_t γ₁ _,
    varifoldInner_symm σ_x σ_t γ₁ γ₂]
  exact varifoldInner_subcurve_add_left σ_x σ_t γ₂ γ₁ hac hcb

private noncomputable def gaussLip (σ : ℝ) : ℝ :=
  if σ = 0 then 0 else 2 / |σ|

private lemma gaussLip_nonneg (σ : ℝ) : 0 ≤ gaussLip σ := by
  unfold gaussLip
  split_ifs <;> positivity

private lemma abs_exp_neg_sq_div_sub_le (σ r₁ r₂ : ℝ) :
    |Real.exp (-r₁ ^ 2 / σ ^ 2) - Real.exp (-r₂ ^ 2 / σ ^ 2)| ≤ gaussLip σ * |r₁ - r₂| := by
  by_cases hσ : σ = 0
  · simp [hσ, gaussLip]
  · let g : ℝ → ℝ := fun r ↦ Real.exp (-r ^ 2 / σ ^ 2)
    let g' : ℝ → ℝ := fun r ↦ (-2 * r / σ ^ 2) * Real.exp (-r ^ 2 / σ ^ 2)
    have hg : ∀ r : ℝ, HasDerivAt g (g' r) r := fun r ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / σ ^ 2) (-2 * r / σ ^ 2) r := by
        have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
          simpa using HasDerivAt.fun_pow (hasDerivAt_id r) 2
        simpa [neg_mul, neg_div] using (hsq.neg.div_const (σ ^ 2))
      convert (Real.hasDerivAt_exp _).comp r h1 using 1
      · ext x; simp [g, div_eq_mul_inv]
      · dsimp [g']; ring
    have hg'_bound : ∀ r : ℝ, ‖g' r‖ ≤ gaussLip σ := fun r ↦ by
      dsimp only [g']
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sq,
        abs_of_pos (Real.exp_pos _)]
      let u : ℝ := |r| / |σ|
      have hu_nonneg : 0 ≤ u := div_nonneg (abs_nonneg r) (abs_nonneg σ)
      have hu_exp : u * Real.exp (-u ^ 2) ≤ 1 := by
        have h1 : u ≤ 1 + u ^ 2 := by nlinarith
        have h2 : 1 + u ^ 2 ≤ Real.exp (u ^ 2) := by
          linarith [Real.add_one_le_exp (u ^ 2)]
        have h3 : u ≤ Real.exp (u ^ 2) := h1.trans h2
        calc
          u * Real.exp (-u ^ 2) ≤ Real.exp (u ^ 2) * Real.exp (-u ^ 2) :=
            mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hrew_arg : -r ^ 2 / σ ^ 2 = -u ^ 2 := by
        dsimp only [u]
        rw [div_pow, sq_abs, sq_abs, neg_div]
      have hrew_pref : 2 * |r| / σ ^ 2 = (2 / |σ|) * u := by
        rw [← sq_abs σ]; dsimp only [u]; ring
      rw [hrew_arg, hrew_pref, mul_assoc]
      have hlip : gaussLip σ = 2 / |σ| := by simp [gaussLip, hσ]
      rw [hlip]
      calc
        (2 / |σ|) * (u * Real.exp (-u ^ 2)) ≤ (2 / |σ|) * 1 :=
          mul_le_mul_of_nonneg_left hu_exp (by positivity)
        _ = 2 / |σ| := mul_one _
    have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ ↦ (hg r).hasDerivWithinAt) (fun r _ ↦ hg'_bound r) (mem_univ r₂) (mem_univ r₁)
    simpa [g, Real.norm_eq_abs] using hmvt

omit [InnerProductSpace ℝ E] in
private lemma abs_varifoldKernel_sub_le (σ_x σ_t : ℝ) (x₁ x₁' x₂ x₂' t₁ t₁' t₂ t₂' : E) :
    |varifoldKernel σ_x σ_t x₁ t₁ x₂ t₂ - varifoldKernel σ_x σ_t x₁' t₁' x₂' t₂'| ≤
      gaussLip σ_x * (‖x₁ - x₁'‖ + ‖x₂ - x₂'‖) +
      gaussLip σ_t * (‖t₁ - t₁'‖ + ‖t₂ - t₂'‖) := by
  rw [varifoldKernel_def, varifoldKernel_def]
  set ax := Real.exp (-‖x₁ - x₂‖ ^ 2 / σ_x ^ 2)
  set ax' := Real.exp (-‖x₁' - x₂'‖ ^ 2 / σ_x ^ 2)
  set at_ := Real.exp (-‖t₁ - t₂‖ ^ 2 / σ_t ^ 2)
  set at' := Real.exp (-‖t₁' - t₂'‖ ^ 2 / σ_t ^ 2)
  have hax'_nonneg : 0 ≤ ax' := (Real.exp_pos _).le
  have hax'_le : ax' ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _))
  have hat_nonneg : 0 ≤ at_ := (Real.exp_pos _).le
  have hat_le : at_ ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _))
  have hsplit : ax * at_ - ax' * at' = (ax - ax') * at_ + ax' * (at_ - at') := by ring
  have hx_lip : |ax - ax'| ≤ gaussLip σ_x * (‖x₁ - x₁'‖ + ‖x₂ - x₂'‖) := by
    have h1 := abs_exp_neg_sq_div_sub_le σ_x ‖x₁ - x₂‖ ‖x₁' - x₂'‖
    have h2 : |‖x₁ - x₂‖ - ‖x₁' - x₂'‖| ≤ ‖x₁ - x₁'‖ + ‖x₂ - x₂'‖ := by
      have hsub : (x₁ - x₂) - (x₁' - x₂') = (x₁ - x₁') - (x₂ - x₂') := by abel
      calc
        |‖x₁ - x₂‖ - ‖x₁' - x₂'‖| ≤ ‖(x₁ - x₂) - (x₁' - x₂')‖ := abs_norm_sub_norm_le _ _
        _ = ‖(x₁ - x₁') - (x₂ - x₂')‖ := by rw [hsub]
        _ ≤ ‖x₁ - x₁'‖ + ‖x₂ - x₂'‖ := norm_sub_le _ _
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (gaussLip_nonneg σ_x))
  have ht_lip : |at_ - at'| ≤ gaussLip σ_t * (‖t₁ - t₁'‖ + ‖t₂ - t₂'‖) := by
    have h1 := abs_exp_neg_sq_div_sub_le σ_t ‖t₁ - t₂‖ ‖t₁' - t₂'‖
    have h2 : |‖t₁ - t₂‖ - ‖t₁' - t₂'‖| ≤ ‖t₁ - t₁'‖ + ‖t₂ - t₂'‖ := by
      have hsub : (t₁ - t₂) - (t₁' - t₂') = (t₁ - t₁') - (t₂ - t₂') := by abel
      calc
        |‖t₁ - t₂‖ - ‖t₁' - t₂'‖| ≤ ‖(t₁ - t₂) - (t₁' - t₂')‖ := abs_norm_sub_norm_le _ _
        _ = ‖(t₁ - t₁') - (t₂ - t₂')‖ := by rw [hsub]
        _ ≤ ‖t₁ - t₁'‖ + ‖t₂ - t₂'‖ := norm_sub_le _ _
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (gaussLip_nonneg σ_t))
  calc
    |ax * at_ - ax' * at'|
      = |(ax - ax') * at_ + ax' * (at_ - at')| := by rw [hsplit]
    _ ≤ |(ax - ax') * at_| + |ax' * (at_ - at')| := abs_add_le _ _
    _ = |ax - ax'| * at_ + ax' * |at_ - at'| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hat_nonneg, abs_of_nonneg hax'_nonneg]
    _ ≤ |ax - ax'| * 1 + 1 * |at_ - at'| :=
        add_le_add (mul_le_mul_of_nonneg_left hat_le (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hax'_le (abs_nonneg _))
    _ = |ax - ax'| + |at_ - at'| := by ring
    _ ≤ gaussLip σ_x * (‖x₁ - x₁'‖ + ‖x₂ - x₂'‖) +
          gaussLip σ_t * (‖t₁ - t₁'‖ + ‖t₂ - t₂'‖) := add_le_add hx_lip ht_lip

private lemma pushforward_kinematics_bound (γ : RegularCurve E)
    {m M : ℝ} (hm : 0 < m) (hm_le : ∀ u ∈ Icc γ.a γ.b, m ≤ γ.speed u)
    (hM_le : ∀ u ∈ Icc γ.a γ.b, γ.speed u ≤ M)
    {ϕ : E → E} (hϕ : ContDiff ℝ 2 ϕ) {δ_x δ_t : ℝ} (hδt_nonneg : 0 ≤ δ_t) (hδt_half : δ_t ≤ 1 / 2)
    (hval : ∀ u ∈ Icc γ.a γ.b, ‖ϕ (γ u) - γ u‖ ≤ δ_x)
    (hdif : ∀ u ∈ Icc γ.a γ.b, ‖fderiv ℝ ϕ (γ u) - ContinuousLinearMap.id ℝ E‖ ≤ δ_t) :
    ∃ hreg : ∀ t ∈ Icc γ.a γ.b, fderiv ℝ ϕ (γ t) (γ.velocity t) ≠ 0,
      ∀ u ∈ Icc γ.a γ.b,
        ‖(γ.pushforward ϕ hϕ hreg) u - γ u‖ ≤ δ_x ∧
        |(γ.pushforward ϕ hϕ hreg).speed u - γ.speed u| ≤ M * δ_t ∧
        (γ.pushforward ϕ hϕ hreg).speed u ≤ 2 * M ∧
        ‖(γ.pushforward ϕ hϕ hreg).unitTangent u - γ.unitTangent u‖ ≤ (4 * M / m) * δ_t := by
  have hvel_diff : ∀ u ∈ Icc γ.a γ.b,
      ‖fderiv ℝ ϕ (γ u) (γ.velocity u) - γ.velocity u‖ ≤ M * δ_t := by
    intro u hu
    have h1 : fderiv ℝ ϕ (γ u) (γ.velocity u) - γ.velocity u =
        (fderiv ℝ ϕ (γ u) - ContinuousLinearMap.id ℝ E) (γ.velocity u) := by
      simp [sub_apply]
    rw [h1]
    calc
      ‖(fderiv ℝ ϕ (γ u) - ContinuousLinearMap.id ℝ E) (γ.velocity u)‖
        ≤ ‖fderiv ℝ ϕ (γ u) - ContinuousLinearMap.id ℝ E‖ * ‖γ.velocity u‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ ϕ (γ u) - ContinuousLinearMap.id ℝ E‖ * γ.speed u := by
          rw [← RegularCurve.speed_def]
      _ ≤ δ_t * M := mul_le_mul (hdif u hu) (hM_le u hu) (γ.speed_nonneg u) hδt_nonneg
      _ = M * δ_t := mul_comm _ _
  have hreg : ∀ u ∈ Icc γ.a γ.b, fderiv ℝ ϕ (γ u) (γ.velocity u) ≠ 0 := by
    intro u hu hzero
    have hd := hvel_diff u hu
    rw [hzero, zero_sub, norm_neg, ← RegularCurve.speed_def] at hd
    have hM_pos : 0 < M := lt_of_lt_of_le hm ((hm_le u hu).trans (hM_le u hu))
    have h1 : γ.speed u ≤ M * (1 / 2) := hd.trans (mul_le_mul_of_nonneg_left hδt_half hM_pos.le)
    have h2 : ‖fderiv ℝ ϕ (γ u) (γ.velocity u) - γ.velocity u‖ ≤ (1 / 2) * γ.speed u := by
      have h1' : ‖(fderiv ℝ ϕ (γ u) - ContinuousLinearMap.id ℝ E) (γ.velocity u)‖ ≤
          (1 / 2) * γ.speed u :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right ((hdif u hu).trans hδt_half) (γ.speed_nonneg u))
      simpa [sub_apply] using h1'
    rw [hzero, zero_sub, norm_neg, ← RegularCurve.speed_def] at h2
    linarith [hm_le u hu]
  refine ⟨hreg, fun u hu ↦ ?_⟩
  let γ' := γ.pushforward ϕ hϕ hreg
  have hvel' : γ'.velocity u = fderiv ℝ ϕ (γ u) (γ.velocity u) :=
    γ.pushforward_velocity ϕ hϕ hreg hu
  have hspd_diff : |γ'.speed u - γ.speed u| ≤ M * δ_t := by
    rw [RegularCurve.speed_def, RegularCurve.speed_def, hvel']
    exact (abs_norm_sub_norm_le _ _).trans (hvel_diff u hu)
  have hM_pos : 0 < M := lt_of_lt_of_le hm ((hm_le u hu).trans (hM_le u hu))
  have hspd'_ub : γ'.speed u ≤ 2 * M := by
    have habs := abs_le.mp hspd_diff
    have h1 : γ'.speed u ≤ γ.speed u + M * δ_t := by linarith [habs.2]
    have h2 : M * δ_t ≤ M * (1 / 2) := mul_le_mul_of_nonneg_left hδt_half hM_pos.le
    linarith [hM_le u hu]
  have hspd'_lb : m / 2 ≤ γ'.speed u := by
    have h1 : ‖(fderiv ℝ ϕ (γ u) - ContinuousLinearMap.id ℝ E) (γ.velocity u)‖ ≤
        (1 / 2) * γ.speed u :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((hdif u hu).trans hδt_half) (γ.speed_nonneg u))
    have h2 : ‖γ'.velocity u - γ.velocity u‖ ≤ (1 / 2) * γ.speed u := by
      rw [hvel']; simpa [sub_apply] using h1
    have h3 : γ.speed u - γ'.speed u ≤ ‖γ'.velocity u - γ.velocity u‖ := by
      rw [RegularCurve.speed_def, RegularCurve.speed_def]
      exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact abs_norm_sub_norm_le _ _)
    linarith [hm_le u hu]
  have htan_diff : ‖γ'.unitTangent u - γ.unitTangent u‖ ≤ (4 * M / m) * δ_t := by
    rw [RegularCurve.unitTangent_def, RegularCurve.unitTangent_def]
    have hsplit : (γ'.speed u)⁻¹ • γ'.velocity u - (γ.speed u)⁻¹ • γ.velocity u =
        (γ'.speed u)⁻¹ • (γ'.velocity u - γ.velocity u) +
        ((γ'.speed u)⁻¹ - (γ.speed u)⁻¹) • γ.velocity u := by
      rw [smul_sub, sub_smul]; abel
    have hspd'_pos : 0 < γ'.speed u := lt_of_lt_of_le (by positivity) hspd'_lb
    have hspd_pos : 0 < γ.speed u := lt_of_lt_of_le hm (hm_le u hu)
    have hinv_id : |(γ'.speed u)⁻¹ - (γ.speed u)⁻¹| * γ.speed u =
        |γ.speed u - γ'.speed u| / γ'.speed u := by
      rw [inv_sub_inv hspd'_pos.ne' hspd_pos.ne', abs_div, abs_mul,
        abs_of_pos hspd'_pos, abs_of_pos hspd_pos, div_mul_eq_mul_div,
        mul_div_mul_right _ _ hspd_pos.ne']
    have hterm1 : ‖(γ'.speed u)⁻¹ • (γ'.velocity u - γ.velocity u)‖ ≤
        (2 / m) * (M * δ_t) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hspd'_pos), inv_mul_eq_div]
      calc
        ‖γ'.velocity u - γ.velocity u‖ / γ'.speed u
          ≤ (M * δ_t) / (m / 2) :=
            div_le_div₀ (by positivity) (hvel' ▸ hvel_diff u hu) (by positivity) hspd'_lb
        _ = (2 / m) * (M * δ_t) := by ring
    have hterm2 : ‖((γ'.speed u)⁻¹ - (γ.speed u)⁻¹) • γ.velocity u‖ ≤
        (2 / m) * (M * δ_t) := by
      rw [norm_smul, Real.norm_eq_abs, ← RegularCurve.speed_def, hinv_id]
      calc
        |γ.speed u - γ'.speed u| / γ'.speed u
          ≤ (M * δ_t) / (m / 2) :=
            div_le_div₀ (by positivity) (by rwa [abs_sub_comm]) (by positivity) hspd'_lb
        _ = (2 / m) * (M * δ_t) := by ring
    calc
      ‖(γ'.speed u)⁻¹ • γ'.velocity u - (γ.speed u)⁻¹ • γ.velocity u‖
        ≤ ‖(γ'.speed u)⁻¹ • (γ'.velocity u - γ.velocity u)‖ +
            ‖((γ'.speed u)⁻¹ - (γ.speed u)⁻¹) • γ.velocity u‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ (2 / m) * (M * δ_t) + (2 / m) * (M * δ_t) := add_le_add hterm1 hterm2
      _ = (4 * M / m) * δ_t := by ring
  exact ⟨hval u hu, hspd_diff, hspd'_ub, htan_diff⟩

/-- Quantitative stability of `varifoldDistSq` under $C^2$ perturbations $\phi$ close to
$\mathrm{id}$ in $C^1$ norm along $\gamma_2$ (Section 2.1, Equation (7)). -/
theorem varifoldDistSq_diffeo_stability_of_norm_lt (σ_x σ_t : ℝ) (γ₁ γ₂ : RegularCurve E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (ϕ : E → E) (hϕ : ContDiff ℝ 2 ϕ),
      (∀ u ∈ Icc γ₂.a γ₂.b, ‖ϕ (γ₂ u) - γ₂ u‖ < δ) →
      (∀ u ∈ Icc γ₂.a γ₂.b, ‖fderiv ℝ ϕ (γ₂ u) - ContinuousLinearMap.id ℝ E‖ < δ) →
      ∃ hreg : ∀ t ∈ Icc γ₂.a γ₂.b, fderiv ℝ ϕ (γ₂ t) (γ₂.velocity t) ≠ 0,
        |varifoldDistSq σ_x σ_t γ₁ (γ₂.pushforward ϕ hϕ hreg) -
          varifoldDistSq σ_x σ_t γ₁ γ₂| < ε := by
  obtain ⟨m, hm, hm_le⟩ := γ₂.exists_speed_ge
  obtain ⟨M₁_raw, hM₁_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn γ₁.continuousOn_speed
  obtain ⟨M₂_raw, hM₂_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn γ₂.continuousOn_speed
  let M₁ : ℝ := max M₁_raw 1
  let M₂ : ℝ := max M₂_raw 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM₁_le : ∀ s ∈ Icc γ₁.a γ₁.b, γ₁.speed s ≤ M₁ := fun s hs ↦ by
    have hb := hM₁_raw s hs
    rw [Real.norm_of_nonneg (γ₁.speed_nonneg s)] at hb
    exact hb.trans (le_max_left _ _)
  have hM₂_le : ∀ u ∈ Icc γ₂.a γ₂.b, γ₂.speed u ≤ M₂ := fun u hu ↦ by
    have hb := hM₂_raw u hu
    rw [Real.norm_of_nonneg (γ₂.speed_nonneg u)] at hb
    exact hb.trans (le_max_left _ _)
  let L₁ : ℝ := γ₁.b - γ₁.a
  let L₂ : ℝ := γ₂.b - γ₂.a
  have hL₁_pos : 0 < L₁ := sub_pos.mpr γ₁.hab
  have hL₂_pos : 0 < L₂ := sub_pos.mpr γ₂.hab
  let K_step : ℝ := 2 * (gaussLip σ_x + gaussLip σ_t * (4 * M₂ / m)) * M₂ + M₂
  have hK_step_nonneg : 0 ≤ K_step := by
    have := gaussLip_nonneg σ_x
    have := gaussLip_nonneg σ_t
    positivity
  let C_tot : ℝ := 4 * L₂ ^ 2 * M₂ * K_step + 2 * L₁ * L₂ * M₁ * K_step + 1
  have hC_tot_pos : 0 < C_tot := by positivity
  let δ : ℝ := min (1 / 2) (ε / (2 * C_tot))
  refine ⟨δ, lt_min (by norm_num) (by positivity), fun ϕ hϕ hval hdif ↦ ?_⟩
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_nonneg : 0 ≤ δ := (lt_min (by norm_num) (by positivity)).le
  obtain ⟨hreg, hkin⟩ := pushforward_kinematics_bound γ₂ hm hm_le hM₂_le hϕ hδ_nonneg hδ_le_half
    (fun u hu ↦ (hval u hu).le) (fun u hu ↦ (hdif u hu).le)
  let γ₂' := γ₂.pushforward ϕ hϕ hreg
  have hpair_bd : ∀ (α : RegularCurve E) (M_α : ℝ) (_hM_α_pos : 0 < M_α)
      (hM_α_le : ∀ s ∈ Icc α.a α.b, α.speed s ≤ M_α)
      (β₁ β₂ : RegularCurve E) (hβ_a : β₁.a = γ₂.a) (hβ_b : β₁.b = γ₂.b)
      (hβ₂_a : β₂.a = γ₂.a) (hβ₂_b : β₂.b = γ₂.b)
      (hβ₁_spd : ∀ u ∈ Icc γ₂.a γ₂.b, β₁.speed u ≤ 2 * M₂)
      (hβ₂_spd : ∀ u ∈ Icc γ₂.a γ₂.b, β₂.speed u ≤ 2 * M₂)
      (hβ_diff : ∀ u ∈ Icc γ₂.a γ₂.b,
        ‖β₁ u - β₂ u‖ ≤ δ ∧
        |β₁.speed u - β₂.speed u| ≤ M₂ * δ ∧
        ‖β₁.unitTangent u - β₂.unitTangent u‖ ≤ (4 * M₂ / m) * δ),
      |varifoldInner σ_x σ_t α β₁ - varifoldInner σ_x σ_t α β₂| ≤
        (α.b - α.a) * L₂ * M_α * K_step * δ := by
    intro α M_α hM_α_pos hM_α_le β₁ β₂ hβ_a hβ_b hβ₂_a hβ₂_b hβ₁_spd hβ₂_spd hβ_diff
    rw [varifoldInner_def, varifoldInner_def]
    let f₁ : ℝ → ℝ := fun s ↦ ∫ u in γ₂.a..γ₂.b,
      varifoldKernel σ_x σ_t (α s) (α.unitTangent s) (β₁ u) (β₁.unitTangent u) *
        β₁.speed u * α.speed s
    let f₂ : ℝ → ℝ := fun s ↦ ∫ u in γ₂.a..γ₂.b,
      varifoldKernel σ_x σ_t (α s) (α.unitTangent s) (β₂ u) (β₂.unitTangent u) *
        β₂.speed u * α.speed s
    have houter_eq : (∫ s in α.a..α.b, ∫ u in β₁.a..β₁.b,
          varifoldKernel σ_x σ_t (α s) (α.unitTangent s) (β₁ u) (β₁.unitTangent u) *
            β₁.speed u * α.speed s) -
        (∫ s in α.a..α.b, ∫ u in β₂.a..β₂.b,
          varifoldKernel σ_x σ_t (α s) (α.unitTangent s) (β₂ u) (β₂.unitTangent u) *
            β₂.speed u * α.speed s) =
        ∫ s in α.a..α.b, (f₁ s - f₂ s) := by
      have h1 : (∫ s in α.a..α.b, ∫ u in β₁.a..β₁.b,
          varifoldKernel σ_x σ_t (α s) (α.unitTangent s) (β₁ u) (β₁.unitTangent u) *
            β₁.speed u * α.speed s) = ∫ s in α.a..α.b, f₁ s := by
        simp only [f₁, hβ_a, hβ_b]
      have h2 : (∫ s in α.a..α.b, ∫ u in β₂.a..β₂.b,
          varifoldKernel σ_x σ_t (α s) (α.unitTangent s) (β₂ u) (β₂.unitTangent u) *
            β₂.speed u * α.speed s) = ∫ s in α.a..α.b, f₂ s := by
        simp only [f₂, hβ₂_a, hβ₂_b]
      rw [h1, h2]
      refine (intervalIntegral.integral_sub ?_ ?_).symm
      · have hint : IntervalIntegrable (fun s ↦ ∫ u in β₁.a..β₁.b,
            varifoldKernel σ_x σ_t (α s) (α.unitTangent s) (β₁ u) (β₁.unitTangent u) *
              β₁.speed u * α.speed s) volume α.a α.b :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le α.hab.le).mpr
            (continuousOn_inner_right σ_x σ_t α β₁).integrableOn_Icc
        simpa only [f₁, hβ_a, hβ_b] using hint
      · have hint : IntervalIntegrable (fun s ↦ ∫ u in β₂.a..β₂.b,
            varifoldKernel σ_x σ_t (α s) (α.unitTangent s) (β₂ u) (β₂.unitTangent u) *
              β₂.speed u * α.speed s) volume α.a α.b :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le α.hab.le).mpr
            (continuousOn_inner_right σ_x σ_t α β₂).integrableOn_Icc
        simpa only [f₂, hβ₂_a, hβ₂_b] using hint
    rw [houter_eq]
    have hinner_bd : ∀ s ∈ Icc α.a α.b, ‖f₁ s - f₂ s‖ ≤ L₂ * M_α * K_step * δ := by
      intro s hs
      dsimp only [f₁, f₂]
      have hint₁ : IntervalIntegrable (fun u ↦
          varifoldKernel σ_x σ_t (α s) (α.unitTangent s) (β₁ u) (β₁.unitTangent u) *
            β₁.speed u * α.speed s) volume γ₂.a γ₂.b := by
        rw [← hβ_a, ← hβ_b]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le β₁.hab.le).mpr
          (continuousOn_integrand_right σ_x σ_t α β₁ s).integrableOn_Icc
      have hint₂ : IntervalIntegrable (fun u ↦
          varifoldKernel σ_x σ_t (α s) (α.unitTangent s) (β₂ u) (β₂.unitTangent u) *
            β₂.speed u * α.speed s) volume γ₂.a γ₂.b := by
        rw [← hβ₂_a, ← hβ₂_b]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le β₂.hab.le).mpr
          (continuousOn_integrand_right σ_x σ_t α β₂ s).integrableOn_Icc
      rw [← intervalIntegral.integral_sub hint₁ hint₂]
      have hpt : ∀ u ∈ uIoc γ₂.a γ₂.b,
          ‖varifoldKernel σ_x σ_t (α s) (α.unitTangent s) (β₁ u) (β₁.unitTangent u) *
              β₁.speed u * α.speed s -
            varifoldKernel σ_x σ_t (α s) (α.unitTangent s) (β₂ u) (β₂.unitTangent u) *
              β₂.speed u * α.speed s‖ ≤ M_α * K_step * δ := by
        intro u hu
        rw [uIoc_of_le γ₂.hab.le] at hu
        have hu' : u ∈ Icc γ₂.a γ₂.b := Ioc_subset_Icc_self hu
        obtain ⟨hx_d, hspd_d, htan_d⟩ := hβ_diff u hu'
        set k₁ := varifoldKernel σ_x σ_t (α s) (α.unitTangent s) (β₁ u) (β₁.unitTangent u)
        set k₂ := varifoldKernel σ_x σ_t (α s) (α.unitTangent s) (β₂ u) (β₂.unitTangent u)
        have hk_diff : |k₁ - k₂| ≤ (gaussLip σ_x + gaussLip σ_t * (4 * M₂ / m)) * δ := by
          have hk := abs_varifoldKernel_sub_le σ_x σ_t
            (α s) (α s) (β₁ u) (β₂ u)
            (α.unitTangent s) (α.unitTangent s) (β₁.unitTangent u) (β₂.unitTangent u)
          simp only [sub_self, norm_zero, zero_add] at hk
          calc
            |k₁ - k₂| ≤ gaussLip σ_x * ‖β₁ u - β₂ u‖ +
                gaussLip σ_t * ‖β₁.unitTangent u - β₂.unitTangent u‖ := hk
            _ ≤ gaussLip σ_x * δ + gaussLip σ_t * ((4 * M₂ / m) * δ) :=
                add_le_add
                  (mul_le_mul_of_nonneg_left hx_d (gaussLip_nonneg σ_x))
                  (mul_le_mul_of_nonneg_left htan_d (gaussLip_nonneg σ_t))
            _ = (gaussLip σ_x + gaussLip σ_t * (4 * M₂ / m)) * δ := by ring
        have hk₂_nonneg : 0 ≤ k₂ := (varifoldKernel_pos _ _ _ _ _ _).le
        have hk₂_le : k₂ ≤ 1 := varifoldKernel_le_one _ _ _ _ _ _
        have hterm : |k₁ * β₁.speed u - k₂ * β₂.speed u| ≤ K_step * δ := by
          have hsp : k₁ * β₁.speed u - k₂ * β₂.speed u =
              (k₁ - k₂) * β₁.speed u + k₂ * (β₁.speed u - β₂.speed u) := by ring
          calc
            |k₁ * β₁.speed u - k₂ * β₂.speed u|
              = |(k₁ - k₂) * β₁.speed u + k₂ * (β₁.speed u - β₂.speed u)| := by rw [hsp]
            _ ≤ |(k₁ - k₂) * β₁.speed u| + |k₂ * (β₁.speed u - β₂.speed u)| := abs_add_le _ _
            _ = |k₁ - k₂| * β₁.speed u + k₂ * |β₁.speed u - β₂.speed u| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (β₁.speed_nonneg u),
                  abs_of_nonneg hk₂_nonneg]
            _ ≤ ((gaussLip σ_x + gaussLip σ_t * (4 * M₂ / m)) * δ) * (2 * M₂) +
                  1 * (M₂ * δ) :=
                add_le_add
                  (mul_le_mul hk_diff (hβ₁_spd u hu') (β₁.speed_nonneg u) (by
                    have := gaussLip_nonneg σ_x; have := gaussLip_nonneg σ_t; positivity))
                  (mul_le_mul hk₂_le hspd_d (abs_nonneg _) zero_le_one)
            _ = K_step * δ := by dsimp [K_step]; ring
        rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (α.speed_nonneg s)]
        calc
          |k₁ * β₁.speed u - k₂ * β₂.speed u| * α.speed s
            ≤ (K_step * δ) * M_α :=
              mul_le_mul hterm (hM_α_le s hs) (α.speed_nonneg s) (by positivity)
          _ = M_α * K_step * δ := by ring
      calc
        ‖∫ u in γ₂.a..γ₂.b,
            (varifoldKernel σ_x σ_t (α s) (α.unitTangent s) (β₁ u) (β₁.unitTangent u) *
              β₁.speed u * α.speed s -
             varifoldKernel σ_x σ_t (α s) (α.unitTangent s) (β₂ u) (β₂.unitTangent u) *
              β₂.speed u * α.speed s)‖
          ≤ (M_α * K_step * δ) * |γ₂.b - γ₂.a| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hpt
        _ = L₂ * M_α * K_step * δ := by
            rw [abs_of_pos hL₂_pos]; dsimp [L₂]; ring
    have houter_pt : ∀ s ∈ uIoc α.a α.b, ‖f₁ s - f₂ s‖ ≤ L₂ * M_α * K_step * δ := by
      intro s hs
      rw [uIoc_of_le α.hab.le] at hs
      exact hinner_bd s (Ioc_subset_Icc_self hs)
    calc
      |∫ s in α.a..α.b, (f₁ s - f₂ s)|
        = ‖∫ s in α.a..α.b, (f₁ s - f₂ s)‖ := (Real.norm_eq_abs _).symm
      _ ≤ (L₂ * M_α * K_step * δ) * |α.b - α.a| :=
          intervalIntegral.norm_integral_le_of_norm_le_const houter_pt
      _ = (α.b - α.a) * L₂ * M_α * K_step * δ := by
          rw [abs_of_pos (sub_pos.mpr α.hab)]; ring
  have hγ₂'_spd : ∀ u ∈ Icc γ₂.a γ₂.b, γ₂'.speed u ≤ 2 * M₂ := fun u hu ↦
    (hkin u hu).2.2.1
  have hγ₂_spd2 : ∀ u ∈ Icc γ₂.a γ₂.b, γ₂.speed u ≤ 2 * M₂ := fun u hu ↦ by
    linarith [hM₂_le u hu, hM₂_pos]
  have hγ₂_diff : ∀ u ∈ Icc γ₂.a γ₂.b,
      ‖γ₂' u - γ₂ u‖ ≤ δ ∧ |γ₂'.speed u - γ₂.speed u| ≤ M₂ * δ ∧
      ‖γ₂'.unitTangent u - γ₂.unitTangent u‖ ≤ (4 * M₂ / m) * δ := fun u hu ↦
    ⟨(hkin u hu).1, (hkin u hu).2.1, (hkin u hu).2.2.2⟩
  have hcross : |varifoldInner σ_x σ_t γ₁ γ₂' - varifoldInner σ_x σ_t γ₁ γ₂| ≤
      L₁ * L₂ * M₁ * K_step * δ :=
    hpair_bd γ₁ M₁ hM₁_pos hM₁_le γ₂' γ₂ rfl rfl rfl rfl hγ₂'_spd hγ₂_spd2 hγ₂_diff
  have hself₁ : |varifoldInner σ_x σ_t γ₂' γ₂' - varifoldInner σ_x σ_t γ₂' γ₂| ≤
      L₂ * L₂ * (2 * M₂) * K_step * δ :=
    hpair_bd γ₂' (2 * M₂) (by positivity) hγ₂'_spd γ₂' γ₂ rfl rfl rfl rfl
      hγ₂'_spd hγ₂_spd2 hγ₂_diff
  have hself₂ : |varifoldInner σ_x σ_t γ₂' γ₂ - varifoldInner σ_x σ_t γ₂ γ₂| ≤
      L₂ * L₂ * (2 * M₂) * K_step * δ := by
    have h := hpair_bd γ₂ (2 * M₂) (by positivity) hγ₂_spd2 γ₂' γ₂ rfl rfl rfl rfl
      hγ₂'_spd hγ₂_spd2 hγ₂_diff
    rwa [varifoldInner_symm σ_x σ_t γ₂ γ₂'] at h
  refine ⟨hreg, ?_⟩
  rw [varifoldDistSq_def, varifoldDistSq_def]
  let d₁ : ℝ := varifoldInner σ_x σ_t γ₂' γ₂' - varifoldInner σ_x σ_t γ₂' γ₂
  let d₂ : ℝ := varifoldInner σ_x σ_t γ₂' γ₂ - varifoldInner σ_x σ_t γ₂ γ₂
  let d₃ : ℝ := varifoldInner σ_x σ_t γ₁ γ₂' - varifoldInner σ_x σ_t γ₁ γ₂
  have hsplit_dist :
      (varifoldInner σ_x σ_t γ₁ γ₁ + varifoldInner σ_x σ_t γ₂' γ₂' -
        2 * varifoldInner σ_x σ_t γ₁ γ₂') -
      (varifoldInner σ_x σ_t γ₁ γ₁ + varifoldInner σ_x σ_t γ₂ γ₂ -
        2 * varifoldInner σ_x σ_t γ₁ γ₂) = d₁ + d₂ - 2 * d₃ := by
    dsimp [d₁, d₂, d₃]; ring
  have htri : |d₁ + d₂ - 2 * d₃| ≤ |d₁| + |d₂| + 2 * |d₃| := by
    calc
      |d₁ + d₂ - 2 * d₃| ≤ |d₁ + d₂| + |2 * d₃| := abs_sub _ _
      _ ≤ |d₁| + |d₂| + 2 * |d₃| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact add_le_add (abs_add_le d₁ d₂) le_rfl
  have hδ_lt : δ < ε / C_tot := by
    have hle : δ ≤ ε / (2 * C_tot) := min_le_right _ _
    have hlt : ε / (2 * C_tot) < ε / C_tot :=
      div_lt_div_of_pos_left hε hC_tot_pos (by linarith)
    exact lt_of_le_of_lt hle hlt
  calc
    |(varifoldInner σ_x σ_t γ₁ γ₁ + varifoldInner σ_x σ_t γ₂' γ₂' -
        2 * varifoldInner σ_x σ_t γ₁ γ₂') -
      (varifoldInner σ_x σ_t γ₁ γ₁ + varifoldInner σ_x σ_t γ₂ γ₂ -
        2 * varifoldInner σ_x σ_t γ₁ γ₂)|
      = |d₁ + d₂ - 2 * d₃| := by rw [hsplit_dist]
    _ ≤ |d₁| + |d₂| + 2 * |d₃| := htri
    _ ≤ (L₂ * L₂ * (2 * M₂) * K_step * δ) + (L₂ * L₂ * (2 * M₂) * K_step * δ) +
          2 * (L₁ * L₂ * M₁ * K_step * δ) := by
        gcongr
    _ = (4 * L₂ ^ 2 * M₂ * K_step + 2 * L₁ * L₂ * M₁ * K_step) * δ := by ring
    _ ≤ C_tot * δ := mul_le_mul_of_nonneg_right (by dsimp [C_tot]; linarith) hδ_nonneg
    _ < C_tot * (ε / C_tot) := mul_lt_mul_of_pos_left hδ_lt hC_tot_pos
    _ = ε := mul_div_cancel₀ ε hC_tot_pos.ne'

/-- **Diffeomorphism stability of squared varifold distance** (Section 2.1, Equation (7),
): for any two regular $C^2$ curves $\gamma_1, \gamma_2$ and any family of
$C^2$ maps $\phi_i$ converging uniformly along $\gamma_2$ to $\mathrm{id}$ in value and
differential along a filter $l$, eventually $\phi_i \circ \gamma_2$ is a regular curve and
$d_{W^\ast}(\gamma_1, \phi_i \circ \gamma_2)^2 \to d_{W^\ast}(\gamma_1, \gamma_2)^2$. -/
theorem varifoldDistSq_diffeo_stability {ι : Type*} {l : Filter ι}
    (σ_x σ_t : ℝ) (γ₁ γ₂ : RegularCurve E)
    (ϕ : ι → E → E) (hϕ : ∀ i, ContDiff ℝ 2 (ϕ i))
    (hval : ∀ ε > 0, ∀ᶠ i in l, ∀ u ∈ Icc γ₂.a γ₂.b, ‖ϕ i (γ₂ u) - γ₂ u‖ < ε)
    (hdif : ∀ ε > 0, ∀ᶠ i in l,
      ∀ u ∈ Icc γ₂.a γ₂.b, ‖fderiv ℝ (ϕ i) (γ₂ u) - ContinuousLinearMap.id ℝ E‖ < ε) :
    (∀ᶠ i in l, ∀ t ∈ Icc γ₂.a γ₂.b, fderiv ℝ (ϕ i) (γ₂ t) (γ₂.velocity t) ≠ 0) ∧
    ∀ ε > 0, ∀ᶠ i in l,
      ∃ hreg : ∀ t ∈ Icc γ₂.a γ₂.b, fderiv ℝ (ϕ i) (γ₂ t) (γ₂.velocity t) ≠ 0,
        |varifoldDistSq σ_x σ_t γ₁ (γ₂.pushforward (ϕ i) (hϕ i) hreg) -
          varifoldDistSq σ_x σ_t γ₁ γ₂| < ε := by
  refine ⟨?_, ?_⟩
  · obtain ⟨δ, hδ, hstab⟩ := varifoldDistSq_diffeo_stability_of_norm_lt σ_x σ_t γ₁ γ₂ zero_lt_one
    filter_upwards [hval δ hδ, hdif δ hδ] with i hvi hdi
    obtain ⟨hreg, _⟩ := hstab (ϕ i) (hϕ i) hvi hdi
    exact hreg
  · intro ε hε
    obtain ⟨δ, hδ, hstab⟩ := varifoldDistSq_diffeo_stability_of_norm_lt σ_x σ_t γ₁ γ₂ hε
    filter_upwards [hval δ hδ, hdif δ hδ] with i hvi hdi
    exact hstab (ϕ i) (hϕ i) hvi hdi

/-- Hilbert-space norm squared $\left\|\sum_{p} c_p \mu_{\gamma_p}\right\|_{W^\ast}^2
= \sum_{p, q} c_p c_q \langle \mu_{\gamma_p}, \mu_{\gamma_q} \rangle_{W^\ast}$
of a finite signed linear combination of oriented curve varifolds. -/
noncomputable def varifoldChainNormSq {ι : Type*} [Fintype ι]
    (σ_x σ_t : ℝ) (c : ι → ℝ) (γ : ι → RegularCurve E) : ℝ :=
  ∑ p : ι, ∑ q : ι, c p * c q * varifoldInner σ_x σ_t (γ p) (γ q)

lemma varifoldChainNormSq_def {ι : Type*} [Fintype ι]
    (σ_x σ_t : ℝ) (c : ι → ℝ) (γ : ι → RegularCurve E) :
    varifoldChainNormSq σ_x σ_t c γ =
      ∑ p : ι, ∑ q : ι, c p * c q * varifoldInner σ_x σ_t (γ p) (γ q) := rfl

/-- Diagonal plus off-diagonal expansion of `varifoldChainNormSq` over `Fin m`. -/
theorem varifoldChainNormSq_fin_eq {m : ℕ}
    (σ_x σ_t : ℝ) (c : Fin m → ℝ) (γ : Fin m → RegularCurve E) :
    varifoldChainNormSq σ_x σ_t c γ =
      (∑ p : Fin m, c p ^ 2 * varifoldInner σ_x σ_t (γ p) (γ p)) +
        2 * ∑ p : Fin m, ∑ q ∈ Finset.univ.filter (fun q : Fin m ↦ p < q),
          c p * c q * varifoldInner σ_x σ_t (γ p) (γ q) := by
  unfold varifoldChainNormSq
  have hsplit : ∀ p : Fin m,
      (∑ q : Fin m, c p * c q * varifoldInner σ_x σ_t (γ p) (γ q)) =
        c p ^ 2 * varifoldInner σ_x σ_t (γ p) (γ p) +
        (∑ q ∈ Finset.univ.filter (fun q : Fin m ↦ p < q),
          c p * c q * varifoldInner σ_x σ_t (γ p) (γ q)) +
        (∑ q ∈ Finset.univ.filter (fun q : Fin m ↦ q < p),
          c p * c q * varifoldInner σ_x σ_t (γ p) (γ q)) := by
    intro p
    have huniv : (Finset.univ : Finset (Fin m)) =
        insert p (Finset.univ.filter (fun q ↦ p < q) ∪ Finset.univ.filter (fun q ↦ q < p)) := by
      ext q; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy q p with hlt | heq | hgt
      · exact Or.inr (Or.inr hlt)
      · exact Or.inl heq
      · exact Or.inr (Or.inl hgt)
    have hdisj1 : p ∉ Finset.univ.filter (fun q : Fin m ↦ p < q) ∪
        Finset.univ.filter (fun q : Fin m ↦ q < p) := by simp
    have hdisj2 : Disjoint (Finset.univ.filter (fun q : Fin m ↦ p < q))
        (Finset.univ.filter (fun q : Fin m ↦ q < p)) := by
      rw [Finset.disjoint_filter]; intro q _ h1 h2; exact lt_asymm h1 h2
    conv_lhs => rw [huniv, Finset.sum_insert hdisj1, Finset.sum_union hdisj2]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ p : Fin m, ∑ q ∈ Finset.univ.filter (fun q : Fin m ↦ q < p),
        c p * c q * varifoldInner σ_x σ_t (γ p) (γ q)) =
      ∑ p : Fin m, ∑ q ∈ Finset.univ.filter (fun q : Fin m ↦ p < q),
        c p * c q * varifoldInner σ_x σ_t (γ p) (γ q) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs with h
    · rw [varifoldInner_symm σ_x σ_t (γ q) (γ p)]; ring
    · rfl
  rw [hswap]; ring

end VarifoldInnerDist

section MethodDefinitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Nadaraya--Watson kernel-smoothed backward RNA velocity field on $E$
(Section 3, Step 2, Equation (8)):
$V(y) = -\sum_{i} \frac{K(y, x_i)}{\sum_j K(y, x_j)} v_i$. -/
noncomputable def nadarayaWatsonVelocity {ι : Type*} [Fintype ι]
    (K : E → E → ℝ) (x v : ι → E) (y : E) : E :=
  -(∑ i : ι, (K y (x i) / ∑ j : ι, K y (x j)) • v i)

/-- Pairwise dissimilarity matrix $\Delta_{ij} = d_{W^\ast}(\gamma_i, \gamma_j)^2$
defined as the squared oriented varifold distance between integral curves
(Section 3, Step 3, Equation (9), and Section 4.2). -/
noncomputable def dissimilarityMatrix {ι : Type*}
    (σ_x σ_t : ℝ) (γ : ι → RegularCurve E) (i j : ι) : ℝ :=
  varifoldDistSq σ_x σ_t (γ i) (γ j)

lemma dissimilarityMatrix_def {ι : Type*}
    (σ_x σ_t : ℝ) (γ : ι → RegularCurve E) (i j : ι) :
    dissimilarityMatrix σ_x σ_t γ i j = varifoldDistSq σ_x σ_t (γ i) (γ j) := rfl

@[simp] lemma dissimilarityMatrix_self {ι : Type*}
    (σ_x σ_t : ℝ) (γ : ι → RegularCurve E) (i : ι) :
    dissimilarityMatrix σ_x σ_t γ i i = 0 :=
  varifoldDistSq_self σ_x σ_t (γ i)

end MethodDefinitions

end Papers.arxiv_2604_02380
