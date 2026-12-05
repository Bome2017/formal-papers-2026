module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rezounenko, "On the
   non-uniqueness of continuous solutions to differential equations with a discrete
   state-dependent delay", arXiv:2604.10265, https://arxiv.org/abs/2604.10265. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2604_10265.Defs

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Key Example of Uncountably Many Continuous Solutions, Delay Colors, and Extended Graphs

Formalization of Section 2.3 (Example 3), Section 2.4 (delay-color classification of Example 3),
Section 2.6 Corollary 1, and Section 4 Item 1 (immediate vs.
waiting-time non-uniqueness) of Rezounenko (`arXiv:2604.10265`) for the scalar state-dependent
delay differential equation
$$\dot{x}(t) = -x\bigl(t - |x(t)|\bigr), \qquad t \ge 0.$$

## Main declarations

All declarations reside in `Papers.arxiv_2604_10265`:

* Equation right-hand side, initial function, linear connector, and horizon bounds:
  * `keyExampleRHS`, `keyExampleIC`, `continuousOn_keyExampleIC`,
    `keyExampleLinearConnector`, `continuous_keyExampleLinearConnector`,
    `keyExampleYellowCoeff`, `keyExampleBlueCoeff`, `keyExampleMaxHorizon`,
    `keyExample_exists_horizon`.
* Solution families and verification (Section 2.3):
  * `keyExampleRed`, `keyExampleRed_isSimpleSDDSolIci`, `keyExampleRed_isSimpleSDDSolOn`,
  * `keyExampleYellowTau`, `keyExampleYellowTau_isSimpleSDDSolOn`,
  * `keyExampleBlueTau`, `keyExampleBlueTau_isSimpleSDDSolOn`,
  * `keyExampleYellowTau_injOn_Icc`, `keyExampleBlueTau_injOn_Icc`,
    `keyExample_uncountable_solutions`.
* Delay-color classification (Section 2.4):
  * `keyExampleRed_isRedDelayOn`, `keyExampleYellowTau_isRedDelayOn`,
    `keyExampleYellowTau_isYellowDelayOn`, `keyExampleYellowZero_isYellowDelayOn`,
    `keyExampleBlueTau_isRedDelayOn`, `keyExampleBlueTau_isBlueDelayOn`,
    `keyExampleBlueZero_isBlueDelayOn`.
* Extended $(t, s, x)$ graph geometry (Section 2.6 Corollary 1) and non-uniqueness modes
  (Section 4 Item 1):
  * `keyExampleRed_extendedGraph_eq`, `keyExampleRed_extendedGraph_mem_plane`,
    `keyExampleYellowTau_extendedGraph_eq_of_gt`, `keyExampleYellowTau_extendedGraph_mem_plane`,
    `keyExampleBlueTau_extendedGraph_eq_of_gt`, `keyExampleBlueTau_extendedGraph_mem_plane`,
  * `keyExample_immediate_nonuniqueness`, `keyExample_waitingTime_nonuniqueness`.
-/

@[expose] public section

open Filter Set
open scoped Cardinal Topology

namespace Papers.arxiv_2604_10265

section ExampleData

/-- Right-hand side $f(y) = -y$ of the key example equation $\dot{x}(t) = -x(t - |x(t)|)$. -/
def keyExampleRHS (y : ℝ) : ℝ := -y

/-- Definitional unfolding of `keyExampleRHS`. -/
lemma keyExampleRHS_def : keyExampleRHS = fun y ↦ -y := rfl

/-- Pointwise evaluation of `keyExampleRHS`. -/
@[simp, grind =]
lemma keyExampleRHS_apply (y : ℝ) : keyExampleRHS y = -y := rfl

/-- Piecewise initial function $\varphi$ for Example 3 having two distinct one-sided Hölder
behaviors at the single non-Lipschitz point $s^0 = -1$ and glued via a connector $\chi$ on
$(-\delta, 0]$. -/
noncomputable def keyExampleIC (A B α β δ : ℝ) (χ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  if θ ≤ -1 then -1 - B * (-1 - θ) ^ β
  else if θ ≤ -δ then -1 + A * (θ + 1) ^ α
  else χ θ

/-- Definitional unfolding of `keyExampleIC`. -/
lemma keyExampleIC_def (A B α β δ : ℝ) (χ : ℝ → ℝ) :
    keyExampleIC A B α β δ χ = fun θ ↦
      if θ ≤ -1 then -1 - B * (-1 - θ) ^ β
      else if θ ≤ -δ then -1 + A * (θ + 1) ^ α
      else χ θ := rfl

/-- Evaluation of `keyExampleIC` on $(-\infty, -1]$. -/
lemma keyExampleIC_apply_le_neg_one (A B α β δ : ℝ) (χ : ℝ → ℝ) {θ : ℝ} (hθ : θ ≤ -1) :
    keyExampleIC A B α β δ χ θ = -1 - B * (-1 - θ) ^ β :=
  ite_eq_left_iff.mpr fun h ↦ absurd hθ h

/-- Evaluation of `keyExampleIC` on $(-1, -\delta]$. -/
lemma keyExampleIC_apply_Ioc (A B α β δ : ℝ) (χ : ℝ → ℝ) {θ : ℝ}
    (hθ1 : -1 < θ) (hθ2 : θ ≤ -δ) :
    keyExampleIC A B α β δ χ θ = -1 + A * (θ + 1) ^ α := by
  rw [keyExampleIC, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hθ1),
    ite_eq_left_iff.mpr fun h ↦ absurd hθ2 h]

/-- Evaluation of `keyExampleIC` on $(-\delta, +\infty)$ when $\delta < 1$. -/
lemma keyExampleIC_apply_gt (A B α β δ : ℝ) (χ : ℝ → ℝ) (hδ : δ < 1) {θ : ℝ} (hθ : -δ < θ) :
    keyExampleIC A B α β δ χ θ = χ θ := by
  have h1 : ¬ θ ≤ -1 := not_le.mpr (by linarith)
  rw [keyExampleIC, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hθ)]

/-- At $s^0 = -1$, `keyExampleIC` equals $-1$ whenever $\beta > 0$. -/
lemma keyExampleIC_neg_one (A B α β δ : ℝ) (χ : ℝ → ℝ) (hβ : 0 < β) :
    keyExampleIC A B α β δ χ (-1) = -1 := by
  rw [keyExampleIC_apply_le_neg_one A B α β δ χ le_rfl]
  simp [Real.zero_rpow hβ.ne']

/-- At $\theta = -\delta$, `keyExampleIC` equals $-1 + A(1 - \delta)^\alpha$ whenever
$\delta < 1$. -/
lemma keyExampleIC_neg_delta (A B α β δ : ℝ) (χ : ℝ → ℝ) (hδ : δ < 1) :
    keyExampleIC A B α β δ χ (-δ) = -1 + A * (1 - δ) ^ α := by
  rw [keyExampleIC_apply_Ioc A B α β δ χ (by linarith) le_rfl]
  ring_nf

/-- At $\theta = 0$, `keyExampleIC` equals $\chi(0)$ whenever $0 < \delta < 1$. -/
lemma keyExampleIC_zero (A B α β δ : ℝ) (χ : ℝ → ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    keyExampleIC A B α β δ χ 0 = χ 0 :=
  keyExampleIC_apply_gt A B α β δ χ hδ1 (by linarith)

/-- Continuity of `keyExampleIC` on $(-\infty, 0]$ whenever $\alpha, \beta > 0$,
$\delta \in (0, 1)$, and $\chi$ is continuous on $[-\delta, 0]$ with matching boundary value at
$-\delta$. -/
theorem continuousOn_keyExampleIC {A B α β δ : ℝ} {χ : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hχ_cont : ContinuousOn χ (Icc (-δ) 0))
    (hχ_glue : χ (-δ) = -1 + A * (1 - δ) ^ α) :
    ContinuousOn (keyExampleIC A B α β δ χ) (Iic 0) := by
  have hunion : Iic (0 : ℝ) = Iic (-1) ∪ (Icc (-1) (-δ) ∪ Icc (-δ) 0) := by
    ext θ
    simp only [mem_Iic, mem_union, mem_Icc]
    constructor
    · intro hθ
      rcases le_or_gt θ (-1) with h1 | h1
      · exact Or.inl h1
      · rcases le_or_gt θ (-δ) with h2 | h2
        · exact Or.inr (Or.inl ⟨h1.le, h2⟩)
        · exact Or.inr (Or.inr ⟨h2.le, hθ⟩)
    · rintro (h1 | ⟨_, h2⟩ | ⟨_, hθ⟩) <;> linarith
  rw [hunion]
  have hχ_piece : ContinuousOn (keyExampleIC A B α β δ χ) (Icc (-δ) 0) := by
    refine hχ_cont.congr fun θ hθ ↦ ?_
    rcases eq_or_lt_of_le hθ.1 with rfl | hgt
    · rw [keyExampleIC_neg_delta A B α β δ χ hδ1, hχ_glue]
    · exact keyExampleIC_apply_gt A B α β δ χ hδ1 hgt
  refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ hχ_piece
    isClosed_Icc isClosed_Icc) isClosed_Iic (isClosed_Icc.union isClosed_Icc)
  · have hc1 : ContinuousOn (fun θ : ℝ ↦ -1 - B * (-1 - θ) ^ β) (Iic (-1)) :=
      continuousOn_const.sub (continuousOn_const.mul
        ((continuous_const.sub continuous_id).continuousOn.rpow_const fun _ _ ↦ Or.inr hβ.le))
    exact hc1.congr fun θ hθ ↦ keyExampleIC_apply_le_neg_one A B α β δ χ hθ
  · have hc2 : ContinuousOn (fun θ : ℝ ↦ -1 + A * (θ + 1) ^ α) (Icc (-1) (-δ)) :=
      continuousOn_const.add (continuousOn_const.mul
        ((continuous_id.add continuous_const).continuousOn.rpow_const fun _ _ ↦ Or.inr hα.le))
    refine hc2.congr fun θ hθ ↦ ?_
    rcases eq_or_lt_of_le hθ.1 with rfl | hlt
    · rw [keyExampleIC_neg_one A B α β δ χ hβ]
      simp [Real.zero_rpow hα.ne']
    · exact keyExampleIC_apply_Ioc A B α β δ χ hlt hθ.2

/-- Canonical affine connector $\chi$ on $[-\delta, 0]$ satisfying
$\chi(-\delta) = -1 + A(1 - \delta)^\alpha$ and $\chi(0) = 1$. -/
noncomputable def keyExampleLinearConnector (A α δ θ : ℝ) : ℝ :=
  (-1 + A * (1 - δ) ^ α) + ((2 - A * (1 - δ) ^ α) / δ) * (θ + δ)

/-- Definitional unfolding of `keyExampleLinearConnector`. -/
lemma keyExampleLinearConnector_def (A α δ : ℝ) :
    keyExampleLinearConnector A α δ = fun θ ↦
      (-1 + A * (1 - δ) ^ α) + ((2 - A * (1 - δ) ^ α) / δ) * (θ + δ) := rfl

/-- Pointwise evaluation of `keyExampleLinearConnector`. -/
@[simp, grind =]
lemma keyExampleLinearConnector_apply (A α δ θ : ℝ) :
    keyExampleLinearConnector A α δ θ =
      (-1 + A * (1 - δ) ^ α) + ((2 - A * (1 - δ) ^ α) / δ) * (θ + δ) := rfl

/-- Left endpoint value of `keyExampleLinearConnector` at $\theta = -\delta$. -/
lemma keyExampleLinearConnector_neg_delta (A α δ : ℝ) :
    keyExampleLinearConnector A α δ (-δ) = -1 + A * (1 - δ) ^ α := by
  simp

/-- Right endpoint value of `keyExampleLinearConnector` at $\theta = 0$ for $\delta \ne 0$. -/
lemma keyExampleLinearConnector_zero (A α δ : ℝ) (hδ : δ ≠ 0) :
    keyExampleLinearConnector A α δ 0 = 1 := by
  simp only [keyExampleLinearConnector_apply, zero_add]
  rw [div_mul_cancel₀ _ hδ]
  ring

/-- Global continuity of `keyExampleLinearConnector`. -/
theorem continuous_keyExampleLinearConnector (A α δ : ℝ) :
    Continuous (keyExampleLinearConnector A α δ) :=
  continuous_const.add (continuous_const.mul (continuous_id.add continuous_const))

/-- Right-side amplitude constant $C = (A(1 - \alpha))^{1/(1 - \alpha)}$ for the yellow family
$x^\tau$ in Example 3. -/
noncomputable def keyExampleYellowCoeff (A α : ℝ) : ℝ :=
  (A * (1 - α)) ^ (1 / (1 - α))

/-- Definitional unfolding of `keyExampleYellowCoeff`. -/
lemma keyExampleYellowCoeff_def (A α : ℝ) :
    keyExampleYellowCoeff A α = (A * (1 - α)) ^ (1 / (1 - α)) := rfl

/-- Positivity of `keyExampleYellowCoeff A α` for $A > 0$ and $\alpha < 1$. -/
lemma keyExampleYellowCoeff_pos {A α : ℝ} (hA : 0 < A) (hα : α < 1) :
    0 < keyExampleYellowCoeff A α :=
  Real.rpow_pos_of_pos (mul_pos hA (sub_pos.mpr hα)) _

/-- Characteristic ODE identity $A C^\alpha = C / (1 - \alpha)$ for
$C =$ `keyExampleYellowCoeff`. -/
lemma keyExampleYellowCoeff_mul_rpow {A α : ℝ} (hA : 0 < A) (hα : α < 1) :
    A * (keyExampleYellowCoeff A α) ^ α = keyExampleYellowCoeff A α / (1 - α) := by
  have h1 : 0 < 1 - α := sub_pos.mpr hα
  have hbase : 0 < A * (1 - α) := mul_pos hA h1
  have hexp : 1 + α / (1 - α) = 1 / (1 - α) := by
    field_simp [h1.ne']
    ring
  rw [keyExampleYellowCoeff_def, ← Real.rpow_mul hbase.le, one_div_mul_eq_div]
  calc
    A * (A * (1 - α)) ^ (α / (1 - α))
      = ((A * (1 - α)) ^ (1 : ℝ) * (A * (1 - α)) ^ (α / (1 - α))) / (1 - α) := by
          rw [Real.rpow_one]
          field_simp [h1.ne']
    _ = (A * (1 - α)) ^ (1 + α / (1 - α)) / (1 - α) := by
          rw [← Real.rpow_add hbase]
    _ = (A * (1 - α)) ^ (1 / (1 - α)) / (1 - α) := by
          rw [hexp]

/-- Left-side amplitude constant $D = (B(1 - \beta))^{1/(1 - \beta)}$ for the blue family
$y^\tau$ in Example 3. -/
noncomputable def keyExampleBlueCoeff (B β : ℝ) : ℝ :=
  (B * (1 - β)) ^ (1 / (1 - β))

/-- Definitional unfolding of `keyExampleBlueCoeff`. -/
lemma keyExampleBlueCoeff_def (B β : ℝ) :
    keyExampleBlueCoeff B β = (B * (1 - β)) ^ (1 / (1 - β)) := rfl

/-- Positivity of `keyExampleBlueCoeff B β` for $B > 0$ and $\beta < 1$. -/
lemma keyExampleBlueCoeff_pos {B β : ℝ} (hB : 0 < B) (hβ : β < 1) :
    0 < keyExampleBlueCoeff B β :=
  Real.rpow_pos_of_pos (mul_pos hB (sub_pos.mpr hβ)) _

/-- Characteristic ODE identity $B D^\beta = D / (1 - \beta)$ for $D =$ `keyExampleBlueCoeff`. -/
lemma keyExampleBlueCoeff_mul_rpow {B β : ℝ} (hB : 0 < B) (hβ : β < 1) :
    B * (keyExampleBlueCoeff B β) ^ β = keyExampleBlueCoeff B β / (1 - β) :=
  keyExampleYellowCoeff_mul_rpow hB hβ

/-- Admissible post-branching step size $\sigma > 0$ ensuring that $s(t)$ stays in $[-h, -\delta]$
on $[\tau, \tau + \sigma]$ for both $x^\tau$ and $y^\tau$. -/
noncomputable def keyExampleMaxHorizon (A B α β δ h : ℝ) : ℝ :=
  min (((1 - δ) / keyExampleYellowCoeff A α) ^ (1 - α))
    (((h - 1) / keyExampleBlueCoeff B β) ^ (1 - β))

/-- Positivity of `keyExampleMaxHorizon` and the two smallness bounds for any
$\sigma \in (0, \text{keyExampleMaxHorizon}]$. -/
theorem keyExample_exists_horizon {A B α β δ h : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1)
    (hδ : δ ∈ Ioo 0 1) (hh : 1 < h) :
    ∃ σ > 0,
      keyExampleYellowCoeff A α * σ ^ (1 / (1 - α)) ≤ 1 - δ ∧
      keyExampleBlueCoeff B β * σ ^ (1 / (1 - β)) ≤ h - 1 := by
  set C := keyExampleYellowCoeff A α
  set D := keyExampleBlueCoeff B β
  have hC : 0 < C := keyExampleYellowCoeff_pos hA hα.2
  have hD : 0 < D := keyExampleBlueCoeff_pos hB hβ.2
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have hσ_pos : 0 < keyExampleMaxHorizon A B α β δ h :=
    lt_min (Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hδ.2) hC) _)
      (Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hh) hD) _)
  refine ⟨keyExampleMaxHorizon A B α β δ h, hσ_pos, ?_, ?_⟩
  · have hle : keyExampleMaxHorizon A B α β δ h ≤ ((1 - δ) / C) ^ (1 - α) := min_le_left _ _
    have hpow := Real.rpow_le_rpow hσ_pos.le hle (one_div_nonneg.mpr h1α.le)
    rw [← Real.rpow_mul (div_nonneg (sub_pos.mpr hδ.2).le hC.le),
      mul_one_div_cancel h1α.ne', Real.rpow_one] at hpow
    calc
      C * (keyExampleMaxHorizon A B α β δ h) ^ (1 / (1 - α))
        ≤ C * ((1 - δ) / C) := mul_le_mul_of_nonneg_left hpow hC.le
      _ = 1 - δ := mul_div_cancel₀ _ hC.ne'
  · have hle : keyExampleMaxHorizon A B α β δ h ≤ ((h - 1) / D) ^ (1 - β) := min_le_right _ _
    have hpow := Real.rpow_le_rpow hσ_pos.le hle (one_div_nonneg.mpr h1β.le)
    rw [← Real.rpow_mul (div_nonneg (sub_pos.mpr hh).le hD.le),
      mul_one_div_cancel h1β.ne', Real.rpow_one] at hpow
    calc
      D * (keyExampleMaxHorizon A B α β δ h) ^ (1 / (1 - β))
        ≤ D * ((h - 1) / D) := mul_le_mul_of_nonneg_left hpow hD.le
      _ = h - 1 := mul_div_cancel₀ _ hD.ne'

end ExampleData

section SolutionsAndVerification

private lemma one_lt_inv_one_sub_key {α : ℝ} (hα : α ∈ Ioo 0 1) : 1 < 1 / (1 - α) := by
  rw [one_lt_div (sub_pos.mpr hα.2)]
  linarith [hα.1]

private lemma inv_one_sub_mul_key {α : ℝ} (hα : α ∈ Ioo 0 1) :
    (1 / (1 - α)) * α = 1 / (1 - α) - 1 := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  field_simp [h1]
  ring

/-- The global red solution $x^r(t) = t + 1$ ($t \ge 0$) extended by `keyExampleIC` for $t < 0$. -/
noncomputable def keyExampleRed (A B α β δ : ℝ) (χ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 + t else keyExampleIC A B α β δ χ t

/-- Definitional unfolding of `keyExampleRed`. -/
lemma keyExampleRed_def (A B α β δ : ℝ) (χ : ℝ → ℝ) :
    keyExampleRed A B α β δ χ = fun t ↦ if 0 ≤ t then 1 + t else keyExampleIC A B α β δ χ t := rfl

/-- Evaluation of `keyExampleRed` for $t \ge 0$. -/
@[simp]
lemma keyExampleRed_of_nonneg (A B α β δ : ℝ) (χ : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    keyExampleRed A B α β δ χ t = 1 + t :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Evaluation of `keyExampleRed` for $t \le 0$ when $\delta \in (0, 1)$ and $\chi(0) = 1$. -/
lemma keyExampleRed_of_nonpos (A B α β δ : ℝ) (χ : ℝ → ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hχ0 : χ 0 = 1) {t : ℝ} (ht : t ≤ 0) :
    keyExampleRed A B α β δ χ t = keyExampleIC A B α β δ χ t := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge
  · rw [keyExampleRed_of_nonneg A B α β δ χ le_rfl, add_zero,
      keyExampleIC_zero A B α β δ χ hδ0 hδ1, hχ0]

/-- Along `keyExampleRed`, the delayed argument $t - |x^r(t)|$ equals $-1$ for all $t \ge 0$. -/
lemma sddDelayedArg_keyExampleRed_of_nonneg (A B α β δ : ℝ) (χ : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    sddDelayedArg abs (keyExampleRed A B α β δ χ) t = -1 := by
  rw [sddDelayedArg_apply, keyExampleRed_of_nonneg A B α β δ χ ht, abs_of_nonneg (by linarith)]
  ring

/-- `keyExampleRed` is a global forward solution on $[-h, +\infty)$ of Example 3 for all
$h \ge 1$. -/
theorem keyExampleRed_isSimpleSDDSolIci {A B α β δ h : ℝ} {χ : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 1 ≤ h)
    (hχ_cont : ContinuousOn χ (Icc (-δ) 0))
    (hχ_glue : χ (-δ) = -1 + A * (1 - δ) ^ α) (hχ0 : χ 0 = 1) :
    IsSimpleSDDSolIci univ keyExampleRHS abs h (keyExampleIC A B α β δ χ)
      (keyExampleRed A B α β δ χ) := by
  have hcont_ic := continuousOn_keyExampleIC (B := B) hα hβ hδ0 hδ1 hχ_cont hχ_glue
  have hcont_all : ContinuousOn (keyExampleRed A B α β δ χ) (Ici (-h)) := by
    have hunion : Ici (-h) = Icc (-h) 0 ∪ Ici 0 := (Icc_union_Ici_eq_Ici (by linarith)).symm
    rw [hunion]
    refine ContinuousOn.union_of_isClosed
      ((hcont_ic.mono Icc_subset_Iic_self).congr fun t ht ↦
        keyExampleRed_of_nonpos A B α β δ χ hδ0 hδ1 hχ0 ht.2)
      ((continuous_const.add continuous_id).continuousOn.congr fun t ht ↦
        keyExampleRed_of_nonneg A B α β δ χ ht)
      isClosed_Icc isClosed_Ici
  rw [isSimpleSDDSolIci_iff, isSDDSolIci_iff]
  refine ⟨fun _ ht ↦ keyExampleRed_of_nonpos A B α β δ χ hδ0 hδ1 hχ0 ht.2, hcont_all,
    mapsTo_univ _ _, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [sddDelayedArg_keyExampleRed_of_nonneg A B α β δ χ ht, mem_Ici]
    linarith
  · rw [sddDelayedArg_keyExampleRed_of_nonneg A B α β δ χ ht,
      keyExampleRed_of_nonpos A B α β δ χ hδ0 hδ1 hχ0 (by norm_num),
      keyExampleIC_neg_one A B α β δ χ hβ, keyExampleRHS_apply]
    norm_num only
    have hd : HasDerivWithinAt (fun u : ℝ ↦ 1 + u) 1 (Ici t) t := by
      simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).hasDerivWithinAt
    exact hd.congr (fun u hu ↦ keyExampleRed_of_nonneg A B α β δ χ (ht.trans hu))
      (keyExampleRed_of_nonneg A B α β δ χ ht)

/-- `keyExampleRed` is a finite-horizon solution on $[-h, T]$ of Example 3 for all $h \ge 1$ and
all $T \in \mathbb{R}$. -/
theorem keyExampleRed_isSimpleSDDSolOn {A B α β δ h : ℝ} {χ : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hh : 1 ≤ h)
    (hχ_cont : ContinuousOn χ (Icc (-δ) 0))
    (hχ_glue : χ (-δ) = -1 + A * (1 - δ) ^ α) (hχ0 : χ 0 = 1) (T : ℝ) :
    IsSimpleSDDSolOn univ keyExampleRHS abs h (keyExampleIC A B α β δ χ) T
      (keyExampleRed A B α β δ χ) :=
  (keyExampleRed_isSimpleSDDSolIci hα hβ hδ0 hδ1 hh hχ_cont hχ_glue hχ0).isSDDSolOn
    (by linarith) (fun _ _ ↦ abs_nonneg _) T

/-- The red-yellow family $x^\tau(t)$ ($\tau \ge 0$) of Example 3,
agreeing with $1 + t$ on $[0, \tau]$, branching via $1 + t - C(t - \tau)^{1/(1 - \alpha)}$ for
$t > \tau$, and extended by `keyExampleIC` for $t < 0$. -/
noncomputable def keyExampleYellowTau (A B α β δ : ℝ) (χ : ℝ → ℝ) (τ t : ℝ) : ℝ :=
  if t < 0 then keyExampleIC A B α β δ χ t
  else if t ≤ τ then 1 + t
  else 1 + t - keyExampleYellowCoeff A α * (t - τ) ^ (1 / (1 - α))

/-- Evaluation of `keyExampleYellowTau` for $t < 0$. -/
lemma keyExampleYellowTau_of_lt (A B α β δ : ℝ) (χ : ℝ → ℝ) (τ : ℝ) {t : ℝ} (ht : t < 0) :
    keyExampleYellowTau A B α β δ χ τ t = keyExampleIC A B α β δ χ t :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Evaluation of `keyExampleYellowTau` on $[0, \tau]$. -/
lemma keyExampleYellowTau_of_Icc (A B α β δ : ℝ) (χ : ℝ → ℝ) {τ t : ℝ}
    (ht0 : 0 ≤ t) (htτ : t ≤ τ) :
    keyExampleYellowTau A B α β δ χ τ t = 1 + t := by
  rw [keyExampleYellowTau, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht0),
    ite_eq_left_iff.mpr fun h ↦ absurd htτ h]

/-- Evaluation of `keyExampleYellowTau` for $t \ge \tau$ when $\tau \ge 0$ and $\alpha < 1$. -/
lemma keyExampleYellowTau_of_ge (A B α β δ : ℝ) (χ : ℝ → ℝ) {τ t : ℝ}
    (hτ : 0 ≤ τ) (hα : α < 1) (ht : τ ≤ t) :
    keyExampleYellowTau A B α β δ χ τ t =
      1 + t - keyExampleYellowCoeff A α * (t - τ) ^ (1 / (1 - α)) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · have hp : 1 / (1 - α) ≠ 0 := one_div_ne_zero (sub_ne_zero.mpr hα.ne')
    rw [keyExampleYellowTau_of_Icc A B α β δ χ hτ le_rfl, sub_self, Real.zero_rpow hp,
      mul_zero, sub_zero]
  · have ht0 : ¬ t < 0 := not_lt.mpr (hτ.trans ht)
    rw [keyExampleYellowTau, ite_eq_right_iff.mpr fun h ↦ absurd h ht0,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)]

/-- Evaluation of `keyExampleYellowTau` for $t \le 0$ when $\tau \ge 0$, $\delta \in (0, 1)$, and
$\chi(0) = 1$. -/
lemma keyExampleYellowTau_of_nonpos (A B α β δ : ℝ) (χ : ℝ → ℝ) {τ t : ℝ}
    (hτ : 0 ≤ τ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hχ0 : χ 0 = 1) (ht : t ≤ 0) :
    keyExampleYellowTau A B α β δ χ τ t = keyExampleIC A B α β δ χ t := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact keyExampleYellowTau_of_lt A B α β δ χ τ hlt
  · rw [keyExampleYellowTau_of_Icc A B α β δ χ le_rfl hτ, add_zero,
      keyExampleIC_zero A B α β δ χ hδ0 hδ1, hχ0]

/-- Along `keyExampleYellowTau`, for $t \in [\tau, \tau + \sigma]$ with
$C \sigma^{1/(1 - \alpha)} \le 1 - \delta$ ($\delta \in (0, 1)$), the delayed argument satisfies
$s(t) = -1 + C (t - \tau)^{1/(1 - \alpha)} \in [-1, -\delta]$. -/
lemma sddDelayedArg_keyExampleYellowTau_of_Icc {A B α β δ σ τ t : ℝ} {χ : ℝ → ℝ}
    (hA : 0 < A) (hα : α ∈ Ioo 0 1) (hδ : δ ∈ Ioo 0 1) (hτ : 0 ≤ τ)
    (hbound : keyExampleYellowCoeff A α * σ ^ (1 / (1 - α)) ≤ 1 - δ)
    (ht : t ∈ Icc τ (τ + σ)) :
    sddDelayedArg abs (keyExampleYellowTau A B α β δ χ τ) t =
      -1 + keyExampleYellowCoeff A α * (t - τ) ^ (1 / (1 - α)) ∧
    sddDelayedArg abs (keyExampleYellowTau A B α β δ χ τ) t ∈ Icc (-1) (-δ) := by
  set C := keyExampleYellowCoeff A α
  have hC : 0 < C := keyExampleYellowCoeff_pos hA hα.2
  have hp_pos : 0 < 1 / (1 - α) := div_pos one_pos (sub_pos.mpr hα.2)
  have hu0 : 0 ≤ t - τ := sub_nonneg.mpr ht.1
  have huσ : t - τ ≤ σ := sub_le_iff_le_add'.mpr ht.2
  have hpow_nonneg : 0 ≤ (t - τ) ^ (1 / (1 - α)) := Real.rpow_nonneg hu0 _
  have hpow_le : (t - τ) ^ (1 / (1 - α)) ≤ σ ^ (1 / (1 - α)) :=
    Real.rpow_le_rpow hu0 huσ hp_pos.le
  have hC_le : C * (t - τ) ^ (1 / (1 - α)) ≤ 1 - δ :=
    (mul_le_mul_of_nonneg_left hpow_le hC.le).trans hbound
  have hx_nonneg : 0 ≤ 1 + t - C * (t - τ) ^ (1 / (1 - α)) := by linarith [hδ.1]
  have hs_eq : sddDelayedArg abs (keyExampleYellowTau A B α β δ χ τ) t =
      -1 + C * (t - τ) ^ (1 / (1 - α)) := by
    rw [sddDelayedArg_apply, keyExampleYellowTau_of_ge A B α β δ χ hτ hα.2 ht.1,
      abs_of_nonneg hx_nonneg]
    ring
  refine ⟨hs_eq, ?_⟩
  rw [hs_eq]
  exact ⟨by linarith [mul_nonneg hC.le hpow_nonneg], by linarith⟩

/-- Every member $x^\tau$ ($\tau \ge 0$) of the red-yellow family solves Example 3 on $[-h, T]$
for all $T \in [0, \tau + \sigma]$ whenever $C \sigma^{1/(1 - \alpha)} \le 1 - \delta$. -/
theorem keyExampleYellowTau_isSimpleSDDSolOn {A B α β δ h σ τ T : ℝ} {χ : ℝ → ℝ}
    (hA : 0 < A) (hα : α ∈ Ioo 0 1) (hβ : 0 < β) (hδ : δ ∈ Ioo 0 1) (hh : 1 ≤ h)
    (hχ_cont : ContinuousOn χ (Icc (-δ) 0))
    (hχ_glue : χ (-δ) = -1 + A * (1 - δ) ^ α) (hχ0 : χ 0 = 1)
    (hτ : 0 ≤ τ)
    (hbound : keyExampleYellowCoeff A α * σ ^ (1 / (1 - α)) ≤ 1 - δ)
    (hT : T ∈ Icc 0 (τ + σ)) :
    IsSimpleSDDSolOn univ keyExampleRHS abs h (keyExampleIC A B α β δ χ) T
      (keyExampleYellowTau A B α β δ χ τ) := by
  set C := keyExampleYellowCoeff A α
  have hC : 0 < C := keyExampleYellowCoeff_pos hA hα.2
  have hp : 1 < 1 / (1 - α) := one_lt_inv_one_sub_key hα
  have hcont_ic := continuousOn_keyExampleIC (B := B) hα.1 hβ hδ.1 hδ.2 hχ_cont hχ_glue
  have hcont_all : ContinuousOn (keyExampleYellowTau A B α β δ χ τ) (Icc (-h) T) := by
    have hunion : Icc (-h) T ⊆ Icc (-h) 0 ∪ (Icc 0 τ ∪ Ici τ) := by
      intro t ht
      rcases le_or_gt t 0 with h0 | h0
      · exact Or.inl ⟨ht.1, h0⟩
      · rcases le_or_gt t τ with h1 | h1
        · exact Or.inr (Or.inl ⟨h0.le, h1⟩)
        · exact Or.inr (Or.inr h1.le)
    refine ContinuousOn.mono ?_ hunion
    have hc_ge : ContinuousOn (fun t : ℝ ↦ 1 + t - C * (t - τ) ^ (1 / (1 - α))) (Ici τ) :=
      ((continuous_const.add continuous_id).sub (continuous_const.mul
        ((continuous_id.sub continuous_const).rpow_const
          fun _ ↦ Or.inr (by linarith)))).continuousOn
    refine ContinuousOn.union_of_isClosed
      ((hcont_ic.mono Icc_subset_Iic_self).congr fun t ht ↦
        keyExampleYellowTau_of_nonpos A B α β δ χ hτ hδ.1 hδ.2 hχ0 ht.2)
      (ContinuousOn.union_of_isClosed
        ((continuous_const.add continuous_id).continuousOn.congr fun t ht ↦
          keyExampleYellowTau_of_Icc A B α β δ χ ht.1 ht.2)
        (hc_ge.congr fun t ht ↦ keyExampleYellowTau_of_ge A B α β δ χ hτ hα.2 ht)
        isClosed_Icc isClosed_Ici)
      isClosed_Icc (isClosed_Icc.union isClosed_Ici)
  rw [isSimpleSDDSolOn_iff, isSDDSolOn_iff]
  refine ⟨fun _ ht ↦ keyExampleYellowTau_of_nonpos A B α β δ χ hτ hδ.1 hδ.2 hχ0 ht.2, hcont_all,
    mapsTo_univ _ _, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases le_or_gt t τ with htτ | htτ
    · have hs_eq : sddDelayedArg abs (keyExampleYellowTau A B α β δ χ τ) t = -1 := by
        rw [sddDelayedArg_apply, keyExampleYellowTau_of_Icc A B α β δ χ ht.1 htτ,
          abs_of_nonneg (by linarith [ht.1])]
        ring
      rw [hs_eq]
      exact ⟨by linarith, by linarith [ht.1, ht.2]⟩
    · have hs_mem := (sddDelayedArg_keyExampleYellowTau_of_Icc (B := B) (β := β) (χ := χ)
        hA hα hδ hτ hbound ⟨htτ.le, ht.2.trans hT.2⟩).2
      exact ⟨by linarith [hs_mem.1], by linarith [hs_mem.2, hδ.1, ht.1, ht.2]⟩
  · rcases lt_or_ge t τ with htτ | htτ
    · have hs_eq : sddDelayedArg abs (keyExampleYellowTau A B α β δ χ τ) t = -1 := by
        rw [sddDelayedArg_apply, keyExampleYellowTau_of_Icc A B α β δ χ ht.1 htτ.le,
          abs_of_nonneg (by linarith [ht.1])]
        ring
      rw [hs_eq, keyExampleYellowTau_of_nonpos A B α β δ χ hτ hδ.1 hδ.2 hχ0 (by norm_num),
        keyExampleIC_neg_one A B α β δ χ hβ, keyExampleRHS_apply]
      norm_num only
      have hd : HasDerivWithinAt (fun u : ℝ ↦ 1 + u) 1 (Ici t) t := by
        simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).hasDerivWithinAt
      have hev : ∀ᶠ u in 𝓝[Ici t] t, keyExampleYellowTau A B α β δ χ τ u = 1 + u := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htτ), self_mem_nhdsWithin] with u huτ hut
        exact keyExampleYellowTau_of_Icc A B α β δ χ (ht.1.trans hut) huτ.le
      exact hd.congr_of_eventuallyEq hev (keyExampleYellowTau_of_Icc A B α β δ χ ht.1 htτ.le)
    · obtain ⟨hs_eq, hs_mem⟩ := sddDelayedArg_keyExampleYellowTau_of_Icc (B := B) (β := β) (χ := χ)
        hA hα hδ hτ hbound ⟨htτ, ht.2.le.trans hT.2⟩
      have hs_nonpos : sddDelayedArg abs (keyExampleYellowTau A B α β δ χ τ) t ≤ 0 := by
        linarith [hs_mem.2, hδ.1]
      rw [keyExampleYellowTau_of_nonpos A B α β δ χ hτ hδ.1 hδ.2 hχ0 hs_nonpos, hs_eq]
      have hval : keyExampleIC A B α β δ χ (-1 + C * (t - τ) ^ (1 / (1 - α))) =
          -1 + (C / (1 - α)) * (t - τ) ^ (1 / (1 - α) - 1) := by
        rcases eq_or_lt_of_le htτ with rfl | htτ_pos
        · have hp1 : 1 / (1 - α) - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
          rw [sub_self, Real.zero_rpow (by linarith), mul_zero, add_zero,
            keyExampleIC_neg_one A B α β δ χ hβ, Real.zero_rpow hp1, mul_zero, add_zero]
        · have hu_pos : 0 < t - τ := sub_pos.mpr htτ_pos
          have hs_gt : -1 < -1 + C * (t - τ) ^ (1 / (1 - α)) := by
            linarith [mul_pos hC (Real.rpow_pos_of_pos hu_pos (1 / (1 - α)))]
          have hs_le : -1 + C * (t - τ) ^ (1 / (1 - α)) ≤ -δ := by
            rw [← hs_eq]
            exact hs_mem.2
          rw [keyExampleIC_apply_Ioc A B α β δ χ hs_gt hs_le]
          have hadd : -1 + C * (t - τ) ^ (1 / (1 - α)) + 1 =
              C * (t - τ) ^ (1 / (1 - α)) := by ring
          rw [hadd, Real.mul_rpow hC.le (Real.rpow_nonneg hu_pos.le _),
            ← Real.rpow_mul hu_pos.le, inv_one_sub_mul_key hα, ← mul_assoc,
            keyExampleYellowCoeff_mul_rpow hA hα.2]
      rw [hval, keyExampleRHS_apply]
      have hrhs : -(-1 + (C / (1 - α)) * (t - τ) ^ (1 / (1 - α) - 1)) =
          1 - C * ((1 / (1 - α)) * (t - τ) ^ (1 / (1 - α) - 1)) := by ring
      rw [hrhs]
      have hsub : HasDerivAt (fun u : ℝ ↦ u - τ) 1 t := by
        simpa using (hasDerivAt_id' t).sub_const τ
      have hpow : HasDerivAt (fun u : ℝ ↦ (u - τ) ^ (1 / (1 - α)))
          ((1 / (1 - α)) * (t - τ) ^ (1 / (1 - α) - 1)) t := by
        simpa using hsub.rpow_const (Or.inr hp.le)
      have hd : HasDerivWithinAt (fun u : ℝ ↦ 1 + u - C * (u - τ) ^ (1 / (1 - α)))
          (1 - C * ((1 / (1 - α)) * (t - τ) ^ (1 / (1 - α) - 1))) (Ici t) t := by
        exact (((hasDerivAt_id' t).const_add (1 : ℝ)).sub (hpow.const_mul C)).hasDerivWithinAt
      exact hd.congr (fun u hu ↦ keyExampleYellowTau_of_ge A B α β δ χ hτ hα.2 (htτ.trans hu))
        (keyExampleYellowTau_of_ge A B α β δ χ hτ hα.2 htτ)

/-- The red-blue family $y^\tau(t)$ ($\tau \ge 0$) of Example 3,
agreeing with $1 + t$ on $[0, \tau]$, branching via $1 + t + D(t - \tau)^{1/(1 - \beta)}$ for
$t > \tau$, and extended by `keyExampleIC` for $t < 0$. -/
noncomputable def keyExampleBlueTau (A B α β δ : ℝ) (χ : ℝ → ℝ) (τ t : ℝ) : ℝ :=
  if t < 0 then keyExampleIC A B α β δ χ t
  else if t ≤ τ then 1 + t
  else 1 + t + keyExampleBlueCoeff B β * (t - τ) ^ (1 / (1 - β))

/-- Evaluation of `keyExampleBlueTau` for $t < 0$. -/
lemma keyExampleBlueTau_of_lt (A B α β δ : ℝ) (χ : ℝ → ℝ) (τ : ℝ) {t : ℝ} (ht : t < 0) :
    keyExampleBlueTau A B α β δ χ τ t = keyExampleIC A B α β δ χ t :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Evaluation of `keyExampleBlueTau` on $[0, \tau]$. -/
lemma keyExampleBlueTau_of_Icc (A B α β δ : ℝ) (χ : ℝ → ℝ) {τ t : ℝ}
    (ht0 : 0 ≤ t) (htτ : t ≤ τ) :
    keyExampleBlueTau A B α β δ χ τ t = 1 + t := by
  rw [keyExampleBlueTau, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht0),
    ite_eq_left_iff.mpr fun h ↦ absurd htτ h]

/-- Evaluation of `keyExampleBlueTau` for $t \ge \tau$ when $\tau \ge 0$ and $\beta < 1$. -/
lemma keyExampleBlueTau_of_ge (A B α β δ : ℝ) (χ : ℝ → ℝ) {τ t : ℝ}
    (hτ : 0 ≤ τ) (hβ : β < 1) (ht : τ ≤ t) :
    keyExampleBlueTau A B α β δ χ τ t =
      1 + t + keyExampleBlueCoeff B β * (t - τ) ^ (1 / (1 - β)) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · have hp : 1 / (1 - β) ≠ 0 := one_div_ne_zero (sub_ne_zero.mpr hβ.ne')
    rw [keyExampleBlueTau_of_Icc A B α β δ χ hτ le_rfl, sub_self, Real.zero_rpow hp,
      mul_zero, add_zero]
  · have ht0 : ¬ t < 0 := not_lt.mpr (hτ.trans ht)
    rw [keyExampleBlueTau, ite_eq_right_iff.mpr fun h ↦ absurd h ht0,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)]

/-- Evaluation of `keyExampleBlueTau` for $t \le 0$ when $\tau \ge 0$, $\delta \in (0, 1)$, and
$\chi(0) = 1$. -/
lemma keyExampleBlueTau_of_nonpos (A B α β δ : ℝ) (χ : ℝ → ℝ) {τ t : ℝ}
    (hτ : 0 ≤ τ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hχ0 : χ 0 = 1) (ht : t ≤ 0) :
    keyExampleBlueTau A B α β δ χ τ t = keyExampleIC A B α β δ χ t := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact keyExampleBlueTau_of_lt A B α β δ χ τ hlt
  · rw [keyExampleBlueTau_of_Icc A B α β δ χ le_rfl hτ, add_zero,
      keyExampleIC_zero A B α β δ χ hδ0 hδ1, hχ0]

/-- Along `keyExampleBlueTau`, for $t \in [\tau, \tau + \sigma]$ with
$D \sigma^{1/(1 - \beta)} \le h - 1$, the delayed argument satisfies
$s(t) = -1 - D (t - \tau)^{1/(1 - \beta)} \in [-h, -1]$. -/
lemma sddDelayedArg_keyExampleBlueTau_of_Icc {A B α β δ h σ τ t : ℝ} {χ : ℝ → ℝ}
    (hB : 0 < B) (hβ : β ∈ Ioo 0 1) (hτ : 0 ≤ τ)
    (hbound : keyExampleBlueCoeff B β * σ ^ (1 / (1 - β)) ≤ h - 1)
    (ht : t ∈ Icc τ (τ + σ)) :
    sddDelayedArg abs (keyExampleBlueTau A B α β δ χ τ) t =
      -1 - keyExampleBlueCoeff B β * (t - τ) ^ (1 / (1 - β)) ∧
    sddDelayedArg abs (keyExampleBlueTau A B α β δ χ τ) t ∈ Icc (-h) (-1) := by
  set D := keyExampleBlueCoeff B β
  have hD : 0 < D := keyExampleBlueCoeff_pos hB hβ.2
  have hp_pos : 0 < 1 / (1 - β) := div_pos one_pos (sub_pos.mpr hβ.2)
  have hu0 : 0 ≤ t - τ := sub_nonneg.mpr ht.1
  have huσ : t - τ ≤ σ := sub_le_iff_le_add'.mpr ht.2
  have hpow_nonneg : 0 ≤ (t - τ) ^ (1 / (1 - β)) := Real.rpow_nonneg hu0 _
  have hpow_le : (t - τ) ^ (1 / (1 - β)) ≤ σ ^ (1 / (1 - β)) :=
    Real.rpow_le_rpow hu0 huσ hp_pos.le
  have hD_le : D * (t - τ) ^ (1 / (1 - β)) ≤ h - 1 :=
    (mul_le_mul_of_nonneg_left hpow_le hD.le).trans hbound
  have hx_nonneg : 0 ≤ 1 + t + D * (t - τ) ^ (1 / (1 - β)) := by
    linarith [hτ, ht.1, mul_nonneg hD.le hpow_nonneg]
  have hs_eq : sddDelayedArg abs (keyExampleBlueTau A B α β δ χ τ) t =
      -1 - D * (t - τ) ^ (1 / (1 - β)) := by
    rw [sddDelayedArg_apply, keyExampleBlueTau_of_ge A B α β δ χ hτ hβ.2 ht.1,
      abs_of_nonneg hx_nonneg]
    ring
  refine ⟨hs_eq, ?_⟩
  rw [hs_eq]
  exact ⟨by linarith, by linarith [mul_nonneg hD.le hpow_nonneg]⟩

/-- Every member $y^\tau$ ($\tau \ge 0$) of the red-blue family solves Example 3 on $[-h, T]$
for all $T \in [0, \tau + \sigma]$ whenever $D \sigma^{1/(1 - \beta)} \le h - 1$. -/
theorem keyExampleBlueTau_isSimpleSDDSolOn {A B α β δ h σ τ T : ℝ} {χ : ℝ → ℝ}
    (hB : 0 < B) (hα : 0 < α) (hβ : β ∈ Ioo 0 1) (hδ : δ ∈ Ioo 0 1) (hh : 1 < h)
    (hχ_cont : ContinuousOn χ (Icc (-δ) 0))
    (hχ_glue : χ (-δ) = -1 + A * (1 - δ) ^ α) (hχ0 : χ 0 = 1)
    (hτ : 0 ≤ τ)
    (hbound : keyExampleBlueCoeff B β * σ ^ (1 / (1 - β)) ≤ h - 1)
    (hT : T ∈ Icc 0 (τ + σ)) :
    IsSimpleSDDSolOn univ keyExampleRHS abs h (keyExampleIC A B α β δ χ) T
      (keyExampleBlueTau A B α β δ χ τ) := by
  set D := keyExampleBlueCoeff B β
  have hD : 0 < D := keyExampleBlueCoeff_pos hB hβ.2
  have hp : 1 < 1 / (1 - β) := one_lt_inv_one_sub_key hβ
  have hcont_ic := continuousOn_keyExampleIC (B := B) hα hβ.1 hδ.1 hδ.2 hχ_cont hχ_glue
  have hcont_all : ContinuousOn (keyExampleBlueTau A B α β δ χ τ) (Icc (-h) T) := by
    have hunion : Icc (-h) T ⊆ Icc (-h) 0 ∪ (Icc 0 τ ∪ Ici τ) := by
      intro t ht
      rcases le_or_gt t 0 with h0 | h0
      · exact Or.inl ⟨ht.1, h0⟩
      · rcases le_or_gt t τ with h1 | h1
        · exact Or.inr (Or.inl ⟨h0.le, h1⟩)
        · exact Or.inr (Or.inr h1.le)
    refine ContinuousOn.mono ?_ hunion
    have hc_ge : ContinuousOn (fun t : ℝ ↦ 1 + t + D * (t - τ) ^ (1 / (1 - β))) (Ici τ) :=
      ((continuous_const.add continuous_id).add (continuous_const.mul
        ((continuous_id.sub continuous_const).rpow_const
          fun _ ↦ Or.inr (by linarith)))).continuousOn
    refine ContinuousOn.union_of_isClosed
      ((hcont_ic.mono Icc_subset_Iic_self).congr fun t ht ↦
        keyExampleBlueTau_of_nonpos A B α β δ χ hτ hδ.1 hδ.2 hχ0 ht.2)
      (ContinuousOn.union_of_isClosed
        ((continuous_const.add continuous_id).continuousOn.congr fun t ht ↦
          keyExampleBlueTau_of_Icc A B α β δ χ ht.1 ht.2)
        (hc_ge.congr fun t ht ↦ keyExampleBlueTau_of_ge A B α β δ χ hτ hβ.2 ht)
        isClosed_Icc isClosed_Ici)
      isClosed_Icc (isClosed_Icc.union isClosed_Ici)
  rw [isSimpleSDDSolOn_iff, isSDDSolOn_iff]
  refine ⟨fun _ ht ↦ keyExampleBlueTau_of_nonpos A B α β δ χ hτ hδ.1 hδ.2 hχ0 ht.2, hcont_all,
    mapsTo_univ _ _, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases le_or_gt t τ with htτ | htτ
    · have hs_eq : sddDelayedArg abs (keyExampleBlueTau A B α β δ χ τ) t = -1 := by
        rw [sddDelayedArg_apply, keyExampleBlueTau_of_Icc A B α β δ χ ht.1 htτ,
          abs_of_nonneg (by linarith [ht.1])]
        ring
      rw [hs_eq]
      exact ⟨by linarith, by linarith [ht.1, ht.2]⟩
    · have hs_mem := (sddDelayedArg_keyExampleBlueTau_of_Icc (A := A) (α := α) (δ := δ) (χ := χ)
        hB hβ hτ hbound ⟨htτ.le, ht.2.trans hT.2⟩).2
      exact ⟨hs_mem.1, by linarith [hs_mem.2, ht.1, ht.2]⟩
  · rcases lt_or_ge t τ with htτ | htτ
    · have hs_eq : sddDelayedArg abs (keyExampleBlueTau A B α β δ χ τ) t = -1 := by
        rw [sddDelayedArg_apply, keyExampleBlueTau_of_Icc A B α β δ χ ht.1 htτ.le,
          abs_of_nonneg (by linarith [ht.1])]
        ring
      rw [hs_eq, keyExampleBlueTau_of_nonpos A B α β δ χ hτ hδ.1 hδ.2 hχ0 (by norm_num),
        keyExampleIC_neg_one A B α β δ χ hβ.1, keyExampleRHS_apply]
      norm_num only
      have hd : HasDerivWithinAt (fun u : ℝ ↦ 1 + u) 1 (Ici t) t := by
        simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).hasDerivWithinAt
      have hev : ∀ᶠ u in 𝓝[Ici t] t, keyExampleBlueTau A B α β δ χ τ u = 1 + u := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htτ), self_mem_nhdsWithin] with u huτ hut
        exact keyExampleBlueTau_of_Icc A B α β δ χ (ht.1.trans hut) huτ.le
      exact hd.congr_of_eventuallyEq hev (keyExampleBlueTau_of_Icc A B α β δ χ ht.1 htτ.le)
    · obtain ⟨hs_eq, hs_mem⟩ := sddDelayedArg_keyExampleBlueTau_of_Icc (A := A) (α := α) (δ := δ)
        (χ := χ) hB hβ hτ hbound ⟨htτ, ht.2.le.trans hT.2⟩
      have hs_nonpos : sddDelayedArg abs (keyExampleBlueTau A B α β δ χ τ) t ≤ 0 := by
        linarith [hs_mem.2]
      rw [keyExampleBlueTau_of_nonpos A B α β δ χ hτ hδ.1 hδ.2 hχ0 hs_nonpos, hs_eq]
      have hval : keyExampleIC A B α β δ χ (-1 - D * (t - τ) ^ (1 / (1 - β))) =
          -1 - (D / (1 - β)) * (t - τ) ^ (1 / (1 - β) - 1) := by
        rcases eq_or_lt_of_le htτ with rfl | htτ_pos
        · have hp1 : 1 / (1 - β) - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
          rw [sub_self, Real.zero_rpow (by linarith), mul_zero, sub_zero,
            keyExampleIC_neg_one A B α β δ χ hβ.1, Real.zero_rpow hp1, mul_zero, sub_zero]
        · have hu_pos : 0 < t - τ := sub_pos.mpr htτ_pos
          have hs_le : -1 - D * (t - τ) ^ (1 / (1 - β)) ≤ -1 := by
            linarith [mul_nonneg hD.le (Real.rpow_nonneg hu_pos.le (1 / (1 - β)))]
          rw [keyExampleIC_apply_le_neg_one A B α β δ χ hs_le]
          have hsub_eq : -1 - (-1 - D * (t - τ) ^ (1 / (1 - β))) =
              D * (t - τ) ^ (1 / (1 - β)) := by ring
          rw [hsub_eq, Real.mul_rpow hD.le (Real.rpow_nonneg hu_pos.le _),
            ← Real.rpow_mul hu_pos.le, inv_one_sub_mul_key hβ, ← mul_assoc,
            keyExampleBlueCoeff_mul_rpow hB hβ.2]
      rw [hval, keyExampleRHS_apply]
      have hrhs : -(-1 - (D / (1 - β)) * (t - τ) ^ (1 / (1 - β) - 1)) =
          1 + D * ((1 / (1 - β)) * (t - τ) ^ (1 / (1 - β) - 1)) := by ring
      rw [hrhs]
      have hsub : HasDerivAt (fun u : ℝ ↦ u - τ) 1 t := by
        simpa using (hasDerivAt_id' t).sub_const τ
      have hpow : HasDerivAt (fun u : ℝ ↦ (u - τ) ^ (1 / (1 - β)))
          ((1 / (1 - β)) * (t - τ) ^ (1 / (1 - β) - 1)) t := by
        simpa using hsub.rpow_const (Or.inr hp.le)
      have hd : HasDerivWithinAt (fun u : ℝ ↦ 1 + u + D * (u - τ) ^ (1 / (1 - β)))
          (1 + D * ((1 / (1 - β)) * (t - τ) ^ (1 / (1 - β) - 1))) (Ici t) t := by
        exact (((hasDerivAt_id' t).const_add (1 : ℝ)).add (hpow.const_mul D)).hasDerivWithinAt
      exact hd.congr (fun u hu ↦ keyExampleBlueTau_of_ge A B α β δ χ hτ hβ.2 (htτ.trans hu))
        (keyExampleBlueTau_of_ge A B α β δ χ hτ hβ.2 htτ)

/-- Injectivity of the red-yellow parameterization $\tau \mapsto x^\tau$ on any interval
$[a, b]$ with $0 \le a \le b$: for $\tau_1 < \tau_2$,
$x^{\tau_1}(\tau_2) < 1 + \tau_2 = x^{\tau_2}(\tau_2)$. -/
theorem keyExampleYellowTau_injOn_Icc {A B α β δ a b : ℝ} {χ : ℝ → ℝ}
    (hA : 0 < A) (hα : α ∈ Ioo 0 1) (ha : 0 ≤ a) :
    InjOn (fun τ ↦ keyExampleYellowTau A B α β δ χ τ) (Icc a b) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hfun
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := congrFun hfun τ₂
    dsimp only at h1
    rw [keyExampleYellowTau_of_ge A B α β δ χ (ha.trans hτ₁.1) hα.2 hlt.le,
      keyExampleYellowTau_of_Icc A B α β δ χ (ha.trans hτ₂.1) le_rfl] at h1
    have hpos : 0 < keyExampleYellowCoeff A α * (τ₂ - τ₁) ^ (1 / (1 - α)) :=
      mul_pos (keyExampleYellowCoeff_pos hA hα.2)
        (Real.rpow_pos_of_pos (sub_pos.mpr hlt) _)
    linarith
  · have h1 := congrFun hfun τ₁
    dsimp only at h1
    rw [keyExampleYellowTau_of_Icc A B α β δ χ (ha.trans hτ₁.1) le_rfl,
      keyExampleYellowTau_of_ge A B α β δ χ (ha.trans hτ₂.1) hα.2 hgt.le] at h1
    have hpos : 0 < keyExampleYellowCoeff A α * (τ₁ - τ₂) ^ (1 / (1 - α)) :=
      mul_pos (keyExampleYellowCoeff_pos hA hα.2)
        (Real.rpow_pos_of_pos (sub_pos.mpr hgt) _)
    linarith

/-- Injectivity of the red-blue parameterization $\tau \mapsto y^\tau$ on any interval $[a, b]$
with $0 \le a \le b$. -/
theorem keyExampleBlueTau_injOn_Icc {A B α β δ a b : ℝ} {χ : ℝ → ℝ}
    (hB : 0 < B) (hβ : β ∈ Ioo 0 1) (ha : 0 ≤ a) :
    InjOn (fun τ ↦ keyExampleBlueTau A B α β δ χ τ) (Icc a b) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hfun
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := congrFun hfun τ₂
    dsimp only at h1
    rw [keyExampleBlueTau_of_ge A B α β δ χ (ha.trans hτ₁.1) hβ.2 hlt.le,
      keyExampleBlueTau_of_Icc A B α β δ χ (ha.trans hτ₂.1) le_rfl] at h1
    have hpos : 0 < keyExampleBlueCoeff B β * (τ₂ - τ₁) ^ (1 / (1 - β)) :=
      mul_pos (keyExampleBlueCoeff_pos hB hβ.2)
        (Real.rpow_pos_of_pos (sub_pos.mpr hlt) _)
    linarith
  · have h1 := congrFun hfun τ₁
    dsimp only at h1
    rw [keyExampleBlueTau_of_Icc A B α β δ χ (ha.trans hτ₁.1) le_rfl,
      keyExampleBlueTau_of_ge A B α β δ χ (ha.trans hτ₂.1) hβ.2 hgt.le] at h1
    have hpos : 0 < keyExampleBlueCoeff B β * (τ₁ - τ₂) ^ (1 / (1 - β)) :=
      mul_pos (keyExampleBlueCoeff_pos hB hβ.2)
        (Real.rpow_pos_of_pos (sub_pos.mpr hgt) _)
    linarith

/-- **Answer to Question (A) (Section 2.3)**: For every forward horizon $T > 0$, Example 3 admits
uncountably many continuous solutions on $[-h, T]$ (with one discrete state-dependent delay and a
continuous initial function having only one non-Lipschitz point $s^0 = -1$). -/
theorem keyExample_uncountable_solutions {A B α β δ h T : ℝ} {χ : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1)
    (hδ : δ ∈ Ioo 0 1) (hh : 1 < h)
    (hχ_cont : ContinuousOn χ (Icc (-δ) 0))
    (hχ_glue : χ (-δ) = -1 + A * (1 - δ) ^ α) (hχ0 : χ 0 = 1)
    (hT : 0 < T) :
    Uncountable
      {x : ℝ → ℝ // IsSimpleSDDSolOn univ keyExampleRHS abs h (keyExampleIC A B α β δ χ) T x} := by
  obtain ⟨σ₀, hσ₀, hbound₀, _⟩ := keyExample_exists_horizon hA hB hα hβ hδ hh
  set σ := min σ₀ T
  have hσ : 0 < σ := lt_min hσ₀ hT
  have hσ_le_T : σ ≤ T := min_le_right σ₀ T
  have ha_nonneg : 0 ≤ T - σ := sub_nonneg.mpr hσ_le_T
  have hbound : keyExampleYellowCoeff A α * σ ^ (1 / (1 - α)) ≤ 1 - δ := by
    have hp_pos : 0 < 1 / (1 - α) := div_pos one_pos (sub_pos.mpr hα.2)
    have hpow := Real.rpow_le_rpow hσ.le (min_le_left σ₀ T) hp_pos.le
    exact (mul_le_mul_of_nonneg_left hpow (keyExampleYellowCoeff_pos hA hα.2).le).trans hbound₀
  have hmem : ∀ τ ∈ Icc (T - σ) T,
      IsSimpleSDDSolOn univ keyExampleRHS abs h (keyExampleIC A B α β δ χ) T
        (keyExampleYellowTau A B α β δ χ τ) := by
    intro τ hτ
    exact keyExampleYellowTau_isSimpleSDDSolOn hA hα hβ.1 hδ hh.le hχ_cont hχ_glue hχ0
      (ha_nonneg.trans hτ.1) hbound ⟨hT.le, by linarith [hτ.1]⟩
  let emb : Icc (T - σ) T →
      {x : ℝ → ℝ // IsSimpleSDDSolOn univ keyExampleRHS abs h (keyExampleIC A B α β δ χ) T x} :=
    fun τ ↦ ⟨keyExampleYellowTau A B α β δ χ τ.1, hmem τ.1 τ.2⟩
  have hemb_inj : Function.Injective emb := by
    intro τ₁ τ₂ heq
    ext
    exact keyExampleYellowTau_injOn_Icc (B := B) (β := β) (δ := δ) (χ := χ) hA hα ha_nonneg
      τ₁.2 τ₂.2 (congrArg Subtype.val heq)
  have hunc : Uncountable (Icc (T - σ) T) :=
    ⟨fun hc ↦ (Cardinal.aleph0_lt_continuum).not_ge
      ((Cardinal.mk_Icc_real (sub_lt_self T hσ)) ▸ Cardinal.mk_le_aleph0)⟩
  exact Function.Injective.uncountable hemb_inj

end SolutionsAndVerification

section ColorsAndGraphs

/-- `keyExampleRed` is a red solution on $[0, +\infty)$: its delayed argument is identically
$-1$. -/
theorem keyExampleRed_isRedDelayOn (A B α β δ : ℝ) (χ : ℝ → ℝ) :
    IsRedDelayOn abs (keyExampleRed A B α β δ χ) (Ici 0) :=
  ⟨-1, fun _ ht ↦ sddDelayedArg_keyExampleRed_of_nonneg A B α β δ χ ht⟩

/-- On $[0, \tau]$ ($\tau \ge 0$), `keyExampleYellowTau` is red. -/
theorem keyExampleYellowTau_isRedDelayOn (A B α β δ : ℝ) (χ : ℝ → ℝ) (τ : ℝ) :
    IsRedDelayOn abs (keyExampleYellowTau A B α β δ χ τ) (Icc 0 τ) := by
  refine ⟨-1, fun t ht ↦ ?_⟩
  rw [sddDelayedArg_apply, keyExampleYellowTau_of_Icc A B α β δ χ ht.1 ht.2,
    abs_of_nonneg (by linarith [ht.1])]
  ring

/-- On $[\tau, \tau + \sigma]$, `keyExampleYellowTau` is yellow (strictly increasing delayed
argument). -/
theorem keyExampleYellowTau_isYellowDelayOn {A B α β δ σ τ : ℝ} {χ : ℝ → ℝ}
    (hA : 0 < A) (hα : α ∈ Ioo 0 1) (hδ : δ ∈ Ioo 0 1) (hτ : 0 ≤ τ)
    (hbound : keyExampleYellowCoeff A α * σ ^ (1 / (1 - α)) ≤ 1 - δ) :
    IsYellowDelayOn abs (keyExampleYellowTau A B α β δ χ τ) (Icc τ (τ + σ)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [(sddDelayedArg_keyExampleYellowTau_of_Icc (B := B) (β := β) (χ := χ)
      hA hα hδ hτ hbound ht₁).1,
    (sddDelayedArg_keyExampleYellowTau_of_Icc (B := B) (β := β) (χ := χ)
      hA hα hδ hτ hbound ht₂).1]
  have hC : 0 < keyExampleYellowCoeff A α := keyExampleYellowCoeff_pos hA hα.2
  have hp_pos : 0 < 1 / (1 - α) := div_pos one_pos (sub_pos.mpr hα.2)
  linarith [mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (sub_nonneg.mpr ht₁.1) (sub_lt_sub_right hlt τ) hp_pos) hC]

/-- For $\tau = 0$, $x^0$ is purely yellow on $[0, \sigma]$. -/
theorem keyExampleYellowZero_isYellowDelayOn {A B α β δ σ : ℝ} {χ : ℝ → ℝ}
    (hA : 0 < A) (hα : α ∈ Ioo 0 1) (hδ : δ ∈ Ioo 0 1)
    (hbound : keyExampleYellowCoeff A α * σ ^ (1 / (1 - α)) ≤ 1 - δ) :
    IsYellowDelayOn abs (keyExampleYellowTau A B α β δ χ 0) (Icc 0 σ) := by
  simpa only [zero_add] using
    keyExampleYellowTau_isYellowDelayOn (B := B) (β := β) (χ := χ) hA hα hδ le_rfl hbound

/-- On $[0, \tau]$ ($\tau \ge 0$), `keyExampleBlueTau` is red. -/
theorem keyExampleBlueTau_isRedDelayOn (A B α β δ : ℝ) (χ : ℝ → ℝ) (τ : ℝ) :
    IsRedDelayOn abs (keyExampleBlueTau A B α β δ χ τ) (Icc 0 τ) := by
  refine ⟨-1, fun t ht ↦ ?_⟩
  rw [sddDelayedArg_apply, keyExampleBlueTau_of_Icc A B α β δ χ ht.1 ht.2,
    abs_of_nonneg (by linarith [ht.1])]
  ring

/-- On $[\tau, \tau + \sigma]$, `keyExampleBlueTau` is blue (strictly decreasing delayed
argument). -/
theorem keyExampleBlueTau_isBlueDelayOn {A B α β δ h σ τ : ℝ} {χ : ℝ → ℝ}
    (hB : 0 < B) (hβ : β ∈ Ioo 0 1) (hτ : 0 ≤ τ)
    (hbound : keyExampleBlueCoeff B β * σ ^ (1 / (1 - β)) ≤ h - 1) :
    IsBlueDelayOn abs (keyExampleBlueTau A B α β δ χ τ) (Icc τ (τ + σ)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [(sddDelayedArg_keyExampleBlueTau_of_Icc (χ := χ) hB hβ hτ hbound ht₁).1,
    (sddDelayedArg_keyExampleBlueTau_of_Icc (χ := χ) hB hβ hτ hbound ht₂).1]
  have hD : 0 < keyExampleBlueCoeff B β := keyExampleBlueCoeff_pos hB hβ.2
  have hp_pos : 0 < 1 / (1 - β) := div_pos one_pos (sub_pos.mpr hβ.2)
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (sub_nonneg.mpr ht₁.1) (sub_lt_sub_right hlt τ) hp_pos) hD) (-1)

/-- For $\tau = 0$, $y^0$ is purely blue on $[0, \sigma]$. -/
theorem keyExampleBlueZero_isBlueDelayOn {A B α β δ h σ : ℝ} {χ : ℝ → ℝ}
    (hB : 0 < B) (hβ : β ∈ Ioo 0 1)
    (hbound : keyExampleBlueCoeff B β * σ ^ (1 / (1 - β)) ≤ h - 1) :
    IsBlueDelayOn abs (keyExampleBlueTau A B α β δ χ 0) (Icc 0 σ) := by
  simpa only [zero_add] using
    keyExampleBlueTau_isBlueDelayOn (A := A) (α := α) (δ := δ) (χ := χ) hB hβ le_rfl hbound

/-- Explicit 3D coordinate formula `\label{red-solution-3D}` for $x^r$ on $[0, +\infty)$. -/
theorem keyExampleRed_extendedGraph_eq (A B α β δ : ℝ) (χ : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    sddExtendedGraph abs (keyExampleRed A B α β δ χ) t = (t, -1, 1 + t) := by
  rw [sddExtendedGraph_apply, sddDelayedArg_keyExampleRed_of_nonneg A B α β δ χ ht,
    keyExampleRed_of_nonneg A B α β δ χ ht]

/-- **Corollary 1 for $x^r$**: For all $t \ge 0$, the extended
graph $(t, s(t), x^r(t))$ lies in the plane $-t + s + x = 0$. -/
theorem keyExampleRed_extendedGraph_mem_plane (A B α β δ : ℝ) (χ : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    sddExtendedGraph abs (keyExampleRed A B α β δ χ) t ∈
      {p : ℝ × ℝ × ℝ | -p.1 + p.2.1 + p.2.2 = 0} := by
  rw [keyExampleRed_extendedGraph_eq A B α β δ χ ht]
  dsimp only [Set.mem_ofPred_eq]
  ring

/-- Explicit 3D coordinate formula `\label{yellow-tau-solutions-3D}` for $x^\tau$ on
$[\tau, \tau + \sigma]$. -/
theorem keyExampleYellowTau_extendedGraph_eq_of_gt {A B α β δ σ τ t : ℝ} {χ : ℝ → ℝ}
    (hA : 0 < A) (hα : α ∈ Ioo 0 1) (hδ : δ ∈ Ioo 0 1) (hτ : 0 ≤ τ)
    (hbound : keyExampleYellowCoeff A α * σ ^ (1 / (1 - α)) ≤ 1 - δ)
    (ht : t ∈ Icc τ (τ + σ)) :
    sddExtendedGraph abs (keyExampleYellowTau A B α β δ χ τ) t =
      (t, -1 + keyExampleYellowCoeff A α * (t - τ) ^ (1 / (1 - α)),
        1 + t - keyExampleYellowCoeff A α * (t - τ) ^ (1 / (1 - α))) := by
  rw [sddExtendedGraph_apply,
    (sddDelayedArg_keyExampleYellowTau_of_Icc (χ := χ) hA hα hδ hτ hbound ht).1,
    keyExampleYellowTau_of_ge A B α β δ χ hτ hα.2 ht.1]

/-- **Corollary 1 for $x^\tau$**: For all
$t \in [0, \tau + \sigma]$, the extended graph $(t, s(t), x^\tau(t))$ lies in the plane
$-t + s + x = 0$. -/
theorem keyExampleYellowTau_extendedGraph_mem_plane {A B α β δ σ τ t : ℝ} {χ : ℝ → ℝ}
    (hA : 0 < A) (hα : α ∈ Ioo 0 1) (hδ : δ ∈ Ioo 0 1) (hτ : 0 ≤ τ)
    (hbound : keyExampleYellowCoeff A α * σ ^ (1 / (1 - α)) ≤ 1 - δ)
    (ht : t ∈ Icc 0 (τ + σ)) :
    sddExtendedGraph abs (keyExampleYellowTau A B α β δ χ τ) t ∈
      {p : ℝ × ℝ × ℝ | -p.1 + p.2.1 + p.2.2 = 0} := by
  have hmaps : MapsTo (keyExampleYellowTau A B α β δ χ τ) (Icc 0 (τ + σ)) (Ici 0) := by
    intro u hu
    rcases le_or_gt u τ with huτ | huτ
    · rw [keyExampleYellowTau_of_Icc A B α β δ χ hu.1 huτ, mem_Ici]
      linarith [hu.1]
    · have hC := keyExampleYellowCoeff_pos hA hα.2
      have hpow : (u - τ) ^ (1 / (1 - α)) ≤ σ ^ (1 / (1 - α)) :=
        Real.rpow_le_rpow (sub_nonneg.mpr huτ.le) (sub_le_iff_le_add'.mpr hu.2)
          (div_pos one_pos (sub_pos.mpr hα.2)).le
      have hle : keyExampleYellowCoeff A α * (u - τ) ^ (1 / (1 - α)) ≤ 1 - δ :=
        (mul_le_mul_of_nonneg_left hpow hC.le).trans hbound
      rw [keyExampleYellowTau_of_ge A B α β δ χ hτ hα.2 huτ.le, mem_Ici]
      linarith [hu.1, hδ.1]
  simpa using sddExtendedGraph_mem_plane_of_affineOn (a := 1) (b := 0) hmaps
    (fun z hz ↦ by simp [abs_of_nonneg hz]) t ht

/-- Explicit 3D coordinate formula `\label{blue-tau-solutions-3D}` for $y^\tau$ on
$[\tau, \tau + \sigma]$. -/
theorem keyExampleBlueTau_extendedGraph_eq_of_gt {A B α β δ h σ τ t : ℝ} {χ : ℝ → ℝ}
    (hB : 0 < B) (hβ : β ∈ Ioo 0 1) (hτ : 0 ≤ τ)
    (hbound : keyExampleBlueCoeff B β * σ ^ (1 / (1 - β)) ≤ h - 1)
    (ht : t ∈ Icc τ (τ + σ)) :
    sddExtendedGraph abs (keyExampleBlueTau A B α β δ χ τ) t =
      (t, -1 - keyExampleBlueCoeff B β * (t - τ) ^ (1 / (1 - β)),
        1 + t + keyExampleBlueCoeff B β * (t - τ) ^ (1 / (1 - β))) := by
  rw [sddExtendedGraph_apply,
    (sddDelayedArg_keyExampleBlueTau_of_Icc (χ := χ) hB hβ hτ hbound ht).1,
    keyExampleBlueTau_of_ge A B α β δ χ hτ hβ.2 ht.1]

/-- **Corollary 1 for $y^\tau$**: For all
$t \in [0, \tau + \sigma]$, the extended graph $(t, s(t), y^\tau(t))$ lies in the plane
$-t + s + x = 0$. -/
theorem keyExampleBlueTau_extendedGraph_mem_plane {A B α β δ σ τ t : ℝ} {χ : ℝ → ℝ}
    (hB : 0 < B) (hβ : β ∈ Ioo 0 1) (hτ : 0 ≤ τ)
    (ht : t ∈ Icc 0 (τ + σ)) :
    sddExtendedGraph abs (keyExampleBlueTau A B α β δ χ τ) t ∈
      {p : ℝ × ℝ × ℝ | -p.1 + p.2.1 + p.2.2 = 0} := by
  have hmaps : MapsTo (keyExampleBlueTau A B α β δ χ τ) (Icc 0 (τ + σ)) (Ici 0) := by
    intro u hu
    rcases le_or_gt u τ with huτ | huτ
    · rw [keyExampleBlueTau_of_Icc A B α β δ χ hu.1 huτ, mem_Ici]
      linarith [hu.1]
    · rw [keyExampleBlueTau_of_ge A B α β δ χ hτ hβ.2 huτ.le, mem_Ici]
      have hpos := mul_nonneg (keyExampleBlueCoeff_pos hB hβ.2).le
        (Real.rpow_nonneg (sub_nonneg.mpr huτ.le) (1 / (1 - β)))
      linarith [hu.1]
  simpa using sddExtendedGraph_mem_plane_of_affineOn (a := 1) (b := 0) hmaps
    (fun z hz ↦ by simp [abs_of_nonneg hz]) t ht

/-- **Section 4 Item 1 — Immediate non-uniqueness ($\tau = 0$)**: For $\tau = 0$, the three
solutions $x^r$ (red), $x^0$ (yellow), and $y^0$ (blue) already bifurcate immediately at $t = 0$,
differing on $(0, \varepsilon]$ for every $\varepsilon \in (0, \sigma]$. -/
theorem keyExample_immediate_nonuniqueness {A B α β δ h σ : ℝ} {χ : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1)
    (hδ : δ ∈ Ioo 0 1) (hh : 1 < h)
    (hχ_cont : ContinuousOn χ (Icc (-δ) 0))
    (hχ_glue : χ (-δ) = -1 + A * (1 - δ) ^ α) (hχ0 : χ 0 = 1)
    (hσ : 0 < σ)
    (hboundY : keyExampleYellowCoeff A α * σ ^ (1 / (1 - α)) ≤ 1 - δ)
    (hboundB : keyExampleBlueCoeff B β * σ ^ (1 / (1 - β)) ≤ h - 1) :
    let φ := keyExampleIC A B α β δ χ
    let xr := keyExampleRed A B α β δ χ
    let x0 := keyExampleYellowTau A B α β δ χ 0
    let y0 := keyExampleBlueTau A B α β δ χ 0
    IsSimpleSDDSolOn univ keyExampleRHS abs h φ σ xr ∧
      IsSimpleSDDSolOn univ keyExampleRHS abs h φ σ x0 ∧
      IsSimpleSDDSolOn univ keyExampleRHS abs h φ σ y0 ∧
      IsRedDelayOn abs xr (Icc 0 σ) ∧
      IsYellowDelayOn abs x0 (Icc 0 σ) ∧
      IsBlueDelayOn abs y0 (Icc 0 σ) ∧
      ∀ ε ∈ Ioc 0 σ, ¬ EqOn xr x0 (Ioc 0 ε) ∧ ¬ EqOn xr y0 (Ioc 0 ε) ∧ ¬ EqOn x0 y0 (Ioc 0 ε) := by
  dsimp only
  have h0σ : σ ∈ Icc 0 (0 + σ) := ⟨hσ.le, by ring_nf; exact le_rfl⟩
  refine ⟨keyExampleRed_isSimpleSDDSolOn hα.1 hβ.1 hδ.1 hδ.2 hh.le hχ_cont hχ_glue hχ0 σ,
    keyExampleYellowTau_isSimpleSDDSolOn hA hα hβ.1 hδ hh.le hχ_cont hχ_glue hχ0
      le_rfl hboundY h0σ,
    keyExampleBlueTau_isSimpleSDDSolOn hB hα.1 hβ hδ hh hχ_cont hχ_glue hχ0
      le_rfl hboundB h0σ,
    (keyExampleRed_isRedDelayOn A B α β δ χ).mono Icc_subset_Ici_self,
    keyExampleYellowZero_isYellowDelayOn (B := B) (β := β) (χ := χ) hA hα hδ hboundY,
    keyExampleBlueZero_isBlueDelayOn (A := A) (α := α) (δ := δ) (χ := χ) hB hβ hboundB,
    fun ε hε ↦ ?_⟩
  have hCy : 0 < keyExampleYellowCoeff A α * (ε - 0) ^ (1 / (1 - α)) :=
    mul_pos (keyExampleYellowCoeff_pos hA hα.2) (Real.rpow_pos_of_pos (by linarith [hε.1]) _)
  have hDb : 0 < keyExampleBlueCoeff B β * (ε - 0) ^ (1 / (1 - β)) :=
    mul_pos (keyExampleBlueCoeff_pos hB hβ.2) (Real.rpow_pos_of_pos (by linarith [hε.1]) _)
  have h1 : keyExampleYellowTau A B α β δ χ 0 ε < keyExampleRed A B α β δ χ ε := by
    rw [keyExampleYellowTau_of_ge A B α β δ χ le_rfl hα.2 hε.1.le,
      keyExampleRed_of_nonneg A B α β δ χ hε.1.le]
    linarith
  have h2 : keyExampleRed A B α β δ χ ε < keyExampleBlueTau A B α β δ χ 0 ε := by
    rw [keyExampleRed_of_nonneg A B α β δ χ hε.1.le,
      keyExampleBlueTau_of_ge A B α β δ χ le_rfl hβ.2 hε.1.le]
    linarith
  exact ⟨fun heq ↦ h1.ne' (heq ⟨hε.1, le_rfl⟩),
    fun heq ↦ h2.ne (heq ⟨hε.1, le_rfl⟩),
    fun heq ↦ (h1.trans h2).ne (heq ⟨hε.1, le_rfl⟩)⟩

/-- **Section 4 Item 1 — Waiting-time non-uniqueness ($\tau > 0$)**: For every waiting time
$\tau > 0$, the solutions $x^r$, $x^\tau$, and $y^\tau$ all solve Example 3 on
$[-h, \tau + \sigma]$, agree identically on $[-h, \tau]$ (so uniqueness holds up to time $\tau$),
and then bifurcate on $(\tau, \tau + \varepsilon]$ for every $\varepsilon \in (0, \sigma]$. -/
theorem keyExample_waitingTime_nonuniqueness {A B α β δ h σ τ : ℝ} {χ : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1)
    (hδ : δ ∈ Ioo 0 1) (hh : 1 < h)
    (hχ_cont : ContinuousOn χ (Icc (-δ) 0))
    (hχ_glue : χ (-δ) = -1 + A * (1 - δ) ^ α) (hχ0 : χ 0 = 1)
    (hτ : 0 < τ) (hσ : 0 < σ)
    (hboundY : keyExampleYellowCoeff A α * σ ^ (1 / (1 - α)) ≤ 1 - δ)
    (hboundB : keyExampleBlueCoeff B β * σ ^ (1 / (1 - β)) ≤ h - 1) :
    let φ := keyExampleIC A B α β δ χ
    let xr := keyExampleRed A B α β δ χ
    let xτ := keyExampleYellowTau A B α β δ χ τ
    let yτ := keyExampleBlueTau A B α β δ χ τ
    IsSimpleSDDSolOn univ keyExampleRHS abs h φ (τ + σ) xr ∧
      IsSimpleSDDSolOn univ keyExampleRHS abs h φ (τ + σ) xτ ∧
      IsSimpleSDDSolOn univ keyExampleRHS abs h φ (τ + σ) yτ ∧
      EqOn xr xτ (Icc (-h) τ) ∧
      EqOn xr yτ (Icc (-h) τ) ∧
      ∀ ε ∈ Ioc 0 σ,
        ¬ EqOn xr xτ (Ioc τ (τ + ε)) ∧
        ¬ EqOn xr yτ (Ioc τ (τ + ε)) ∧
        ¬ EqOn xτ yτ (Ioc τ (τ + ε)) := by
  dsimp only
  have hT : τ + σ ∈ Icc 0 (τ + σ) := ⟨by linarith, le_rfl⟩
  refine ⟨keyExampleRed_isSimpleSDDSolOn hα.1 hβ.1 hδ.1 hδ.2 hh.le hχ_cont hχ_glue hχ0 (τ + σ),
    keyExampleYellowTau_isSimpleSDDSolOn hA hα hβ.1 hδ hh.le hχ_cont hχ_glue hχ0
      hτ.le hboundY hT,
    keyExampleBlueTau_isSimpleSDDSolOn hB hα.1 hβ hδ hh hχ_cont hχ_glue hχ0
      hτ.le hboundB hT,
    fun t ht ↦ ?_, fun t ht ↦ ?_, fun ε hε ↦ ?_⟩
  · rcases le_or_gt t 0 with ht0 | ht0
    · rw [keyExampleRed_of_nonpos A B α β δ χ hδ.1 hδ.2 hχ0 ht0,
        keyExampleYellowTau_of_nonpos A B α β δ χ hτ.le hδ.1 hδ.2 hχ0 ht0]
    · rw [keyExampleRed_of_nonneg A B α β δ χ ht0.le,
        keyExampleYellowTau_of_Icc A B α β δ χ ht0.le ht.2]
  · rcases le_or_gt t 0 with ht0 | ht0
    · rw [keyExampleRed_of_nonpos A B α β δ χ hδ.1 hδ.2 hχ0 ht0,
        keyExampleBlueTau_of_nonpos A B α β δ χ hτ.le hδ.1 hδ.2 hχ0 ht0]
    · rw [keyExampleRed_of_nonneg A B α β δ χ ht0.le,
        keyExampleBlueTau_of_Icc A B α β δ χ ht0.le ht.2]
  · have hCy : 0 < keyExampleYellowCoeff A α * (τ + ε - τ) ^ (1 / (1 - α)) :=
      mul_pos (keyExampleYellowCoeff_pos hA hα.2) (Real.rpow_pos_of_pos (by linarith [hε.1]) _)
    have hDb : 0 < keyExampleBlueCoeff B β * (τ + ε - τ) ^ (1 / (1 - β)) :=
      mul_pos (keyExampleBlueCoeff_pos hB hβ.2) (Real.rpow_pos_of_pos (by linarith [hε.1]) _)
    have h1 : keyExampleYellowTau A B α β δ χ τ (τ + ε) < keyExampleRed A B α β δ χ (τ + ε) := by
      rw [keyExampleYellowTau_of_ge A B α β δ χ hτ.le hα.2 (by linarith [hε.1]),
        keyExampleRed_of_nonneg A B α β δ χ (by linarith [hε.1])]
      linarith
    have h2 : keyExampleRed A B α β δ χ (τ + ε) < keyExampleBlueTau A B α β δ χ τ (τ + ε) := by
      rw [keyExampleRed_of_nonneg A B α β δ χ (by linarith [hε.1]),
        keyExampleBlueTau_of_ge A B α β δ χ hτ.le hβ.2 (by linarith [hε.1])]
      linarith
    have hmem : τ + ε ∈ Ioc τ (τ + ε) := ⟨by linarith [hε.1], le_rfl⟩
    exact ⟨fun heq ↦ h1.ne' (heq hmem),
      fun heq ↦ h2.ne (heq hmem),
      fun heq ↦ (h1.trans h2).ne (heq hmem)⟩

end ColorsAndGraphs

end Papers.arxiv_2604_10265
