module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ashwin, Claire Postlethwaite, Jan
   Sieber, "Local interaction of two systems with saddle-node bifurcations: mutualistic and
   mixed cases", arXiv:2605.03557 (v1), https://arxiv.org/abs/2605.03557, DOI:
   https://doi.org/10.1088/1361-6544/ae788a. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarNormalForm.Symmetry
public import Papers.arxiv_2605_03557.Equilibria

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Defining Boundary-Value Systems for Non-Central SNIC and SNICeroclinic Continuation

Boundary-value defining systems for numerical continuation of non-central SNIC and SNICeroclinic
codimension-two bifurcations in Section 4.3 and Appendix A of
`arXiv:2605.03557v1` (`main-new.tex`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_03557.euclidDot`, `Papers.arxiv_2605_03557.euclidNorm`,
  `Papers.arxiv_2605_03557.appendixODE`: Euclidean geometry on `ℝ × ℝ` and Appendix A vector
  field `f(u, p)` (`\eqref{gen:ode}`) for `p = (mu, β, gam)`.
- `Papers.arxiv_2605_03557.isOrbitSegment_iff_flow_sub_eq_zero`,
  `Papers.arxiv_2605_03557.exists_isOrbitSegment_iff_flow_sub_eq_zero`,
  `Papers.arxiv_2605_03557.isOrbitSegment_iff_physicalTime`: `[0, 1]` orbit-segment shooting
  and physical-time `[0, T]` equivalences (`\eqref{gen:orbitseg}`).
- `Papers.arxiv_2605_03557.IsSaddleNodeNullPair`,
  `Papers.arxiv_2605_03557.existsUnique_isSaddleNodeNullPair`,
  `Papers.arxiv_2605_03557.not_exists_isSaddleNodeNullPair_of_trace_zero`,
  `Papers.arxiv_2605_03557.snRightNullvec`, `Papers.arxiv_2605_03557.snLeftNullvec`:
  existence, uniqueness, and `trace J = 0` sharpness for `\eqref{gen:ncsnic:nullvecs}`.
- `Papers.arxiv_2605_03557.IsSaddleStableEigenvec`,
  `Papers.arxiv_2605_03557.existsUnique_isSaddleStableEigenvec`,
  `Papers.arxiv_2605_03557.saddleStableEigval`,
  `Papers.arxiv_2605_03557.saddleStableEigenvec`: unique oriented saddle stable unit
  eigenvector `\eqref{gen:homsnic:evec}` when `det J < 0`.
- `Papers.arxiv_2605_03557.phaseConditionPrinted`,
  `Papers.arxiv_2605_03557.phaseConditionRef`,
  `Papers.arxiv_2605_03557.phaseConditionRef_eq_integral`,
  `Papers.arxiv_2605_03557.phaseConditionRef_self_eq_zero`,
  `Papers.arxiv_2605_03557.hasDerivAt_phaseConditionRef_shift`,
  `Papers.arxiv_2605_03557.phaseConditionPrinted_periodic_self_eq_norm_sq`: integral phase
  conditions `\eqref{gen:ncsnic:phase}` and `\eqref{gen:homsnic:phase}`.
- `Papers.arxiv_2605_03557.IsSNICDefiningSol`,
  `Papers.arxiv_2605_03557.IsSNICeroclinicDefiningSol`,
  `Papers.arxiv_2605_03557.mixed_transversally_stable_sn_and_saddle_coexistence`,
  `Papers.arxiv_2605_03557.mixed_snicDefiningSol_witness`: SNIC and SNICeroclinic defining
  systems, gap signs, `s_+ = 0` characterization, endpoint distances, and mixed-case witnesses.

## Source correspondence

- Section 4.3 (`main-new.tex`, lines 477–486) and Appendix A (`main-new.tex`, lines 714–819).

## Formalization Notes

- Lines 759 & 806 (`\eqref{gen:ncsnic:phase}`, `\eqref{gen:homsnic:phase}`) omit the derivative
  dot on `\dot u_{\mathrm{r}}(t)`; see `phaseConditionPrinted_periodic_self_eq_norm_sq`,
  `phaseConditionRef_eq_integral`, and `README.md#formalization-notes`.
-/

public section

open Filter Matrix MeasureTheory Metric Polynomial Set Topology
open scoped ContDiff Interval NNReal

namespace Papers.arxiv_2605_03557

/-! ### 1. Euclidean Geometry, Appendix ODE `\eqref{gen:ode}`, and Orbit Segments -/

/-- Standard Euclidean dot product `uᵀ v = u.1 * v.1 + u.2 * v.2` on `ℝ × ℝ`. -/
def euclidDot (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

theorem euclidDot_def (u v : ℝ × ℝ) : euclidDot u v = u.1 * v.1 + u.2 * v.2 := by rfl

@[simp, grind =] theorem euclidDot_apply (x₁ y₁ x₂ y₂ : ℝ) :
    euclidDot (x₁, y₁) (x₂, y₂) = x₁ * x₂ + y₁ * y₂ := by rfl

theorem euclidDot_comm (u v : ℝ × ℝ) : euclidDot u v = euclidDot v u := by
  rw [euclidDot_def, euclidDot_def]; ring

@[simp, grind =] theorem euclidDot_zero_left (v : ℝ × ℝ) : euclidDot 0 v = 0 := by
  simp [euclidDot_def]

@[simp, grind =] theorem euclidDot_zero_right (u : ℝ × ℝ) : euclidDot u 0 = 0 := by
  simp [euclidDot_def]

@[simp, grind =] theorem euclidDot_neg_left (u v : ℝ × ℝ) :
    euclidDot (-u) v = -euclidDot u v := by
  rw [euclidDot_def, euclidDot_def]; simp only [Prod.fst_neg, Prod.snd_neg]; ring

@[simp, grind =] theorem euclidDot_smul_left (c : ℝ) (u v : ℝ × ℝ) :
    euclidDot (c • u) v = c * euclidDot u v := by
  rw [euclidDot_def, euclidDot_def]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

@[simp, grind =] theorem euclidDot_smul_right (c : ℝ) (u v : ℝ × ℝ) :
    euclidDot u (c • v) = c * euclidDot u v := by
  rw [euclidDot_def, euclidDot_def]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem euclidDot_self_nonneg (u : ℝ × ℝ) : 0 ≤ euclidDot u u := by
  rw [euclidDot_def]; nlinarith [sq_nonneg u.1, sq_nonneg u.2]

theorem euclidDot_self_eq_zero {u : ℝ × ℝ} : euclidDot u u = 0 ↔ u = (0, 0) := by
  rw [euclidDot_def, Prod.ext_iff]
  exact ⟨fun h ↦ ⟨by nlinarith [sq_nonneg u.1, sq_nonneg u.2],
    by nlinarith [sq_nonneg u.1, sq_nonneg u.2]⟩, fun ⟨hx, hy⟩ ↦ by simp [hx, hy]⟩

/-- Matrix transpose adjoint identity `uᵀ (J v) = (Jᵀ u)ᵀ v` for `ODE.prodMatrixCLM`. -/
theorem euclidDot_prodMatrixCLM (J : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) :
    euclidDot u (ODE.prodMatrixCLM J v) = euclidDot (ODE.prodMatrixCLM J.transpose u) v := by
  rw [euclidDot_def, euclidDot_def]; simp only [ODE.prodMatrixCLM_apply, Matrix.transpose_apply]
  ring

/-- Standard Euclidean norm `‖u‖₂ = √(uᵀ u)` on `ℝ × ℝ`. -/
noncomputable def euclidNorm (u : ℝ × ℝ) : ℝ := Real.sqrt (euclidDot u u)

theorem euclidNorm_def (u : ℝ × ℝ) : euclidNorm u = Real.sqrt (euclidDot u u) := by rfl

theorem euclidNorm_smul (c : ℝ) (u : ℝ × ℝ) : euclidNorm (c • u) = |c| * euclidNorm u := by
  rw [euclidNorm_def, euclidNorm_def, euclidDot_smul_left, euclidDot_smul_right, ← mul_assoc,
    ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem euclidNorm_eq_one_of_sub_eq_zero {v : ℝ × ℝ} (hv : euclidDot v v - 1 = 0) :
    euclidNorm v = 1 := by
  rw [euclidNorm_def, show euclidDot v v = 1 by linarith, Real.sqrt_one]

/-- Parameter-grouped normal-form vector field `f(u, p)` from Appendix A `\eqref{gen:ode}`, where
`p = (mu, β, gam) : ℝ × ℝ × ℝ` and `u = (x, y) : ℝ × ℝ`. -/
noncomputable def appendixODE (α : ℝ) (p : ℝ × ℝ × ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  vectorFieldMu α p.2.1 p.1 p.2.2 u

theorem appendixODE_def (α : ℝ) (p : ℝ × ℝ × ℝ) :
    appendixODE α p = vectorFieldMu α p.2.1 p.1 p.2.2 := by rfl

@[simp, grind =] theorem appendixODE_apply (α : ℝ) (p : ℝ × ℝ × ℝ) (u : ℝ × ℝ) :
    appendixODE α p u = vectorFieldMu α p.2.1 p.1 p.2.2 u := by rfl

/-- Explicit coordinate formula matching `\eqref{gen:ode}` (`main-new.tex`, lines 722–726). -/
theorem appendixODE_mk_apply (α mu β gam x y : ℝ) :
    appendixODE α (mu, β, gam) (x, y) =
      (-mu - gam + 2 * α * y + x ^ 2 - lambdaTr0 gam α β,
        gam - mu + 2 * β * x + y ^ 2 - lambdaTr0 gam α β) := by
  rw [appendixODE_apply, vectorFieldMu_apply]; ext <;> ring

theorem contDiff_appendixODE (α : ℝ) (p : ℝ × ℝ × ℝ) : ContDiff ℝ ⊤ (appendixODE α p) := by
  rw [appendixODE_def, vectorFieldMu_def]
  exact contDiff_vectorField α p.2.1 (p.1 + lambdaTr0 p.2.2 α p.2.1) p.2.2

theorem locallyLipschitzOn_appendixODE (α : ℝ) (p : ℝ × ℝ × ℝ) (U : Set (ℝ × ℝ)) :
    LocallyLipschitzOn U (appendixODE α p) := by
  rw [appendixODE_def, vectorFieldMu_def]
  exact locallyLipschitzOn_vectorField α p.2.1 (p.1 + lambdaTr0 p.2.2 α p.2.1) p.2.2 U

/-- State-variable Fréchet derivative `\partial_1 f(u, p)` of `appendixODE α p` at `u`. -/
theorem hasFDerivAt_appendixODE (α : ℝ) (p : ℝ × ℝ × ℝ) (u : ℝ × ℝ) :
    HasFDerivAt (appendixODE α p) (ODE.prodMatrixCLM (jacobian α p.2.1 u.1 u.2)) u := by
  rw [appendixODE_def, vectorFieldMu_def]
  exact hasFDerivAt_vectorField α p.2.1 (p.1 + lambdaTr0 p.2.2 α p.2.1) p.2.2 u

/-- **Orbit segment flow-shooting equivalence (`\eqref{gen:orbitseg}`, lines 734–741)**. -/
theorem isOrbitSegment_iff_flow_sub_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} {K : ℝ≥0} (hf : LipschitzWith K f)
    (u_minus u_plus : E) (T : ℝ) (u : ℝ → E) :
    ODE.IsOrbitSegment f u_minus u_plus T u ↔
      0 = ODE.globalSolution f hf u_minus T - u_plus ∧
        EqOn u (fun t ↦ ODE.globalSolution f hf u_minus (T * t)) (Icc 0 1) := by
  rw [ODE.isOrbitSegment_iff_globalSolution hf u_minus u_plus T u]
  exact ⟨fun ⟨h, heq⟩ ↦ ⟨by rw [h, sub_self], heq⟩,
    fun ⟨h, heq⟩ ↦ ⟨(sub_eq_zero.mp h.symm).symm, heq⟩⟩

/-- Existential shooting characterization of `\eqref{gen:orbitseg}` (`main-new.tex`, line 740). -/
theorem exists_isOrbitSegment_iff_flow_sub_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} {K : ℝ≥0} (hf : LipschitzWith K f)
    (u_minus u_plus : E) (T : ℝ) :
    (∃ u : ℝ → E, ODE.IsOrbitSegment f u_minus u_plus T u) ↔
      0 = ODE.globalSolution f hf u_minus T - u_plus :=
  ⟨fun ⟨u, hu⟩ ↦ ((isOrbitSegment_iff_flow_sub_eq_zero hf u_minus u_plus T u).mp hu).1,
   fun h ↦ ⟨fun t ↦ ODE.globalSolution f hf u_minus (T * t),
     (isOrbitSegment_iff_flow_sub_eq_zero hf u_minus u_plus T _).mpr ⟨h, eqOn_refl _ _⟩⟩⟩

/-- **Physical-time `[0, T]` trajectory equivalence (`0 < T`)**: `ODE.IsOrbitSegment f u_minus
u_plus T u` holds iff `v(τ) := u(τ / T)` solves `HasDerivWithinAt v (f (v τ)) (Icc 0 T) τ` on
`[0, T]` with `v 0 = u_minus` and `v T = u_plus`. -/
theorem isOrbitSegment_iff_physicalTime {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (u_minus u_plus : E) {T : ℝ} (hT : 0 < T) (u : ℝ → E) :
    ODE.IsOrbitSegment f u_minus u_plus T u ↔
      let v : ℝ → E := fun τ ↦ u (τ / T)
      v 0 = u_minus ∧ v T = u_plus ∧
        ∀ τ ∈ Icc 0 T, HasDerivWithinAt v (f (v τ)) (Icc 0 T) τ := by
  rw [ODE.isOrbitSegment_iff]; dsimp only; rw [zero_div, div_self hT.ne']
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hm1 : MapsTo (fun τ : ℝ ↦ τ / T) (Icc 0 T) (Icc 0 1) := fun τ hτ ↦
    ⟨div_nonneg hτ.1 hT.le, (div_le_one hT).mpr hτ.2⟩
  have hm2 : MapsTo (fun t : ℝ ↦ T * t) (Icc 0 1) (Icc 0 T) := fun t ht ↦
    ⟨mul_nonneg hT.le ht.1, by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hT.le⟩
  refine ⟨fun hu τ hτ ↦ ?_, fun hv t ht ↦ ?_⟩
  · have hd :=
      (((hasDerivAt_id τ).div_const T).congr_deriv (one_div T)).hasDerivWithinAt (s := Icc 0 T)
    exact ((hu (τ / T) (hm1 hτ)).scomp τ hd hm1).congr_deriv
      (by rw [smul_smul, inv_mul_cancel₀ hT.ne', one_smul])
  · have hd :=
      (((hasDerivAt_id t).const_mul T).congr_deriv (mul_one T)).hasDerivWithinAt (s := Icc 0 1)
    exact (((hv (T * t) (hm2 ht)).scomp t hd hm2).congr
      (fun r _ ↦ congrArg u (mul_div_cancel_left₀ r hT.ne').symm)
      (congrArg u (mul_div_cancel_left₀ t hT.ne').symm)).congr_deriv
      (by rw [mul_div_cancel_left₀ t hT.ne'])

/-! ### 2. Saddle-Node Right and Left Nullvectors `\eqref{gen:ncsnic:nullvecs}` -/

/-- Defining conditions `\eqref{gen:ncsnic:nullvecs}` (`main-new.tex`, lines 764–771) for the
uniquely normalized and oriented right and left nullvectors `(v, w)` of `J` relative to
`(u, u_dev)`. -/
def IsSaddleNodeNullPair (J : Matrix (Fin 2) (Fin 2) ℝ) (u u_dev v w : ℝ × ℝ) : Prop :=
  ODE.prodMatrixCLM J v = (0, 0) ∧ euclidDot v v - 1 = 0 ∧ 0 < euclidDot v (u_dev - u) ∧
  ODE.prodMatrixCLM J.transpose w = (0, 0) ∧ euclidDot w v - 1 = 0

theorem isSaddleNodeNullPair_def (J : Matrix (Fin 2) (Fin 2) ℝ) (u u_dev v w : ℝ × ℝ) :
    IsSaddleNodeNullPair J u u_dev v w =
      (ODE.prodMatrixCLM J v = (0, 0) ∧ euclidDot v v - 1 = 0 ∧ 0 < euclidDot v (u_dev - u) ∧
        ODE.prodMatrixCLM J.transpose w = (0, 0) ∧ euclidDot w v - 1 = 0) := by rfl

@[simp, grind =] theorem isSaddleNodeNullPair_iff {J : Matrix (Fin 2) (Fin 2) ℝ}
    {u u_dev v w : ℝ × ℝ} :
    IsSaddleNodeNullPair J u u_dev v w ↔
      ODE.prodMatrixCLM J v = (0, 0) ∧ euclidDot v v - 1 = 0 ∧ 0 < euclidDot v (u_dev - u) ∧
        ODE.prodMatrixCLM J.transpose w = (0, 0) ∧ euclidDot w v - 1 = 0 := by rfl

private lemma row_perp_span {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < euclidDot (-b, a) (-b, a) ∧ ∀ v : ℝ × ℝ, a * v.1 + b * v.2 = 0 →
      v = (euclidDot (-b, a) v / euclidDot (-b, a) (-b, a)) • (-b, a) := by
  have hpos : 0 < (-b) * (-b) + a * a :=
    hab.elim (fun ha ↦ by nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b])
      (fun hb ↦ by nlinarith [sq_pos_of_ne_zero hb, sq_nonneg a])
  refine ⟨hpos, fun v hv ↦ ?_⟩
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, euclidDot_def] <;>
    rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
  · linear_combination a * hv
  · linear_combination b * hv

private lemma exists_unit_ker_generator {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : J.det = 0) (hJ : J ≠ 0) :
    ∃ v₁ : ℝ × ℝ, euclidDot v₁ v₁ = 1 ∧ ODE.prodMatrixCLM J v₁ = (0, 0) ∧
      ∀ v : ℝ × ℝ, ODE.prodMatrixCLM J v = (0, 0) ↔ ∃ c : ℝ, v = c • v₁ := by
  have hraw : ∃ r : ℝ × ℝ, 0 < euclidDot r r ∧ ODE.prodMatrixCLM J r = (0, 0) ∧
      ∀ v : ℝ × ℝ, ODE.prodMatrixCLM J v = (0, 0) →
        v = (euclidDot r v / euclidDot r r) • r := by
    rw [Matrix.det_fin_two] at hdet
    by_cases hrow0 : J 0 0 ≠ 0 ∨ J 0 1 ≠ 0
    · obtain ⟨hpos, hspan⟩ := row_perp_span hrow0
      refine ⟨(-J 0 1, J 0 0), hpos, ?_, fun v hv ↦
        hspan v (by simpa [ODE.prodMatrixCLM_apply] using congrArg Prod.fst hv)⟩
      ext
      · simp only [ODE.prodMatrixCLM_apply]; ring
      · simp only [ODE.prodMatrixCLM_apply]; linear_combination hdet
    · push Not at hrow0
      have hrow1 : J 1 0 ≠ 0 ∨ J 1 1 ≠ 0 := by
        by_contra h1; push Not at h1
        exact hJ (by ext i j; fin_cases i <;> fin_cases j <;> simp [hrow0.1, hrow0.2, h1.1, h1.2])
      obtain ⟨hpos, hspan⟩ := row_perp_span hrow1
      refine ⟨(-J 1 1, J 1 0), hpos, ?_, fun v hv ↦
        hspan v (by simpa [ODE.prodMatrixCLM_apply] using congrArg Prod.snd hv)⟩
      ext <;> simp [ODE.prodMatrixCLM_apply, hrow0.1, hrow0.2]; ring
  obtain ⟨r, hr_pos, hr_ker, hr_span⟩ := hraw
  let s : ℝ := Real.sqrt (euclidDot r r)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hr_pos
  have hsq : s * s = euclidDot r r := Real.mul_self_sqrt hr_pos.le
  let v₁ : ℝ × ℝ := s⁻¹ • r
  have hv₁_unit : euclidDot v₁ v₁ = 1 := by
    simp only [v₁, euclidDot_smul_left, euclidDot_smul_right]; field_simp [hs_pos.ne']; linarith
  have hv₁_ker : ODE.prodMatrixCLM J v₁ = (0, 0) := by
    change ODE.prodMatrixCLM J (s⁻¹ • r) = 0; rw [map_smul, hr_ker]; exact smul_zero s⁻¹
  refine ⟨v₁, hv₁_unit, hv₁_ker, fun v ↦ ⟨fun hv ↦ ⟨euclidDot r v / s, ?_⟩, ?_⟩⟩
  · have hc : euclidDot r v / euclidDot r r = euclidDot r v / s * s⁻¹ := by
      rw [← hsq]; field_simp [hs_pos.ne']
    conv_lhs => rw [hr_span v hv]
    rw [hc, ← smul_smul]
  · rintro ⟨c, rfl⟩
    change ODE.prodMatrixCLM J (c • v₁) = 0; rw [map_smul, hv₁_ker]; exact smul_zero c

private lemma existsUnique_oriented_unit_ker {J : Matrix (Fin 2) (Fin 2) ℝ} {d : ℝ × ℝ}
    (hdet : J.det = 0) (hJ : J ≠ 0)
    (hdev : ∃ v₀ : ℝ × ℝ, ODE.prodMatrixCLM J v₀ = (0, 0) ∧ euclidDot v₀ d ≠ 0) :
    ∃! v : ℝ × ℝ, ODE.prodMatrixCLM J v = (0, 0) ∧ euclidDot v v - 1 = 0 ∧ 0 < euclidDot v d := by
  obtain ⟨v₁, hv₁_unit, hv₁_ker, hv₁_span⟩ := exists_unit_ker_generator hdet hJ
  obtain ⟨v₀, hv₀_ker, hv₀_dev⟩ := hdev
  obtain ⟨c₀, rfl⟩ := (hv₁_span v₀).mp hv₀_ker
  have hv₁_dev : euclidDot v₁ d ≠ 0 := fun h0 ↦
    hv₀_dev (by rw [euclidDot_smul_left, h0, mul_zero])
  let v : ℝ × ℝ := if 0 < euclidDot v₁ d then v₁ else -v₁
  have hv_ker : ODE.prodMatrixCLM J v = (0, 0) := by
    dsimp [v]; split_ifs
    · exact hv₁_ker
    · change ODE.prodMatrixCLM J (-v₁) = 0; rw [map_neg]; exact neg_eq_zero.mpr hv₁_ker
  have hv_unit : euclidDot v v = 1 := by
    dsimp [v]; split_ifs
    · exact hv₁_unit
    · rw [euclidDot_def] at hv₁_unit ⊢; simp only [Prod.fst_neg, Prod.snd_neg, neg_mul_neg]
      exact hv₁_unit
  have hv_pos : 0 < euclidDot v d := by
    dsimp [v]; split_ifs with hpos
    · exact hpos
    · rw [euclidDot_neg_left]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hv₁_dev)
  refine ⟨v, ⟨hv_ker, by linarith, hv_pos⟩, fun v' ⟨hv'_ker, hv'_unit, hv'_pos⟩ ↦ ?_⟩
  obtain ⟨c₁, rfl⟩ := (hv₁_span v').mp hv'_ker
  obtain ⟨c, hcv⟩ : ∃ c : ℝ, c₁ • v₁ = c • v := by
    dsimp [v]; split_ifs
    · exact ⟨c₁, rfl⟩
    · exact ⟨-c₁, by simp⟩
  rw [hcv] at hv'_unit hv'_pos ⊢
  have hc_sq : c ^ 2 = 1 := by
    rw [euclidDot_smul_left, euclidDot_smul_right, hv_unit] at hv'_unit; nlinarith
  rcases sq_eq_one_iff.mp hc_sq with rfl | rfl
  · exact one_smul ℝ v
  · rw [euclidDot_smul_left] at hv'_pos; linarith

private lemma orthogonal_collinear_finTwo {w e d : ℝ × ℝ}
    (hw : 0 < euclidDot w w) (he : 0 < euclidDot e e)
    (hwe : euclidDot w e = 0) (hwd : euclidDot w d = 0) :
    d = (euclidDot e d / euclidDot e e) • e := by
  rw [euclidDot_def] at hw he hwe hwd
  have hdet0 : e.2 * d.1 - e.1 * d.2 = 0 := (mul_eq_zero.mp (show
    (w.1 * w.1 + w.2 * w.2) * (e.2 * d.1 - e.1 * d.2) = 0 by
      linear_combination (w.1 * e.2 - w.2 * e.1) * hwd - (w.1 * d.2 - w.2 * d.1) * hwe
    )).resolve_left hw.ne'
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, euclidDot_def] <;>
    rw [div_mul_eq_mul_div, eq_div_iff he.ne']
  · linear_combination e.2 * hdet0
  · linear_combination -e.1 * hdet0

/-- **Existence and uniqueness of saddle-node right and left nullvectors
(`\eqref{gen:ncsnic:nullvecs}`, lines 763–772)**. -/
theorem existsUnique_isSaddleNodeNullPair {J : Matrix (Fin 2) (Fin 2) ℝ} {u u_dev : ℝ × ℝ}
    (hdet : J.det = 0) (htr : J.trace ≠ 0)
    (hdev : ∃ v₀ : ℝ × ℝ, ODE.prodMatrixCLM J v₀ = (0, 0) ∧ euclidDot v₀ (u_dev - u) ≠ 0) :
    ∃! vw : (ℝ × ℝ) × (ℝ × ℝ), IsSaddleNodeNullPair J u u_dev vw.1 vw.2 := by
  have hJ : J ≠ 0 := fun h0 ↦ htr (by simp [h0])
  have hJt : J.transpose ≠ 0 := fun h0 ↦ hJ (by simpa using congrArg Matrix.transpose h0)
  obtain ⟨v, ⟨hv_ker, hv_unit, hv_pos⟩, hv_uniq⟩ := existsUnique_oriented_unit_ker hdet hJ hdev
  obtain ⟨w₁, hw₁_unit, hw₁_ker, hw₁_span⟩ :=
    exists_unit_ker_generator (by rw [Matrix.det_transpose, hdet]) hJt
  have hw₁v_ne : euclidDot w₁ v ≠ 0 := fun hwv ↦ by
    have hJ2 : J ^ 2 = 0 := by
      rw [sq]; apply ODE.prodMatrixCLM_injective
      rw [ODE.prodMatrixCLM_mul, ODE.prodMatrixCLM_zero]
      refine ContinuousLinearMap.ext fun x ↦ ?_
      have hwz : euclidDot w₁ (ODE.prodMatrixCLM J x) = 0 := by
        rw [euclidDot_prodMatrixCLM, hw₁_ker, Prod.mk_zero_zero, euclidDot_zero_left]
      have hz := orthogonal_collinear_finTwo (by linarith) (by linarith) hwv hwz
      change ODE.prodMatrixCLM J (ODE.prodMatrixCLM J x) = 0
      rw [hz, map_smul, hv_ker]; exact smul_zero _
    exact htr (((double_zero_eigenvalue_dichotomy J).1.mpr hJ2).1)
  let w : ℝ × ℝ := (euclidDot w₁ v)⁻¹ • w₁
  have hw_ker : ODE.prodMatrixCLM J.transpose w = (0, 0) := by
    change ODE.prodMatrixCLM J.transpose ((euclidDot w₁ v)⁻¹ • w₁) = 0
    rw [map_smul, hw₁_ker]; exact smul_zero _
  refine ⟨(v, w), ⟨hv_ker, hv_unit, hv_pos, hw_ker,
    by simp [w, euclidDot_smul_left, inv_mul_cancel₀ hw₁v_ne]⟩, ?_⟩
  rintro ⟨v', w'⟩ ⟨hv'_ker, hv'_unit, hv'_pos, hw'_ker, hw'v'_one⟩
  have hv_eq : v' = v := hv_uniq v' ⟨hv'_ker, hv'_unit, hv'_pos⟩
  subst hv_eq
  obtain ⟨d, rfl⟩ := (hw₁_span w').mp hw'_ker
  rw [euclidDot_smul_left] at hw'v'_one
  exact Prod.ext rfl (congrArg (· • w₁) (eq_inv_of_mul_eq_one_left (by linarith)))

/-- **Takens–Bogdanov sharpness (`trace J = 0`)**: if `J.det = 0`, `J.trace = 0`, and `J ≠ 0`,
no `(v, w)` satisfies `IsSaddleNodeNullPair J u u_dev v w`. -/
theorem not_exists_isSaddleNodeNullPair_of_trace_zero {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : J.det = 0) (htr : J.trace = 0) (hJ : J ≠ 0) (u u_dev : ℝ × ℝ) :
    ¬ ∃ v w : ℝ × ℝ, IsSaddleNodeNullPair J u u_dev v w := by
  rintro ⟨v, w, hv_ker, _, _, hw_ker, hwv_one⟩
  obtain ⟨v₁, _, _, hv₁_span⟩ := exists_unit_ker_generator hdet hJ
  rcases (double_zero_eigenvalue_dichotomy J).2.2 ⟨htr, hdet⟩ with ⟨rfl, _⟩ |
    ⟨_, hJ2, ⟨z₀, hz₀_ne⟩, _⟩
  · exact hJ rfl
  · let x₀ : ℝ × ℝ := (z₀ 0, z₀ 1)
    let z : ℝ × ℝ := ODE.prodMatrixCLM J x₀
    have hz_ne : z ≠ (0, 0) := fun hz0 ↦ hz₀_ne <| by
      ext i; fin_cases i
      · simpa [z, x₀, ODE.prodMatrixCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          congrArg Prod.fst hz0
      · simpa [z, x₀, ODE.prodMatrixCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          congrArg Prod.snd hz0
    have hz_ker : ODE.prodMatrixCLM J z = (0, 0) := by
      have hmul : ODE.prodMatrixCLM (J * J) x₀ = (0, 0) := by
        rw [← sq, hJ2, ODE.prodMatrixCLM_zero]; rfl
      rwa [ODE.prodMatrixCLM_mul] at hmul
    obtain ⟨cz, hcz⟩ := (hv₁_span z).mp hz_ker
    have hcz_ne : cz ≠ 0 := fun h0 ↦ hz_ne (by rw [hcz, h0, zero_smul]; rfl)
    obtain ⟨cv, rfl⟩ := (hv₁_span v).mp hv_ker
    have hv_range : cv • v₁ = ODE.prodMatrixCLM J ((cv * cz⁻¹) • x₀) := by
      rw [map_smul]; change cv • v₁ = (cv * cz⁻¹) • z
      rw [hcz, smul_smul, mul_assoc, inv_mul_cancel₀ hcz_ne, mul_one]
    have hwv_zero : euclidDot w (cv • v₁) = 0 := by
      rw [hv_range, euclidDot_prodMatrixCLM, hw_ker, Prod.mk_zero_zero, euclidDot_zero_left]
    linarith

private noncomputable def snNullPair (J : Matrix (Fin 2) (Fin 2) ℝ) (u u_dev : ℝ × ℝ) :
    (ℝ × ℝ) × (ℝ × ℝ) := by
  classical
  exact if h : ∃ vw : (ℝ × ℝ) × (ℝ × ℝ), IsSaddleNodeNullPair J u u_dev vw.1 vw.2 then h.choose
    else ((0, 0), (0, 0))

/-- Canonical oriented right nullvector `v_c(u, p, u_dev)` of `\eqref{gen:ncsnic:nullvecs}`. -/
noncomputable def snRightNullvec (J : Matrix (Fin 2) (Fin 2) ℝ) (u u_dev : ℝ × ℝ) : ℝ × ℝ :=
  (snNullPair J u u_dev).1

/-- Canonical dual left nullvector `w_c(u, p, u_dev)` of `\eqref{gen:ncsnic:nullvecs}`. -/
noncomputable def snLeftNullvec (J : Matrix (Fin 2) (Fin 2) ℝ) (u u_dev : ℝ × ℝ) : ℝ × ℝ :=
  (snNullPair J u u_dev).2

/-- Specification of `snRightNullvec` and `snLeftNullvec` under saddle-node non-degeneracy. -/
theorem snRightNullvec_snLeftNullvec_spec {J : Matrix (Fin 2) (Fin 2) ℝ} {u u_dev : ℝ × ℝ}
    (hdet : J.det = 0) (htr : J.trace ≠ 0)
    (hdev : ∃ v₀ : ℝ × ℝ, ODE.prodMatrixCLM J v₀ = (0, 0) ∧ euclidDot v₀ (u_dev - u) ≠ 0) :
    IsSaddleNodeNullPair J u u_dev (snRightNullvec J u u_dev) (snLeftNullvec J u u_dev) := by
  obtain ⟨vw, hvw, _⟩ := existsUnique_isSaddleNodeNullPair hdet htr hdev
  rw [snRightNullvec, snLeftNullvec, snNullPair]
  split_ifs with h
  · exact h.choose_spec
  · exact (h ⟨vw, hvw⟩).elim

/-- Uniqueness characterization pinning `(v, w)` to `(snRightNullvec, snLeftNullvec)`. -/
theorem isSaddleNodeNullPair_iff_eq {J : Matrix (Fin 2) (Fin 2) ℝ} {u u_dev v w : ℝ × ℝ}
    (hdet : J.det = 0) (htr : J.trace ≠ 0)
    (hdev : ∃ v₀ : ℝ × ℝ, ODE.prodMatrixCLM J v₀ = (0, 0) ∧ euclidDot v₀ (u_dev - u) ≠ 0) :
    IsSaddleNodeNullPair J u u_dev v w ↔
      v = snRightNullvec J u u_dev ∧ w = snLeftNullvec J u u_dev := by
  have hspec := snRightNullvec_snLeftNullvec_spec hdet htr hdev
  obtain ⟨_, _, hunique⟩ := existsUnique_isSaddleNodeNullPair hdet htr hdev
  exact ⟨fun h ↦ Prod.ext_iff.mp ((hunique (v, w) h).trans
    (hunique (snRightNullvec J u u_dev, snLeftNullvec J u u_dev) hspec).symm),
    fun ⟨hv, hw⟩ ↦ hv ▸ hw ▸ hspec⟩

/-! ### 3. Saddle Stable Unit Eigenvector `\eqref{gen:homsnic:evec}` -/

/-- Defining conditions `\eqref{gen:homsnic:evec}` (`main-new.tex`, line 811) for the stable
eigenvalue `lam < 0` and oriented unit stable eigenvector `v_s(u, p, u_dev)` of a saddle `J`. -/
def IsSaddleStableEigenvec (J : Matrix (Fin 2) (Fin 2) ℝ) (u u_dev : ℝ × ℝ)
    (lam : ℝ) (v : ℝ × ℝ) : Prop :=
  ODE.prodMatrixCLM J v - lam • v = (0, 0) ∧ euclidDot v v - 1 = 0 ∧
  lam < 0 ∧ 0 < euclidDot v (u_dev - u)

theorem isSaddleStableEigenvec_def (J : Matrix (Fin 2) (Fin 2) ℝ) (u u_dev : ℝ × ℝ)
    (lam : ℝ) (v : ℝ × ℝ) :
    IsSaddleStableEigenvec J u u_dev lam v =
      (ODE.prodMatrixCLM J v - lam • v = (0, 0) ∧ euclidDot v v - 1 = 0 ∧
        lam < 0 ∧ 0 < euclidDot v (u_dev - u)) := by rfl

@[simp, grind =] theorem isSaddleStableEigenvec_iff {J : Matrix (Fin 2) (Fin 2) ℝ}
    {u u_dev : ℝ × ℝ} {lam : ℝ} {v : ℝ × ℝ} :
    IsSaddleStableEigenvec J u u_dev lam v ↔
      ODE.prodMatrixCLM J v - lam • v = (0, 0) ∧ euclidDot v v - 1 = 0 ∧
        lam < 0 ∧ 0 < euclidDot v (u_dev - u) := by rfl

/-- Unique negative (stable) eigenvalue `(trace J - √(trace J ^ 2 - 4 * det J)) / 2` of a
hyperbolic planar saddle matrix `J` (`J.det < 0`). -/
noncomputable def saddleStableEigval (J : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (J.trace - Real.sqrt (J.trace ^ 2 - 4 * J.det)) / 2

theorem saddleStableEigval_def (J : Matrix (Fin 2) (Fin 2) ℝ) :
    saddleStableEigval J = (J.trace - Real.sqrt (J.trace ^ 2 - 4 * J.det)) / 2 := by rfl

theorem saddleStableEigval_neg {J : Matrix (Fin 2) (Fin 2) ℝ} (hdet : J.det < 0) :
    saddleStableEigval J < 0 := by
  rw [saddleStableEigval_def]
  have hsqrt : |J.trace| < Real.sqrt (J.trace ^ 2 - 4 * J.det) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  linarith [le_abs_self J.trace]

private lemma prodMatrixCLM_sub_smul_one (J : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) (v : ℝ × ℝ) :
    ODE.prodMatrixCLM (J - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v =
      ODE.prodMatrixCLM J v - lam • v := by
  ext <;> simp [ODE.prodMatrixCLM_apply] <;> ring

private lemma saddle_shifted_props {J : Matrix (Fin 2) (Fin 2) ℝ} (hdet : J.det < 0) :
    (J - saddleStableEigval J • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ∧
    0 < (J - saddleStableEigval J • (1 : Matrix (Fin 2) (Fin 2) ℝ)).trace ∧
    ∀ {lam : ℝ} {v : ℝ × ℝ}, ODE.prodMatrixCLM J v - lam • v = (0, 0) →
      euclidDot v v - 1 = 0 → lam < 0 → lam = saddleStableEigval J := by
  have h00 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := rfl
  have h01 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := rfl
  have h10 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := rfl
  have h11 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := rfl
  have hchar : ∀ μ : ℝ,
      (J - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = μ ^ 2 - J.trace * μ + J.det := fun μ ↦ by
    rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h00, h01, h10, h11]; ring
  let Δ : ℝ := J.trace ^ 2 - 4 * J.det
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; nlinarith [sq_nonneg J.trace]
  have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
  refine ⟨?_, ?_, fun {lam v} hv_eig hv_unit hlam_neg ↦ ?_⟩
  · rw [hchar, saddleStableEigval_def]; dsimp [Δ] at hsq; linear_combination (1 / 4 : ℝ) * hsq
  · rw [Matrix.trace_fin_two]
    have htr : J.trace = J 0 0 + J 1 1 := Matrix.trace_fin_two J
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h00, h11, mul_one,
      saddleStableEigval_def]
    linarith [Real.sqrt_pos.mpr hΔ_pos]
  · let M := J - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hM : ODE.prodMatrixCLM M v = (0, 0) := by rwa [prodMatrixCLM_sub_smul_one]
    have h0 : M 0 0 * v.1 + M 0 1 * v.2 = 0 := by
      simpa [ODE.prodMatrixCLM_apply] using congrArg Prod.fst hM
    have h1 : M 1 0 * v.1 + M 1 1 * v.2 = 0 := by
      simpa [ODE.prodMatrixCLM_apply] using congrArg Prod.snd hM
    have hdet0 : M.det = 0 := by
      by_contra hne
      have hv1 : v.1 = 0 := (mul_eq_zero.mp (by
        rw [Matrix.det_fin_two]; linear_combination M 1 1 * h0 - M 0 1 * h1 : M.det * v.1 = 0
        )).resolve_left hne
      have hv2 : v.2 = 0 := (mul_eq_zero.mp (by
        rw [Matrix.det_fin_two]; linear_combination -M 1 0 * h0 + M 0 0 * h1 : M.det * v.2 = 0
        )).resolve_left hne
      rw [euclidDot_def, hv1, hv2] at hv_unit; norm_num at hv_unit
    have hfac : (lam - saddleStableEigval J) * (lam - (J.trace + Real.sqrt Δ) / 2) = 0 := by
      dsimp [M] at hdet0; rw [hchar] at hdet0; rw [saddleStableEigval_def]; dsimp [Δ] at hsq ⊢
      linear_combination hdet0 - (1 / 4 : ℝ) * hsq
    have hu_pos : 0 < (J.trace + Real.sqrt Δ) / 2 := by
      have hsqrt : |J.trace| < Real.sqrt Δ := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by dsimp [Δ]; linarith)
      linarith [neg_abs_le J.trace]
    rcases mul_eq_zero.mp hfac with h | h <;> linarith

/-- **Existence and uniqueness of the saddle stable unit eigenvector (`\eqref{gen:homsnic:evec}`,
lines 808–812)**. -/
theorem existsUnique_isSaddleStableEigenvec {J : Matrix (Fin 2) (Fin 2) ℝ} {u u_dev : ℝ × ℝ}
    (hdet : J.det < 0)
    (hdev : ∃ v₀ : ℝ × ℝ,
      ODE.prodMatrixCLM J v₀ = saddleStableEigval J • v₀ ∧ euclidDot v₀ (u_dev - u) ≠ 0) :
    ∃! lv : ℝ × (ℝ × ℝ), IsSaddleStableEigenvec J u u_dev lv.1 lv.2 := by
  obtain ⟨hM_det, hM_tr, hpin⟩ := saddle_shifted_props hdet
  let M := J - saddleStableEigval J • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  obtain ⟨v₀, hv₀_eig, hv₀_dev⟩ := hdev
  obtain ⟨v, ⟨hv_ker, hv_unit, hv_pos⟩, hv_uniq⟩ :=
    existsUnique_oriented_unit_ker hM_det (fun h0 ↦ hM_tr.ne' (by simp [h0]))
      ⟨v₀, by rw [prodMatrixCLM_sub_smul_one, hv₀_eig, sub_self]; rfl, hv₀_dev⟩
  rw [prodMatrixCLM_sub_smul_one] at hv_ker
  refine ⟨(saddleStableEigval J, v), ⟨hv_ker, hv_unit, saddleStableEigval_neg hdet, hv_pos⟩, ?_⟩
  rintro ⟨lam', v'⟩ ⟨hv'_eig, hv'_unit, hlam'_neg, hv'_pos⟩
  have hlam_eq : lam' = saddleStableEigval J := hpin hv'_eig hv'_unit hlam'_neg
  subst hlam_eq
  exact Prod.ext rfl (hv_uniq v' ⟨by rwa [prodMatrixCLM_sub_smul_one], hv'_unit, hv'_pos⟩)

/-- Canonical oriented stable unit eigenvector `v_s(u, p, u_dev)` (`\eqref{gen:homsnic:evec}`). -/
noncomputable def saddleStableEigenvec (J : Matrix (Fin 2) (Fin 2) ℝ) (u u_dev : ℝ × ℝ) :
    ℝ × ℝ := by
  classical
  exact if h : ∃ lv : ℝ × (ℝ × ℝ), IsSaddleStableEigenvec J u u_dev lv.1 lv.2 then h.choose.2
    else (0, 0)

/-- Specification of `saddleStableEigval` and `saddleStableEigenvec` when `J.det < 0`. -/
theorem saddleStableEigenvec_spec {J : Matrix (Fin 2) (Fin 2) ℝ} {u u_dev : ℝ × ℝ}
    (hdet : J.det < 0)
    (hdev : ∃ v₀ : ℝ × ℝ,
      ODE.prodMatrixCLM J v₀ = saddleStableEigval J • v₀ ∧ euclidDot v₀ (u_dev - u) ≠ 0) :
    IsSaddleStableEigenvec J u u_dev (saddleStableEigval J)
      (saddleStableEigenvec J u u_dev) := by
  obtain ⟨lv, hlv, _⟩ := existsUnique_isSaddleStableEigenvec hdet hdev
  rw [saddleStableEigenvec]
  split_ifs with h
  · have hch := h.choose_spec
    have hlam : h.choose.1 = saddleStableEigval J :=
      (saddle_shifted_props hdet).2.2 hch.1 hch.2.1 hch.2.2.1
    rwa [← hlam]
  · exact (h ⟨lv, hlv⟩).elim

/-- Uniqueness pinning `(lam, v)` to `(saddleStableEigval, saddleStableEigenvec)`. -/
theorem isSaddleStableEigenvec_iff_eq {J : Matrix (Fin 2) (Fin 2) ℝ} {u u_dev : ℝ × ℝ}
    {lam : ℝ} {v : ℝ × ℝ} (hdet : J.det < 0)
    (hdev : ∃ v₀ : ℝ × ℝ,
      ODE.prodMatrixCLM J v₀ = saddleStableEigval J • v₀ ∧ euclidDot v₀ (u_dev - u) ≠ 0) :
    IsSaddleStableEigenvec J u u_dev lam v ↔
      lam = saddleStableEigval J ∧ v = saddleStableEigenvec J u u_dev := by
  have hspec := saddleStableEigenvec_spec hdet hdev
  obtain ⟨_, _, hunique⟩ := existsUnique_isSaddleStableEigenvec hdet hdev
  exact ⟨fun h ↦ Prod.ext_iff.mp ((hunique (lam, v) h).trans
    (hunique (saddleStableEigval J, saddleStableEigenvec J u u_dev) hspec).symm),
    fun ⟨hl, hv⟩ ↦ hl ▸ hv ▸ hspec⟩

/-! ### 4. Integral Phase Condition `\eqref{gen:ncsnic:phase}` and `\eqref{gen:homsnic:phase}` -/

/-- Printed integral phase functional `\eqref{gen:ncsnic:phase}` / `\eqref{gen:homsnic:phase}`
(`main-new.tex`, lines 759 & 806). -/
noncomputable def phaseConditionPrinted (w_r : ℝ → ℝ × ℝ) (u_r_minus u_r_plus : ℝ × ℝ)
    (u : ℝ → ℝ × ℝ) (u_minus u_plus : ℝ × ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, euclidDot (w_r t) (u t)) +
    euclidDot u_plus ((1 / 2 : ℝ) • u_plus - u_r_plus) -
    euclidDot u_minus ((1 / 2 : ℝ) • u_minus - u_r_minus)

theorem phaseConditionPrinted_def (w_r : ℝ → ℝ × ℝ) (u_r_minus u_r_plus : ℝ × ℝ)
    (u : ℝ → ℝ × ℝ) (u_minus u_plus : ℝ × ℝ) :
    phaseConditionPrinted w_r u_r_minus u_r_plus u u_minus u_plus =
      (∫ t in (0 : ℝ)..1, euclidDot (w_r t) (u t)) +
        euclidDot u_plus ((1 / 2 : ℝ) • u_plus - u_r_plus) -
        euclidDot u_minus ((1 / 2 : ℝ) • u_minus - u_r_minus) := by rfl

/-- Derivative-weighted reference phase functional substituting `w_r = deriv u_ref`. -/
noncomputable def phaseConditionRef (u_ref u : ℝ → ℝ × ℝ) : ℝ :=
  phaseConditionPrinted (deriv u_ref) (u_ref 0) (u_ref 1) u (u 0) (u 1)

theorem phaseConditionRef_def (u_ref u : ℝ → ℝ × ℝ) :
    phaseConditionRef u_ref u =
      phaseConditionPrinted (deriv u_ref) (u_ref 0) (u_ref 1) u (u 0) (u 1) := by rfl

private lemma hasDerivAt_euclidDot {f g : ℝ → ℝ × ℝ} {df dg : ℝ × ℝ} {t : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s ↦ euclidDot (f s) (g s)) (euclidDot df (g t) + euclidDot (f t) dg) t := by
  have hf1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf
  have hg1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hg
  have hf2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf
  have hg2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hg
  refine ((hf1.mul hg1).add (hf2.mul hg2)).congr_deriv ?_
  simp only [Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    euclidDot_def]
  ring

private lemma continuousOn_euclidDot {f g : ℝ → ℝ × ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun t ↦ euclidDot (f t) (g t)) s :=
  ((continuous_fst.comp_continuousOn hf).mul (continuous_fst.comp_continuousOn hg)).add
    ((continuous_snd.comp_continuousOn hf).mul (continuous_snd.comp_continuousOn hg))

/-- **Integration-by-parts identity**: for curves `u_ref, u` differentiable on `[0, 1]` with
continuous derivatives on `[0, 1]`,
`phaseConditionRef u_ref u = ∫ t in (0 : ℝ)..1, euclidDot (u t - u_ref t) (deriv u t)`. -/
theorem phaseConditionRef_eq_integral {u_ref u : ℝ → ℝ × ℝ}
    (hu_ref : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ u_ref t)
    (hdu_ref : ContinuousOn (deriv u_ref) (Icc 0 1))
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ u t)
    (hdu : ContinuousOn (deriv u) (Icc 0 1)) :
    phaseConditionRef u_ref u =
      ∫ t in (0 : ℝ)..1, euclidDot (u t - u_ref t) (deriv u t) := by
  let F : ℝ → ℝ := fun t ↦ euclidDot (u t) ((1 / 2 : ℝ) • u t - u_ref t)
  have hu_cont : ContinuousOn u (Icc 0 1) := fun t ht ↦ (hu t ht).continuousAt.continuousWithinAt
  have huref_cont : ContinuousOn u_ref (Icc 0 1) :=
    fun t ht ↦ (hu_ref t ht).continuousAt.continuousWithinAt
  have hF_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F
      (euclidDot (u t - u_ref t) (deriv u t) - euclidDot (deriv u_ref t) (u t)) t := by
    rw [uIcc_of_le zero_le_one]; intro t ht
    refine (hasDerivAt_euclidDot (hu t ht).hasDerivAt
      (((hu t ht).hasDerivAt.const_smul (1 / 2 : ℝ)).fun_sub
        (hu_ref t ht).hasDerivAt)).congr_deriv ?_
    simp only [Pi.smul_apply, euclidDot_def, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul]; ring
  have hint1 : IntervalIntegrable (fun t ↦ euclidDot (u t - u_ref t) (deriv u t)) volume 0 1 :=
    (continuousOn_euclidDot (hu_cont.sub huref_cont) hdu).intervalIntegrable_of_Icc zero_le_one
  have hint2 : IntervalIntegrable (fun t ↦ euclidDot (deriv u_ref t) (u t)) volume 0 1 :=
    (continuousOn_euclidDot hdu_ref hu_cont).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2] at hftc
  rw [phaseConditionRef_def, phaseConditionPrinted_def]; dsimp [F] at hftc; linarith

/-- **Exact consistency at the reference guess**: `phaseConditionRef u_ref u_ref = 0`. -/
theorem phaseConditionRef_self_eq_zero {u_ref : ℝ → ℝ × ℝ}
    (hu_ref : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ u_ref t)
    (hdu_ref : ContinuousOn (deriv u_ref) (Icc 0 1)) :
    phaseConditionRef u_ref u_ref = 0 := by
  rw [phaseConditionRef_eq_integral hu_ref hdu_ref hu_ref hdu_ref]; simp [sub_self]

/-- **Time-shift transversality of `phaseConditionRef`**: along autonomous time shifts
`s ↦ (fun t ↦ u_ref (t + s))` of any `C¹` (in particular `C²`) trajectory `u_ref`, the derivative
at `s = 0` equals `∫₀¹ ‖deriv u_ref t‖₂² dt`. -/
theorem hasDerivAt_phaseConditionRef_shift {u_ref : ℝ → ℝ × ℝ} (hu_ref : ContDiff ℝ 1 u_ref) :
    HasDerivAt (fun s ↦ phaseConditionRef u_ref (fun t ↦ u_ref (t + s)))
      (∫ t in (0 : ℝ)..1, euclidDot (deriv u_ref t) (deriv u_ref t)) 0 := by
  have hu_diff : Differentiable ℝ u_ref := hu_ref.differentiable one_ne_zero
  have hdu_cont : Continuous (deriv u_ref) := hu_ref.continuous_deriv le_rfl
  let F : ℝ → ℝ → ℝ := fun s t ↦ euclidDot (deriv u_ref t) (u_ref (t + s))
  let F' : ℝ → ℝ → ℝ := fun s t ↦ euclidDot (deriv u_ref t) (deriv u_ref (t + s))
  have hF_cont : ∀ s : ℝ, Continuous (F s) := fun s ↦
    continuousOn_univ.mp (continuousOn_euclidDot hdu_cont.continuousOn
      (hu_ref.continuous.comp (continuous_id.add continuous_const)).continuousOn)
  have hF'0_cont : Continuous (F' 0) :=
    continuousOn_univ.mp (continuousOn_euclidDot hdu_cont.continuousOn
      (hdu_cont.comp (continuous_id.add continuous_const)).continuousOn)
  have hjoint : Continuous fun p : ℝ × ℝ ↦ ‖F' p.1 p.2‖ :=
    continuous_norm.comp (((continuous_fst.comp (hdu_cont.comp continuous_snd)).mul
      (continuous_fst.comp (hdu_cont.comp (continuous_snd.add continuous_fst)))).add
      ((continuous_snd.comp (hdu_cont.comp continuous_snd)).mul
      (continuous_snd.comp (hdu_cont.comp (continuous_snd.add continuous_fst)))))
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) hjoint.continuousOn
  have hd_int : HasDerivAt (fun s ↦ ∫ t in (0 : ℝ)..1, F s t)
      (∫ t in (0 : ℝ)..1, F' 0 t) 0 := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Icc (-1 : ℝ) 1) (bound := fun _ ↦ B) (Icc_mem_nhds (by norm_num) (by norm_num))
      (.of_forall fun s ↦ (hF_cont s).aestronglyMeasurable) ((hF_cont 0).intervalIntegrable 0 1)
      hF'0_cont.aestronglyMeasurable (.of_forall fun t ht s hs ↦ ?_) intervalIntegrable_const
      (.of_forall fun t _ s _ ↦ ?_)).2
    · rw [Set.uIoc_of_le zero_le_one] at ht; simpa using hB (s, t) ⟨hs, ht.1.le, ht.2⟩
    · have hshift : HasDerivAt (fun x : ℝ ↦ u_ref (t + x)) (deriv u_ref (t + s)) s := by
        simpa only [Function.comp_def, id_eq, one_smul] using
          (hu_diff (t + s)).hasDerivAt.scomp s ((hasDerivAt_id s).const_add t)
      simpa only [F, F', euclidDot_zero_left, zero_add] using
        hasDerivAt_euclidDot (hasDerivAt_const s (deriv u_ref t)) hshift
  have hbnd : ∀ t₀ : ℝ,
      HasDerivAt (fun s ↦ euclidDot (u_ref (t₀ + s)) ((1 / 2 : ℝ) • u_ref (t₀ + s) - u_ref t₀))
        0 0 := fun t₀ ↦ by
    have h0 : HasDerivAt u_ref (deriv u_ref t₀) (t₀ + id 0) := by
      simpa only [id_eq, add_zero] using (hu_diff t₀).hasDerivAt
    have hu_at : HasDerivAt (fun s : ℝ ↦ u_ref (t₀ + s)) (deriv u_ref t₀) 0 := by
      simpa only [Function.comp_def, one_smul] using
        h0.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add t₀)
    refine (hasDerivAt_euclidDot hu_at
      ((hu_at.const_smul (1 / 2 : ℝ)).sub_const (u_ref t₀))).congr_deriv ?_
    simp only [Pi.smul_apply, add_zero, euclidDot_def, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
  refine (((hd_int.add (hbnd 1)).sub (hbnd 0)).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
    |>.congr_deriv ?_)
  · simp only [phaseConditionRef_def, phaseConditionPrinted_def, F, Pi.add_apply, Pi.sub_apply]
  · simp only [F', add_zero, sub_zero]

private lemma integral_euclidDot_self_pos {g : ℝ → ℝ × ℝ}
    (hg : ContinuousOn g (Icc 0 1)) (hne : ∃ t₀ ∈ Icc (0 : ℝ) 1, g t₀ ≠ (0, 0)) :
    0 < ∫ t in (0 : ℝ)..1, euclidDot (g t) (g t) := by
  obtain ⟨t₀, ht₀, hne₀⟩ := hne
  exact intervalIntegral.integral_pos zero_lt_one (continuousOn_euclidDot hg hg)
    (fun t _ ↦ euclidDot_self_nonneg (g t))
    ⟨t₀, ht₀, lt_of_le_of_ne (euclidDot_self_nonneg _)
      (fun h ↦ hne₀ (euclidDot_self_eq_zero.mp h.symm))⟩

/-- Strict positivity of `∫₀¹ ‖deriv u_ref t‖₂² dt` when `deriv u_ref` is nonzero somewhere on
`[0, 1]`. -/
theorem integral_euclidDot_deriv_pos {u_ref : ℝ → ℝ × ℝ}
    (hdu_ref : ContinuousOn (deriv u_ref) (Icc 0 1))
    (hne : ∃ t₀ ∈ Icc (0 : ℝ) 1, deriv u_ref t₀ ≠ (0, 0)) :
    0 < ∫ t in (0 : ℝ)..1, euclidDot (deriv u_ref t) (deriv u_ref t) :=
  integral_euclidDot_self_pos hdu_ref hne

/-- **Undotted periodic self-evaluation identity**: when undotted `w_r = u_ref` is plugged into
`phaseConditionPrinted` on a periodic curve `u_ref 0 = u_ref 1`, the boundary terms cancel and
leave `∫ t in (0 : ℝ)..1, euclidDot (u_ref t) (u_ref t)`. -/
theorem phaseConditionPrinted_periodic_self_eq_norm_sq {u_ref : ℝ → ℝ × ℝ}
    (hper : u_ref 0 = u_ref 1) :
    phaseConditionPrinted u_ref (u_ref 0) (u_ref 1) u_ref (u_ref 0) (u_ref 1) =
      ∫ t in (0 : ℝ)..1, euclidDot (u_ref t) (u_ref t) := by
  rw [phaseConditionPrinted_def, hper]; ring

/-- Strict positivity of the undotted printed phase condition on any continuous nonzero periodic
curve `u_ref 0 = u_ref 1`. -/
theorem phaseConditionPrinted_periodic_self_pos {u_ref : ℝ → ℝ × ℝ}
    (hper : u_ref 0 = u_ref 1) (hcont : ContinuousOn u_ref (Icc 0 1))
    (hne : ∃ t₀ ∈ Icc (0 : ℝ) 1, u_ref t₀ ≠ (0, 0)) :
    0 < phaseConditionPrinted u_ref (u_ref 0) (u_ref 1) u_ref (u_ref 0) (u_ref 1) := by
  rw [phaseConditionPrinted_periodic_self_eq_norm_sq hper]
  exact integral_euclidDot_self_pos hcont hne

/-! ### 5. Non-Central SNIC and SNICeroclinic Defining Systems and Mixed Witnesses -/

private lemma sub_eq_smul_of_bc {a b v : ℝ × ℝ} {s : ℝ} (h : a - b + s • v = (0, 0)) :
    b - a = s • v := by
  ext
  · have h1 := congrArg Prod.fst h; simp at h1 ⊢; linarith
  · have h2 := congrArg Prod.snd h; simp at h2 ⊢; linarith

/-- Full SNIC defining boundary-value system `\eqref{gen:ncsnic:orbit}`–`\eqref{gen:ncsnic:phase}`
(`main-new.tex`, lines 746–772) at a transversally stable saddle-node `u_sn`. -/
def IsSNICDefiningSol (α : ℝ) (u_ref : ℝ → ℝ × ℝ) (p : ℝ × ℝ × ℝ)
    (u_minus u_plus u_sn : ℝ × ℝ) (s_minus s_plus T : ℝ) (u : ℝ → ℝ × ℝ)
    (v_c w_c : ℝ × ℝ) : Prop :=
  ODE.IsOrbitSegment (appendixODE α p) u_minus u_plus T u ∧
  appendixODE α p u_sn = (0, 0) ∧ (jacobian α p.2.1 u_sn.1 u_sn.2).det = 0 ∧
  (jacobian α p.2.1 u_sn.1 u_sn.2).trace < 0 ∧
  IsSaddleNodeNullPair (jacobian α p.2.1 u_sn.1 u_sn.2) u_sn u_minus v_c w_c ∧
  u_sn - u_minus + s_minus • v_c = (0, 0) ∧
  euclidDot w_c (u_plus - u_sn) - s_plus = 0 ∧ phaseConditionRef u_ref u = 0

theorem isSNICDefiningSol_def (α : ℝ) (u_ref : ℝ → ℝ × ℝ) (p : ℝ × ℝ × ℝ)
    (u_minus u_plus u_sn : ℝ × ℝ) (s_minus s_plus T : ℝ) (u : ℝ → ℝ × ℝ) (v_c w_c : ℝ × ℝ) :
    IsSNICDefiningSol α u_ref p u_minus u_plus u_sn s_minus s_plus T u v_c w_c =
      (ODE.IsOrbitSegment (appendixODE α p) u_minus u_plus T u ∧
        appendixODE α p u_sn = (0, 0) ∧ (jacobian α p.2.1 u_sn.1 u_sn.2).det = 0 ∧
        (jacobian α p.2.1 u_sn.1 u_sn.2).trace < 0 ∧
        IsSaddleNodeNullPair (jacobian α p.2.1 u_sn.1 u_sn.2) u_sn u_minus v_c w_c ∧
        u_sn - u_minus + s_minus • v_c = (0, 0) ∧
        euclidDot w_c (u_plus - u_sn) - s_plus = 0 ∧ phaseConditionRef u_ref u = 0) := by rfl

@[simp, grind =] theorem isSNICDefiningSol_iff {α : ℝ} {u_ref : ℝ → ℝ × ℝ} {p : ℝ × ℝ × ℝ}
    {u_minus u_plus u_sn : ℝ × ℝ} {s_minus s_plus T : ℝ} {u : ℝ → ℝ × ℝ} {v_c w_c : ℝ × ℝ} :
    IsSNICDefiningSol α u_ref p u_minus u_plus u_sn s_minus s_plus T u v_c w_c ↔
      ODE.IsOrbitSegment (appendixODE α p) u_minus u_plus T u ∧
        appendixODE α p u_sn = (0, 0) ∧ (jacobian α p.2.1 u_sn.1 u_sn.2).det = 0 ∧
        (jacobian α p.2.1 u_sn.1 u_sn.2).trace < 0 ∧
        IsSaddleNodeNullPair (jacobian α p.2.1 u_sn.1 u_sn.2) u_sn u_minus v_c w_c ∧
        u_sn - u_minus + s_minus • v_c = (0, 0) ∧
        euclidDot w_c (u_plus - u_sn) - s_plus = 0 ∧ phaseConditionRef u_ref u = 0 := by rfl

/-- Full SNICeroclinic defining boundary-value system
`\eqref{gen:homsnic:orbit}`–`\eqref{gen:homsnic:phase}` (`main-new.tex`, lines 791–813). -/
def IsSNICeroclinicDefiningSol (α : ℝ) (u_ref : ℝ → ℝ × ℝ) (p : ℝ × ℝ × ℝ)
    (u_minus u_plus u_sn u_sa : ℝ × ℝ) (s_minus s_plus T : ℝ) (u : ℝ → ℝ × ℝ)
    (v_c w_c : ℝ × ℝ) (lam_s : ℝ) (v_s : ℝ × ℝ) : Prop :=
  ODE.IsOrbitSegment (appendixODE α p) u_minus u_plus T u ∧
  appendixODE α p u_sn = (0, 0) ∧ (jacobian α p.2.1 u_sn.1 u_sn.2).det = 0 ∧
  (jacobian α p.2.1 u_sn.1 u_sn.2).trace < 0 ∧
  appendixODE α p u_sa = (0, 0) ∧ (jacobian α p.2.1 u_sa.1 u_sa.2).det < 0 ∧
  IsSaddleNodeNullPair (jacobian α p.2.1 u_sn.1 u_sn.2) u_sn u_minus v_c w_c ∧
  IsSaddleStableEigenvec (jacobian α p.2.1 u_sa.1 u_sa.2) u_sa u_plus lam_s v_s ∧
  u_sn - u_minus + s_minus • v_c = (0, 0) ∧ u_sa - u_plus + s_plus • v_s = (0, 0) ∧
  phaseConditionRef u_ref u = 0

theorem isSNICeroclinicDefiningSol_def (α : ℝ) (u_ref : ℝ → ℝ × ℝ) (p : ℝ × ℝ × ℝ)
    (u_minus u_plus u_sn u_sa : ℝ × ℝ) (s_minus s_plus T : ℝ) (u : ℝ → ℝ × ℝ)
    (v_c w_c : ℝ × ℝ) (lam_s : ℝ) (v_s : ℝ × ℝ) :
    IsSNICeroclinicDefiningSol α u_ref p u_minus u_plus u_sn u_sa s_minus s_plus T u
        v_c w_c lam_s v_s =
      (ODE.IsOrbitSegment (appendixODE α p) u_minus u_plus T u ∧
        appendixODE α p u_sn = (0, 0) ∧ (jacobian α p.2.1 u_sn.1 u_sn.2).det = 0 ∧
        (jacobian α p.2.1 u_sn.1 u_sn.2).trace < 0 ∧
        appendixODE α p u_sa = (0, 0) ∧ (jacobian α p.2.1 u_sa.1 u_sa.2).det < 0 ∧
        IsSaddleNodeNullPair (jacobian α p.2.1 u_sn.1 u_sn.2) u_sn u_minus v_c w_c ∧
        IsSaddleStableEigenvec (jacobian α p.2.1 u_sa.1 u_sa.2) u_sa u_plus lam_s v_s ∧
        u_sn - u_minus + s_minus • v_c = (0, 0) ∧ u_sa - u_plus + s_plus • v_s = (0, 0) ∧
        phaseConditionRef u_ref u = 0) := by rfl

@[simp, grind =] theorem isSNICeroclinicDefiningSol_iff {α : ℝ} {u_ref : ℝ → ℝ × ℝ}
    {p : ℝ × ℝ × ℝ} {u_minus u_plus u_sn u_sa : ℝ × ℝ} {s_minus s_plus T : ℝ}
    {u : ℝ → ℝ × ℝ} {v_c w_c : ℝ × ℝ} {lam_s : ℝ} {v_s : ℝ × ℝ} :
    IsSNICeroclinicDefiningSol α u_ref p u_minus u_plus u_sn u_sa s_minus s_plus T u
        v_c w_c lam_s v_s ↔
      ODE.IsOrbitSegment (appendixODE α p) u_minus u_plus T u ∧
        appendixODE α p u_sn = (0, 0) ∧ (jacobian α p.2.1 u_sn.1 u_sn.2).det = 0 ∧
        (jacobian α p.2.1 u_sn.1 u_sn.2).trace < 0 ∧
        appendixODE α p u_sa = (0, 0) ∧ (jacobian α p.2.1 u_sa.1 u_sa.2).det < 0 ∧
        IsSaddleNodeNullPair (jacobian α p.2.1 u_sn.1 u_sn.2) u_sn u_minus v_c w_c ∧
        IsSaddleStableEigenvec (jacobian α p.2.1 u_sa.1 u_sa.2) u_sa u_plus lam_s v_s ∧
        u_sn - u_minus + s_minus • v_c = (0, 0) ∧ u_sa - u_plus + s_plus • v_s = (0, 0) ∧
        phaseConditionRef u_ref u = 0 := by rfl

section DefiningProperties

variable {α : ℝ} {u_ref : ℝ → ℝ × ℝ} {p : ℝ × ℝ × ℝ}
  {u_minus u_plus u_sn u_sa : ℝ × ℝ} {s_minus s_plus T : ℝ} {u : ℝ → ℝ × ℝ}
  {v_c w_c : ℝ × ℝ} {lam_s : ℝ} {v_s : ℝ × ℝ}

theorem IsSNICDefiningSol.nullvecs_eq
    (h : IsSNICDefiningSol α u_ref p u_minus u_plus u_sn s_minus s_plus T u v_c w_c) :
    v_c = snRightNullvec (jacobian α p.2.1 u_sn.1 u_sn.2) u_sn u_minus ∧
      w_c = snLeftNullvec (jacobian α p.2.1 u_sn.1 u_sn.2) u_sn u_minus :=
  (isSaddleNodeNullPair_iff_eq h.2.2.1 h.2.2.2.1.ne
    ⟨v_c, h.2.2.2.2.1.1, h.2.2.2.2.1.2.2.1.ne'⟩).mp h.2.2.2.2.1

theorem IsSNICDefiningSol.s_minus_eq
    (h : IsSNICDefiningSol α u_ref p u_minus u_plus u_sn s_minus s_plus T u v_c w_c) :
    s_minus = euclidDot v_c (u_minus - u_sn) := by
  rw [sub_eq_smul_of_bc h.2.2.2.2.2.1, euclidDot_smul_right,
    show euclidDot v_c v_c = 1 by linarith [h.2.2.2.2.1.2.1], mul_one]

/-- Strict positivity `0 < s_minus` (`main-new.tex`, line 780). -/
theorem IsSNICDefiningSol.s_minus_pos
    (h : IsSNICDefiningSol α u_ref p u_minus u_plus u_sn s_minus s_plus T u v_c w_c) :
    0 < s_minus := by
  rw [h.s_minus_eq]; exact h.2.2.2.2.1.2.2.1

/-- **Non-central SNIC arrival characterization (`s_plus = 0`, lines 482 & 783)**: `s_plus = 0`
holds iff `u_plus - u_sn` lies in `range J(u_sn)`. -/
theorem IsSNICDefiningSol.s_plus_eq_zero_iff_mem_range_jacobian
    (h : IsSNICDefiningSol α u_ref p u_minus u_plus u_sn s_minus s_plus T u v_c w_c) :
    s_plus = 0 ↔
      ∃ z : ℝ × ℝ, u_plus - u_sn = ODE.prodMatrixCLM (jacobian α p.2.1 u_sn.1 u_sn.2) z := by
  obtain ⟨_, _, _, htr, hnull, _, hbc_p, _⟩ := h
  let J := jacobian α p.2.1 u_sn.1 u_sn.2
  rw [show s_plus = euclidDot w_c (u_plus - u_sn) by linarith]
  refine ⟨fun horth ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · have hJ_ne : J ≠ 0 := fun h0 ↦ htr.ne (by simp [J, h0])
    have hw_ne : w_c ≠ (0, 0) := fun h0 ↦ by
      have hw1 := hnull.2.2.2.2; rw [h0, Prod.mk_zero_zero, euclidDot_zero_left] at hw1
      norm_num at hw1
    have hw_pos : 0 < euclidDot w_c w_c := lt_of_le_of_ne (euclidDot_self_nonneg w_c)
      (fun h0 ↦ hw_ne (euclidDot_self_eq_zero.mp h0.symm))
    have hex_col : ∃ b : ℝ × ℝ, ODE.prodMatrixCLM J b ≠ (0, 0) := by
      by_cases h10 : ODE.prodMatrixCLM J (1, 0) ≠ (0, 0)
      · exact ⟨(1, 0), h10⟩
      · push Not at h10
        refine ⟨(0, 1), fun h01 ↦ hJ_ne (ODE.prodMatrixCLM_injective ?_)⟩
        rw [ODE.prodMatrixCLM_zero]; refine ContinuousLinearMap.ext fun q ↦ ?_
        have hq : q = q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        rw [hq, map_add, map_smul, map_smul]
        change q.1 • ODE.prodMatrixCLM J (1, 0) + q.2 • ODE.prodMatrixCLM J (0, 1) = 0
        rw [h10, h01]; simp
    obtain ⟨b, hb_ne⟩ := hex_col
    have he_pos : 0 < euclidDot (ODE.prodMatrixCLM J b) (ODE.prodMatrixCLM J b) :=
      lt_of_le_of_ne (euclidDot_self_nonneg _)
        (fun h0 ↦ hb_ne (euclidDot_self_eq_zero.mp h0.symm))
    have hwe : euclidDot w_c (ODE.prodMatrixCLM J b) = 0 := by
      rw [euclidDot_prodMatrixCLM, hnull.2.2.2.1, Prod.mk_zero_zero, euclidDot_zero_left]
    refine ⟨(euclidDot (ODE.prodMatrixCLM J b) (u_plus - u_sn) /
      euclidDot (ODE.prodMatrixCLM J b) (ODE.prodMatrixCLM J b)) • b, ?_⟩
    rw [map_smul]; exact orthogonal_collinear_finTwo hw_pos he_pos hwe horth
  · rw [hz, euclidDot_prodMatrixCLM, hnull.2.2.2.1, Prod.mk_zero_zero, euclidDot_zero_left]

/-- Strong-stable eigenspace equivalence: `s_plus = 0` iff `u_plus - u_sn` is an eigenvector of
`J(u_sn)` with negative eigenvalue `trace J(u_sn) < 0`. -/
theorem IsSNICDefiningSol.s_plus_eq_zero_iff_strong_stable_eigenspace
    (h : IsSNICDefiningSol α u_ref p u_minus u_plus u_sn s_minus s_plus T u v_c w_c) :
    s_plus = 0 ↔
      ODE.prodMatrixCLM (jacobian α p.2.1 u_sn.1 u_sn.2) (u_plus - u_sn) =
        (jacobian α p.2.1 u_sn.1 u_sn.2).trace • (u_plus - u_sn) := by
  rw [h.s_plus_eq_zero_iff_mem_range_jacobian]
  let J := jacobian α p.2.1 u_sn.1 u_sn.2
  have hdet : J.det = 0 := h.2.2.1
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun heig ↦ ⟨J.trace⁻¹ • (u_plus - u_sn), ?_⟩⟩
  · rw [hz]; rw [Matrix.det_fin_two] at hdet
    ext <;> simp only [ODE.prodMatrixCLM_apply, Matrix.trace_fin_two, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    · linear_combination -z.1 * hdet
    · linear_combination -z.2 * hdet
  · rw [map_smul, heig, smul_smul, inv_mul_cancel₀ h.2.2.2.1.ne, one_smul]

/-- **Exact SNIC endpoint distance identity (`main-new.tex`, line 786)**:
`‖u_- - u_sn‖₂ + ‖u_+ - u_sn‖₂ = |s_-| + ‖u_+ - u_sn‖₂ = s_- + ‖u_+ - u_sn‖₂`. -/
theorem IsSNICDefiningSol.endpoint_distance_eq
    (h : IsSNICDefiningSol α u_ref p u_minus u_plus u_sn s_minus s_plus T u v_c w_c) :
    euclidNorm (u_minus - u_sn) + euclidNorm (u_plus - u_sn) =
        |s_minus| + euclidNorm (u_plus - u_sn) ∧
      euclidNorm (u_minus - u_sn) + euclidNorm (u_plus - u_sn) =
        s_minus + euclidNorm (u_plus - u_sn) := by
  have hnorm_m : euclidNorm (u_minus - u_sn) = |s_minus| := by
    rw [sub_eq_smul_of_bc h.2.2.2.2.2.1, euclidNorm_smul,
      euclidNorm_eq_one_of_sub_eq_zero h.2.2.2.2.1.2.1, mul_one]
  exact ⟨by rw [hnorm_m], by rw [hnorm_m, abs_of_pos h.s_minus_pos]⟩

theorem IsSNICeroclinicDefiningSol.u_sn_ne_u_sa
    (h : IsSNICeroclinicDefiningSol α u_ref p u_minus u_plus u_sn u_sa s_minus s_plus T u
      v_c w_c lam_s v_s) :
    u_sn ≠ u_sa := fun heq ↦ by
  have hd0 := h.2.2.1; rw [heq] at hd0; linarith [h.2.2.2.2.2.1]

theorem IsSNICeroclinicDefiningSol.vectors_eq
    (h : IsSNICeroclinicDefiningSol α u_ref p u_minus u_plus u_sn u_sa s_minus s_plus T u
      v_c w_c lam_s v_s) :
    v_c = snRightNullvec (jacobian α p.2.1 u_sn.1 u_sn.2) u_sn u_minus ∧
      w_c = snLeftNullvec (jacobian α p.2.1 u_sn.1 u_sn.2) u_sn u_minus ∧
      lam_s = saddleStableEigval (jacobian α p.2.1 u_sa.1 u_sa.2) ∧
      v_s = saddleStableEigenvec (jacobian α p.2.1 u_sa.1 u_sa.2) u_sa u_plus := by
  obtain ⟨_, _, hdet_sn, htr_sn, _, hdet_sa, hnull, heig, _, _, _⟩ := h
  obtain ⟨hvc, hwc⟩ :=
    (isSaddleNodeNullPair_iff_eq hdet_sn htr_sn.ne ⟨v_c, hnull.1, hnull.2.2.1.ne'⟩).mp hnull
  have hlam : lam_s = saddleStableEigval (jacobian α p.2.1 u_sa.1 u_sa.2) :=
    (saddle_shifted_props hdet_sa).2.2 heig.1 heig.2.1 heig.2.2.1
  have hv_eig : ODE.prodMatrixCLM (jacobian α p.2.1 u_sa.1 u_sa.2) v_s =
      saddleStableEigval (jacobian α p.2.1 u_sa.1 u_sa.2) • v_s := by
    rw [← hlam]; exact sub_eq_zero.mp heig.1
  exact ⟨hvc, hwc, hlam,
    ((isSaddleStableEigenvec_iff_eq hdet_sa ⟨v_s, hv_eig, heig.2.2.2.ne'⟩).mp heig).2⟩

/-- **Strict positivity `0 < s_minus ∧ 0 < s_plus` (`main-new.tex`, line 813)**. -/
theorem IsSNICeroclinicDefiningSol.s_minus_pos_and_s_plus_pos
    (h : IsSNICeroclinicDefiningSol α u_ref p u_minus u_plus u_sn u_sa s_minus s_plus T u
      v_c w_c lam_s v_s) :
    0 < s_minus ∧ 0 < s_plus := by
  obtain ⟨_, _, _, _, _, _, hnull, heig, hbc_m, hbc_p, _⟩ := h
  have hm : euclidDot v_c (u_minus - u_sn) = s_minus := by
    rw [sub_eq_smul_of_bc hbc_m, euclidDot_smul_right,
      show euclidDot v_c v_c = 1 by linarith [hnull.2.1], mul_one]
  have hp : euclidDot v_s (u_plus - u_sa) = s_plus := by
    rw [sub_eq_smul_of_bc hbc_p, euclidDot_smul_right,
      show euclidDot v_s v_s = 1 by linarith [heig.2.1], mul_one]
  exact ⟨hm ▸ hnull.2.2.1, hp ▸ heig.2.2.2⟩

/-- **Exact SNICeroclinic endpoint gap distance (`main-new.tex`, line 816)**:
`‖u_- - u_sn‖₂ + ‖u_+ - u_sa‖₂ = s_- + s_+`. -/
theorem IsSNICeroclinicDefiningSol.endpoint_distance_eq
    (h : IsSNICeroclinicDefiningSol α u_ref p u_minus u_plus u_sn u_sa s_minus s_plus T u
      v_c w_c lam_s v_s) :
    euclidNorm (u_minus - u_sn) + euclidNorm (u_plus - u_sa) = s_minus + s_plus := by
  obtain ⟨hs_m, hs_p⟩ := h.s_minus_pos_and_s_plus_pos
  rw [sub_eq_smul_of_bc h.2.2.2.2.2.2.2.2.1, sub_eq_smul_of_bc h.2.2.2.2.2.2.2.2.2.1,
    euclidNorm_smul, euclidNorm_smul, euclidNorm_eq_one_of_sub_eq_zero h.2.2.2.2.2.2.1.2.1,
    euclidNorm_eq_one_of_sub_eq_zero h.2.2.2.2.2.2.2.1.2.1, mul_one, mul_one,
    abs_of_pos hs_m, abs_of_pos hs_p]

end DefiningProperties

private lemma mixed_sn_base :
    IsMixed (31 / 10) (-13 / 10) ∧ (31 / 10 : ℝ) + (-13 / 10) ≠ 0 ∧
    appendixODE (31 / 10)
      (muParam (31 / 10) (-13 / 10) (791967 / 62500) (55827 / 15625), -13 / 10, 55827 / 15625) =
      vectorField (31 / 10) (-13 / 10) (791967 / 62500) (55827 / 15625) ∧
    appendixODE (31 / 10)
      (muParam (31 / 10) (-13 / 10) (791967 / 62500) (55827 / 15625), -13 / 10, 55827 / 15625)
      (-5 / 2, 403 / 250) = (0, 0) ∧
    (jacobian (31 / 10) (-13 / 10) (-5 / 2) (403 / 250)).det = 0 ∧
    (jacobian (31 / 10) (-13 / 10) (-5 / 2) (403 / 250)).trace = -222 / 125 ∧
    ∀ x : ℝ, (eqQuarticX (31 / 10) (-13 / 10) (791967 / 62500) (55827 / 15625)).eval x =
      (x + 5 / 2) ^ 2 * (x ^ 2 - 5 * x - 34347 / 2500) := by
  have hvf := vectorFieldMu_muParam (31 / 10) (-13 / 10) (791967 / 62500) (55827 / 15625)
  refine ⟨by rw [isMixed_iff]; norm_num, by norm_num, hvf,
    by rw [appendixODE_apply]; dsimp only; rw [hvf, vectorField_apply]; ext <;> norm_num,
    by rw [jacobian_det]; norm_num, by rw [jacobian_trace]; norm_num, fun x ↦ ?_⟩
  rw [eqQuarticX_eval]; ring

/-- **Mixed-case transversally stable saddle-node and hyperbolic saddle coexistence witness**:
at `(α, β) = (31/10, -13/10)` (`IsMixed (31/10) (-13/10)`, `α + β ≠ 0`) with
`(lam, gam) = (791967/62500, 55827/15625)` and `mu = muParam (31/10) (-13/10) lam gam`,
`appendixODE (31/10) (mu, -13/10, gam)` possesses both the transversally stable saddle-node
`u_sn = (-5/2, 403/250)` (`det J = 0`, `trace J = -222/125 < 0`) and a distinct hyperbolic saddle
`u_sa` (`det J < 0`) in `(-10, 10) × (-10, 10)` realizing `IsSaddleStableEigenvec`. -/
theorem mixed_transversally_stable_sn_and_saddle_coexistence :
    let α : ℝ := 31 / 10; let β : ℝ := -13 / 10
    let lam : ℝ := 791967 / 62500; let gam : ℝ := 55827 / 15625
    let p : ℝ × ℝ × ℝ := (muParam α β lam gam, β, gam)
    let u_sn : ℝ × ℝ := (-5 / 2, 403 / 250)
    IsMixed α β ∧ α + β ≠ 0 ∧ appendixODE α p u_sn = (0, 0) ∧
    (jacobian α β u_sn.1 u_sn.2).det = 0 ∧ (jacobian α β u_sn.1 u_sn.2).trace = -222 / 125 ∧
    (jacobian α β u_sn.1 u_sn.2).trace < 0 ∧ u_sn ∈ Ioo (-10 : ℝ) 10 ×ˢ Ioo (-10 : ℝ) 10 ∧
    ∃ u_sa u_dev : ℝ × ℝ,
      u_sa ≠ u_sn ∧ u_sa ∈ Ioo (-10 : ℝ) 10 ×ˢ Ioo (-10 : ℝ) 10 ∧
      appendixODE α p u_sa = (0, 0) ∧ (jacobian α β u_sa.1 u_sa.2).det < 0 ∧
      ¬ ODE.IsLyapunovStable (appendixODE α p) u_sa ∧
      IsSaddleStableEigenvec (jacobian α β u_sa.1 u_sa.2) u_sa u_dev
        (saddleStableEigval (jacobian α β u_sa.1 u_sa.2))
        (saddleStableEigenvec (jacobian α β u_sa.1 u_sa.2) u_sa u_dev) := by
  intro α β lam gam p u_sn
  obtain ⟨hmix, hsum, hvf, husn_eq, husn_det, husn_tr, hfac⟩ := mixed_sn_base
  let Q : ℝ → ℝ := fun x ↦ x ^ 2 - 5 * x - 34347 / 2500
  have hQ_cont : ContinuousOn Q (Icc 5 7) :=
    (((continuous_pow 2).sub (continuous_const.mul continuous_id)).sub
      continuous_const).continuousOn
  obtain ⟨x_sa, hx_sa, hQx_sa⟩ := intermediate_value_Icc (by norm_num : (5 : ℝ) ≤ 7) hQ_cont
    (show (0 : ℝ) ∈ Icc (Q 5) (Q 7) from ⟨by dsimp [Q]; norm_num, by dsimp [Q]; norm_num⟩)
  change Q x_sa = 0 at hQx_sa
  have hx_gt5 : 5 < x_sa := lt_of_le_of_ne hx_sa.1 fun h ↦ by
    rw [← h] at hQx_sa; dsimp [Q] at hQx_sa; norm_num at hQx_sa
  have hx_lt7 : x_sa < 7 := lt_of_le_of_ne hx_sa.2 fun h ↦ by
    rw [h] at hQx_sa; dsimp [Q] at hQx_sa; norm_num at hQx_sa
  let u_sa : ℝ × ℝ := (x_sa, (lam + gam - x_sa ^ 2) / (2 * α))
  have husa_vf : IsEquilibrium α β lam gam u_sa :=
    (isEquilibrium_iff_eqQuarticX (by norm_num [α]) β lam gam u_sa).mpr
      ⟨by change (eqQuarticX α β lam gam).eval x_sa = 0; rw [hfac]; change _ * Q x_sa = 0
          rw [hQx_sa, mul_zero], rfl⟩
  have husa_det : (jacobian α β u_sa.1 u_sa.2).det < 0 := by
    have hder := derivative_eqQuarticX_eval husa_vf
    rw [(eval_derivative_eqQuarticX α β lam gam u_sa.1).1] at hder
    have hid : 4 * x_sa ^ 3 - 4 * (lam + gam) * x_sa + 8 * α ^ 2 * β =
        (x_sa + 5 / 2) ^ 2 * (2 * x_sa - 5) + 2 * (x_sa + 5 / 2) * Q x_sa := by
      dsimp [Q, α, β, lam, gam]; ring
    have hder_pos : 0 < 4 * u_sa.1 ^ 3 - 4 * (lam + gam) * u_sa.1 + 8 * α ^ 2 * β := by
      change 0 < 4 * x_sa ^ 3 - 4 * (lam + gam) * x_sa + 8 * α ^ 2 * β
      rw [hid, hQx_sa, mul_zero, add_zero]; exact mul_pos (by positivity) (by linarith)
    have h2α : -2 * α = -31 / 5 := by norm_num [α]
    rw [h2α] at hder; rw [hder] at hder_pos
    change (jacobian α β x_sa ((lam + gam - x_sa ^ 2) / (2 * α))).det < 0; linarith
  have husa_box : u_sa ∈ Ioo (-10 : ℝ) 10 ×ˢ Ioo (-10 : ℝ) 10 := by
    have hx2_lo : 25 < x_sa ^ 2 := by nlinarith [hx_gt5]
    have hx2_hi : x_sa ^ 2 < 49 := by nlinarith [hx_gt5, hx_lt7]
    have hy_eq : u_sa.2 = (40611 / 2500 - x_sa ^ 2) * (5 / 31) := by
      dsimp [u_sa, α, lam, gam]; ring
    exact ⟨⟨by dsimp [u_sa]; linarith, by dsimp [u_sa]; linarith⟩,
      ⟨by rw [hy_eq]; linarith, by rw [hy_eq]; linarith⟩⟩
  obtain ⟨hM_det, hM_tr, _⟩ := saddle_shifted_props husa_det
  obtain ⟨v₀, hv₀_unit, hv₀_ker, _⟩ :=
    exists_unit_ker_generator hM_det (fun h0 ↦ hM_tr.ne' (by simp [h0]))
  have hv₀_eig : ODE.prodMatrixCLM (jacobian α β u_sa.1 u_sa.2) v₀ =
      saddleStableEigval (jacobian α β u_sa.1 u_sa.2) • v₀ := by
    rw [prodMatrixCLM_sub_smul_one] at hv₀_ker; exact sub_eq_zero.mp hv₀_ker
  refine ⟨hmix, hsum, husn_eq, husn_det, husn_tr, by rw [husn_tr]; norm_num,
    ⟨⟨by norm_num [u_sn], by norm_num [u_sn]⟩, ⟨by norm_num [u_sn], by norm_num [u_sn]⟩⟩,
    u_sa, u_sa + v₀,
    fun h ↦ by have := congrArg Prod.fst h; dsimp [u_sa, u_sn] at this; linarith,
    husa_box, by rw [hvf]; exact (isEquilibrium_def α β lam gam u_sa).mp husa_vf, husa_det,
    by rw [hvf]; exact not_isLyapunovStable_of_det_neg husa_vf husa_det,
    saddleStableEigenvec_spec husa_det ⟨v₀, hv₀_eig,
      by rw [add_sub_cancel_left, hv₀_unit]; norm_num⟩⟩

private lemma exists_c1_orbitSegment_from {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ⊤ f)
    (u_minus : ℝ × ℝ) :
    ∃ T > 0, ∃ u : ℝ → ℝ × ℝ,
      ODE.IsOrbitSegment f u_minus (u 1) T u ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (T • f (u t)) t) ∧
      ContinuousOn (deriv u) (Icc 0 1) := by
  have hf_lip : LocallyLipschitzOn univ f := fun _ _ ↦
    let ⟨K, V, hV, hK⟩ := (hf.of_le le_top).contDiffAt.exists_lipschitzOnWith
    ⟨K, V, nhdsWithin_le_nhds hV, hK⟩
  obtain ⟨δ₀, hδ₀, x₀, hx₀⟩ := ODE.exists_localForwardODESol isOpen_univ hf_lip (mem_univ u_minus)
  let T : ℝ := δ₀ / 2
  have hT_pos : 0 < T := half_pos hδ₀
  let γ : ℝ → ℝ × ℝ := fun s ↦ if s ≤ 0 then u_minus + s • f u_minus else x₀ s
  have hγ0 : γ 0 = u_minus := by simp [γ]
  have hγ_eqOn : EqOn γ x₀ (Icc 0 δ₀) := fun s hs ↦ by
    dsimp [γ]; split_ifs with hle
    · have hs0 : s = 0 := le_antisymm hle hs.1; subst hs0; simp [hx₀.apply_zero]
    · rfl
  have hγ_deriv0 : HasDerivAt γ (f (γ 0)) 0 := by
    have hlin : HasDerivWithinAt (fun s : ℝ ↦ u_minus + s • f u_minus) (f u_minus) (Iic 0) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).smul_const (f u_minus)).const_add u_minus).congr_deriv
        (one_smul ℝ _)).hasDerivWithinAt
    have hleft : HasDerivWithinAt γ (f u_minus) (Iic 0) 0 :=
      hlin.congr (fun s hs ↦ by simp [γ, mem_Iic.mp hs]) (by simp [γ])
    have hd0 := hx₀.hasDerivWithinAt ⟨le_rfl, hδ₀.le⟩; rw [hx₀.apply_zero] at hd0
    have hright : HasDerivWithinAt γ (f u_minus) (Ici 0) 0 :=
      (hd0.congr hγ_eqOn (hγ0.trans hx₀.apply_zero.symm)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE hδ₀)
    rw [hγ0, ← hasDerivWithinAt_univ, ← Iic_union_Ici]; exact hleft.union hright
  have hγ_deriv : ∀ s ∈ Icc 0 T, HasDerivAt γ (f (γ s)) s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · exact hγ_deriv0
    · have hev : γ =ᶠ[𝓝 s] x₀ := by
        filter_upwards [Ioi_mem_nhds hs_pos] with r hr
        exact ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr hr hle).elim
      have hs_eq : γ s = x₀ s := ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr hs_pos hle).elim
      rw [hs_eq]
      exact (hx₀.hasDerivAt ⟨hs_pos, hs.2.trans_lt (half_lt_self hδ₀)⟩).congr_of_eventuallyEq hev
  let u : ℝ → ℝ × ℝ := fun t ↦ γ (T * t)
  have hu_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (T • f (u t)) t := fun t ht ↦ by
    have hTt : T * t ∈ Icc 0 T :=
      ⟨mul_nonneg hT_pos.le ht.1,
        by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hT_pos.le⟩
    simpa only [u, Function.comp_def, mul_one] using
      (hγ_deriv (T * t) hTt).scomp t ((hasDerivAt_id t).const_mul T)
  have hu_cont : ContinuousOn u (Icc 0 1) :=
    fun t ht ↦ (hu_deriv t ht).continuousAt.continuousWithinAt
  have hdu_cont : ContinuousOn (deriv u) (Icc 0 1) :=
    ((hf.continuous.comp_continuousOn hu_cont).const_smul T).congr
      fun t ht ↦ (hu_deriv t ht).deriv
  exact ⟨T, hT_pos, u, ⟨by simp [u, hγ0], rfl, fun t ht ↦ (hu_deriv t ht).hasDerivWithinAt⟩,
    hu_deriv, hdu_cont⟩

/-- **Intended-domain mixed-case `IsSNICDefiningSol` witness**: at `(α, β) = (31/10, -13/10)`
(`IsMixed (31/10) (-13/10)`, `α + β ≠ 0`), the transversally stable saddle-node
`u_sn = (-5/2, 403/250)` admits a genuine `T > 0`, nonconstant solution of `IsSNICDefiningSol`
with `s_minus = 1 / 10` and `deriv u 0 ≠ (0, 0)`. -/
theorem mixed_snicDefiningSol_witness :
    let α : ℝ := 31 / 10; let β : ℝ := -13 / 10
    let lam : ℝ := 791967 / 62500; let gam : ℝ := 55827 / 15625
    let p : ℝ × ℝ × ℝ := (muParam α β lam gam, β, gam)
    let u_sn : ℝ × ℝ := (-5 / 2, 403 / 250)
    IsMixed α β ∧ α + β ≠ 0 ∧
    ∃ (u_minus u_plus v_c w_c : ℝ × ℝ) (s_plus T : ℝ) (u : ℝ → ℝ × ℝ),
      0 < T ∧ deriv u 0 ≠ (0, 0) ∧
      IsSNICDefiningSol α u p u_minus u_plus u_sn (1 / 10) s_plus T u v_c w_c := by
  intro α β lam gam p u_sn
  obtain ⟨hmix, hsum, hvf, husn_eq, husn_det, husn_tr_eq, hfac⟩ := mixed_sn_base
  have husn_tr : (jacobian α p.2.1 u_sn.1 u_sn.2).trace < 0 := by
    change (jacobian α β u_sn.1 u_sn.2).trace < 0; rw [husn_tr_eq]; norm_num
  let v_c : ℝ × ℝ := (Real.sqrt 1586)⁻¹ • ((31 : ℝ), (25 : ℝ))
  let w_c : ℝ × ℝ := (Real.sqrt 1586 / 222) • ((-13 : ℝ), (25 : ℝ))
  let u_minus : ℝ × ℝ := u_sn + (1 / 10 : ℝ) • v_c
  have hsq1586 : Real.sqrt 1586 * Real.sqrt 1586 = 1586 := Real.mul_self_sqrt (by norm_num)
  have hs1586_ne : Real.sqrt 1586 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hvc_unit : euclidDot v_c v_c = 1 := by
    simp only [v_c, euclidDot_smul_left, euclidDot_smul_right, euclidDot_apply]
    field_simp [hs1586_ne]; linarith
  have hnull : IsSaddleNodeNullPair (jacobian α p.2.1 u_sn.1 u_sn.2) u_sn u_minus v_c w_c := by
    refine ⟨by ext <;> simp [v_c, α, p, β, u_sn, ODE.prodMatrixCLM_apply] <;> ring,
      by linarith, ?_,
      by ext <;> simp [w_c, α, p, β, u_sn, ODE.prodMatrixCLM_apply] <;> ring, ?_⟩
    · rw [show u_minus - u_sn = (1 / 10 : ℝ) • v_c by simp [u_minus], euclidDot_smul_right,
        hvc_unit]; norm_num
    · simp only [v_c, w_c, euclidDot_smul_left, euclidDot_smul_right, euclidDot_apply]
      field_simp [hs1586_ne]; linarith
  obtain ⟨T, hT_pos, u, hseg, hu_deriv, hdu_cont⟩ :=
    exists_c1_orbitSegment_from (contDiff_appendixODE α p) u_minus
  have hf_uminus_ne : appendixODE α p u_minus ≠ (0, 0) := fun hf0 ↦ by
    rw [hvf] at hf0
    have heq : IsEquilibrium α β lam gam u_minus :=
      (isEquilibrium_def α β lam gam u_minus).mpr hf0
    have hq := ((isEquilibrium_iff_eqQuarticX (by norm_num [α]) β lam gam u_minus).mp heq).1
    rw [hfac] at hq
    have hs_lo : (39 : ℝ) < Real.sqrt 1586 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 39)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hx_gt : -5 / 2 < u_minus.1 := by
      dsimp [u_minus, u_sn, v_c]
      have : 0 < (Real.sqrt 1586)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)); linarith
    have hx_lt : u_minus.1 < -2 := by
      dsimp [u_minus, u_sn, v_c]
      have : (Real.sqrt 1586)⁻¹ < 1 / 39 := by
        rw [one_div]; exact inv_strictAnti₀ (by norm_num) hs_lo
      linarith
    have hpos : 0 < (u_minus.1 + 5 / 2) ^ 2 * (u_minus.1 ^ 2 - 5 * u_minus.1 - 34347 / 2500) :=
      mul_pos (sq_pos_of_pos (by linarith)) (by nlinarith)
    linarith
  have hdu0_ne : deriv u 0 ≠ (0, 0) := by
    rw [(hu_deriv 0 ⟨le_rfl, zero_le_one⟩).deriv, hseg.1]
    exact fun h0 ↦ hf_uminus_ne ((smul_eq_zero.mp h0).resolve_left hT_pos.ne')
  refine ⟨hmix, hsum, u_minus, u 1, v_c, w_c, euclidDot w_c (u 1 - u_sn), T, u, hT_pos, hdu0_ne,
    hseg, husn_eq, husn_det, husn_tr, hnull, by dsimp [u_minus]; ext <;> simp,
    sub_self _, phaseConditionRef_self_eq_zero (fun t ht ↦ (hu_deriv t ht).differentiableAt)
      hdu_cont⟩

end Papers.arxiv_2605_03557

end
