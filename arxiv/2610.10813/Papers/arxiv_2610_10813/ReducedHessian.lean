module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Boarotto, "Strong Legendre
   regularity and short-time analysis of abnormal curves", arXiv:2610.10813,
   https://arxiv.org/abs/2610.10813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10813.AdaptedFrame
public import Papers.arxiv_2610_10813.ChronologicalDiff
public import Papers.arxiv_2610_10813.CotangentTransport
public import Papers.arxiv_2610_10813.Simplices

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Reduced Hessian and Extended Quadratic Form (`arXiv:2610.10813`)

Formalization of the reduced Hessian `\mathcal Q^t(\bv)`, elimination of
the first control component via `\label{eq:X1_identity}` and `\label{eq:cruc_vanishing}`, the
extended quadratic mapping `\widehat{H^t}(a, f)`, its bilinear kernel
splitting `I₁ + I₂`, identification of `I₁` with the integrated transported Legendre form, and
uniform kernel bounds on `[0, t₀]`, using standard Lean axioms.

## Source correspondence

* `Legendre_paper.tex`: Section 4.1.
-/

noncomputable section

namespace Papers.arxiv_2610_10813

open AdaptedNormalization Bundle Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Manifold NNReal Topology

public section

/-! ### 1. Index embedding `Fin (d - 1) → Fin d` and control splitting helpers -/

section TailIndex

/-- Canonical embedding of transverse indices `j : Fin (d - 1)` into `Fin d` (`j ↦ j + 1`). -/
def tailIdx {d : ℕ} (j : Fin (d - 1)) : Fin d :=
  ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩

lemma tailIdx_def {d : ℕ} (j : Fin (d - 1)) :
    tailIdx j = (⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : Fin d) := by rfl

@[simp, grind =]
lemma tailIdx_val {d : ℕ} (j : Fin (d - 1)) : (tailIdx j : Fin d).1 = j.1 + 1 := by rfl

lemma splitTail_apply_tailIdx {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (j : Fin (d - 1)) :
    splitTail w j = w (tailIdx j) := by
  rw [splitTail_apply, tailIdx_def]

@[simp]
lemma joinSplit_zero_at_zero {d : ℕ} (hd : 0 < d) (a : ℝ)
    (w : EuclideanSpace ℝ (Fin (d - 1))) :
    joinSplit a w ⟨0, hd⟩ = a := by
  rw [joinSplit_def]
  simp

@[simp]
lemma joinSplit_tailIdx {d : ℕ} (a : ℝ) (w : EuclideanSpace ℝ (Fin (d - 1)))
    (j : Fin (d - 1)) :
    joinSplit a w (tailIdx j) = w j := by
  rw [joinSplit_def, tailIdx_def]
  simp

@[simp]
lemma norm_joinSplit_zero {d : ℕ} (hd : 0 < d) (w : EuclideanSpace ℝ (Fin (d - 1))) :
    ‖joinSplit (0 : ℝ) w‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_split hd,
    splitFirst_joinSplit hd, splitTail_joinSplit, zero_pow two_ne_zero, zero_add]

lemma sum_fin_eq_zero_add_tail {F : Type*} [AddCommMonoid F] {d : ℕ} (hd : 0 < d)
    (g : Fin d → F) :
    (∑ i : Fin d, g i) = g ⟨0, hd⟩ + ∑ j : Fin (d - 1), g (tailIdx j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [Fin.sum_univ_succ]
  congr 1

lemma sum_tailIdx_eq_joinSplit_zero {F : Type*} [AddCommGroup F] [Module ℝ F] {d : ℕ}
    (hd : 0 < d) (w : EuclideanSpace ℝ (Fin (d - 1))) (g : Fin d → F) :
    (∑ j : Fin (d - 1), w j • g (tailIdx j)) =
      ∑ i : Fin d, joinSplit (0 : ℝ) w i • g i := by
  rw [sum_fin_eq_zero_add_tail hd fun i ↦ joinSplit (0 : ℝ) w i • g i,
    joinSplit_zero_at_zero, zero_smul, zero_add]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [joinSplit_tailIdx]

end TailIndex

/-! ### 2. Chart coordinates of transported frame and chart-to-manifold tangent lift -/

section ChartTransportedHelpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x} {q₀ : M}
  {u : ℝ → EuclideanSpace ℝ (Fin d)} {q : ℝ → M}
  {lam : ℝ → TauCeti.CotangentBundle I M} {c : ℝ}

/-- Shifted chart coordinate field `H_joint A i (τ - t, z)` representing `X^τ_i` in `κ`. -/
def transportedCoord (A : AdaptedNormalization X q₀ u q lam c) (i : Fin d) (t τ : ℝ)
    (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  H_joint A i (τ - t, z)

lemma transportedCoord_def (A : AdaptedNormalization X q₀ u q lam c) (i : Fin d) (t τ : ℝ) :
    transportedCoord A i t τ = fun z ↦ H_joint A i (τ - t, z) := by rfl

@[simp, grind =]
lemma transportedCoord_apply (A : AdaptedNormalization X q₀ u q lam c) (i : Fin d) (t τ : ℝ)
    (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    transportedCoord A i t τ z = H_joint A i (τ - t, z) := by rfl

lemma transportedCoord_eq_chartFieldCoord (A : AdaptedNormalization X q₀ u q lam c) (i : Fin d)
    {t τ : ℝ} (ht : t ∈ Icc 0 A.t₀) (hτ : τ ∈ Icc 0 A.t₀)
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hz : z ∈ A.U_B) :
    transportedCoord A i t τ z =
      chartFieldCoord I q₀ (transportedField A.Y₀ (A.Y i) t τ) z := by
  rw [transportedCoord_apply, H_joint_apply, Y₀_def]
  exact (A.transported_eq_shift i t τ z ht hτ hz).symm

lemma transportedCoord_self_eq (A : AdaptedNormalization X q₀ u q lam c) (i : Fin d)
    (t : ℝ) (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    transportedCoord A i t t z = chartFieldCoord I q₀ (A.Y i) z := by
  rw [transportedCoord_apply, sub_self, H_joint_apply]
  exact congrFun (congrArg (chartFieldCoord I q₀)
    (funext fun x ↦ transportedField_at_horizon A.Y₀ (A.Y i) 0 x)) z

lemma shiftedUt_isOpen (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ) :
    IsOpen {τ : ℝ | τ - t ∈ A.U_t} :=
  A.hUt_open.preimage (continuous_id.sub continuous_const)

lemma Icc_subset_shiftedUt' (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Icc 0 A.t₀) : Icc 0 A.t₀ ⊆ {τ : ℝ | τ - t ∈ A.U_t} := fun _ hτ ↦
  A.hUt_sub ⟨by linarith [hτ.1, ht.2, A.ht₀_pos.le], by linarith [hτ.2, ht.1, A.ht₀_pos.le]⟩

lemma qt_chart_mem_UB (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Icc 0 A.t₀) : adaptedBaseChart I q₀ (q t) ∈ A.U_B :=
  A.hUB_sub (subset_closure ⟨q t, A.hq_O₁ t ht, rfl⟩)

private lemma contDiffOn_H_joint_at (A : AdaptedNormalization X q₀ u q lam c) (i : Fin d) :
    ContDiffOn ℝ ∞ (H_joint A i) (A.U_t ×ˢ A.U_B) := by
  rw [H_joint_def]
  exact (A.contDiffOn_H_joint i).congr fun p _ ↦ by simp [Y₀_def]

lemma contDiffOn_transportedCoord (A : AdaptedNormalization X q₀ u q lam c) (i : Fin d)
    (t : ℝ) :
    ContDiffOn ℝ ∞ (uncurry (transportedCoord A i t))
      ({τ : ℝ | τ - t ∈ A.U_t} ×ˢ A.U_B) :=
  ((contDiffOn_H_joint_at A i).comp
    ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffOn
    fun _ (hp : _ ∈ {τ : ℝ | τ - t ∈ A.U_t} ×ˢ A.U_B) ↦ ⟨hp.1, hp.2⟩).congr fun _ _ ↦ rfl

lemma contDiffOn_transportedCoord_slice (A : AdaptedNormalization X q₀ u q lam c) (i : Fin d)
    {t τ : ℝ} (hτ : τ - t ∈ A.U_t) :
    ContDiffOn ℝ ∞ (transportedCoord A i t τ) A.U_B :=
  (contDiffOn_transportedCoord A i t).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun _ hz ↦ ⟨hτ, hz⟩

lemma contDiffOn_dTransportedCoord_slice (A : AdaptedNormalization X q₀ u q lam c) (i : Fin d)
    {t τ : ℝ} (hτ : τ - t ∈ A.U_t) :
    ContDiffOn ℝ 2 (dTransportedCoord A i t τ) A.U_B :=
  (A.contDiffOn_dTransportedCoord i t).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun _ hz ↦ ⟨hτ, hz⟩

lemma contDiffAt_transportedCoord (A : AdaptedNormalization X q₀ u q lam c) (i : Fin d)
    {t τ : ℝ} (ht : t ∈ Icc 0 A.t₀) (hτ : τ ∈ Icc 0 A.t₀)
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hz : z ∈ A.U_B) :
    ContDiffAt ℝ 1 (transportedCoord A i t τ) z :=
  ((contDiffOn_transportedCoord_slice A i (Icc_subset_shiftedUt' A ht hτ)).contDiffAt
    (A.hUB_open.mem_nhds hz)).of_le (by simp)

lemma contDiffAt_dTransportedCoord (A : AdaptedNormalization X q₀ u q lam c) (i : Fin d)
    {t τ : ℝ} (ht : t ∈ Icc 0 A.t₀) (hτ : τ ∈ Icc 0 A.t₀)
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hz : z ∈ A.U_B) :
    ContDiffAt ℝ 1 (dTransportedCoord A i t τ) z :=
  ((contDiffOn_dTransportedCoord_slice A i (Icc_subset_shiftedUt' A ht hτ)).contDiffAt
    (A.hUB_open.mem_nhds hz)).of_le (by simp)

lemma differentiableAt_transportedCoord (A : AdaptedNormalization X q₀ u q lam c)
    (i : Fin d) {t τ : ℝ} (ht : t ∈ Icc 0 A.t₀) (hτ : τ ∈ Icc 0 A.t₀)
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hz : z ∈ A.U_B) :
    DifferentiableAt ℝ (transportedCoord A i t τ) z :=
  (contDiffAt_transportedCoord A i ht hτ hz).differentiableAt one_ne_zero

lemma differentiableAt_dTransportedCoord (A : AdaptedNormalization X q₀ u q lam c)
    (i : Fin d) {t τ : ℝ} (ht : t ∈ Icc 0 A.t₀) (hτ : τ ∈ Icc 0 A.t₀)
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hz : z ∈ A.U_B) :
    DifferentiableAt ℝ (dTransportedCoord A i t τ) z :=
  (contDiffAt_dTransportedCoord A i ht hτ hz).differentiableAt one_ne_zero

private lemma fderiv_snd_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ × F → F} {s : ℝ} {z : F} (hg : DifferentiableAt ℝ g (s, z)) :
    fderiv ℝ (fun w ↦ g (s, w)) z =
      (fderiv ℝ g (s, z)).comp (ContinuousLinearMap.inr ℝ ℝ F) := by
  have h_comp := hg.hasFDerivAt.comp (𝕜 := ℝ) (E := F) (F := ℝ × F) (G := F) z
    (HasFDerivAt.prodMk (hasFDerivAt_const s z) (hasFDerivAt_id z))
  have h_inr : (0 : F →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ F) =
      ContinuousLinearMap.inr ℝ ℝ F := by ext x <;> rfl
  rw [h_inr] at h_comp
  exact h_comp.fderiv

lemma hasDerivAt_transportedCoord (A : AdaptedNormalization X q₀ u q lam c) (i : Fin d)
    {t τ : ℝ} (hτ : τ - t ∈ A.U_t)
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hz : z ∈ A.U_B) :
    HasDerivAt (fun s ↦ transportedCoord A i t s z) (dTransportedCoord A i t τ z) τ := by
  have hH_diff : DifferentiableAt ℝ (H_joint A i) (τ - t, z) :=
    ((contDiffOn_H_joint_at A i).contDiffAt
      ((A.hUt_open.prod A.hUB_open).mem_nhds ⟨hτ, hz⟩)).differentiableAt (by simp)
  have hd := hH_diff.hasFDerivAt.comp_hasDerivAt τ
    (HasDerivAt.prodMk ((hasDerivAt_id τ).sub_const t) (hasDerivAt_const τ z))
  simpa only [transportedCoord_def, dTransportedCoord_apply, Function.comp_def, id_eq] using hd

omit [CompleteSpace E] [T2Space M] in
/-- Canonical differential isomorphism pushing chart vectors at `κ x` to `T_x M`. -/
def chartToTangent (I : ModelWithCorners ℝ E H) (q₀ x : M) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] TangentSpace I x :=
  (mfderiv 𝓘(ℝ, E) I (extChartAt I q₀).symm (extChartAt I q₀ x)).comp
    (modelChartEquiv E).symm.toContinuousLinearMap

omit [CompleteSpace E] [T2Space M] in
lemma chartToTangent_def (I : ModelWithCorners ℝ E H) (q₀ x : M) :
    chartToTangent I q₀ x =
      (mfderiv 𝓘(ℝ, E) I (extChartAt I q₀).symm (extChartAt I q₀ x)).comp
        (modelChartEquiv E).symm.toContinuousLinearMap := by rfl

lemma chartToTangent_chartFieldCoord (A : AdaptedNormalization X q₀ u q lam c) {t : ℝ}
    (ht : t ∈ Icc 0 A.t₀) (V : (x : M) → TangentSpace I x) :
    chartToTangent I q₀ (q t) (chartFieldCoord I q₀ V (adaptedBaseChart I q₀ (q t))) =
      V (q t) := by
  have hsrc : q t ∈ (extChartAt I q₀).source :=
    A.hO_src (A.hO₁_sub (subset_closure (A.hq_O₁ t ht)))
  change (mfderiv 𝓘(ℝ, E) I (extChartAt I q₀).symm (extChartAt I q₀ (q t)))
    ((modelChartEquiv E).symm (chartFieldCoord I q₀ V (adaptedBaseChart I q₀ (q t)))) = V (q t)
  rw [chartFieldCoord_apply, adaptedBaseChart_apply, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply, chartField_apply,
    VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv V hsrc
      (by rw [I.range_eq_univ]; exact Filter.univ_mem)]
  have hcomp := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) hsrc
  rw [I.range_eq_univ, mfderivWithin_univ] at hcomp
  exact DFunLike.congr_fun hcomp (V (q t))

lemma lam_chartToTangent_eq (A : AdaptedNormalization X q₀ u q lam c) {t : ℝ}
    (ht : t ∈ Icc 0 A.t₀) (w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    (lam t).2 (chartToTangent I q₀ (q t) w) = A.chartCovector t w := by
  classical
  let V : (x : M) → TangentSpace I x := fun x ↦
    if h : x = q t then h ▸ chartToTangent I q₀ (q t) w else 0
  have hV_qt : V (q t) = chartToTangent I q₀ (q t) w := by dsimp [V]; simp
  have hsrc : q t ∈ (extChartAt I q₀).source :=
    A.hO_src (A.hO₁_sub (subset_closure (A.hq_O₁ t ht)))
  have hcf : chartFieldCoord I q₀ V (adaptedBaseChart I q₀ (q t)) = w := by
    rw [chartFieldCoord_apply, adaptedBaseChart_apply, ContinuousLinearEquiv.symm_apply_apply,
      chartField_apply, VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv V hsrc
        (by rw [I.range_eq_univ]; exact Filter.univ_mem), hV_qt]
    change modelChartEquiv E (mfderiv I 𝓘(ℝ, E) (extChartAt I q₀) (q t)
      (mfderiv 𝓘(ℝ, E) I (extChartAt I q₀).symm (extChartAt I q₀ (q t))
        ((modelChartEquiv E).symm w))) = w
    have hcomp := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (I := I) hsrc
    rw [I.range_eq_univ, mfderivWithin_univ] at hcomp
    have hw := DFunLike.congr_fun hcomp ((modelChartEquiv E).symm w)
    change mfderiv I 𝓘(ℝ, E) (extChartAt I q₀) (q t)
      (mfderiv 𝓘(ℝ, E) I (extChartAt I q₀).symm (extChartAt I q₀ (q t))
        ((modelChartEquiv E).symm w)) = (modelChartEquiv E).symm w at hw
    rw [hw, ContinuousLinearEquiv.apply_symm_apply]
  have h := A.hchartCovector_apply t ht V
  rw [hcf, hV_qt] at h
  exact h.symm

private lemma hY₀_cd' (A : AdaptedNormalization X q₀ u q lam c) :
    ContMDiff I I.tangent ∞ (T% A.Y₀) := by rw [Y₀_def]; exact A.hY_cd ⟨0, A.hd_pos⟩

private lemma contMDiff_controlField_adapted' (A : AdaptedNormalization X q₀ u q lam c)
    (w : EuclideanSpace ℝ (Fin d)) :
    ContMDiff I I.tangent ∞ (T% (controlField A.Y w)) := fun x ↦ by
  rw [show (T% (controlField A.Y w)) = T% (fun y ↦ ∑ i : Fin d, (w i • A.Y i) y) from
    funext fun y ↦ by simp [controlField_apply]]
  exact ContMDiffAt.sum_section fun i _ ↦ (A.hY_cd i).const_smul_section x

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
private lemma chartFieldCoord_sum' (q₀ : M) {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (V : ι → (x : M) → TangentSpace I x) (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    chartFieldCoord I q₀ (fun x ↦ ∑ i ∈ s, a i • V i x) z =
      ∑ i ∈ s, a i • chartFieldCoord I q₀ (V i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact chartFieldCoord_zero I q₀ z
  | insert k s hk ih =>
    rw [show (fun x ↦ ∑ i ∈ insert k s, a i • V i x) = (a k • V k) +
      fun x ↦ ∑ i ∈ s, a i • V i x from funext fun x ↦ Finset.sum_insert hk,
      chartFieldCoord_add, chartFieldCoord_smul, ih, Finset.sum_insert hk]

lemma chartFieldCoord_controlField_transported_eq
    (A : AdaptedNormalization X q₀ u q lam c) {t τ : ℝ} (ht : t ∈ Icc 0 A.t₀)
    (hτ : τ ∈ Icc 0 A.t₀) (w : EuclideanSpace ℝ (Fin d))
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hz : z ∈ A.U_B) :
    chartFieldCoord I q₀ (transportedField A.Y₀ (controlField A.Y w) t τ) z =
      ∑ i : Fin d, w i • transportedCoord A i t τ z := by
  have htf : transportedField A.Y₀ (controlField A.Y w) t τ =
      fun x ↦ ∑ i : Fin d, w i • transportedField A.Y₀ (A.Y i) t τ x := funext fun x ↦ by
    rw [transportedField_apply, VectorField.mpullback_apply, controlField_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, transportedField_apply]; rfl
  rw [htf, chartFieldCoord_sum' q₀ Finset.univ (fun i ↦ w i)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [transportedCoord_eq_chartFieldCoord A i ht hτ hz]

lemma chartFieldCoord_mlieBracket_Y₀_controlField_eq
    (A : AdaptedNormalization X q₀ u q lam c) {t τ : ℝ} (ht : t ∈ Icc 0 A.t₀)
    (hτ : τ ∈ Icc 0 A.t₀) (w : EuclideanSpace ℝ (Fin (d - 1)))
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hz : z ∈ A.U_B) :
    chartFieldCoord I q₀ (VectorField.mlieBracket I A.Y₀
        (transportedField A.Y₀ (controlField A.Y (joinSplit 0 w)) t τ)) z =
      ∑ j : Fin (d - 1), w j • dTransportedCoord A (tailIdx j) t τ z := by
  have hdom : (τ - t, adaptedBaseChartSymm I q₀ z) ∈ TauCeti.flowDomain A.Y₀ := by
    simpa only [Y₀_def] using A.hU_dom (τ - t) (Icc_subset_shiftedUt' A ht hτ) z hz
  have h1 := hasDerivAt_chartFieldCoord_transportedField (hY₀_cd' A)
    (contMDiff_controlField_adapted' A (joinSplit 0 w)) q₀ (A.hUB_tar hz) hdom
  have hfun : (fun s ↦ chartFieldCoord I q₀
        (transportedField A.Y₀ (controlField A.Y (joinSplit 0 w)) t s) z) =
      fun s ↦ ∑ j : Fin (d - 1),
        w j • chartFieldCoord I q₀ (transportedField A.Y₀ (A.Y (tailIdx j)) t s) z := by
    ext s
    have htr : transportedField A.Y₀ (controlField A.Y (joinSplit 0 w)) t s =
        fun x ↦ ∑ j : Fin (d - 1), w j • transportedField A.Y₀ (A.Y (tailIdx j)) t s x := by
      ext x; rw [transportedField_apply, VectorField.mpullback_apply]
      rw [show controlField A.Y (joinSplit 0 w) (TauCeti.flowOf A.Y₀ (s - t) x) =
        ∑ j : Fin (d - 1), w j • A.Y (tailIdx j) (TauCeti.flowOf A.Y₀ (s - t) x) from by
        rw [controlField_apply, sum_tailIdx_eq_joinSplit_zero A.hd_pos w fun i ↦ A.Y i _], map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, transportedField_apply]; rfl
    rw [htr, chartFieldCoord_sum' q₀ Finset.univ (fun j ↦ w j)]
  have h2 : HasDerivAt (fun s ↦ ∑ j : Fin (d - 1),
        w j • chartFieldCoord I q₀ (transportedField A.Y₀ (A.Y (tailIdx j)) t s) z)
      (∑ j : Fin (d - 1), w j • dTransportedCoord A (tailIdx j) t τ z) τ := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hj := hasDerivAt_chartFieldCoord_transportedField (hY₀_cd' A)
      (A.hY_cd (tailIdx j)) q₀ (A.hUB_tar hz) hdom
    rw [← A.dTransportedCoord_eq_chartFieldCoord (tailIdx j)
      (Icc_subset_shiftedUt' A ht hτ) hz] at hj
    exact hj.const_smul (w j)
  rw [hfun] at h1
  exact h1.unique h2

end ChartTransportedHelpers

/-! ### 3. Reduced Hessian (`eq:hessGnoV1`), extended Hessian (`eq:extensHessian`), and kernels -/

section HessianDefinitions

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x} {q₀ : M}
  {u : ℝ → EuclideanSpace ℝ (Fin d)} {q : ℝ → M}
  {lam : ℝ → TauCeti.CotangentBundle I M} {c : ℝ}

/-- Reduced quadratic Hessian `\mathcal Q^t(\bv)`:
`∫_{Σ₂(t)} ⟨λ(t), [X^{τ₂}_{v(τ₂)}, X^{τ₁}_{v(τ₁)}](q(t))⟩ dτ₂ dτ₁`. -/
def reducedHessian (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  simplex2Integral t fun τ₂ τ₁ ↦ (lam t).2 (VectorField.mlieBracket I
    (transportedField A.Y₀ (controlField A.Y (v τ₂)) t τ₂)
    (transportedField A.Y₀ (controlField A.Y (v τ₁)) t τ₁) (q t))

lemma reducedHessian_def (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) :
    reducedHessian A t v = simplex2Integral t fun τ₂ τ₁ ↦ (lam t).2 (VectorField.mlieBracket I
      (transportedField A.Y₀ (controlField A.Y (v τ₂)) t τ₂)
      (transportedField A.Y₀ (controlField A.Y (v τ₁)) t τ₁) (q t)) := by rfl

@[simp, grind =]
lemma reducedHessian_apply (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) :
    reducedHessian A t v = simplex2Integral t fun τ₂ τ₁ ↦ (lam t).2 (VectorField.mlieBracket I
      (transportedField A.Y₀ (controlField A.Y (v τ₂)) t τ₂)
      (transportedField A.Y₀ (controlField A.Y (v τ₁)) t τ₁) (q t)) := by rfl

/-- Chart coordinate expression of `\widehat{H^t}(a, f)` at
`κ(q(t))`. -/
def extendedHessianChart (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    (a : EuclideanSpace ℝ (Fin (d - 1))) (f : ℝ → EuclideanSpace ℝ (Fin (d - 1))) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  let Xf : ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    fun τ z ↦ ∑ j : Fin (d - 1), f τ j • transportedCoord A (tailIdx j) t τ z
  let dXf : ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    fun τ z ↦ ∑ j : Fin (d - 1), f τ j • dTransportedCoord A (tailIdx j) t τ z
  let Xa : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    fun z ↦ ∑ j : Fin (d - 1), a j • transportedCoord A (tailIdx j) t t z
  (∫ τ in (0 : ℝ)..t, VectorField.lieBracket ℝ (dXf τ) (Xf τ) (adaptedBaseChart I q₀ (q t))) +
    (∫ τ in (0 : ℝ)..t, VectorField.lieBracket ℝ
      (fun z ↦ Xa z + ∫ θ in (0 : ℝ)..τ, dXf θ z) (dXf τ) (adaptedBaseChart I q₀ (q t)))

lemma extendedHessianChart_def (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    (a : EuclideanSpace ℝ (Fin (d - 1))) (f : ℝ → EuclideanSpace ℝ (Fin (d - 1))) :
    extendedHessianChart A t a f =
      (∫ τ in (0 : ℝ)..t, VectorField.lieBracket ℝ
        (fun z ↦ ∑ j : Fin (d - 1), f τ j • dTransportedCoord A (tailIdx j) t τ z)
        (fun z ↦ ∑ j : Fin (d - 1), f τ j • transportedCoord A (tailIdx j) t τ z)
        (adaptedBaseChart I q₀ (q t))) +
      (∫ τ in (0 : ℝ)..t, VectorField.lieBracket ℝ
        (fun z ↦ (∑ j : Fin (d - 1), a j • transportedCoord A (tailIdx j) t t z) +
          ∫ θ in (0 : ℝ)..τ, ∑ j : Fin (d - 1), f θ j • dTransportedCoord A (tailIdx j) t θ z)
        (fun z ↦ ∑ j : Fin (d - 1), f τ j • dTransportedCoord A (tailIdx j) t τ z)
        (adaptedBaseChart I q₀ (q t))) := by rfl

/-- Extended Hessian mapping `\widehat{H^t}(a, f) ∈ T_{q(t)} M`. -/
def extendedHessian (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    (a : EuclideanSpace ℝ (Fin (d - 1))) (f : ℝ → EuclideanSpace ℝ (Fin (d - 1))) :
    TangentSpace I (q t) :=
  chartToTangent I q₀ (q t) (extendedHessianChart A t a f)

lemma extendedHessian_def (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    (a : EuclideanSpace ℝ (Fin (d - 1))) (f : ℝ → EuclideanSpace ℝ (Fin (d - 1))) :
    extendedHessian A t a f = chartToTangent I q₀ (q t) (extendedHessianChart A t a f) := by rfl

@[simp]
lemma lam_extendedHessian_eq (A : AdaptedNormalization X q₀ u q lam c) {t : ℝ}
    (ht : t ∈ Icc 0 A.t₀) (a : EuclideanSpace ℝ (Fin (d - 1)))
    (f : ℝ → EuclideanSpace ℝ (Fin (d - 1))) :
    (lam t).2 (extendedHessian A t a f) = A.chartCovector t (extendedHessianChart A t a f) :=
  lam_chartToTangent_eq A ht (extendedHessianChart A t a f)

/-- Bilinear kernel for the Legendre term `I₁`: `⟨λ(t), [Ẋ^τ_j, X^τ_k](q(t))⟩`. -/
def legKernel (A : AdaptedNormalization X q₀ u q lam c) (t τ : ℝ) (j k : Fin (d - 1)) : ℝ :=
  A.chartCovector t (VectorField.lieBracket ℝ
    (dTransportedCoord A (tailIdx j) t τ) (transportedCoord A (tailIdx k) t τ)
    (adaptedBaseChart I q₀ (q t)))

/-- Bilinear kernel for the cross term in `I₂`: `⟨λ(t), [X_j, Ẋ^τ_k](q(t))⟩`. -/
def crossKernel (A : AdaptedNormalization X q₀ u q lam c) (t τ : ℝ) (j k : Fin (d - 1)) : ℝ :=
  A.chartCovector t (VectorField.lieBracket ℝ
    (transportedCoord A (tailIdx j) t t) (dTransportedCoord A (tailIdx k) t τ)
    (adaptedBaseChart I q₀ (q t)))

/-- Bilinear kernel for the iterated term in `I₂`: `⟨λ(t), [Ẋ^θ_j, Ẋ^τ_k](q(t))⟩`. -/
def iterKernel (A : AdaptedNormalization X q₀ u q lam c) (t θ τ : ℝ) (j k : Fin (d - 1)) :
    ℝ :=
  A.chartCovector t (VectorField.lieBracket ℝ
    (dTransportedCoord A (tailIdx j) t θ) (dTransportedCoord A (tailIdx k) t τ)
    (adaptedBaseChart I q₀ (q t)))

lemma legKernel_def (A : AdaptedNormalization X q₀ u q lam c) (t τ : ℝ) (j k : Fin (d - 1)) :
    legKernel A t τ j k = A.chartCovector t (VectorField.lieBracket ℝ
      (dTransportedCoord A (tailIdx j) t τ) (transportedCoord A (tailIdx k) t τ)
      (adaptedBaseChart I q₀ (q t))) := by rfl

lemma crossKernel_def (A : AdaptedNormalization X q₀ u q lam c) (t τ : ℝ) (j k : Fin (d - 1)) :
    crossKernel A t τ j k = A.chartCovector t (VectorField.lieBracket ℝ
      (transportedCoord A (tailIdx j) t t) (dTransportedCoord A (tailIdx k) t τ)
      (adaptedBaseChart I q₀ (q t))) := by rfl

lemma iterKernel_def (A : AdaptedNormalization X q₀ u q lam c) (t θ τ : ℝ) (j k : Fin (d - 1)) :
    iterKernel A t θ τ j k = A.chartCovector t (VectorField.lieBracket ℝ
      (dTransportedCoord A (tailIdx j) t θ) (dTransportedCoord A (tailIdx k) t τ)
      (adaptedBaseChart I q₀ (q t))) := by rfl

/-- Bilinear Legendre part `I₁(f, g) = ∫₀^t ∑ j k, f(τ)_j g(τ)_k legKernel A t τ j k dτ`. -/
def hessianLegTerm (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    (f g : ℝ → EuclideanSpace ℝ (Fin (d - 1))) : ℝ :=
  ∫ τ in (0 : ℝ)..t, ∑ j : Fin (d - 1), ∑ k : Fin (d - 1), f τ j * g τ k * legKernel A t τ j k

/-- Bilinear boundary cross part `I₂₁(a, g) = ∫₀^t ∑ j k, a_j g(τ)_k crossKernel A t τ j k dτ`. -/
def hessianCrossTerm (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    (a : EuclideanSpace ℝ (Fin (d - 1))) (g : ℝ → EuclideanSpace ℝ (Fin (d - 1))) : ℝ :=
  ∫ τ in (0 : ℝ)..t, ∑ j : Fin (d - 1), ∑ k : Fin (d - 1), a j * g τ k * crossKernel A t τ j k

/-- Bilinear iterated part
`I₂₂(f, g) = ∫₀^t ∫₀^τ ∑ j k, f(θ)_j g(τ)_k iterKernel A t θ τ j k dθ dτ`. -/
def hessianIterTerm (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    (f g : ℝ → EuclideanSpace ℝ (Fin (d - 1))) : ℝ :=
  ∫ τ in (0 : ℝ)..t, ∫ θ in (0 : ℝ)..τ, ∑ j : Fin (d - 1), ∑ k : Fin (d - 1),
    f θ j * g τ k * iterKernel A t θ τ j k

lemma hessianLegTerm_def (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    (f g : ℝ → EuclideanSpace ℝ (Fin (d - 1))) :
    hessianLegTerm A t f g = ∫ τ in (0 : ℝ)..t,
      ∑ j : Fin (d - 1), ∑ k : Fin (d - 1), f τ j * g τ k * legKernel A t τ j k := by rfl

lemma hessianCrossTerm_def (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    (a : EuclideanSpace ℝ (Fin (d - 1))) (g : ℝ → EuclideanSpace ℝ (Fin (d - 1))) :
    hessianCrossTerm A t a g = ∫ τ in (0 : ℝ)..t,
      ∑ j : Fin (d - 1), ∑ k : Fin (d - 1), a j * g τ k * crossKernel A t τ j k := by rfl

lemma hessianIterTerm_def (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    (f g : ℝ → EuclideanSpace ℝ (Fin (d - 1))) :
    hessianIterTerm A t f g = ∫ τ in (0 : ℝ)..t, ∫ θ in (0 : ℝ)..τ,
      ∑ j : Fin (d - 1), ∑ k : Fin (d - 1), f θ j * g τ k * iterKernel A t θ τ j k := by rfl

end HessianDefinitions

/-! ### 4. Kernel continuity and uniform Hilbert-Schmidt / operator bounds -/

section KernelBounds

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x} {q₀ : M}
  {u : ℝ → EuclideanSpace ℝ (Fin d)} {q : ℝ → M}
  {lam : ℝ → TauCeti.CotangentBundle I M} {c : ℝ}

private lemma continuousOn_qt_chart (A : AdaptedNormalization X q₀ u q lam c) :
    ContinuousOn (fun t ↦ adaptedBaseChart I q₀ (q t)) (Icc 0 A.t₀) := by
  have hq_c : ContinuousOn q (Icc 0 A.t₀) :=
    (isControlledCurve_iff A.Y q₀ (fun _ ↦ e1Vec d) 0 A.t₀ q).mp A.hq_ctrl |>.2.2.2.1
  rw [adaptedBaseChart_def]
  exact (modelChartEquiv E).continuous.comp_continuousOn ((continuousOn_extChartAt q₀).comp hq_c
    fun s hs ↦ A.hO_src (A.hO₁_sub (subset_closure (A.hq_O₁ s hs))))

private lemma continuousOn_joint_slice_pair (A : AdaptedNormalization X q₀ u q lam c)
    {G : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hG : ContDiffOn ℝ 2 G (A.U_t ×ˢ A.U_B)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ G (p.2 - p.1, adaptedBaseChart I q₀ (q p.1)))
      (Icc 0 A.t₀ ×ˢ Icc 0 A.t₀) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦
      fderiv ℝ (fun z ↦ G (p.2 - p.1, z)) (adaptedBaseChart I q₀ (q p.1)))
      (Icc 0 A.t₀ ×ˢ Icc 0 A.t₀) := by
  let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hU_open : IsOpen (A.U_t ×ˢ A.U_B) := A.hUt_open.prod A.hUB_open
  have hfd_cd : ContinuousOn (fderiv ℝ G) (A.U_t ×ˢ A.U_B) :=
    (hG.fderiv_of_isOpen hU_open (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousOn
  have hmk_c : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 - p.1, adaptedBaseChart I q₀ (q p.1)))
      (Icc 0 A.t₀ ×ˢ Icc 0 A.t₀) :=
    (continuousOn_snd.sub continuousOn_fst).prodMk
      ((continuousOn_qt_chart A).comp continuousOn_fst fun _ hp ↦ hp.1)
  have hmk_map : MapsTo (fun p : ℝ × ℝ ↦ (p.2 - p.1, adaptedBaseChart I q₀ (q p.1)))
      (Icc 0 A.t₀ ×ˢ Icc 0 A.t₀) (A.U_t ×ˢ A.U_B) := fun p hp ↦
    ⟨Icc_subset_shiftedUt' A hp.1 hp.2, qt_chart_mem_UB A hp.1⟩
  refine ⟨hG.continuousOn.comp hmk_c hmk_map, ?_⟩
  have hcomp := (((ContinuousLinearMap.compL ℝ F_κ (ℝ × F_κ) F_κ).flip
    (ContinuousLinearMap.inr ℝ ℝ F_κ)).continuous.continuousOn.comp hfd_cd
    (mapsTo_univ _ _)).comp hmk_c hmk_map
  refine hcomp.congr fun p hp ↦ ?_
  exact fderiv_snd_slice ((hG.contDiffAt (hU_open.mem_nhds (hmk_map hp))).differentiableAt
    (by simp))

private lemma continuousOn_transported_pair (A : AdaptedNormalization X q₀ u q lam c) (i : Fin d) :
    ContinuousOn (fun p : ℝ × ℝ ↦ transportedCoord A i p.1 p.2 (adaptedBaseChart I q₀ (q p.1)))
      (Icc 0 A.t₀ ×ˢ Icc 0 A.t₀) ∧
    ContinuousOn
      (fun p : ℝ × ℝ ↦ fderiv ℝ (transportedCoord A i p.1 p.2) (adaptedBaseChart I q₀ (q p.1)))
      (Icc 0 A.t₀ ×ˢ Icc 0 A.t₀) :=
  continuousOn_joint_slice_pair A ((contDiffOn_H_joint_at A i).of_le (by simp))

private lemma continuousOn_dTransported_pair (A : AdaptedNormalization X q₀ u q lam c)
    (i : Fin d) :
    ContinuousOn (fun p : ℝ × ℝ ↦ dTransportedCoord A i p.1 p.2 (adaptedBaseChart I q₀ (q p.1)))
      (Icc 0 A.t₀ ×ˢ Icc 0 A.t₀) ∧
    ContinuousOn
      (fun p : ℝ × ℝ ↦ fderiv ℝ (dTransportedCoord A i p.1 p.2) (adaptedBaseChart I q₀ (q p.1)))
      (Icc 0 A.t₀ ×ˢ Icc 0 A.t₀) := by
  let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let D_joint : ℝ × F_κ → F_κ := fun p ↦ fderiv ℝ (H_joint A i) p (1, 0)
  have hD_cd : ContDiffOn ℝ 2 D_joint (A.U_t ×ˢ A.U_B) :=
    ((contDiffOn_H_joint_at A i).fderiv_of_isOpen (A.hUt_open.prod A.hUB_open)
      (by simp : (2 : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiffOn_const
  have hpair := continuousOn_joint_slice_pair A hD_cd
  refine ⟨hpair.1.congr fun p _ ↦ dTransportedCoord_apply A i p.1 p.2 _,
    hpair.2.congr fun p _ ↦ ?_⟩
  have h_eq : dTransportedCoord A i p.1 p.2 = fun z ↦ D_joint (p.2 - p.1, z) :=
    funext fun z ↦ dTransportedCoord_apply A i p.1 p.2 z
  rw [h_eq]

lemma continuousOn_legKernel (A : AdaptedNormalization X q₀ u q lam c) (j k : Fin (d - 1)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ legKernel A p.1 p.2 j k) (Icc 0 A.t₀ ×ˢ Icc 0 A.t₀) := by
  have h1 := continuousOn_dTransported_pair A (tailIdx j)
  have h2 := continuousOn_transported_pair A (tailIdx k)
  refine (A.hchartCovector_cont.comp continuousOn_fst
    fun _ (hp : _ ∈ Icc 0 A.t₀ ×ˢ Icc 0 A.t₀) ↦ hp.1).clm_apply ?_
  exact (h2.2.clm_apply h1.1).sub (h1.2.clm_apply h2.1)

lemma continuousOn_crossKernel (A : AdaptedNormalization X q₀ u q lam c) (j k : Fin (d - 1)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ crossKernel A p.1 p.2 j k) (Icc 0 A.t₀ ×ˢ Icc 0 A.t₀) := by
  have h1 := continuousOn_transported_pair A (tailIdx j)
  have h2 := continuousOn_dTransported_pair A (tailIdx k)
  have hdiag : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, p.1)) (Icc 0 A.t₀ ×ˢ Icc 0 A.t₀) :=
    continuousOn_fst.prodMk continuousOn_fst
  have hdiag_map : MapsTo (fun p : ℝ × ℝ ↦ (p.1, p.1))
      (Icc 0 A.t₀ ×ˢ Icc 0 A.t₀) (Icc 0 A.t₀ ×ˢ Icc 0 A.t₀) := fun _ hp ↦ ⟨hp.1, hp.1⟩
  refine (A.hchartCovector_cont.comp continuousOn_fst
    fun _ (hp : _ ∈ Icc 0 A.t₀ ×ˢ Icc 0 A.t₀) ↦ hp.1).clm_apply ?_
  exact (h2.2.clm_apply (h1.1.comp hdiag hdiag_map)).sub
    ((h1.2.comp hdiag hdiag_map).clm_apply h2.1)

lemma continuousOn_iterKernel (A : AdaptedNormalization X q₀ u q lam c) (j k : Fin (d - 1)) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ iterKernel A p.1 p.2.1 p.2.2 j k)
      (Icc 0 A.t₀ ×ˢ Icc 0 A.t₀ ×ˢ Icc 0 A.t₀) := by
  have h1 := continuousOn_dTransported_pair A (tailIdx j)
  have h2 := continuousOn_dTransported_pair A (tailIdx k)
  let c1 : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1))
      (Icc 0 A.t₀ ×ˢ Icc 0 A.t₀ ×ˢ Icc 0 A.t₀) :=
    continuousOn_fst.prodMk (continuousOn_fst.comp continuousOn_snd (mapsTo_univ _ _))
  let c2 : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.2))
      (Icc 0 A.t₀ ×ˢ Icc 0 A.t₀ ×ˢ Icc 0 A.t₀) :=
    continuousOn_fst.prodMk (continuousOn_snd.comp continuousOn_snd (mapsTo_univ _ _))
  have hm1 : MapsTo (fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1))
      (Icc 0 A.t₀ ×ˢ Icc 0 A.t₀ ×ˢ Icc 0 A.t₀) (Icc 0 A.t₀ ×ˢ Icc 0 A.t₀) :=
    fun _ hp ↦ ⟨hp.1, hp.2.1⟩
  have hm2 : MapsTo (fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.2))
      (Icc 0 A.t₀ ×ˢ Icc 0 A.t₀ ×ˢ Icc 0 A.t₀) (Icc 0 A.t₀ ×ˢ Icc 0 A.t₀) :=
    fun _ hp ↦ ⟨hp.1, hp.2.2⟩
  refine (A.hchartCovector_cont.comp continuousOn_fst
    fun _ (hp : _ ∈ Icc 0 A.t₀ ×ˢ Icc 0 A.t₀ ×ˢ Icc 0 A.t₀) ↦ hp.1).clm_apply ?_
  exact ((h2.2.comp c2 hm2).clm_apply (h1.1.comp c1 hm1)).sub
    ((h1.2.comp c1 hm1).clm_apply (h2.1.comp c2 hm2))

private lemma abs_sum_sum_mul_le_norm (a b : EuclideanSpace ℝ (Fin (d - 1)))
    (B : Fin (d - 1) → Fin (d - 1) → ℝ) :
    |∑ j : Fin (d - 1), ∑ k : Fin (d - 1), a j * b k * B j k| ≤
      √(∑ j : Fin (d - 1), ∑ k : Fin (d - 1), B j k ^ 2) * ‖a‖ * ‖b‖ := by
  have hnorm : ∀ w : EuclideanSpace ℝ (Fin (d - 1)), √(∑ i, |w i| ^ 2) = ‖w‖ := fun w ↦ by
    rw [EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs])
  have hcs1 : ∀ j, |∑ k, b k * B j k| ≤ ‖b‖ * √(∑ k, B j k ^ 2) := fun j ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k ↦ |b k|) (fun k ↦ |B j k|)
    simp only [sq_abs] at hle
    calc ∑ k, |b k * B j k| = ∑ k, |b k| * |B j k| := Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
      _ ≤ √(∑ k, b k ^ 2) * √(∑ k, B j k ^ 2) := hle
      _ = ‖b‖ * √(∑ k, B j k ^ 2) := by
          rw [← hnorm b]; exact congrArg (· * _) (congrArg Real.sqrt
            (Finset.sum_congr rfl fun k _ ↦ (sq_abs _).symm))
  have hre : ∑ j, ∑ k, a j * b k * B j k = ∑ j, a j * ∑ k, b k * B j k :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hre]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |a j * ∑ k, b k * B j k|
    _ ≤ ∑ j, |a j| * (‖b‖ * √(∑ k, B j k ^ 2)) :=
        Finset.sum_le_sum fun j _ ↦ (abs_mul _ _).le.trans
          (mul_le_mul_of_nonneg_left (hcs1 j) (abs_nonneg _))
    _ = ‖b‖ * ∑ j, |a j| * √(∑ k, B j k ^ 2) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ‖b‖ * (√(∑ j, |a j| ^ 2) * √(∑ j, (√(∑ k, B j k ^ 2)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _) (norm_nonneg _)
    _ = √(∑ j, ∑ k, B j k ^ 2) * ‖a‖ * ‖b‖ := by
        have hB : ∑ j, (√(∑ k, B j k ^ 2)) ^ 2 = ∑ j, ∑ k, B j k ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        rw [hnorm a, hB]; ring

/-- Uniform operator bound `K₀ > 0` (independent of `t ∈ [0, A.t₀]`) for all three bilinear
coordinate kernels `legKernel`, `crossKernel`, and `iterKernel`. -/
theorem exists_kernel_bound (A : AdaptedNormalization X q₀ u q lam c) :
    ∃ K₀ > 0, ∀ t ∈ Icc 0 A.t₀, ∀ θ ∈ Icc 0 A.t₀, ∀ τ ∈ Icc 0 A.t₀,
      ∀ w₁ w₂ : EuclideanSpace ℝ (Fin (d - 1)),
        |∑ j : Fin (d - 1), ∑ k : Fin (d - 1), w₁ j * w₂ k * legKernel A t τ j k| ≤
          K₀ * ‖w₁‖ * ‖w₂‖ ∧
        |∑ j : Fin (d - 1), ∑ k : Fin (d - 1), w₁ j * w₂ k * crossKernel A t τ j k| ≤
          K₀ * ‖w₁‖ * ‖w₂‖ ∧
        |∑ j : Fin (d - 1), ∑ k : Fin (d - 1), w₁ j * w₂ k * iterKernel A t θ τ j k| ≤
          K₀ * ‖w₁‖ * ‖w₂‖ := by
  choose M₁ hM₁ using fun j k ↦ (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_legKernel A j k)
  choose M₂ hM₂ using fun j k ↦ (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_crossKernel A j k)
  choose M₃ hM₃ using fun j k ↦ (isCompact_Icc.prod
    (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn (continuousOn_iterKernel A j k)
  let M_max j k := max (max (M₁ j k) (M₂ j k)) (max (M₃ j k) 0)
  let K₀ : ℝ := 1 + √(∑ j : Fin (d - 1), ∑ k : Fin (d - 1), M_max j k ^ 2)
  refine ⟨K₀, by positivity, fun t ht θ hθ τ hτ w₁ w₂ ↦ ?_⟩
  have hle_K : ∀ B : Fin (d - 1) → Fin (d - 1) → ℝ, (∀ j k, |B j k| ≤ M_max j k) →
      |∑ j : Fin (d - 1), ∑ k : Fin (d - 1), w₁ j * w₂ k * B j k| ≤ K₀ * ‖w₁‖ * ‖w₂‖ := by
    intro B hB
    have hsq : ∑ j, ∑ k, B j k ^ 2 ≤ ∑ j, ∑ k, M_max j k ^ 2 := Finset.sum_le_sum fun j _ ↦
      Finset.sum_le_sum fun k _ ↦ by
        rw [← sq_abs (B j k)]; exact pow_le_pow_left₀ (abs_nonneg _) (hB j k) 2
    have hrt : √(∑ j, ∑ k, B j k ^ 2) ≤ K₀ := (Real.sqrt_le_sqrt hsq).trans
      (by linarith [Real.sqrt_nonneg (∑ j : Fin (d - 1), ∑ k : Fin (d - 1), M_max j k ^ 2)])
    exact (abs_sum_sum_mul_le_norm w₁ w₂ B).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrt (norm_nonneg _)) (norm_nonneg _))
  exact ⟨hle_K _ fun j k ↦ (hM₁ j k (t, τ) ⟨ht,
    hτ⟩).trans ((le_max_left _ _).trans (le_max_left _ _)),
    hle_K _ fun j k ↦ (hM₂ j k (t, τ) ⟨ht, hτ⟩).trans ((le_max_right _ _).trans (le_max_left _ _)),
    hle_K _ fun j k ↦ (hM₃ j k (t, θ, τ) ⟨ht, hθ, hτ⟩).trans
      ((le_max_left _ _).trans (le_max_right _ _))⟩

end KernelBounds

/-! ### 5. Reduction (`eq:hessGnoV1`), `I₁ + I₂` split, and Legendre transport identity -/

section HessianReductionAndSplit

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x} {q₀ : M}
  {u : ℝ → EuclideanSpace ℝ (Fin d)} {q : ℝ → M}
  {lam : ℝ → TauCeti.CotangentBundle I M} {c : ℝ}

lemma lieBracket_sum_sum' {ι κ F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) (t : Finset κ) (a : ι → ℝ) (b : κ → ℝ) (A : ι → F → F) (B : κ → F → F)
    {x₀ : F} (hA : ∀ i ∈ s, DifferentiableAt ℝ (A i) x₀)
    (hB : ∀ j ∈ t, DifferentiableAt ℝ (B j) x₀) :
    VectorField.lieBracket ℝ (fun x ↦ ∑ i ∈ s, a i • A i x)
        (fun x ↦ ∑ j ∈ t, b j • B j x) x₀ =
      ∑ i ∈ s, ∑ j ∈ t, (a i * b j) • VectorField.lieBracket ℝ (A i) (B j) x₀ := by
  have hfdA : fderiv ℝ (fun x ↦ ∑ i ∈ s, a i • A i x) x₀ = ∑ i ∈ s, a i • fderiv ℝ (A i) x₀ :=
    (HasFDerivAt.fun_sum fun i hi ↦ (hA i hi).hasFDerivAt.const_smul (a i)).fderiv
  have hfdB : fderiv ℝ (fun x ↦ ∑ j ∈ t, b j • B j x) x₀ = ∑ j ∈ t, b j • fderiv ℝ (B j) x₀ :=
    (HasFDerivAt.fun_sum fun j hj ↦ (hB j hj).hasFDerivAt.const_smul (b j)).fderiv
  simp only [VectorField.lieBracket_eq, hfdA, hfdB, sum_apply, smul_apply, map_sum, map_smul,
    smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm (s := s) (t := t)]; congr 1; rw [Finset.sum_comm (s := t) (t := s)]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]

lemma chartCovector_lieBracket_sum_sum (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} {ι κ : Type*} (s₁ : Finset ι) (s₂ : Finset κ) (a : ι → ℝ) (b : κ → ℝ)
    {F₁ : ι → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    {F₂ : κ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (h1 : ∀ i ∈ s₁, DifferentiableAt ℝ (F₁ i) z)
    (h2 : ∀ j ∈ s₂, DifferentiableAt ℝ (F₂ j) z) :
    A.chartCovector t (VectorField.lieBracket ℝ (fun w ↦ ∑ i ∈ s₁, a i • F₁ i w)
        (fun w ↦ ∑ j ∈ s₂, b j • F₂ j w) z) =
      ∑ i ∈ s₁, ∑ j ∈ s₂,
        a i * b j * A.chartCovector t (VectorField.lieBracket ℝ (F₁ i) (F₂ j) z) := by
  rw [lieBracket_sum_sum' s₁ s₂ a b F₁ F₂ h1 h2, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]

lemma chartCovector_lieBracket_eq_of_eventuallyEq
    (A : AdaptedNormalization X q₀ u q lam c) {t : ℝ} (ht : t ∈ Icc 0 A.t₀)
    {F₁ F₂ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    {V₁ V₂ : (x : M) → TangentSpace I x}
    (hF₁ : F₁ =ᶠ[𝓝 (adaptedBaseChart I q₀ (q t))] chartFieldCoord I q₀ V₁)
    (hF₂ : F₂ =ᶠ[𝓝 (adaptedBaseChart I q₀ (q t))] chartFieldCoord I q₀ V₂)
    (hcd₁ : ContDiffAt ℝ 1 F₁ (adaptedBaseChart I q₀ (q t)))
    (hcd₂ : ContDiffAt ℝ 1 F₂ (adaptedBaseChart I q₀ (q t))) :
    A.chartCovector t (VectorField.lieBracket ℝ F₁ F₂ (adaptedBaseChart I q₀ (q t))) =
      (lam t).2 (VectorField.mlieBracket I V₁ V₂ (q t)) := by
  have hbr : VectorField.lieBracket ℝ F₁ F₂ (adaptedBaseChart I q₀ (q t)) =
      VectorField.lieBracket ℝ (chartFieldCoord I q₀ V₁) (chartFieldCoord I q₀ V₂)
        (adaptedBaseChart I q₀ (q t)) := by
    simp only [VectorField.lieBracket_eq, hF₁.fderiv_eq, hF₂.fderiv_eq,
      hF₁.self_of_nhds, hF₂.self_of_nhds]
  have hcf := chartFieldCoord_lieBracket_at q₀ (A.hUB_tar (qt_chart_mem_UB A ht))
    (hcd₁.congr_of_eventuallyEq hF₁.symm) (hcd₂.congr_of_eventuallyEq hF₂.symm)
  rw [hbr, hcf, A.hchartCovector_apply t ht]

lemma lieBracket_chart_transported_coord_eq
    (A : AdaptedNormalization X q₀ u q lam c) {t τ₁ τ₂ : ℝ} (ht : t ∈ Icc 0 A.t₀)
    (hτ₁ : τ₁ ∈ Icc 0 A.t₀) (hτ₂ : τ₂ ∈ Icc 0 A.t₀) (i j : Fin d) :
    A.chartCovector t (VectorField.lieBracket ℝ
      (transportedCoord A i t τ₂) (transportedCoord A j t τ₁) (adaptedBaseChart I q₀ (q t))) =
      (lam t).2 (VectorField.mlieBracket I
        (transportedField A.Y₀ (A.Y i) t τ₂) (transportedField A.Y₀ (A.Y j) t τ₁) (q t)) :=
  chartCovector_lieBracket_eq_of_eventuallyEq A ht
    (Eventually.mono (A.hUB_open.mem_nhds (qt_chart_mem_UB A ht)) fun _ hz ↦
      transportedCoord_eq_chartFieldCoord A i ht hτ₂ hz)
    (Eventually.mono (A.hUB_open.mem_nhds (qt_chart_mem_UB A ht)) fun _ hz ↦
      transportedCoord_eq_chartFieldCoord A j ht hτ₁ hz)
    (contDiffAt_transportedCoord A i ht hτ₂ (qt_chart_mem_UB A ht))
    (contDiffAt_transportedCoord A j ht hτ₁ (qt_chart_mem_UB A ht))

/-- Identification of `legKernel A t τ j k` with the manifold bracket pairing
`⟨λ(t), [[Y₀, X^τ_j], X^τ_k](q(t))⟩`. -/
theorem lieBracket_chart_dTransported_transported_eq
    (A : AdaptedNormalization X q₀ u q lam c) {t τ : ℝ} (ht : t ∈ Icc 0 A.t₀)
    (hτ : τ ∈ Icc 0 A.t₀) (j k : Fin (d - 1)) :
    legKernel A t τ j k =
      (lam t).2 (VectorField.mlieBracket I
        (VectorField.mlieBracket I A.Y₀ (transportedField A.Y₀ (A.Y (tailIdx j)) t τ))
        (transportedField A.Y₀ (A.Y (tailIdx k)) t τ) (q t)) := by
  have hz_t := qt_chart_mem_UB A ht
  rw [legKernel_def]
  exact chartCovector_lieBracket_eq_of_eventuallyEq A ht
    (Eventually.mono (A.hUB_open.mem_nhds hz_t) fun _ hz ↦
      A.dTransportedCoord_eq_chartFieldCoord (tailIdx j) (Icc_subset_shiftedUt' A ht hτ) hz)
    (Eventually.mono (A.hUB_open.mem_nhds hz_t) fun _ hz ↦
      transportedCoord_eq_chartFieldCoord A (tailIdx k) ht hτ hz)
    (contDiffAt_dTransportedCoord A (tailIdx j) ht hτ hz_t)
    (contDiffAt_transportedCoord A (tailIdx k) ht hτ hz_t)

lemma lieBracket_chart_dTransported_zero_eq_zero
    (A : AdaptedNormalization X q₀ u q lam c) {t τ : ℝ} (ht : t ∈ Icc 0 A.t₀)
    (hτ : τ ∈ Icc 0 A.t₀) (j : Fin (d - 1)) :
    A.chartCovector t (VectorField.lieBracket ℝ (dTransportedCoord A (tailIdx j) t τ)
      (transportedCoord A ⟨0, A.hd_pos⟩ t τ) (adaptedBaseChart I q₀ (q t))) = 0 := by
  have hz_t := qt_chart_mem_UB A ht
  rw [chartCovector_lieBracket_eq_of_eventuallyEq A ht
    (Eventually.mono (A.hUB_open.mem_nhds hz_t) fun _ hz ↦
      A.dTransportedCoord_eq_chartFieldCoord (tailIdx j) (Icc_subset_shiftedUt' A ht hτ) hz)
    (Eventually.mono (A.hUB_open.mem_nhds hz_t) fun _ hz ↦ by
      rw [transportedCoord_eq_chartFieldCoord A ⟨0, A.hd_pos⟩ ht hτ hz, Y₀_def])
    (contDiffAt_dTransportedCoord A (tailIdx j) ht hτ hz_t)
    (contDiffAt_transportedCoord A ⟨0, A.hd_pos⟩ ht hτ hz_t)]
  have hdom : (τ - t, q t) ∈ TauCeti.flowDomain A.Y₀ := by
    simpa only [Y₀_def] using (A.hq_flow τ hτ t ht).1
  have hp : (lam t).proj = q t :=
    ((isAdjointLift_def A.Y q (fun _ ↦ e1Vec d) 0 A.t₀ lam).mp A.hlam_lift).2.2.1 t ht
  have hcv := A.crucial_vanishing ht hτ (tailIdx j)
  rcases hlt : lam t with ⟨p, ψ⟩
  have hp' : p = q t := by simpa only [hlt] using hp
  subst hp'; rw [hlt] at hcv
  have h_br_eq : VectorField.mlieBracket I
      (VectorField.mlieBracket I A.Y₀ (transportedField A.Y₀ (A.Y (tailIdx j)) t τ))
      (transportedField A.Y₀ A.Y₀ t τ) (q t) =
      -VectorField.mlieBracket I A.Y₀
        (VectorField.mlieBracket I A.Y₀ (transportedField A.Y₀ (A.Y (tailIdx j)) t τ)) (q t) :=
    (Filter.EventuallyEq.mlieBracket_vectorField_eq EventuallyEq.rfl
      (transportedField_self_eventuallyEq (hY₀_cd' A) hdom)).trans
      VectorField.mlieBracket_swap_apply
  rw [← Y₀_def, h_br_eq, ψ.map_neg, hcv, neg_zero]

lemma lieBracket_chart_zero_dTransported_eq_zero
    (A : AdaptedNormalization X q₀ u q lam c) {t τ : ℝ} (ht : t ∈ Icc 0 A.t₀)
    (hτ : τ ∈ Icc 0 A.t₀) (j : Fin (d - 1)) :
    A.chartCovector t (VectorField.lieBracket ℝ (transportedCoord A ⟨0, A.hd_pos⟩ t t)
      (dTransportedCoord A (tailIdx j) t τ) (adaptedBaseChart I q₀ (q t))) = 0 := by
  have hz_t := qt_chart_mem_UB A ht
  rw [chartCovector_lieBracket_eq_of_eventuallyEq A ht
    (Eventually.of_forall fun _ ↦ by rw [transportedCoord_self_eq, ← Y₀_def])
    (Eventually.mono (A.hUB_open.mem_nhds hz_t) fun _ hz ↦
      A.dTransportedCoord_eq_chartFieldCoord (tailIdx j) (Icc_subset_shiftedUt' A ht hτ) hz)
    (contDiffAt_transportedCoord A ⟨0, A.hd_pos⟩ ht ht hz_t)
    (contDiffAt_dTransportedCoord A (tailIdx j) ht hτ hz_t)]
  exact A.crucial_vanishing ht hτ (tailIdx j)

private lemma continuousOn_dTransported_fderiv_prod (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Icc 0 A.t₀) (i : Fin d) :
    ContinuousOn (uncurry (dTransportedCoord A i t)) (Icc 0 t ×ˢ A.U_B) ∧
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
      fderiv ℝ (dTransportedCoord A i t p.1) p.2) (Icc 0 t ×ˢ A.U_B) := by
  let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let I_t := {τ : ℝ | τ - t ∈ A.U_t}
  have hIt_open : IsOpen I_t := shiftedUt_isOpen A t
  have hI_sub : Icc 0 t ⊆ I_t := (Icc_subset_Icc_right ht.2).trans (Icc_subset_shiftedUt' A ht)
  have hD_cd := A.contDiffOn_dTransportedCoord i t
  have hD_fd : ContinuousOn (fderiv ℝ (uncurry (dTransportedCoord A i t))) (I_t ×ˢ A.U_B) :=
    ((hD_cd.of_le (le_of_eq one_add_one_eq_two)).fderiv_of_isOpen (hIt_open.prod A.hUB_open)
      le_rfl).continuousOn
  refine ⟨hD_cd.continuousOn.mono (prod_mono hI_sub Subset.rfl), ?_⟩
  have hcomp := (((ContinuousLinearMap.compL ℝ F_κ (ℝ × F_κ) F_κ).flip
    (ContinuousLinearMap.inr ℝ ℝ F_κ)).continuous.continuousOn.comp hD_fd
    (mapsTo_univ _ _)).mono (prod_mono hI_sub Subset.rfl)
  exact hcomp.congr fun p hp ↦ fderiv_snd_slice (g := uncurry (dTransportedCoord A i t))
    ((hD_cd.contDiffAt ((hIt_open.prod A.hUB_open).mem_nhds
      ⟨hI_sub hp.1, hp.2⟩)).differentiableAt (by simp))

lemma integrableOn_tail_coord {t : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin (d - 1))}
    (hf : IntegrableOn f (Icc 0 t)) (j : Fin (d - 1)) :
    IntegrableOn (fun τ ↦ f τ j) (Icc 0 t) :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] ℝ).integrable_comp hf

private lemma integrableOn_clm_apply_continuousOn {F₁ F₂ : Type*} [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {t : ℝ}
    {L : ℝ → F₁ →L[ℝ] F₂} {v : ℝ → F₁}
    (hL : IntegrableOn L (Icc 0 t)) (hv : ContinuousOn v (Icc 0 t)) :
    IntegrableOn (fun τ ↦ L τ (v τ)) (Icc 0 t) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  refine (hL.norm.mul_const (max B 0)).mono'
    ((ContinuousLinearMap.id ℝ (F₁ →L[ℝ] F₂)).aestronglyMeasurable_comp₂ hL.aestronglyMeasurable
      (hv.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  exact ((L τ).le_opNorm (v τ)).trans
    (mul_le_mul_of_nonneg_left ((hB τ hτ).trans (le_max_left B 0)) (norm_nonneg _))

private lemma integrableOn_continuousOn_clm_apply {F₁ F₂ : Type*} [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {t : ℝ}
    {L : ℝ → F₁ →L[ℝ] F₂} {v : ℝ → F₁}
    (hL : ContinuousOn L (Icc 0 t)) (hv : IntegrableOn v (Icc 0 t)) :
    IntegrableOn (fun τ ↦ L τ (v τ)) (Icc 0 t) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  refine (hv.norm.const_mul (max B 0)).mono'
    ((ContinuousLinearMap.id ℝ (F₁ →L[ℝ] F₂)).aestronglyMeasurable_comp₂
      (hL.aestronglyMeasurable measurableSet_Icc) hv.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  exact ((L τ).le_opNorm (v τ)).trans
    (mul_le_mul_of_nonneg_right ((hB τ hτ).trans (le_max_left B 0)) (norm_nonneg _))

lemma integrableOn_sum_smul_continuousOn_tail {F₀ : Type*} [NormedAddCommGroup F₀]
    [NormedSpace ℝ F₀] {t : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin (d - 1))}
    (hf : IntegrableOn f (Icc 0 t)) {V : Fin (d - 1) → ℝ → F₀}
    (hV : ∀ j, ContinuousOn (V j) (Icc 0 t)) :
    IntegrableOn (fun τ ↦ ∑ j : Fin (d - 1), f τ j • V j τ) (Icc 0 t) := by
  refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
  have hfj := integrableOn_tail_coord hf j
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hV j)
  refine (hfj.norm.mul_const (max B 0)).mono'
    (hfj.aestronglyMeasurable.smul ((hV j).aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  exact (norm_smul (f τ j) (V j τ)).le.trans
    (mul_le_mul_of_nonneg_left ((hB τ hτ).trans (le_max_left B 0)) (norm_nonneg _))

private lemma continuousOn_transported_pt (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Icc 0 A.t₀) (j : Fin (d - 1)) :
    ContinuousOn (fun τ ↦ transportedCoord A (tailIdx j) t τ (adaptedBaseChart I q₀ (q t)))
      (Icc 0 t) ∧
    ContinuousOn (fun τ ↦
      fderiv ℝ (transportedCoord A (tailIdx j) t τ) (adaptedBaseChart I q₀ (q t))) (Icc 0 t) :=
  ⟨(continuousOn_transported_pair A (tailIdx j)).1.comp (continuousOn_const.prodMk continuousOn_id)
    fun _ hτ ↦ ⟨ht, hτ.1, hτ.2.trans ht.2⟩,
   (continuousOn_transported_pair A (tailIdx j)).2.comp (continuousOn_const.prodMk continuousOn_id)
    fun _ hτ ↦ ⟨ht, hτ.1, hτ.2.trans ht.2⟩⟩

private lemma continuousOn_dTransported_pt (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Icc 0 A.t₀) (j : Fin (d - 1)) :
    ContinuousOn (fun τ ↦ dTransportedCoord A (tailIdx j) t τ (adaptedBaseChart I q₀ (q t)))
      (Icc 0 t) ∧
    ContinuousOn (fun τ ↦
      fderiv ℝ (dTransportedCoord A (tailIdx j) t τ) (adaptedBaseChart I q₀ (q t))) (Icc 0 t) :=
  ⟨(continuousOn_dTransported_pair A (tailIdx j)).1.comp
    (continuousOn_const.prodMk continuousOn_id) fun _ hτ ↦ ⟨ht, hτ.1, hτ.2.trans ht.2⟩,
   (continuousOn_dTransported_pair A (tailIdx j)).2.comp
    (continuousOn_const.prodMk continuousOn_id) fun _ hτ ↦ ⟨ht, hτ.1, hτ.2.trans ht.2⟩⟩

lemma lieBracket_add_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V₁ V₂ W : F → F} {z : F} (h₁ : DifferentiableAt ℝ V₁ z) (h₂ : DifferentiableAt ℝ V₂ z) :
    VectorField.lieBracket ℝ (fun w ↦ V₁ w + V₂ w) W z =
      VectorField.lieBracket ℝ V₁ W z + VectorField.lieBracket ℝ V₂ W z := by
  simp only [VectorField.lieBracket_eq]
  rw [fderiv_fun_add h₁ h₂, add_apply, map_add]; abel

lemma lieBracket_add_right {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V W₁ W₂ : F → F} {z : F} (h₁ : DifferentiableAt ℝ W₁ z) (h₂ : DifferentiableAt ℝ W₂ z) :
    VectorField.lieBracket ℝ V (fun w ↦ W₁ w + W₂ w) z =
      VectorField.lieBracket ℝ V W₁ z + VectorField.lieBracket ℝ V W₂ z := by
  simp only [VectorField.lieBracket_eq]
  rw [fderiv_fun_add h₁ h₂, add_apply, map_add]; abel

lemma lieBracket_const_smul_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V W : F → F} {z : F} (a : ℝ) (hV : DifferentiableAt ℝ V z) :
    VectorField.lieBracket ℝ (fun w ↦ a • V w) W z = a • VectorField.lieBracket ℝ V W z := by
  simp only [VectorField.lieBracket_eq]
  rw [fderiv_fun_const_smul hV a, smul_apply, map_smul, smul_sub]

lemma lieBracket_const_smul_right {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V W : F → F} {z : F} (a : ℝ) (hW : DifferentiableAt ℝ W z) :
    VectorField.lieBracket ℝ V (fun w ↦ a • W w) z = a • VectorField.lieBracket ℝ V W z := by
  simp only [VectorField.lieBracket_eq]
  rw [fderiv_fun_const_smul hW a, smul_apply, map_smul, smul_sub]

lemma hasFDerivAt_integral_dXf_tail (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Icc 0 A.t₀) {f : ℝ → EuclideanSpace ℝ (Fin (d - 1))}
    (hf : IntegrableOn f (Icc 0 t)) :
    let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    let z_t := adaptedBaseChart I q₀ (q t)
    let dXf : ℝ → F_κ → F_κ :=
      fun θ z ↦ ∑ j : Fin (d - 1), f θ j • dTransportedCoord A (tailIdx j) t θ z
    (∀ τ ∈ Icc 0 t,
      HasFDerivAt (fun z ↦ ∫ θ in (0 : ℝ)..τ, dXf θ z)
        (∫ θ in (0 : ℝ)..τ, ∑ j : Fin (d - 1),
          f θ j • fderiv ℝ (dTransportedCoord A (tailIdx j) t θ) z_t) z_t) ∧
    IntegrableOn (fun θ ↦ dXf θ z_t) (Icc 0 t) ∧
    IntegrableOn (fun θ ↦ ∑ j : Fin (d - 1),
      f θ j • fderiv ℝ (dTransportedCoord A (tailIdx j) t θ) z_t) (Icc 0 t) := by
  intro F_κ z_t dXf
  have hz_t : z_t ∈ A.U_B := qt_chart_mem_UB A ht
  have hcp := fun j : Fin (d - 1) ↦ continuousOn_dTransported_fderiv_prod A ht (tailIdx j)
  have hdXf_int_z : ∀ z ∈ A.U_B, IntegrableOn (fun θ ↦ dXf θ z) (Icc 0 t) := fun z hz ↦
    integrableOn_sum_smul_continuousOn_tail hf fun j ↦
      (hcp j).1.comp (continuousOn_id.prodMk continuousOn_const) fun _ hθ ↦ ⟨hθ, hz⟩
  have hfd_int_zt : IntegrableOn (fun θ ↦ ∑ j : Fin (d - 1),
      f θ j • fderiv ℝ (dTransportedCoord A (tailIdx j) t θ) z_t) (Icc 0 t) :=
    integrableOn_sum_smul_continuousOn_tail hf fun j ↦
      (hcp j).2.comp (continuousOn_id.prodMk continuousOn_const) fun _ hθ ↦ ⟨hθ, hz_t⟩
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp A.hUB_open z_t hz_t
  let r := r₀ / 2
  have hcb_sub : closedBall z_t r ⊆ A.U_B :=
    (closedBall_subset_ball (half_lt_self hr₀)).trans hr₀_sub
  choose B hB using fun j : Fin (d - 1) ↦
    (isCompact_Icc.prod (isCompact_closedBall z_t r)).exists_bound_of_continuousOn
      ((hcp j).2.mono (prod_mono Subset.rfl hcb_sub))
  refine ⟨fun τ hτ ↦ ?_, hdXf_int_z z_t hz_t, hfd_int_zt⟩
  have hsub_τ : uIoc 0 τ ⊆ Icc 0 t :=
    uIoc_of_le hτ.1 ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hτ.2)
  have hsub_icc : Icc 0 τ ⊆ Icc 0 t := Icc_subset_Icc_right hτ.2
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (F := fun z θ ↦ dXf θ z)
    (F' := fun z θ ↦ ∑ j : Fin (d - 1), f θ j • fderiv ℝ (dTransportedCoord A (tailIdx j) t θ) z)
    (bound := fun θ ↦ ∑ j : Fin (d - 1), |f θ j| * max (B j) 0)
    (ball_mem_nhds z_t (half_pos hr₀))
    (by filter_upwards [A.hUB_open.mem_nhds hz_t] with z hz
        exact (hdXf_int_z z hz).aestronglyMeasurable.mono_measure
          (Measure.restrict_mono hsub_τ le_rfl))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
      ((hdXf_int_z z_t hz_t).mono_set hsub_icc))
    (hfd_int_zt.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub_τ le_rfl))
    ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun θ hθ z hz ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          ((hB j (θ, z) ⟨hsub_τ hθ, ball_subset_closedBall hz⟩).trans (le_max_left _ _))
          (abs_nonneg _))))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr (IntegrableOn.mono_set
      (integrable_finsetSum Finset.univ fun j _ ↦
        (integrableOn_tail_coord hf j).norm.mul_const (max (B j) 0)) hsub_icc))
    ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun θ hθ z hz ↦
      HasFDerivAt.fun_sum fun j _ ↦ (differentiableAt_dTransportedCoord A (tailIdx j) ht
        ⟨(hsub_τ hθ).1, (hsub_τ hθ).2.trans ht.2⟩
        (hcb_sub (ball_subset_closedBall hz))).hasFDerivAt.fun_const_smul _))

lemma extendedHessianChart_part2_split (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Icc 0 A.t₀) (a : EuclideanSpace ℝ (Fin (d - 1)))
    {f : ℝ → EuclideanSpace ℝ (Fin (d - 1))} (hf : IntegrableOn f (Icc 0 t)) :
    let z_t := adaptedBaseChart I q₀ (q t)
    let dXf : ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      fun τ z ↦ ∑ j : Fin (d - 1), f τ j • dTransportedCoord A (tailIdx j) t τ z
    let Xa : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      fun z ↦ ∑ j : Fin (d - 1), a j • transportedCoord A (tailIdx j) t t z
    IntervalIntegrable (fun τ ↦ VectorField.lieBracket ℝ
        (fun z ↦ Xa z + ∫ θ in (0 : ℝ)..τ, dXf θ z) (dXf τ) z_t) volume 0 t ∧
      A.chartCovector t (∫ τ in (0 : ℝ)..t, VectorField.lieBracket ℝ
        (fun z ↦ Xa z + ∫ θ in (0 : ℝ)..τ, dXf θ z) (dXf τ) z_t) =
        hessianCrossTerm A t a f + hessianIterTerm A t f f := by
  intro z_t dXf Xa
  let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hz_t : z_t ∈ A.U_B := qt_chart_mem_UB A ht
  obtain ⟨hW_fder, hdXf_int, hdXf_fd_int⟩ := hasFDerivAt_integral_dXf_tail A ht hf
  have hdtr_pt := fun j : Fin (d - 1) ↦ continuousOn_dTransported_pt A ht j
  have hXa_diff : DifferentiableAt ℝ Xa z_t := DifferentiableAt.fun_sum fun j _ ↦
    (differentiableAt_transportedCoord A (tailIdx j) ht ht hz_t).fun_const_smul _
  have hdXf_fd_eq : ∀ τ ∈ Icc 0 t, fderiv ℝ (dXf τ) z_t =
      ∑ j : Fin (d - 1), f τ j • fderiv ℝ (dTransportedCoord A (tailIdx j) t τ) z_t := fun τ hτ ↦
    (HasFDerivAt.fun_sum fun j _ ↦ (differentiableAt_dTransportedCoord A (tailIdx j) ht
      ⟨hτ.1, hτ.2.trans ht.2⟩ hz_t).hasFDerivAt.fun_const_smul _).fderiv
  let C_term : ℝ → F_κ := fun τ ↦ VectorField.lieBracket ℝ Xa (dXf τ) z_t
  let I_term : ℝ → F_κ := fun τ ↦ fderiv ℝ (dXf τ) z_t (∫ θ in (0 : ℝ)..τ, dXf θ z_t) -
    (∫ θ in (0 : ℝ)..τ, ∑ j : Fin (d - 1),
      f θ j • fderiv ℝ (dTransportedCoord A (tailIdx j) t θ) z_t) (dXf τ z_t)
  have h_split_pt : ∀ τ ∈ Icc 0 t,
      VectorField.lieBracket ℝ (fun z ↦ Xa z + ∫ θ in (0 : ℝ)..τ, dXf θ z) (dXf τ) z_t =
        C_term τ + I_term τ := fun τ hτ ↦ by
    rw [lieBracket_add_left hXa_diff (hW_fder τ hτ).differentiableAt]; congr 1
    dsimp only [I_term, dXf]; rw [VectorField.lieBracket_eq]; dsimp only
    rw [(hW_fder τ hτ).fderiv]
  have hC_int : IntervalIntegrable C_term volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    have h_sum_int : IntegrableOn (fun τ ↦ ∑ j : Fin (d - 1), ∑ k : Fin (d - 1), f τ k •
        (a j • VectorField.lieBracket ℝ (transportedCoord A (tailIdx j) t t)
          (dTransportedCoord A (tailIdx k) t τ) z_t)) (Icc 0 t) := by
      refine integrable_finsetSum Finset.univ fun j _ ↦
        integrableOn_sum_smul_continuousOn_tail hf fun k ↦ ContinuousOn.const_smul ?_ (a j)
      have h_eq : (fun τ ↦ VectorField.lieBracket ℝ (transportedCoord A (tailIdx j) t t)
          (dTransportedCoord A (tailIdx k) t τ) z_t) =
          fun τ ↦ fderiv ℝ (dTransportedCoord A (tailIdx k) t τ) z_t
            (transportedCoord A (tailIdx j) t t z_t) -
            fderiv ℝ (transportedCoord A (tailIdx j) t t) z_t
              (dTransportedCoord A (tailIdx k) t τ z_t) :=
        funext fun τ ↦ by simp only [VectorField.lieBracket_eq]
      rw [h_eq]
      exact ((hdtr_pt k).2.clm_apply continuousOn_const).sub
        ((fderiv ℝ (transportedCoord A (tailIdx j) t t) z_t).continuous.continuousOn.comp
          (hdtr_pt k).1 (mapsTo_univ _ _))
    refine IntegrableOn.congr_fun h_sum_int (fun τ hτ ↦ ?_) measurableSet_Icc
    dsimp only [C_term]
    rw [lieBracket_sum_sum' Finset.univ Finset.univ a (f τ)
      (fun j ↦ transportedCoord A (tailIdx j) t t) (fun k ↦ dTransportedCoord A (tailIdx k) t τ)
      (fun j _ ↦ differentiableAt_transportedCoord A (tailIdx j) ht ht hz_t)
      (fun k _ ↦ differentiableAt_dTransportedCoord A (tailIdx k) ht
        ⟨hτ.1, hτ.2.trans ht.2⟩ hz_t)]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [smul_smul, mul_comm]
  have hI_int : IntervalIntegrable I_term volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    have h1_c : ContinuousOn (fun τ ↦ ∫ θ in (0 : ℝ)..τ, dXf θ z_t) (Icc 0 t) := by
      have hiv : IntegrableOn (fun θ ↦ dXf θ z_t) (uIcc 0 t) volume :=
        uIcc_of_le ht.1 ▸ hdXf_int
      simpa only [uIcc_of_le ht.1] using intervalIntegral.continuousOn_primitive_interval hiv
    have h2_c : ContinuousOn (fun τ ↦ ∫ θ in (0 : ℝ)..τ, ∑ j : Fin (d - 1),
        f θ j • fderiv ℝ (dTransportedCoord A (tailIdx j) t θ) z_t) (Icc 0 t) := by
      have hiv : IntegrableOn (fun θ ↦ ∑ j : Fin (d - 1),
          f θ j • fderiv ℝ (dTransportedCoord A (tailIdx j) t θ) z_t) (uIcc 0 t) volume :=
        uIcc_of_le ht.1 ▸ hdXf_fd_int
      simpa only [uIcc_of_le ht.1] using intervalIntegral.continuousOn_primitive_interval hiv
    exact (integrableOn_clm_apply_continuousOn (IntegrableOn.congr_fun hdXf_fd_int
      (fun τ hτ ↦ (hdXf_fd_eq τ hτ).symm) measurableSet_Icc) h1_c).sub
      (integrableOn_continuousOn_clm_apply h2_c hdXf_int)
  have h_tot_int : IntervalIntegrable (fun τ ↦ VectorField.lieBracket ℝ
      (fun z ↦ Xa z + ∫ θ in (0 : ℝ)..τ, dXf θ z) (dXf τ) z_t) volume 0 t :=
    (hC_int.add hI_int).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
      (Eventually.of_forall fun τ hτ ↦
        (h_split_pt τ (Ioc_subset_Icc_self (uIoc_of_le ht.1 ▸ hτ))).symm))
  refine ⟨h_tot_int, ?_⟩
  have h_int_split : ∫ τ in (0 : ℝ)..t, VectorField.lieBracket ℝ
      (fun z ↦ Xa z + ∫ θ in (0 : ℝ)..τ, dXf θ z) (dXf τ) z_t =
      (∫ τ in (0 : ℝ)..t, C_term τ) + ∫ τ in (0 : ℝ)..t, I_term τ := by
    rw [← intervalIntegral.integral_add hC_int hI_int]
    exact intervalIntegral.integral_congr fun τ hτ ↦ h_split_pt τ (uIcc_of_le ht.1 ▸ hτ)
  rw [h_int_split, map_add, ← (A.chartCovector t).intervalIntegral_comp_comm hC_int,
    ← (A.chartCovector t).intervalIntegral_comp_comm hI_int]
  congr 1
  · rw [hessianCrossTerm_def]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ' : τ ∈ Icc 0 t := uIcc_of_le ht.1 ▸ hτ
    dsimp only [C_term]
    rw [chartCovector_lieBracket_sum_sum A Finset.univ Finset.univ a (f τ)
      (fun j _ ↦ differentiableAt_transportedCoord A (tailIdx j) ht ht hz_t)
      (fun k _ ↦ differentiableAt_dTransportedCoord A (tailIdx k) ht
        ⟨hτ'.1, hτ'.2.trans ht.2⟩ hz_t)]
    dsimp only [z_t]; simp_rw [← crossKernel_def]
  · rw [hessianIterTerm_def]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ' : τ ∈ Icc 0 t := uIcc_of_le ht.1 ▸ hτ
    have hsub : Icc 0 τ ⊆ Icc 0 t := Icc_subset_Icc_right hτ'.2
    have hdXf_τ : IntervalIntegrable (fun θ ↦ dXf θ z_t) volume 0 τ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ'.1).mpr (hdXf_int.mono_set hsub)
    have hfd_τ : IntervalIntegrable (fun θ ↦ ∑ j : Fin (d - 1),
        f θ j • fderiv ℝ (dTransportedCoord A (tailIdx j) t θ) z_t) volume 0 τ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ'.1).mpr (hdXf_fd_int.mono_set hsub)
    have hbr_int : IntervalIntegrable (fun θ ↦ VectorField.lieBracket ℝ (dXf θ) (dXf τ) z_t)
        volume 0 τ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ'.1).mpr (IntegrableOn.congr_fun
        (((fderiv ℝ (dXf τ) z_t).integrable_comp (hdXf_int.mono_set hsub)).sub
          ((ContinuousLinearMap.apply ℝ F_κ (dXf τ z_t)).integrable_comp
            (hdXf_fd_int.mono_set hsub)))
        (fun θ hθ ↦ by simp only [VectorField.lieBracket_eq, hdXf_fd_eq θ (hsub hθ)]; rfl)
        measurableSet_Icc)
    have hI_eq : I_term τ = ∫ θ in (0 : ℝ)..τ, VectorField.lieBracket ℝ (dXf θ) (dXf τ) z_t := by
      dsimp only [I_term]
      have h1 := ((fderiv ℝ (dXf τ) z_t).intervalIntegral_comp_comm hdXf_τ).symm
      have h2 : (∫ θ in (0 : ℝ)..τ, ∑ j : Fin (d - 1),
            f θ j • fderiv ℝ (dTransportedCoord A (tailIdx j) t θ) z_t) (dXf τ z_t) =
          ∫ θ in (0 : ℝ)..τ, (ContinuousLinearMap.apply ℝ F_κ (dXf τ z_t))
            (∑ j : Fin (d - 1), f θ j • fderiv ℝ (dTransportedCoord A (tailIdx j) t θ) z_t) :=
        ((ContinuousLinearMap.apply ℝ F_κ (dXf τ z_t)).intervalIntegral_comp_comm hfd_τ).symm
      rw [h1, h2, ← intervalIntegral.integral_sub
        ⟨(fderiv ℝ (dXf τ) z_t).integrable_comp hdXf_τ.1,
         (fderiv ℝ (dXf τ) z_t).integrable_comp hdXf_τ.2⟩
        ⟨(ContinuousLinearMap.apply ℝ F_κ (dXf τ z_t)).integrable_comp hfd_τ.1,
         (ContinuousLinearMap.apply ℝ F_κ (dXf τ z_t)).integrable_comp hfd_τ.2⟩]
      exact intervalIntegral.integral_congr fun θ hθ ↦ by
        simp only [ContinuousLinearMap.apply_apply, VectorField.lieBracket_eq,
          hdXf_fd_eq θ (hsub (uIcc_of_le hτ'.1 ▸ hθ))]
    rw [hI_eq, ← (A.chartCovector t).intervalIntegral_comp_comm hbr_int]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    have hθ' : θ ∈ Icc 0 t := hsub (uIcc_of_le hτ'.1 ▸ hθ)
    rw [chartCovector_lieBracket_sum_sum A Finset.univ Finset.univ (f θ) (f τ)
      (fun j _ ↦ differentiableAt_dTransportedCoord A (tailIdx j) ht
        ⟨hθ'.1, hθ'.2.trans ht.2⟩ hz_t)
      (fun k _ ↦ differentiableAt_dTransportedCoord A (tailIdx k) ht
        ⟨hτ'.1, hτ'.2.trans ht.2⟩ hz_t)]
    dsimp only [z_t]; simp_rw [← iterKernel_def]

lemma extendedHessianChart_part1_split (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Icc 0 A.t₀) {f : ℝ → EuclideanSpace ℝ (Fin (d - 1))}
    (hf : MemLp f 2 (volume.restrict (Icc 0 t))) :
    let z_t := adaptedBaseChart I q₀ (q t)
    let Xf : ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      fun τ z ↦ ∑ j : Fin (d - 1), f τ j • transportedCoord A (tailIdx j) t τ z
    let dXf : ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      fun τ z ↦ ∑ j : Fin (d - 1), f τ j • dTransportedCoord A (tailIdx j) t τ z
    IntervalIntegrable (fun τ ↦ VectorField.lieBracket ℝ (dXf τ) (Xf τ) z_t) volume 0 t ∧
      A.chartCovector t (∫ τ in (0 : ℝ)..t, VectorField.lieBracket ℝ (dXf τ) (Xf τ) z_t) =
        hessianLegTerm A t f f := by
  intro z_t Xf dXf
  have hz_t : z_t ∈ A.U_B := qt_chart_mem_UB A ht
  have htr_pt := fun k : Fin (d - 1) ↦ continuousOn_transported_pt A ht k
  have hdtr_pt := fun j : Fin (d - 1) ↦ continuousOn_dTransported_pt A ht j
  have h_sum_eq : ∀ τ ∈ Icc 0 t, VectorField.lieBracket ℝ (dXf τ) (Xf τ) z_t =
      ∑ j : Fin (d - 1), ∑ k : Fin (d - 1), (f τ j * f τ k) • VectorField.lieBracket ℝ
        (dTransportedCoord A (tailIdx j) t τ) (transportedCoord A (tailIdx k) t τ) z_t :=
    fun τ hτ ↦ lieBracket_sum_sum' Finset.univ Finset.univ (f τ) (f τ)
      (fun j ↦ dTransportedCoord A (tailIdx j) t τ) (fun k ↦ transportedCoord A (tailIdx k) t τ)
      (fun j _ ↦ differentiableAt_dTransportedCoord A (tailIdx j) ht
        ⟨hτ.1, hτ.2.trans ht.2⟩ hz_t)
      (fun k _ ↦ differentiableAt_transportedCoord A (tailIdx k) ht
        ⟨hτ.1, hτ.2.trans ht.2⟩ hz_t)
  have h_int : IntervalIntegrable (fun τ ↦ VectorField.lieBracket ℝ (dXf τ) (Xf τ) z_t)
      volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    have h_sum_int : IntegrableOn (fun τ ↦ ∑ j : Fin (d - 1), ∑ k : Fin (d - 1),
        (f τ j * f τ k) • VectorField.lieBracket ℝ
          (dTransportedCoord A (tailIdx j) t τ) (transportedCoord A (tailIdx k) t τ) z_t)
        (Icc 0 t) := by
      refine integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ ?_
      have hmul : IntegrableOn (fun τ ↦ f τ j * f τ k) (Icc 0 t) :=
        ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] ℝ).comp_memLp'
          hf).integrable_mul
          ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] ℝ).comp_memLp' hf)
      have hV_cont : ContinuousOn (fun τ ↦ VectorField.lieBracket ℝ
          (dTransportedCoord A (tailIdx j) t τ) (transportedCoord A (tailIdx k) t τ) z_t)
          (Icc 0 t) :=
        ((htr_pt k).2.clm_apply (hdtr_pt j).1).sub ((hdtr_pt j).2.clm_apply (htr_pt k).1)
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hV_cont
      refine (hmul.norm.mul_const (max B 0)).mono'
        (hmul.aestronglyMeasurable.smul (hV_cont.aestronglyMeasurable measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      exact (norm_smul _ _).le.trans
        (mul_le_mul_of_nonneg_left ((hB τ hτ).trans (le_max_left B 0)) (norm_nonneg _))
    exact h_sum_int.congr_fun (fun τ hτ ↦ (h_sum_eq τ hτ).symm) measurableSet_Icc
  refine ⟨h_int, ?_⟩
  rw [← (A.chartCovector t).intervalIntegral_comp_comm h_int, hessianLegTerm_def]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hτ' : τ ∈ Icc 0 t := uIcc_of_le ht.1 ▸ hτ
  rw [chartCovector_lieBracket_sum_sum A Finset.univ Finset.univ (f τ) (f τ)
    (fun j _ ↦ differentiableAt_dTransportedCoord A (tailIdx j) ht
      ⟨hτ'.1, hτ'.2.trans ht.2⟩ hz_t)
    (fun k _ ↦ differentiableAt_transportedCoord A (tailIdx k) ht
      ⟨hτ'.1, hτ'.2.trans ht.2⟩ hz_t)]
  dsimp only [z_t]; simp_rw [← legKernel_def]

/-- **Splitting of the extended Hessian (`I₁ + I₂₁ + I₂₂`)**: for `t ∈ [0, A.t₀]`,
`a ∈ ℝ^{d-1}`, and `f ∈ L²([0, t], ℝ^{d-1})`,
`⟨λ(t), \widehat{H^t}(a, f)⟩ = hessianLegTerm A t f f + hessianCrossTerm A t a f +
hessianIterTerm A t f f`. -/
theorem lam_extendedHessian_eq_split (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Icc 0 A.t₀) (a : EuclideanSpace ℝ (Fin (d - 1)))
    {f : ℝ → EuclideanSpace ℝ (Fin (d - 1))} (hf : MemLp f 2 (volume.restrict (Icc 0 t))) :
    (lam t).2 (extendedHessian A t a f) =
      hessianLegTerm A t f f + hessianCrossTerm A t a f + hessianIterTerm A t f f := by
  have h1 := extendedHessianChart_part1_split A ht hf
  have h2 := extendedHessianChart_part2_split A ht a (hf.integrable one_le_two)
  rw [lam_extendedHessian_eq A ht, extendedHessianChart_def, map_add, h1.2, h2.2, add_assoc]

end HessianReductionAndSplit

end

end Papers.arxiv_2610_10813
