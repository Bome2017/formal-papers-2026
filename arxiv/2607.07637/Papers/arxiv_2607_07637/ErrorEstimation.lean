module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C G Krishnanunni, Thomas Scott, Tan
   Bui-Thanh, "An optimal control approach for neural network architecture adaptation with a
   posteriori error estimation", arXiv:2607.07637 (v1), https://arxiv.org/abs/2607.07637v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07637.Optimality
public import PaperLib.NumericalAnalysis.FiniteElement.PiecewiseLinear
public import Mathlib.Analysis.Normed.Module.HahnBanach

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A Posteriori Error Estimation and Interpolation Bounds

Main a posteriori DWR error representation (`theo_one` / `main_result`), computable
interval-wise error bound (`cor_one` / `error_est`), and quadratic piecewise-linear
interpolation error bounds (`interp_est`) with the resulting `O(h_n^3)` error estimate.

## Main declarations

* Interval supremum norm & adjacent-interval splitting: `supNormOn`,
  `norm_le_supNormOn_Ioo_of_continuousOn`, `supNormOn_Ioo_eq_Icc_of_continuousOn`.
* Exact DWR error representation: `rhoW`, `rhoB`, `trapRemainder`, `theo_one`,
  `goal_error_eq_dwrRemainder`.
* Computable interval-wise upper bound: `omegaW`, `omegaB`, `resNormW`, `resNormB`,
  `errorIndicator`, `cor_one`.
* Interpolation bounds (§5.1): `norm_sub_lineMap_le_of_contDiffOn_two`,
  `supNormOn_sub_polygonalInterp_le`, `exists_paramFem_interp_bounds`, `cor_one_interp_est`.

## Source correspondence

* `main.tex`:
  `\label{theo_one}`, `\label{interp_est}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_07637

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Interval Supremum Norm and Adjacent-Interval Splitting -/

section SupNorm

/-- Supremum norm `sup_{t ∈ s} ‖f t‖` on a subset `s ⊆ ℝ` (`sup_norm`). -/
def supNormOn {E : Type*} [Norm E] (f : ℝ → E) (s : Set ℝ) : ℝ :=
  sSup ((fun r ↦ ‖f r‖) '' s)

lemma supNormOn_def {E : Type*} [Norm E] (f : ℝ → E) (s : Set ℝ) :
    supNormOn f s = sSup ((fun r ↦ ‖f r‖) '' s) := by rfl

/-- On `[a, b]` with `ContinuousOn f (Icc a b)`, the norm image `(fun r ↦ ‖f r‖) '' Icc a b`
is bounded above. -/
theorem bddAbove_norm_image_Icc_of_continuousOn {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    BddAbove ((fun r ↦ ‖f r‖) '' Icc a b) :=
  (isCompact_Icc.image_of_continuousOn hf.norm).bddAbove

/-- On `(a, b)` with `ContinuousOn f (Icc a b)`, the norm image `(fun r ↦ ‖f r‖) '' Ioo a b`
is bounded above. -/
theorem bddAbove_norm_image_Ioo_of_continuousOn {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    BddAbove ((fun r ↦ ‖f r‖) '' Ioo a b) :=
  (bddAbove_norm_image_Icc_of_continuousOn hf).mono (image_mono Ioo_subset_Icc_self)

/-- For `a < b` and `ContinuousOn f (Icc a b)`, `supNormOn f (Ioo a b)` is nonnegative. -/
theorem supNormOn_nonneg_of_continuousOn {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    0 ≤ supNormOn f (Ioo a b) := by
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  exact (norm_nonneg _).trans
    (le_csSup (bddAbove_norm_image_Ioo_of_continuousOn hf) ⟨(a + b) / 2, hmid, rfl⟩)

/-- Pointwise bound on `(a, b)` by `supNormOn f (Ioo a b)` when `BddAbove`. -/
theorem norm_le_supNormOn_of_mem_Ioo {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ}
    (hbdd : BddAbove ((fun r ↦ ‖f r‖) '' Ioo a b)) {r : ℝ} (hr : r ∈ Ioo a b) :
    ‖f r‖ ≤ supNormOn f (Ioo a b) :=
  le_csSup hbdd ⟨r, hr, rfl⟩

/-- Pointwise bound on `[a, b]` by `supNormOn f (Ioo a b)` when `ContinuousOn f (Icc a b)` and
`a < b`. -/
theorem norm_le_supNormOn_Ioo_of_continuousOn {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    {r : ℝ} (hr : r ∈ Icc a b) :
    ‖f r‖ ≤ supNormOn f (Ioo a b) := by
  have hbdd := bddAbove_norm_image_Ioo_of_continuousOn hf
  have hmem_cl : r ∈ closure (Ioo a b) := by
    rw [closure_Ioo hab.ne]
    exact hr
  have : NeBot (𝓝[Ioo a b] r) := mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
  have htend : Tendsto (fun u ↦ ‖f u‖) (𝓝[Ioo a b] r) (𝓝 ‖f r‖) :=
    (hf.norm r hr).mono_left (nhdsWithin_mono r Ioo_subset_Icc_self)
  exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun u hu ↦
    norm_le_supNormOn_of_mem_Ioo hbdd hu)

/-- For `a < b` and `ContinuousOn f (Icc a b)`, `supNormOn f (Ioo a b) = supNormOn f (Icc a b)`.
-/
theorem supNormOn_Ioo_eq_Icc_of_continuousOn {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    supNormOn f (Ioo a b) = supNormOn f (Icc a b) := by
  have hne : ((fun r ↦ ‖f r‖) '' Ioo a b).Nonempty :=
    ⟨‖f ((a + b) / 2)‖, (a + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  refine le_antisymm ?_ ?_
  · exact csSup_le_csSup (bddAbove_norm_image_Icc_of_continuousOn hf) hne
      (image_mono Ioo_subset_Icc_self)
  · refine csSup_le ⟨‖f a‖, a, left_mem_Icc.mpr hab.le, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    exact norm_le_supNormOn_Ioo_of_continuousOn hab hf hr

/-- If `‖f r‖ ≤ M` for all `r ∈ s` and `s.Nonempty`, then `supNormOn f s ≤ M`. -/
theorem supNormOn_le_of_forall_norm_le {E : Type*} [Norm E] {f : ℝ → E} {s : Set ℝ}
    (hs : s.Nonempty) {M : ℝ} (hM : ∀ r ∈ s, ‖f r‖ ≤ M) :
    supNormOn f s ≤ M := by
  refine csSup_le (hs.image _) ?_
  rintro _ ⟨r, hr, rfl⟩
  exact hM r hr

private lemma continuousOn_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_tFirst_tLast_eq_sum {N : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (tFirst t) (tLast t))) :
    ∫ r in tFirst t..tLast t, f r =
      ∑ n : Fin (N + 1), ∫ r in t n.castSucc..t n.succ, f r := by
  let a : ℕ → ℝ := fun k ↦ if hk : k < N + 2 then t ⟨k, hk⟩ else tLast t
  have ha0 : a 0 = tFirst t := by simp [a, tFirst_def]
  have haLast : a (N + 1) = tLast t := by simp [a, tLast_def, Fin.last]
  have ha_eq : ∀ (k : ℕ) (hk : k < N + 2), a k = t ⟨k, hk⟩ := fun k hk ↦ by simp [a, hk]
  have hint : ∀ k < N + 1, IntervalIntegrable f volume (a k) (a (k + 1)) := by
    intro k hk
    rw [ha_eq k (by omega), ha_eq (k + 1) (by omega)]
    have hlt : t ⟨k, by omega⟩ < t ⟨k + 1, by omega⟩ := ht (by simp [Fin.lt_def])
    have hsub : Icc (t ⟨k, by omega⟩) (t ⟨k + 1, by omega⟩) ⊆ Icc (tFirst t) (tLast t) :=
      Icc_subset_Icc (mem_Icc_tFirst_tLast_of_strictMono ht ⟨k, by omega⟩).1
        (mem_Icc_tFirst_tLast_of_strictMono ht ⟨k + 1, by omega⟩).2
    exact (hf.mono hsub).intervalIntegrable_of_Icc hlt.le
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [ha0, haLast] at hsum
  rw [← hsum]
  symm
  refine Finset.sum_bij (fun n _ ↦ (n : ℕ)) (fun n _ ↦ Finset.mem_range.mpr n.isLt)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩) fun n _ ↦ ?_
  rw [ha_eq n (by omega), ha_eq (n + 1) (by omega)]
  rfl

end SupNorm

/-! ### 2. Exact Dual Weighted Residual Error Representation (`theo_one`) -/

section TheoremOne

/-- Weight residual contribution `ρ_w^n` on interval `I_n = (t_n, t_{n+1})` (`theo_one`). -/
def rhoW {N S n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (xh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (Wh : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (bh : ℝ → EuclideanSpace ℝ (Fin n₁))
    (zh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (W What : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ) (n : Fin (N + 1)) : ℝ :=
  -∑ s : Fin S, ∫ r in t n.castSucc..t n.succ,
    ⟪W r - What r, dSigmaDWTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ

lemma rhoW_def {N S n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (xh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (Wh : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (bh : ℝ → EuclideanSpace ℝ (Fin n₁))
    (zh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (W What : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ) (n : Fin (N + 1)) :
    rhoW t σVec xh Wh bh zh W What n =
      -∑ s : Fin S, ∫ r in t n.castSucc..t n.succ,
        ⟪W r - What r, dSigmaDWTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ := by
  rfl

/-- Bias residual contribution `ρ_b^n` on interval `I_n = (t_n, t_{n+1})` (`theo_one`). -/
def rhoB {N S n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (xh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (Wh : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (bh : ℝ → EuclideanSpace ℝ (Fin n₁))
    (zh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (b bhat : ℝ → EuclideanSpace ℝ (Fin n₁)) (n : Fin (N + 1)) : ℝ :=
  -∑ s : Fin S, ∫ r in t n.castSucc..t n.succ,
    ⟪b r - bhat r, dSigmaDbTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ

lemma rhoB_def {N S n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (xh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (Wh : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (bh : ℝ → EuclideanSpace ℝ (Fin n₁))
    (zh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (b bhat : ℝ → EuclideanSpace ℝ (Fin n₁)) (n : Fin (N + 1)) :
    rhoB t σVec xh Wh bh zh b bhat n =
      -∑ s : Fin S, ∫ r in t n.castSucc..t n.succ,
        ⟪b r - bhat r, dSigmaDbTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ := by rfl

/-- Trapezoidal-rule quadrature remainder `R` (`main_result`). -/
def trapRemainder {N S n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (x xh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (W Wh : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b bh : ℝ → EuclideanSpace ℝ (Fin n₁))
    (z zh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)) : ℝ :=
  (∫ τ in (0 : ℝ)..1,
    lagrangianDeriv t Jtilde σVec
      (fun s r ↦ xh s r + τ • (x s r - xh s r))
      (fun r ↦ Wh r + τ • (W r - Wh r))
      (fun r ↦ bh r + τ • (b r - bh r))
      (fun s r ↦ zh s r + τ • (z s r - zh s r))
      (fun s r ↦ x s r - xh s r) (fun r ↦ W r - Wh r) (fun r ↦ b r - bh r)
      (fun s r ↦ z s r - zh s r)) -
    (1 / 2 : ℝ) *
      (lagrangianDeriv t Jtilde σVec xh Wh bh zh
        (fun s r ↦ x s r - xh s r) (fun r ↦ W r - Wh r) (fun r ↦ b r - bh r)
        (fun s r ↦ z s r - zh s r) +
       lagrangianDeriv t Jtilde σVec x W b z
        (fun s r ↦ x s r - xh s r) (fun r ↦ W r - Wh r) (fun r ↦ b r - bh r)
        (fun s r ↦ z s r - zh s r))

lemma trapRemainder_def {N S n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (x xh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (W Wh : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b bh : ℝ → EuclideanSpace ℝ (Fin n₁))
    (z zh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)) :
    trapRemainder t Jtilde σVec x xh W Wh b bh z zh =
      (∫ τ in (0 : ℝ)..1,
        lagrangianDeriv t Jtilde σVec
          (fun s r ↦ xh s r + τ • (x s r - xh s r))
          (fun r ↦ Wh r + τ • (W r - Wh r))
          (fun r ↦ bh r + τ • (b r - bh r))
          (fun s r ↦ zh s r + τ • (z s r - zh s r))
          (fun s r ↦ x s r - xh s r) (fun r ↦ W r - Wh r) (fun r ↦ b r - bh r)
          (fun s r ↦ z s r - zh s r)) -
      (1 / 2 : ℝ) *
        (lagrangianDeriv t Jtilde σVec xh Wh bh zh
          (fun s r ↦ x s r - xh s r) (fun r ↦ W r - Wh r) (fun r ↦ b r - bh r)
          (fun s r ↦ z s r - zh s r) +
         lagrangianDeriv t Jtilde σVec x W b z
          (fun s r ↦ x s r - xh s r) (fun r ↦ W r - Wh r) (fun r ↦ b r - bh r)
          (fun s r ↦ z s r - zh s r)) := by rfl

private lemma continuousOn_matMulVec {m n : ℕ} {s : Set ℝ}
    {W : ℝ → Matrix (Fin m) (Fin n) ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hW : ContinuousOn W s) (hx : ContinuousOn x s) :
    ContinuousOn (fun r ↦ Matrix.toEuclideanLin (W r) (x r)) s := by
  let e : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearMap
  have heq : (fun r ↦ Matrix.toEuclideanLin (W r) (x r)) =
      fun r ↦ e (fun i ↦ ∑ j : Fin n, W r i j * x r j) := by
    ext r i
    simp [e, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  refine e.continuous.comp_continuousOn (continuousOn_pi.mpr fun i ↦ ?_)
  refine continuousOn_sum_real (Finset.univ : Finset (Fin n)) fun j _ ↦ ?_
  have hmat : ContinuousOn (fun r ↦ W r i j) s :=
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hW)
  have hvec : ContinuousOn (fun r ↦ x r j) s :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp_continuousOn hx
  exact hmat.mul hvec

private lemma lagrangianDeriv_at_fem_eq_sum_rho {N S n₁ : ℕ} {t : Fin (N + 2) → ℝ}
    (ht : StrictMono t) (Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ)
    {σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁)} (hσ : ContDiff ℝ 1 σVec)
    {x xh z zh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)}
    {W Wh What : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {b bh bhat : ℝ → EuclideanSpace ℝ (Fin n₁)}
    (hxh : ∀ s, xh s ∈ StateSpace t n₁) (hzh : ∀ s, zh s ∈ StateSpace t n₁)
    (hWh : Wh ∈ ParamFemSpace t (Matrix (Fin n₁) (Fin n₁) ℝ))
    (hbh : bh ∈ ParamFemSpace t (EuclideanSpace ℝ (Fin n₁)))
    (hW : ContinuousOn W (Icc (tFirst t) (tLast t)))
    (hb : ContinuousOn b (Icc (tFirst t) (tLast t)))
    (hWhat : What ∈ ParamFemSpace t (Matrix (Fin n₁) (Fin n₁) ℝ))
    (hbhat : bhat ∈ ParamFemSpace t (EuclideanSpace ℝ (Fin n₁)))
    (hopt_fem : IsFirstOrderOptimalFem t Jtilde σVec xh Wh bh zh)
    (hex : ∀ s, (fun r ↦ x s r - xh s r) ∈ StateVarSpace t n₁)
    (hez : ∀ s, (fun r ↦ z s r - zh s r) ∈ StateSpace t n₁) :
    lagrangianDeriv t Jtilde σVec xh Wh bh zh
      (fun s r ↦ x s r - xh s r) (fun r ↦ W r - Wh r) (fun r ↦ b r - bh r)
      (fun s r ↦ z s r - zh s r) =
      ∑ n : Fin (N + 1),
        (rhoW t σVec xh Wh bh zh W What n + rhoB t σVec xh Wh bh zh b bhat n) := by
  have hWhC : ContinuousOn Wh (Icc (tFirst t) (tLast t)) := (mem_paramFemSpace_iff.mp hWh).1
  have hbhC : ContinuousOn bh (Icc (tFirst t) (tLast t)) := (mem_paramFemSpace_iff.mp hbh).1
  have hWhatC : ContinuousOn What (Icc (tFirst t) (tLast t)) := (mem_paramFemSpace_iff.mp hWhat).1
  have hbhatC : ContinuousOn bhat (Icc (tFirst t) (tLast t)) := (mem_paramFemSpace_iff.mp hbhat).1
  obtain ⟨hfwd, hadj, hstatW, hstatb⟩ :=
    (first_order_fem_iff_opt_system ht Jtilde hσ hxh hzh hWh hbh).mp hopt_fem
  let ex : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁) := fun s r ↦ x s r - xh s r
  let eW : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ := fun r ↦ W r - Wh r
  let eb : ℝ → EuclideanSpace ℝ (Fin n₁) := fun r ↦ b r - bh r
  let ez : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁) := fun s r ↦ z s r - zh s r
  have heWC : ContinuousOn eW (Icc (tFirst t) (tLast t)) := hW.sub hWhC
  have hebC : ContinuousOn eb (Icc (tFirst t) (tLast t)) := hb.sub hbhC
  have hle := (tFirst_lt_tLast ht).le
  have hsum_split : (∑ s : Fin S, ∫ r in tFirst t..tLast t,
      (⟪stateDeriv t (ex s) r, zh s r⟫_ℝ -
        ⟪ex s r, dSigmaDxTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ -
        ⟪eW r, dSigmaDWTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ -
        ⟪eb r, dSigmaDbTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ +
        ⟪stateDeriv t (xh s) r - σVec (Matrix.toEuclideanLin (Wh r) (xh s r) + bh r),
          ez s r⟫_ℝ)) =
      (∑ s : Fin S, ∫ r in tFirst t..tLast t,
        (⟪stateDeriv t (ex s) r, zh s r⟫_ℝ -
          ⟪ex s r, dSigmaDxTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ)) -
      (∑ s : Fin S, ∫ r in tFirst t..tLast t,
        ⟪eW r, dSigmaDWTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ) -
      (∑ s : Fin S, ∫ r in tFirst t..tLast t,
        ⟪eb r, dSigmaDbTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ) +
      (∑ s : Fin S, ∫ r in tFirst t..tLast t,
        ⟪stateDeriv t (xh s) r - σVec (Matrix.toEuclideanLin (Wh r) (xh s r) + bh r),
          ez s r⟫_ℝ) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hxC := (mem_stateSpace_iff.mp (hxh s)).continuousOn
    have hzC := (mem_stateSpace_iff.mp (hzh s)).continuousOn
    have hex1 : ex s ∈ StateSpace t n₁ :=
      mem_stateSpace_iff.mpr (mem_stateVarSpace_iff.mp (hex s)).1
    have hexC := (mem_stateSpace_iff.mp hex1).continuousOn
    have hezC := (mem_stateSpace_iff.mp (hez s)).continuousOn
    have hi1 : IntervalIntegrable
        (fun r ↦ ⟪stateDeriv t (ex s) r, zh s r⟫_ℝ -
          ⟪ex s r, dSigmaDxTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ) volume
        (tFirst t) (tLast t) :=
      (((continuousOn_stateDeriv ht hex1).inner hzC).sub
        (hexC.inner (continuousOn_dSigmaDxTranspose hσ hWhC hxC hbhC
          hzC))).intervalIntegrable_of_Icc hle
    have hiW : IntervalIntegrable
        (fun r ↦ ⟪eW r, dSigmaDWTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ)
        volume (tFirst t) (tLast t) :=
      (heWC.inner (continuousOn_dSigmaDWTranspose hσ hWhC hxC hbhC hzC)).intervalIntegrable_of_Icc
        hle
    have hib : IntervalIntegrable
        (fun r ↦ ⟪eb r, dSigmaDbTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ) volume
        (tFirst t) (tLast t) :=
      (hebC.inner (continuousOn_dSigmaDbTranspose hσ hWhC hxC hbhC hzC)).intervalIntegrable_of_Icc
        hle
    have hiz : IntervalIntegrable
        (fun r ↦ ⟪stateDeriv t (xh s) r - σVec (Matrix.toEuclideanLin (Wh r) (xh s r) + bh r),
          ez s r⟫_ℝ) volume (tFirst t) (tLast t) := by
      have hsub : ContinuousOn
          (fun r ↦ stateDeriv t (xh s) r - σVec (Matrix.toEuclideanLin (Wh r) (xh s r) + bh r))
          (Icc (tFirst t) (tLast t)) :=
        (continuousOn_stateDeriv ht (hxh s)).sub
          (hσ.continuous.comp_continuousOn ((continuousOn_matMulVec hWhC hxC).add hbhC))
      exact (hsub.inner hezC).intervalIntegrable_of_Icc hle
    rw [← intervalIntegral.integral_sub hi1 hiW,
      ← intervalIntegral.integral_sub (hi1.sub hiW) hib,
      ← intervalIntegral.integral_add ((hi1.sub hiW).sub hib) hiz]
  have hxz_zero :
      (∑ s : Fin S, ⟪gradAtSlot s Jtilde (fun s' ↦ xh s' (tLast t)), ex s (tLast t)⟫_ℝ) +
      (∑ s : Fin S, ∫ r in tFirst t..tLast t,
        (⟪stateDeriv t (ex s) r, zh s r⟫_ℝ -
          ⟪ex s r, dSigmaDxTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [lagrangianDeriv_x_eq_weak_form_x ht Jtilde hσ s (hxh s) (hzh s) hWhC hbhC (hex s)]
    exact (weak_form_x_iff_adjoint_ode ht Jtilde hσ s (hxh s) (hzh s) hWhC hbhC).mpr (hadj s)
      (ex s) (hex s)
  have hz_zero : (∑ s : Fin S, ∫ r in tFirst t..tLast t,
      ⟪stateDeriv t (xh s) r - σVec (Matrix.toEuclideanLin (Wh r) (xh s r) + bh r),
        ez s r⟫_ℝ) = 0 :=
    Finset.sum_eq_zero fun s _ ↦
      (weak_forward_iff_forward_ode ht hσ.continuous hWhC hbhC (hxh s)).mpr (hfwd s) (ez s) (hez s)
  have hgalW : (∑ s : Fin S, ∫ r in tFirst t..tLast t,
      ⟪eW r, dSigmaDWTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ) =
      ∑ s : Fin S, ∫ r in tFirst t..tLast t,
        ⟪W r - What r, dSigmaDWTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ := by
    have h0 := hstatW (What - Wh) (Submodule.sub_mem _ hWhat hWh)
    have hsplitW : (∑ s : Fin S, ∫ r in tFirst t..tLast t,
        ⟪eW r, dSigmaDWTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ) =
        (∑ s : Fin S, ∫ r in tFirst t..tLast t,
          ⟪W r - What r, dSigmaDWTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ) +
        ∑ s : Fin S, ∫ r in tFirst t..tLast t,
          ⟪(What - Wh) r, dSigmaDWTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hxC := (mem_stateSpace_iff.mp (hxh s)).continuousOn
      have hzC := (mem_stateSpace_iff.mp (hzh s)).continuousOn
      have hiA : IntervalIntegrable (fun r ↦ ⟪W r - What r,
          dSigmaDWTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ) volume (tFirst t) (tLast t) :=
        ((hW.sub hWhatC).inner
          (continuousOn_dSigmaDWTranspose hσ hWhC hxC hbhC hzC)).intervalIntegrable_of_Icc hle
      have hiB : IntervalIntegrable (fun r ↦ ⟪(What - Wh) r,
          dSigmaDWTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ) volume (tFirst t) (tLast t) :=
        ((hWhatC.sub hWhC).inner
          (continuousOn_dSigmaDWTranspose hσ hWhC hxC hbhC hzC)).intervalIntegrable_of_Icc hle
      rw [← intervalIntegral.integral_add hiA hiB]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      have heW_eq : eW r = (W r - What r) + (What - Wh) r := by
        simp only [eW, Pi.sub_apply]
        abel
      rw [heW_eq, inner_add_left]
    rw [hsplitW, h0, add_zero]
  have hgalb : (∑ s : Fin S, ∫ r in tFirst t..tLast t,
      ⟪eb r, dSigmaDbTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ) =
      ∑ s : Fin S, ∫ r in tFirst t..tLast t,
        ⟪b r - bhat r, dSigmaDbTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ := by
    have h0 := hstatb (bhat - bh) (Submodule.sub_mem _ hbhat hbh)
    have hsplitb : (∑ s : Fin S, ∫ r in tFirst t..tLast t,
        ⟪eb r, dSigmaDbTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ) =
        (∑ s : Fin S, ∫ r in tFirst t..tLast t,
          ⟪b r - bhat r, dSigmaDbTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ) +
        ∑ s : Fin S, ∫ r in tFirst t..tLast t,
          ⟪(bhat - bh) r, dSigmaDbTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hxC := (mem_stateSpace_iff.mp (hxh s)).continuousOn
      have hzC := (mem_stateSpace_iff.mp (hzh s)).continuousOn
      have hiA : IntervalIntegrable (fun r ↦ ⟪b r - bhat r,
          dSigmaDbTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ) volume (tFirst t) (tLast t) :=
        ((hb.sub hbhatC).inner
          (continuousOn_dSigmaDbTranspose hσ hWhC hxC hbhC hzC)).intervalIntegrable_of_Icc hle
      have hiB : IntervalIntegrable (fun r ↦ ⟪(bhat - bh) r,
          dSigmaDbTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ) volume (tFirst t) (tLast t) :=
        ((hbhatC.sub hbhC).inner
          (continuousOn_dSigmaDbTranspose hσ hWhC hxC hbhC hzC)).intervalIntegrable_of_Icc hle
      rw [← intervalIntegral.integral_add hiA hiB]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      have heb_eq : eb r = (b r - bhat r) + (bhat - bh) r := by
        simp only [eb, Pi.sub_apply]
        abel
      rw [heb_eq, inner_add_left]
    rw [hsplitb, h0, add_zero]
  have hcellW : (∑ s : Fin S, ∫ r in tFirst t..tLast t,
      ⟪W r - What r, dSigmaDWTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ) =
      -∑ n : Fin (N + 1), rhoW t σVec xh Wh bh zh W What n := by
    simp only [rhoW_def, Finset.sum_neg_distrib, neg_neg]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hxC := (mem_stateSpace_iff.mp (hxh s)).continuousOn
    have hzC := (mem_stateSpace_iff.mp (hzh s)).continuousOn
    exact integral_tFirst_tLast_eq_sum ht
      ((hW.sub hWhatC).inner (continuousOn_dSigmaDWTranspose hσ hWhC hxC hbhC hzC))
  have hcellb : (∑ s : Fin S, ∫ r in tFirst t..tLast t,
      ⟪b r - bhat r, dSigmaDbTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ) =
      -∑ n : Fin (N + 1), rhoB t σVec xh Wh bh zh b bhat n := by
    simp only [rhoB_def, Finset.sum_neg_distrib, neg_neg]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hxC := (mem_stateSpace_iff.mp (hxh s)).continuousOn
    have hzC := (mem_stateSpace_iff.mp (hzh s)).continuousOn
    exact integral_tFirst_tLast_eq_sum ht
      ((hb.sub hbhatC).inner (continuousOn_dSigmaDbTranspose hσ hWhC hxC hbhC hzC))
  rw [lagrangianDeriv_def]
  change (∑ s : Fin S, ⟪gradAtSlot s Jtilde (fun s' ↦ xh s' (tLast t)), ex s (tLast t)⟫_ℝ) +
    (∑ s : Fin S, ∫ r in tFirst t..tLast t,
      (⟪stateDeriv t (ex s) r, zh s r⟫_ℝ -
        ⟪ex s r, dSigmaDxTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ -
        ⟪eW r, dSigmaDWTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ -
        ⟪eb r, dSigmaDbTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ +
        ⟪stateDeriv t (xh s) r - σVec (Matrix.toEuclideanLin (Wh r) (xh s r) + bh r),
          ez s r⟫_ℝ)) = _
  rw [hsum_split, hz_zero, add_zero]
  have hreord : (∑ s : Fin S, ⟪gradAtSlot s Jtilde (fun s' ↦ xh s' (tLast t)), ex s (tLast t)⟫_ℝ) +
      ((∑ s : Fin S, ∫ r in tFirst t..tLast t,
        (⟪stateDeriv t (ex s) r, zh s r⟫_ℝ -
          ⟪ex s r, dSigmaDxTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ)) -
      (∑ s : Fin S, ∫ r in tFirst t..tLast t,
        ⟪eW r, dSigmaDWTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ) -
      (∑ s : Fin S, ∫ r in tFirst t..tLast t,
        ⟪eb r, dSigmaDbTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ)) =
      ((∑ s : Fin S, ⟪gradAtSlot s Jtilde (fun s' ↦ xh s' (tLast t)), ex s (tLast t)⟫_ℝ) +
        (∑ s : Fin S, ∫ r in tFirst t..tLast t,
          (⟪stateDeriv t (ex s) r, zh s r⟫_ℝ -
            ⟪ex s r, dSigmaDxTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ))) -
      (∑ s : Fin S, ∫ r in tFirst t..tLast t,
        ⟪eW r, dSigmaDWTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ) -
      (∑ s : Fin S, ∫ r in tFirst t..tLast t,
        ⟪eb r, dSigmaDbTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ) := by ring
  rw [hreord, hxz_zero, zero_sub, hgalW, hgalb, hcellW, hcellb, Finset.sum_add_distrib]
  ring

/-- **Theorem 1** (`theo_one` / `main_result`): exact DWR error representation decomposing the
training objective gap `Jtilde(x(t_T)) - Jtilde(x^h(t_T))` across the layer intervals
`I_n = (t_n, t_{n+1})` for arbitrary finite-element interpolants `What, bhat ∈ ParamFemSpace`,
plus the trapezoidal remainder `trapRemainder`. -/
theorem theo_one {N S n₁ : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    {Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ}
    {σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁)}
    (hJ : ContDiff ℝ 1 Jtilde) (hσ : ContDiff ℝ 1 σVec)
    {x xh z zh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)}
    {W Wh What : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {b bh bhat : ℝ → EuclideanSpace ℝ (Fin n₁)}
    (hx : ∀ s, x s ∈ StateSpace t n₁) (hxh : ∀ s, xh s ∈ StateSpace t n₁)
    (hz : ∀ s, z s ∈ StateSpace t n₁) (hzh : ∀ s, zh s ∈ StateSpace t n₁)
    (hW : W ∈ ParamTrueSpace t (Matrix (Fin n₁) (Fin n₁) ℝ))
    (hb : b ∈ ParamTrueSpace t (EuclideanSpace ℝ (Fin n₁)))
    (hWh : Wh ∈ ParamFemSpace t (Matrix (Fin n₁) (Fin n₁) ℝ))
    (hbh : bh ∈ ParamFemSpace t (EuclideanSpace ℝ (Fin n₁)))
    (hWhat : What ∈ ParamFemSpace t (Matrix (Fin n₁) (Fin n₁) ℝ))
    (hbhat : bhat ∈ ParamFemSpace t (EuclideanSpace ℝ (Fin n₁)))
    (hinit : ∀ s, x s (tFirst t) = xh s (tFirst t))
    (hopt_true : IsFirstOrderOptimalTrue t Jtilde σVec x W b z)
    (hopt_fem : IsFirstOrderOptimalFem t Jtilde σVec xh Wh bh zh) :
    Jtilde (fun s ↦ x s (tLast t)) - Jtilde (fun s ↦ xh s (tLast t)) =
      (∑ n : Fin (N + 1),
        ((1 / 2 : ℝ) * rhoW t σVec xh Wh bh zh W What n +
         (1 / 2 : ℝ) * rhoB t σVec xh Wh bh zh b bhat n)) +
      trapRemainder t Jtilde σVec x xh W Wh b bh z zh := by
  have hWC : ContinuousOn W (Icc (tFirst t) (tLast t)) := (mem_paramTrueSpace_iff.mp hW).1
  have hbC : ContinuousOn b (Icc (tFirst t) (tLast t)) := (mem_paramTrueSpace_iff.mp hb).1
  have hWhC : ContinuousOn Wh (Icc (tFirst t) (tLast t)) := (mem_paramFemSpace_iff.mp hWh).1
  have hbhC : ContinuousOn bh (Icc (tFirst t) (tLast t)) := (mem_paramFemSpace_iff.mp hbh).1
  obtain ⟨hfwd_true, -, -, -⟩ :=
    (first_order_true_iff_opt_system ht Jtilde hσ hx hz hW hb).mp hopt_true
  obtain ⟨hfwd_fem, -, -, -⟩ :=
    (first_order_fem_iff_opt_system ht Jtilde hσ hxh hzh hWh hbh).mp hopt_fem
  have hL_true : lagrangian t Jtilde σVec x W b z = Jtilde (fun s ↦ x s (tLast t)) := by
    rw [lagrangian_def]
    have h0 : (∑ s : Fin S, ∫ r in tFirst t..tLast t,
        ⟪stateDeriv t (x s) r - σVec (Matrix.toEuclideanLin (W r) (x s r) + b r), z s r⟫_ℝ) = 0 :=
      Finset.sum_eq_zero fun s _ ↦
        (weak_forward_iff_forward_ode ht hσ.continuous hWC hbC (hx s)).mpr
          (hfwd_true s) (z s) (hz s)
    rw [h0, add_zero]
  have hL_fem : lagrangian t Jtilde σVec xh Wh bh zh = Jtilde (fun s ↦ xh s (tLast t)) := by
    rw [lagrangian_def]
    have h0 : (∑ s : Fin S, ∫ r in tFirst t..tLast t,
        ⟪stateDeriv t (xh s) r - σVec (Matrix.toEuclideanLin (Wh r) (xh s r) + bh r),
          zh s r⟫_ℝ) = 0 :=
      Finset.sum_eq_zero fun s _ ↦
        (weak_forward_iff_forward_ode ht hσ.continuous hWhC hbhC (hxh s)).mpr
          (hfwd_fem s) (zh s) (hzh s)
    rw [h0, add_zero]
  let ex : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁) := fun s r ↦ x s r - xh s r
  let eW : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ := fun r ↦ W r - Wh r
  let eb : ℝ → EuclideanSpace ℝ (Fin n₁) := fun r ↦ b r - bh r
  let ez : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁) := fun s r ↦ z s r - zh s r
  have hex_state : ∀ s, ex s ∈ StateSpace t n₁ := fun s ↦
    Submodule.sub_mem _ (hx s) (hxh s)
  have hex_var : ∀ s, ex s ∈ StateVarSpace t n₁ := fun s ↦
    mem_stateVarSpace_iff.mpr ⟨mem_stateSpace_iff.mp (hex_state s), by simp [ex, hinit s]⟩
  have hez_state : ∀ s, ez s ∈ StateSpace t n₁ := fun s ↦
    Submodule.sub_mem _ (hz s) (hzh s)
  have heW_true : eW ∈ ParamTrueSpace t (Matrix (Fin n₁) (Fin n₁) ℝ) :=
    Submodule.sub_mem _ hW (paramFemSpace_le_paramTrueSpace t _ hWh)
  have heb_true : eb ∈ ParamTrueSpace t (EuclideanSpace ℝ (Fin n₁)) :=
    Submodule.sub_mem _ hb (paramFemSpace_le_paramTrueSpace t _ hbh)
  have heWC : ContinuousOn eW (Icc (tFirst t) (tLast t)) := hWC.sub hWhC
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦
        lagrangian t Jtilde σVec
          (fun s r ↦ xh s r + u • ex s r) (fun r ↦ Wh r + u • eW r)
          (fun r ↦ bh r + u • eb r) (fun s r ↦ zh s r + u • ez s r))
        (lagrangianDeriv t Jtilde σVec
          (fun s r ↦ xh s r + τ • ex s r) (fun r ↦ Wh r + τ • eW r)
          (fun r ↦ bh r + τ • eb r) (fun s r ↦ zh s r + τ • ez s r)
          ex eW eb ez) τ := fun τ _ ↦
    hasDerivAt_lagrangian_line ht hJ hσ hxh hex_state hzh hez_state hWhC heWC hbhC (hbC.sub hbhC) τ
  have hcont := continuous_lagrangianDeriv_line ht hJ hσ hxh hex_state hzh hez_state
    hWhC heWC hbhC (hbC.sub hbhC)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  have h0_L : lagrangian t Jtilde σVec
      (fun s r ↦ xh s r + (0 : ℝ) • ex s r) (fun r ↦ Wh r + (0 : ℝ) • eW r)
      (fun r ↦ bh r + (0 : ℝ) • eb r) (fun s r ↦ zh s r + (0 : ℝ) • ez s r) =
      lagrangian t Jtilde σVec xh Wh bh zh := by
    simp
  have h1_L : lagrangian t Jtilde σVec
      (fun s r ↦ xh s r + (1 : ℝ) • ex s r) (fun r ↦ Wh r + (1 : ℝ) • eW r)
      (fun r ↦ bh r + (1 : ℝ) • eb r) (fun s r ↦ zh s r + (1 : ℝ) • ez s r) =
      lagrangian t Jtilde σVec x W b z := by
    simp [ex, eW, eb, ez]
  rw [h0_L, h1_L, hL_true, hL_fem] at hftc
  have hopt1 : lagrangianDeriv t Jtilde σVec x W b z ex eW eb ez = 0 :=
    (isFirstOrderOptimal_iff _ _ _ _ _ _ _ _ _).mp hopt_true
      ex eW eb ez hex_var heW_true heb_true hez_state
  have hgal := lagrangianDeriv_at_fem_eq_sum_rho ht Jtilde hσ hxh hzh hWh hbh hWC hbC
    hWhat hbhat hopt_fem hex_var hez_state
  change (∫ τ in (0 : ℝ)..1,
      lagrangianDeriv t Jtilde σVec
        (fun s r ↦ xh s r + τ • ex s r) (fun r ↦ Wh r + τ • eW r)
        (fun r ↦ bh r + τ • eb r) (fun s r ↦ zh s r + τ • ez s r)
        ex eW eb ez) =
      Jtilde (fun s ↦ x s (tLast t)) - Jtilde (fun s ↦ xh s (tLast t)) at hftc
  have htrap : trapRemainder t Jtilde σVec x xh W Wh b bh z zh =
      (Jtilde (fun s ↦ x s (tLast t)) - Jtilde (fun s ↦ xh s (tLast t))) -
        (1 / 2 : ℝ) * lagrangianDeriv t Jtilde σVec xh Wh bh zh ex eW eb ez := by
    rw [trapRemainder_def]
    change (∫ τ in (0 : ℝ)..1,
        lagrangianDeriv t Jtilde σVec
          (fun s r ↦ xh s r + τ • ex s r) (fun r ↦ Wh r + τ • eW r)
          (fun r ↦ bh r + τ • eb r) (fun s r ↦ zh s r + τ • ez s r)
          ex eW eb ez) -
        (1 / 2 : ℝ) * (lagrangianDeriv t Jtilde σVec xh Wh bh zh ex eW eb ez +
          lagrangianDeriv t Jtilde σVec x W b z ex eW eb ez) = _
    rw [hftc, hopt1, add_zero]
  rw [htrap, hgal]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  ring

/-- Bridge connecting `theo_one` directly to `ContinuousLinearMap.dwrLagrangian` and
`ContinuousLinearMap.dwrRemainder`. -/
theorem goal_error_eq_dwrRemainder {N S n₁ : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    (Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ)
    {σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁)} (hσ : Continuous σVec)
    {x xh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)}
    {W Wh : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ} {b bh : ℝ → EuclideanSpace ℝ (Fin n₁)}
    (z zh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (hx : ∀ s, x s ∈ StateSpace t n₁) (hxh : ∀ s, xh s ∈ StateSpace t n₁)
    (hz : ∀ s, z s ∈ StateSpace t n₁) (hzh : ∀ s, zh s ∈ StateSpace t n₁)
    (hW : ContinuousOn W (Icc (tFirst t) (tLast t)))
    (hb : ContinuousOn b (Icc (tFirst t) (tLast t)))
    (hWh : ContinuousOn Wh (Icc (tFirst t) (tLast t)))
    (hbh : ContinuousOn bh (Icc (tFirst t) (tLast t)))
    (hfwd_true : ∀ s, IsForwardSol t σVec W b (x s))
    (hfwd_fem : ∀ s, IsForwardSol t σVec Wh bh (xh s)) :
    Jtilde (fun s ↦ x s (tLast t)) - Jtilde (fun s ↦ xh s (tLast t)) =
      ContinuousLinearMap.dwrRemainder
        (fun p ↦ Jtilde (fun s ↦ p.1 s (tLast t))) (odeResidual t σVec) (x, W, b) (xh, Wh, bh)
        zh ∧
      Jtilde (fun s ↦ x s (tLast t)) - Jtilde (fun s ↦ xh s (tLast t)) =
        ContinuousLinearMap.dwrLagrangian
          (fun p ↦ Jtilde (fun s ↦ p.1 s (tLast t))) (odeResidual t σVec) (x, W, b) z -
        ContinuousLinearMap.dwrLagrangian
          (fun p ↦ Jtilde (fun s ↦ p.1 s (tLast t))) (odeResidual t σVec) (xh, Wh, bh) zh := by
  have hres_fem : odeResidual t σVec (xh, Wh, bh) zh = 0 := by
    rw [odeResidual_def]
    exact Finset.sum_eq_zero fun s _ ↦
      (weak_forward_iff_forward_ode ht hσ hWh hbh (hxh s)).mpr (hfwd_fem s) (zh s) (hzh s)
  have hres_true : odeResidual t σVec (x, W, b) z = 0 := by
    rw [odeResidual_def]
    exact Finset.sum_eq_zero fun s _ ↦
      (weak_forward_iff_forward_ode ht hσ hW hb (hx s)).mpr (hfwd_true s) (z s) (hz s)
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.dwrRemainder_def, hres_fem, sub_zero]
  · simp only [ContinuousLinearMap.dwrLagrangian_def, hres_true, hres_fem, add_zero]

end TheoremOne

/-! ### 3. Computable Interval-Wise Upper Bound (`cor_one`) -/

section CorollaryOne

/-- Weight parameter error factor `ω_n^w = h_n ‖W - What‖_{I_n}` (`omega_def`). -/
def omegaW {N n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (W What : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ) (n : Fin (N + 1)) : ℝ :=
  stepSize t n * supNormOn (fun r ↦ W r - What r) (Ioo (t n.castSucc) (t n.succ))

lemma omegaW_def {N n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (W What : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ) (n : Fin (N + 1)) :
    omegaW t W What n =
      stepSize t n * supNormOn (fun r ↦ W r - What r) (Ioo (t n.castSucc) (t n.succ)) := by rfl

/-- Bias parameter error factor `ω_n^b = h_n ‖b - bhat‖_{I_n}` (`omega_def`). -/
def omegaB {N n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (b bhat : ℝ → EuclideanSpace ℝ (Fin n₁)) (n : Fin (N + 1)) : ℝ :=
  stepSize t n * supNormOn (fun r ↦ b r - bhat r) (Ioo (t n.castSucc) (t n.succ))

lemma omegaB_def {N n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (b bhat : ℝ → EuclideanSpace ℝ (Fin n₁)) (n : Fin (N + 1)) :
    omegaB t b bhat n =
      stepSize t n * supNormOn (fun r ↦ b r - bhat r) (Ioo (t n.castSucc) (t n.succ)) := by rfl

/-- Adjoint weight residual factor `R_n^w` (`R_def`). -/
def resNormW {N S n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (xh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (Wh : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (bh : ℝ → EuclideanSpace ℝ (Fin n₁))
    (zh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)) (n : Fin (N + 1)) : ℝ :=
  ∑ s : Fin S,
    supNormOn (fun r ↦ dSigmaDWTranspose σVec (Wh r) (xh s r) (bh r) (zh s r))
      (Ioo (t n.castSucc) (t n.succ))

lemma resNormW_def {N S n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (xh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (Wh : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (bh : ℝ → EuclideanSpace ℝ (Fin n₁))
    (zh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)) (n : Fin (N + 1)) :
    resNormW t σVec xh Wh bh zh n =
      ∑ s : Fin S,
        supNormOn (fun r ↦ dSigmaDWTranspose σVec (Wh r) (xh s r) (bh r) (zh s r))
          (Ioo (t n.castSucc) (t n.succ)) := by rfl

/-- Adjoint bias residual factor `R_n^b` (`R_def`). -/
def resNormB {N S n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (xh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (Wh : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (bh : ℝ → EuclideanSpace ℝ (Fin n₁))
    (zh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)) (n : Fin (N + 1)) : ℝ :=
  ∑ s : Fin S,
    supNormOn (fun r ↦ dSigmaDbTranspose σVec (Wh r) (xh s r) (bh r) (zh s r))
      (Ioo (t n.castSucc) (t n.succ))

lemma resNormB_def {N S n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (xh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (Wh : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (bh : ℝ → EuclideanSpace ℝ (Fin n₁))
    (zh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)) (n : Fin (N + 1)) :
    resNormB t σVec xh Wh bh zh n =
      ∑ s : Fin S,
        supNormOn (fun r ↦ dSigmaDbTranspose σVec (Wh r) (xh s r) (bh r) (zh s r))
          (Ioo (t n.castSucc) (t n.succ)) := by rfl

/-- Interval-wise a posteriori error indicator `E_n = (1 / 2) * (ω_n^w R_n^w + ω_n^b R_n^b)`
(`error_est`). -/
def errorIndicator {N S n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (xh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (Wh : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (bh : ℝ → EuclideanSpace ℝ (Fin n₁))
    (zh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (W What : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b bhat : ℝ → EuclideanSpace ℝ (Fin n₁)) (n : Fin (N + 1)) : ℝ :=
  (1 / 2 : ℝ) *
    (omegaW t W What n * resNormW t σVec xh Wh bh zh n +
     omegaB t b bhat n * resNormB t σVec xh Wh bh zh n)

lemma errorIndicator_def {N S n₁ : ℕ} (t : Fin (N + 2) → ℝ)
    (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (xh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (Wh : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (bh : ℝ → EuclideanSpace ℝ (Fin n₁))
    (zh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
    (W What : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (b bhat : ℝ → EuclideanSpace ℝ (Fin n₁)) (n : Fin (N + 1)) :
    errorIndicator t σVec xh Wh bh zh W What b bhat n =
      (1 / 2 : ℝ) *
        (omegaW t W What n * resNormW t σVec xh Wh bh zh n +
         omegaB t b bhat n * resNormB t σVec xh Wh bh zh n) := by rfl

/-- Bound `|ρ_w^n| ≤ ω_n^w R_n^w` via Cauchy-Schwarz (`abs_real_inner_le_norm`) and
supremum-norm monotonicity on `I_n`. -/
theorem abs_rhoW_le {N S n₁ : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    {σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁)} (hσ : ContDiff ℝ 1 σVec)
    {xh zh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)}
    {Wh W What : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ} {bh : ℝ → EuclideanSpace ℝ (Fin n₁)}
    (hxh : ∀ s, ContinuousOn (xh s) (Icc (tFirst t) (tLast t)))
    (hzh : ∀ s, ContinuousOn (zh s) (Icc (tFirst t) (tLast t)))
    (hWh : ContinuousOn Wh (Icc (tFirst t) (tLast t)))
    (hbh : ContinuousOn bh (Icc (tFirst t) (tLast t)))
    (hW : ContinuousOn W (Icc (tFirst t) (tLast t)))
    (hWhat : ContinuousOn What (Icc (tFirst t) (tLast t))) (n : Fin (N + 1)) :
    |rhoW t σVec xh Wh bh zh W What n| ≤
      omegaW t W What n * resNormW t σVec xh Wh bh zh n := by
  have hlt : t n.castSucc < t n.succ := ht n.castSucc_lt_succ
  have hsub : Icc (t n.castSucc) (t n.succ) ⊆ Icc (tFirst t) (tLast t) :=
    Icc_step_subset_Icc_tFirst_tLast ht n
  have hW_cell : ContinuousOn (fun r ↦ W r - What r) (Icc (t n.castSucc) (t n.succ)) :=
    (hW.sub hWhat).mono hsub
  rw [rhoW_def, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [omegaW_def, resNormW_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hd_cell : ContinuousOn
      (fun r ↦ dSigmaDWTranspose σVec (Wh r) (xh s r) (bh r) (zh s r))
      (Icc (t n.castSucc) (t n.succ)) :=
    (continuousOn_dSigmaDWTranspose hσ hWh (hxh s) hbh (hzh s)).mono hsub
  have hf_cell : ContinuousOn (fun r ↦ ⟪W r - What r,
      dSigmaDWTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ)
      (Icc (t n.castSucc) (t n.succ)) :=
    ((hW.sub hWhat).inner (continuousOn_dSigmaDWTranspose hσ hWh (hxh s) hbh (hzh s))).mono hsub
  refine (intervalIntegral.abs_integral_le_integral_abs hlt.le).trans ?_
  have hi1 : IntervalIntegrable (fun r ↦ |⟪W r - What r,
      dSigmaDWTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ|) volume
      (t n.castSucc) (t n.succ) :=
    hf_cell.abs.intervalIntegrable_of_Icc hlt.le
  have hmono := intervalIntegral.integral_mono_on hlt.le hi1 intervalIntegrable_const
    fun r hr ↦ (abs_real_inner_le_norm _ _).trans <|
      mul_le_mul
        (norm_le_supNormOn_Ioo_of_continuousOn hlt hW_cell hr)
        (norm_le_supNormOn_Ioo_of_continuousOn hlt hd_cell hr)
        (norm_nonneg _)
        (supNormOn_nonneg_of_continuousOn hlt hW_cell)
  refine hmono.trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, stepSize_def]
  ring

/-- Bound `|ρ_b^n| ≤ ω_n^b R_n^b` via Cauchy-Schwarz (`abs_real_inner_le_norm`) and
supremum-norm monotonicity on `I_n`. -/
theorem abs_rhoB_le {N S n₁ : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    {σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁)} (hσ : ContDiff ℝ 1 σVec)
    {xh zh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)}
    {Wh : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ} {bh b bhat : ℝ → EuclideanSpace ℝ (Fin n₁)}
    (hxh : ∀ s, ContinuousOn (xh s) (Icc (tFirst t) (tLast t)))
    (hzh : ∀ s, ContinuousOn (zh s) (Icc (tFirst t) (tLast t)))
    (hWh : ContinuousOn Wh (Icc (tFirst t) (tLast t)))
    (hbh : ContinuousOn bh (Icc (tFirst t) (tLast t)))
    (hb : ContinuousOn b (Icc (tFirst t) (tLast t)))
    (hbhat : ContinuousOn bhat (Icc (tFirst t) (tLast t))) (n : Fin (N + 1)) :
    |rhoB t σVec xh Wh bh zh b bhat n| ≤
      omegaB t b bhat n * resNormB t σVec xh Wh bh zh n := by
  have hlt : t n.castSucc < t n.succ := ht n.castSucc_lt_succ
  have hsub : Icc (t n.castSucc) (t n.succ) ⊆ Icc (tFirst t) (tLast t) :=
    Icc_step_subset_Icc_tFirst_tLast ht n
  have hb_cell : ContinuousOn (fun r ↦ b r - bhat r) (Icc (t n.castSucc) (t n.succ)) :=
    (hb.sub hbhat).mono hsub
  rw [rhoB_def, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [omegaB_def, resNormB_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hd_cell : ContinuousOn
      (fun r ↦ dSigmaDbTranspose σVec (Wh r) (xh s r) (bh r) (zh s r))
      (Icc (t n.castSucc) (t n.succ)) :=
    (continuousOn_dSigmaDbTranspose hσ hWh (hxh s) hbh (hzh s)).mono hsub
  have hf_cell : ContinuousOn (fun r ↦
      ⟪b r - bhat r, dSigmaDbTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ)
      (Icc (t n.castSucc) (t n.succ)) :=
    ((hb.sub hbhat).inner (continuousOn_dSigmaDbTranspose hσ hWh (hxh s) hbh (hzh s))).mono hsub
  refine (intervalIntegral.abs_integral_le_integral_abs hlt.le).trans ?_
  have hi1 : IntervalIntegrable (fun r ↦
      |⟪b r - bhat r, dSigmaDbTranspose σVec (Wh r) (xh s r) (bh r) (zh s r)⟫_ℝ|) volume
      (t n.castSucc) (t n.succ) :=
    hf_cell.abs.intervalIntegrable_of_Icc hlt.le
  have hmono := intervalIntegral.integral_mono_on hlt.le hi1 intervalIntegrable_const
    fun r hr ↦ (abs_real_inner_le_norm _ _).trans <|
      mul_le_mul
        (norm_le_supNormOn_Ioo_of_continuousOn hlt hb_cell hr)
        (norm_le_supNormOn_Ioo_of_continuousOn hlt hd_cell hr)
        (norm_nonneg _)
        (supNormOn_nonneg_of_continuousOn hlt hb_cell)
  refine hmono.trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, stepSize_def]
  ring

/-- **Corollary 1** (`cor_one` / `error_est`): computable interval-wise a posteriori upper bound
on the training objective gap via `errorIndicator`. -/
theorem cor_one {N S n₁ : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    {Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ}
    {σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁)}
    (hJ : ContDiff ℝ 1 Jtilde) (hσ : ContDiff ℝ 1 σVec)
    {x xh z zh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)}
    {W Wh What : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {b bh bhat : ℝ → EuclideanSpace ℝ (Fin n₁)}
    (hx : ∀ s, x s ∈ StateSpace t n₁) (hxh : ∀ s, xh s ∈ StateSpace t n₁)
    (hz : ∀ s, z s ∈ StateSpace t n₁) (hzh : ∀ s, zh s ∈ StateSpace t n₁)
    (hW : W ∈ ParamTrueSpace t (Matrix (Fin n₁) (Fin n₁) ℝ))
    (hb : b ∈ ParamTrueSpace t (EuclideanSpace ℝ (Fin n₁)))
    (hWh : Wh ∈ ParamFemSpace t (Matrix (Fin n₁) (Fin n₁) ℝ))
    (hbh : bh ∈ ParamFemSpace t (EuclideanSpace ℝ (Fin n₁)))
    (hWhat : What ∈ ParamFemSpace t (Matrix (Fin n₁) (Fin n₁) ℝ))
    (hbhat : bhat ∈ ParamFemSpace t (EuclideanSpace ℝ (Fin n₁)))
    (hinit : ∀ s, x s (tFirst t) = xh s (tFirst t))
    (hopt_true : IsFirstOrderOptimalTrue t Jtilde σVec x W b z)
    (hopt_fem : IsFirstOrderOptimalFem t Jtilde σVec xh Wh bh zh) :
    |Jtilde (fun s ↦ x s (tLast t)) - Jtilde (fun s ↦ xh s (tLast t))| ≤
      (∑ n : Fin (N + 1), errorIndicator t σVec xh Wh bh zh W What b bhat n) +
        |trapRemainder t Jtilde σVec x xh W Wh b bh z zh| := by
  have heq := theo_one ht hJ hσ hx hxh hz hzh hW hb hWh hbh hWhat hbhat hinit hopt_true hopt_fem
  rw [heq]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [errorIndicator_def]
  have h1 : |(1 / 2 : ℝ) * rhoW t σVec xh Wh bh zh W What n +
      (1 / 2 : ℝ) * rhoB t σVec xh Wh bh zh b bhat n| ≤
      (1 / 2 : ℝ) * (|rhoW t σVec xh Wh bh zh W What n| +
        |rhoB t σVec xh Wh bh zh b bhat n|) := by
    calc |(1 / 2 : ℝ) * rhoW t σVec xh Wh bh zh W What n +
          (1 / 2 : ℝ) * rhoB t σVec xh Wh bh zh b bhat n|
        ≤ |(1 / 2 : ℝ) * rhoW t σVec xh Wh bh zh W What n| +
          |(1 / 2 : ℝ) * rhoB t σVec xh Wh bh zh b bhat n| := abs_add_le _ _
      _ = (1 / 2 : ℝ) * (|rhoW t σVec xh Wh bh zh W What n| +
          |rhoB t σVec xh Wh bh zh b bhat n|) := by
        simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        ring
  refine h1.trans ?_
  have hw := abs_rhoW_le ht hσ (fun s ↦ (mem_stateSpace_iff.mp (hxh s)).continuousOn)
    (fun s ↦ (mem_stateSpace_iff.mp (hzh s)).continuousOn)
    (mem_paramFemSpace_iff.mp hWh).1 (mem_paramFemSpace_iff.mp hbh).1
    (mem_paramTrueSpace_iff.mp hW).1 (mem_paramFemSpace_iff.mp hWhat).1 n
  have hbb := abs_rhoB_le ht hσ (fun s ↦ (mem_stateSpace_iff.mp (hxh s)).continuousOn)
    (fun s ↦ (mem_stateSpace_iff.mp (hzh s)).continuousOn)
    (mem_paramFemSpace_iff.mp hWh).1 (mem_paramFemSpace_iff.mp hbh).1
    (mem_paramTrueSpace_iff.mp hb).1 (mem_paramFemSpace_iff.mp hbhat).1 n
  linarith

end CorollaryOne

/-! ### 4. Piecewise-Linear Interpolation Error Estimates (§5.1) -/

section InterpEstimate

/-- Vector-valued `P₁` interpolation error bound on `[c, d]` via Hahn-Banach dual lifting and
`FiniteElement.abs_sub_lineMap_le_of_iteratedDeriv_two`. -/
theorem norm_sub_lineMap_le_of_contDiffOn_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c d M : ℝ} (hcd : c < d) (hM : 0 ≤ M) {f : ℝ → E} (hfc : ContinuousOn f (Icc c d))
    (hf2 : ContDiffOn ℝ 2 f (Ioo c d))
    (hbdd : ∀ r ∈ Ioo c d, ‖iteratedDeriv 2 f r‖ ≤ M) {x : ℝ} (hx : x ∈ Icc c d) :
    ‖f x - AffineMap.lineMap (f c) (f d) ((x - c) / (d - c))‖ ≤ (d - c) ^ 2 / 8 * M := by
  let err : E := f x - AffineMap.lineMap (f c) (f d) ((x - c) / (d - c))
  obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector'' ℝ err
  let v : ℝ → ℝ := fun r ↦ φ (f r)
  have hvc : ContinuousOn v (Icc c d) := φ.continuous.comp_continuousOn hfc
  have hf_diff1 : DifferentiableOn ℝ f (Ioo c d) := hf2.differentiableOn (by simp)
  have hvd : DifferentiableOn ℝ v (Ioo c d) := φ.differentiable.comp_differentiableOn hf_diff1
  have hderiv_f_diff : DifferentiableOn ℝ (deriv f) (Ioo c d) := by
    have h1 := hf2.differentiableOn_iteratedDerivWithin
      (by norm_num : ((1 : ℕ) : WithTop ℕ∞) < 2) isOpen_Ioo.uniqueDiffOn
    refine h1.congr fun y hy ↦ ?_
    rw [← iteratedDeriv_one, iteratedDerivWithin_of_isOpen isOpen_Ioo hy]
  have heq_deriv : EqOn (deriv v) (fun y ↦ φ (deriv f y)) (Ioo c d) := by
    intro y hy
    have hfy : DifferentiableAt ℝ f y := (hf_diff1 y hy).differentiableAt (isOpen_Ioo.mem_nhds hy)
    have hvy : HasDerivAt v (φ (deriv f y)) y := φ.hasFDerivAt.comp_hasDerivAt y hfy.hasDerivAt
    exact hvy.deriv
  have hvd2 : DifferentiableOn ℝ (deriv v) (Ioo c d) :=
    (φ.differentiable.comp_differentiableOn hderiv_f_diff).congr heq_deriv
  have hvbdd : ∀ r ∈ Ioo c d, |iteratedDeriv 2 v r| ≤ M := by
    intro r hr
    have hr_nhds : Ioo c d ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr
    have hev : deriv v =ᶠ[𝓝 r] fun y ↦ φ (deriv f y) := eventually_of_mem hr_nhds heq_deriv
    have hdrv2 : deriv (deriv v) r = φ (deriv (deriv f) r) := by
      rw [hev.deriv_eq]
      have hdf : DifferentiableAt ℝ (deriv f) r := (hderiv_f_diff r hr).differentiableAt hr_nhds
      exact (φ.hasFDerivAt.comp_hasDerivAt r hdf.hasDerivAt).deriv
    have hiter_eq : iteratedDeriv 2 v r = φ (iteratedDeriv 2 f r) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
        iteratedDeriv_succ, iteratedDeriv_one, hdrv2]
    rw [hiter_eq, ← Real.norm_eq_abs]
    calc ‖φ (iteratedDeriv 2 f r)‖
        ≤ ‖φ‖ * ‖iteratedDeriv 2 f r‖ := φ.le_opNorm _
      _ ≤ 1 * M := mul_le_mul hφ_norm (hbdd r hr) (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hscal := FiniteElement.abs_sub_lineMap_le_of_iteratedDeriv_two hcd hM hvc hvd hvd2 hvbdd hx
  have hφ_err : φ err = v x - AffineMap.lineMap (v c) (v d) ((x - c) / (d - c)) := by
    simp only [err, v, AffineMap.lineMap_apply_module, map_sub, map_add, map_smul, smul_eq_mul]
  have hnorm : ‖err‖ = φ err := by simpa using hφ_val.symm
  change ‖err‖ ≤ (d - c) ^ 2 / 8 * M
  rw [hnorm, hφ_err]
  exact (le_abs_self _).trans hscal

/-- Nodal polygonal interpolant error on `I_n = (t_n, t_{n+1})` for `f ∈ ParamTrueSpace t E`
given any uniform bound `M ≥ 0` on `‖iteratedDeriv 2 f‖` over `I_n`. -/
theorem supNormOn_sub_polygonalInterp_le {N : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : f ∈ ParamTrueSpace t E) (n : Fin (N + 1)) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ r ∈ Ioo (t n.castSucc) (t n.succ), ‖iteratedDeriv 2 f r‖ ≤ M) :
    supNormOn (fun r ↦ f r - TauCeti.polygonalInterp t (fun j ↦ f (t j)) r)
      (Ioo (t n.castSucc) (t n.succ)) ≤ (stepSize t n) ^ 2 / 8 * M := by
  have hlt : t n.castSucc < t n.succ := ht n.castSucc_lt_succ
  have hfc : ContinuousOn f (Icc (t n.castSucc) (t n.succ)) :=
    (mem_paramTrueSpace_iff.mp hf).1.mono (Icc_step_subset_Icc_tFirst_tLast ht n)
  have hf2 : ContDiffOn ℝ 2 f (Ioo (t n.castSucc) (t n.succ)) :=
    (mem_paramTrueSpace_iff.mp hf).2 n
  have hne : (Ioo (t n.castSucc) (t n.succ)).Nonempty :=
    ⟨(t n.castSucc + t n.succ) / 2, by linarith, by linarith⟩
  refine supNormOn_le_of_forall_norm_le hne fun r hr ↦ ?_
  have hr_icc : r ∈ Icc (t n.castSucc) (t n.succ) := Ioo_subset_Icc_self hr
  have hpol : TauCeti.polygonalInterp t (fun j ↦ f (t j)) r =
      AffineMap.lineMap (f (t n.castSucc)) (f (t n.succ))
        ((r - t n.castSucc) / (t n.succ - t n.castSucc)) := by
    rw [TauCeti.polygonalInterp_eq_secantAffineMap ht _ n hr_icc, TauCeti.secantAffineMap_apply,
      AffineMap.lineMap_apply_module', div_eq_inv_mul, add_comm]
  rw [hpol, stepSize_def]
  exact norm_sub_lineMap_le_of_contDiffOn_two hlt hM hfc hf2 hbdd hr_icc

/-- Supremum-norm version of `supNormOn_sub_polygonalInterp_le` using
`supNormOn (iteratedDeriv 2 f) (Ioo (t n.castSucc) (t n.succ))` when `BddAbove`. -/
theorem supNormOn_sub_polygonalInterp_le_supNormOn {N : ℕ} {t : Fin (N + 2) → ℝ}
    (ht : StrictMono t) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : f ∈ ParamTrueSpace t E) (n : Fin (N + 1))
    (hbdd : BddAbove ((fun r ↦ ‖iteratedDeriv 2 f r‖) '' Ioo (t n.castSucc) (t n.succ))) :
    supNormOn (fun r ↦ f r - TauCeti.polygonalInterp t (fun j ↦ f (t j)) r)
      (Ioo (t n.castSucc) (t n.succ)) ≤
      (stepSize t n) ^ 2 / 8 *
        supNormOn (iteratedDeriv 2 f) (Ioo (t n.castSucc) (t n.succ)) := by
  have hlt : t n.castSucc < t n.succ := ht n.castSucc_lt_succ
  have hM : 0 ≤ supNormOn (iteratedDeriv 2 f) (Ioo (t n.castSucc) (t n.succ)) :=
    (norm_nonneg _).trans
      (le_csSup hbdd ⟨(t n.castSucc + t n.succ) / 2, ⟨by linarith, by linarith⟩, rfl⟩)
  exact supNormOn_sub_polygonalInterp_le ht hf n hM fun r hr ↦ norm_le_supNormOn_of_mem_Ioo hbdd hr

/-- **Interpolation estimate (`interp_est`, §5.1)**: for `W ∈ ParamTrueSpace` and
`b ∈ ParamTrueSpace`, there exist piecewise-linear interpolants `Wbar, bbar ∈ ParamFemSpace`
satisfying the quadratic `h_n^2 / 8` interpolation error bounds on every interval `I_n`. -/
theorem exists_paramFem_interp_bounds {N n₁ : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    {W : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ} {b : ℝ → EuclideanSpace ℝ (Fin n₁)}
    (hW : W ∈ ParamTrueSpace t (Matrix (Fin n₁) (Fin n₁) ℝ))
    (hb : b ∈ ParamTrueSpace t (EuclideanSpace ℝ (Fin n₁)))
    (hW_bdd : ∀ n : Fin (N + 1),
      BddAbove ((fun r ↦ ‖iteratedDeriv 2 W r‖) '' Ioo (t n.castSucc) (t n.succ)))
    (hb_bdd : ∀ n : Fin (N + 1),
      BddAbove ((fun r ↦ ‖iteratedDeriv 2 b r‖) '' Ioo (t n.castSucc) (t n.succ))) :
    ∃ Wbar ∈ ParamFemSpace t (Matrix (Fin n₁) (Fin n₁) ℝ),
      ∃ bbar ∈ ParamFemSpace t (EuclideanSpace ℝ (Fin n₁)),
        ∀ n : Fin (N + 1),
          supNormOn (fun r ↦ W r - Wbar r) (Ioo (t n.castSucc) (t n.succ)) ≤
            (stepSize t n) ^ 2 / 8 *
              supNormOn (iteratedDeriv 2 W) (Ioo (t n.castSucc) (t n.succ)) ∧
          supNormOn (fun r ↦ b r - bbar r) (Ioo (t n.castSucc) (t n.succ)) ≤
            (stepSize t n) ^ 2 / 8 *
              supNormOn (iteratedDeriv 2 b) (Ioo (t n.castSucc) (t n.succ)) :=
  ⟨TauCeti.polygonalInterp t (fun j ↦ W (t j)), polygonalInterp_mem_paramFemSpace ht _,
   TauCeti.polygonalInterp t (fun j ↦ b (t j)), polygonalInterp_mem_paramFemSpace ht _,
   fun n ↦ ⟨supNormOn_sub_polygonalInterp_le_supNormOn ht hW n (hW_bdd n),
     supNormOn_sub_polygonalInterp_le_supNormOn ht hb n (hb_bdd n)⟩⟩

/-- Combined Corollary 1 + §5.1 interpolation bound yielding an explicit `O(h_n^3)` interval-wise
a posteriori error estimate. -/
theorem cor_one_interp_est {N S n₁ : ℕ} {t : Fin (N + 2) → ℝ} (ht : StrictMono t)
    {Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ}
    {σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁)}
    (hJ : ContDiff ℝ 1 Jtilde) (hσ : ContDiff ℝ 1 σVec)
    {x xh z zh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁)}
    {W Wh : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {b bh : ℝ → EuclideanSpace ℝ (Fin n₁)}
    (hx : ∀ s, x s ∈ StateSpace t n₁) (hxh : ∀ s, xh s ∈ StateSpace t n₁)
    (hz : ∀ s, z s ∈ StateSpace t n₁) (hzh : ∀ s, zh s ∈ StateSpace t n₁)
    (hW : W ∈ ParamTrueSpace t (Matrix (Fin n₁) (Fin n₁) ℝ))
    (hb : b ∈ ParamTrueSpace t (EuclideanSpace ℝ (Fin n₁)))
    (hWh : Wh ∈ ParamFemSpace t (Matrix (Fin n₁) (Fin n₁) ℝ))
    (hbh : bh ∈ ParamFemSpace t (EuclideanSpace ℝ (Fin n₁)))
    (hinit : ∀ s, x s (tFirst t) = xh s (tFirst t))
    (hopt_true : IsFirstOrderOptimalTrue t Jtilde σVec x W b z)
    (hopt_fem : IsFirstOrderOptimalFem t Jtilde σVec xh Wh bh zh)
    (hW_bdd : ∀ n : Fin (N + 1),
      BddAbove ((fun r ↦ ‖iteratedDeriv 2 W r‖) '' Ioo (t n.castSucc) (t n.succ)))
    (hb_bdd : ∀ n : Fin (N + 1),
      BddAbove ((fun r ↦ ‖iteratedDeriv 2 b r‖) '' Ioo (t n.castSucc) (t n.succ))) :
    |Jtilde (fun s ↦ x s (tLast t)) - Jtilde (fun s ↦ xh s (tLast t))| ≤
      (∑ n : Fin (N + 1), ((stepSize t n) ^ 3 / 16) *
        (supNormOn (iteratedDeriv 2 W) (Ioo (t n.castSucc) (t n.succ)) *
          resNormW t σVec xh Wh bh zh n +
         supNormOn (iteratedDeriv 2 b) (Ioo (t n.castSucc) (t n.succ)) *
          resNormB t σVec xh Wh bh zh n)) +
        |trapRemainder t Jtilde σVec x xh W Wh b bh z zh| := by
  obtain ⟨Wbar, hWbar, bbar, hbbar, hbounds⟩ :=
    exists_paramFem_interp_bounds ht hW hb hW_bdd hb_bdd
  have hcor := cor_one ht hJ hσ hx hxh hz hzh hW hb hWh hbh hWbar hbbar hinit hopt_true hopt_fem
  refine hcor.trans (add_le_add (Finset.sum_le_sum fun n _ ↦ ?_) le_rfl)
  obtain ⟨hWn, hbn⟩ := hbounds n
  have hstep_nn : 0 ≤ stepSize t n := (stepSize_pos ht n).le
  have hRW_nn : 0 ≤ resNormW t σVec xh Wh bh zh n := by
    refine Finset.sum_nonneg fun s _ ↦ supNormOn_nonneg_of_continuousOn (ht n.castSucc_lt_succ) ?_
    exact (continuousOn_dSigmaDWTranspose hσ (mem_paramFemSpace_iff.mp hWh).1
      (mem_stateSpace_iff.mp (hxh s)).continuousOn (mem_paramFemSpace_iff.mp hbh).1
      (mem_stateSpace_iff.mp (hzh s)).continuousOn).mono (Icc_step_subset_Icc_tFirst_tLast ht n)
  have hRB_nn : 0 ≤ resNormB t σVec xh Wh bh zh n := by
    refine Finset.sum_nonneg fun s _ ↦ supNormOn_nonneg_of_continuousOn (ht n.castSucc_lt_succ) ?_
    exact (continuousOn_dSigmaDbTranspose hσ (mem_paramFemSpace_iff.mp hWh).1
      (mem_stateSpace_iff.mp (hxh s)).continuousOn (mem_paramFemSpace_iff.mp hbh).1
      (mem_stateSpace_iff.mp (hzh s)).continuousOn).mono (Icc_step_subset_Icc_tFirst_tLast ht n)
  have hωW : omegaW t W Wbar n ≤
      (stepSize t n) ^ 3 / 8 * supNormOn (iteratedDeriv 2 W) (Ioo (t n.castSucc) (t n.succ)) := by
    rw [omegaW_def]
    calc stepSize t n * supNormOn (fun r ↦ W r - Wbar r) (Ioo (t n.castSucc) (t n.succ))
        ≤ stepSize t n * ((stepSize t n) ^ 2 / 8 *
            supNormOn (iteratedDeriv 2 W) (Ioo (t n.castSucc) (t n.succ))) :=
          mul_le_mul_of_nonneg_left hWn hstep_nn
      _ = (stepSize t n) ^ 3 / 8 *
            supNormOn (iteratedDeriv 2 W) (Ioo (t n.castSucc) (t n.succ)) := by ring
  have hωB : omegaB t b bbar n ≤
      (stepSize t n) ^ 3 / 8 * supNormOn (iteratedDeriv 2 b) (Ioo (t n.castSucc) (t n.succ)) := by
    rw [omegaB_def]
    calc stepSize t n * supNormOn (fun r ↦ b r - bbar r) (Ioo (t n.castSucc) (t n.succ))
        ≤ stepSize t n * ((stepSize t n) ^ 2 / 8 *
            supNormOn (iteratedDeriv 2 b) (Ioo (t n.castSucc) (t n.succ))) :=
          mul_le_mul_of_nonneg_left hbn hstep_nn
      _ = (stepSize t n) ^ 3 / 8 *
            supNormOn (iteratedDeriv 2 b) (Ioo (t n.castSucc) (t n.succ)) := by ring
  rw [errorIndicator_def]
  have htermW := mul_le_mul_of_nonneg_right hωW hRW_nn
  have htermB := mul_le_mul_of_nonneg_right hωB hRB_nn
  linarith

end InterpEstimate

end Papers.arxiv_2607_07637

end

end
