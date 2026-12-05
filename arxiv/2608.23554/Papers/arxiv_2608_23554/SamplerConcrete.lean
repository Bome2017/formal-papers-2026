module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Dmitriev, Zhihan Huang, Yuting Wei,
   "Provably adaptive sampling with uniform and remasking discrete diffusion models",
   arXiv:2608.23554 (v1), https://arxiv.org/abs/2608.23554. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23554.KLDissipation
public import Papers.arxiv_2608_23554.SamplerFlow
public import Papers.arxiv_2608_23554.CTMCFlow

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Concrete Samplers and Flow Equivalence (Proposition 1)

This module bridges the abstract CTMC KL dissipation and flow machinery of `KLDissipation.lean`,
`SamplerFlow.lean`, and `CTMCFlow.lean` to the concrete uniform and remasking discrete diffusion
processes of `arXiv:2608.23554v1` directly under standard Lean axioms:

1. **Rate-matrix Lemma 1 and reverse-process marginal bridges**:
   `prop_cond_exp_rate`, `trueReverseGen`, `reverseProcess_markovFlow_eq_forwardMarginal`, and
   `hasDerivAt_twoTimeJoint_reverse`.
2. **Concrete uniform and remasking sampling kernels and CTMC flow equivalence (Proposition 1)**:
   `clampedReverseGen`, `ctmcMultiStepFlow`, `uniformSamplerKernel`, `remaskSamplerKernel`,
   `samplerParallelKernel_eq_markovFlow_{uniform,remask}`,
   `samplerStepDist_eq_markovFlow_{uniform,remask}`, and
   `samplerMultiStepDist_eq_markovFlow_{uniform,remask}`.

## Main declarations

- `Papers.arxiv_2608_23554.prop_cond_exp_rate`,
  `Papers.arxiv_2608_23554.reverseProcess_markovFlow_eq_forwardMarginal`,
  `Papers.arxiv_2608_23554.hasDerivAt_twoTimeJoint_reverse`.
- `Papers.arxiv_2608_23554.uniformSamplerKernel`,
  `Papers.arxiv_2608_23554.remaskSamplerKernel`,
  `Papers.arxiv_2608_23554.samplerStepDist_eq_markovFlow_uniform`,
  `Papers.arxiv_2608_23554.samplerStepDist_eq_markovFlow_remask`,
  `Papers.arxiv_2608_23554.samplerMultiStepDist_eq_ctmcMultiStepFlow_uniform`,
  `Papers.arxiv_2608_23554.samplerMultiStepDist_eq_markovFlow_uniform`,
  `Papers.arxiv_2608_23554.samplerMultiStepDist_eq_ctmcMultiStepFlow_remask`,
  `Papers.arxiv_2608_23554.samplerMultiStepDist_eq_markovFlow_remask`.

## Source correspondence

- `setting.tex`:
  - Line 62: `reverseProcess_markovFlow_eq_forwardMarginal`.
  - Lines 176–246: `uniformSamplerKernel`,
    `remaskSamplerKernel`, `samplerParallelKernel_eq_markovFlow_{uniform,remask}`,
    `samplerStepDist_eq_markovFlow_{uniform,remask}`,
    `samplerMultiStepDist_eq_markovFlow_{uniform,remask}`.
  - Lines 265–273: `prop_cond_exp_rate`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Real
open scoped BigOperators Matrix

namespace Papers.arxiv_2608_23554

/-! ### 1. Rate-Matrix Lemma 1 and Reverse-Process Marginal Bridges -/

section ReverseProcessBridges

variable {V : Type*} {d : ℕ}

private lemma continuousOn_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (S : Set α)
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    simp_rw [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma productRateMatrix_row_sum [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) (x : Fin d → V) :
    ∑ y : Fin d → V, productRateMatrix d qtok x y = 0 := by
  rw [← add_sum_erase univ _ (mem_univ x), productRateMatrix_diag]
  have hsum := sum_ne_productRateMatrix_mul qtok x (fun _ ↦ 1)
  simp only [mul_one] at hsum
  linarith

private lemma absolutelyContinuousOnInterval_of_hasDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f f' : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hderiv : ∀ s ∈ Set.Icc a b, HasDerivAt f (f' s) s)
    (hf'_cont : ContinuousOn f' (Set.Icc a b)) :
    AbsolutelyContinuousOnInterval f a b := by
  have hint : IntegrableOn f' (Set.Icc a b) := hf'_cont.integrableOn_Icc
  refine ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab hint).mpr fun t ht ↦ ?_).1
  have hint_t : IntervalIntegrable f' MeasureTheory.volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    exact (hf'_cont.mono (Set.Icc_subset_Icc_right ht.2)).integrableOn_Icc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hderiv s (Set.Icc_subset_Icc_right ht.2 (Set.uIcc_of_le ht.1 ▸ hs))) hint_t
  rw [hftc, add_sub_cancel]

/-- **Lemma 1 (`\label{prop:cond-exp}`, `setting.tex`, lines 265–273), rate-matrix form**:
for any $a \neq b$, the conditional expectation of the true reverse transition rate
$\overleftarrow{Q}_t(X_t, X_t \odot_i b)$ given $X_t^i = a$ and $X_\ell^{-i} = x_\ell^{-i}$ equals
$\mathrm{reverseCoordRateMatrix}(\mathrm{coordRateMatrix}(\mathcal{Q}),
\mathrm{twoTimeLooCondProb}(\dots))(a, b)$. -/
theorem prop_cond_exp_rate [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) (q0 : (Fin d → V) → ℝ) {Pt PΔ : Fin d → Matrix V V ℝ}
    (i : Fin d) (hPt : ∀ c, ∑ b : V, Pt i c b = 1) (hPΔ : ∀ c, ∑ b : V, PΔ i c b = 1)
    (xEllMinus : {j : Fin d // j ≠ i} → V) {a b : V} (hab : a ≠ b)
    (hqt_ne : ∀ xMinus : {j : Fin d // j ≠ i} → V,
      forwardMarginal q0 Pt (insertCoord i xMinus a) ≠ 0)
    (hjoint_ne : twoTimeLooJoint q0 Pt PΔ i xEllMinus a ≠ 0)
    (hmarg_ne : looMarginal (forwardMarginal q0 (fun j ↦ Pt j * PΔ j)) i xEllMinus ≠ 0) :
    (∑ xMinus : {j : Fin d // j ≠ i} → V,
      (forwardMarginal q0 Pt (insertCoord i xMinus a) *
        ∏ j : {j : Fin d // j ≠ i}, PΔ j.1 (xMinus j) (xEllMinus j)) *
      reverseRateMatrix (productRateMatrix d qtok) (concreteScore (forwardMarginal q0 Pt))
        (insertCoord i xMinus a) (insertCoord i xMinus b)) /
    (∑ xMinus : {j : Fin d // j ≠ i} → V,
      forwardMarginal q0 Pt (insertCoord i xMinus a) *
        ∏ j : {j : Fin d // j ≠ i}, PΔ j.1 (xMinus j) (xEllMinus j)) =
      reverseCoordRateMatrix (coordRateMatrix qtok)
        (twoTimeLooCondProb q0 Pt PΔ i xEllMinus) a b := by
  have hrev_eq : ∀ xMinus : {j : Fin d // j ≠ i} → V,
      (forwardMarginal q0 Pt (insertCoord i xMinus a) *
        ∏ j : {j : Fin d // j ≠ i}, PΔ j.1 (xMinus j) (xEllMinus j)) *
      reverseRateMatrix (productRateMatrix d qtok) (concreteScore (forwardMarginal q0 Pt))
        (insertCoord i xMinus a) (insertCoord i xMinus b) =
      qtok b a *
        ((forwardMarginal q0 Pt (insertCoord i xMinus a) *
          ∏ j : {j : Fin d // j ≠ i}, PΔ j.1 (xMinus j) (xEllMinus j)) *
        concreteScore (forwardMarginal q0 Pt)
          (updateCoord (insertCoord i xMinus a) i b) (insertCoord i xMinus a)) := by
    intro xMinus
    have hne : insertCoord i xMinus a ≠ insertCoord i xMinus b := fun h ↦
      hab (by simpa using congrFun h i)
    rw [reverseRateMatrix_offDiag _ _ hne, updateCoord_insertCoord]
    have hq_eq : productRateMatrix d qtok (insertCoord i xMinus b) (insertCoord i xMinus a) =
        qtok b a := by
      have hupd : insertCoord i xMinus a = updateCoord (insertCoord i xMinus b) i a :=
        (updateCoord_insertCoord i xMinus b a).symm
      rw [hupd, productRateMatrix_updateCoord d qtok _ i (by simp [hab])]
      simp
    rw [hq_eq]; ring
  simp_rw [hrev_eq, ← mul_sum, mul_div_assoc]
  rw [prop_cond_exp_div q0 i hPt hPΔ xEllMinus a b hqt_ne hjoint_ne hmarg_ne,
    reverseCoordRateMatrix_offDiag _ _ hab, coordRateMatrix_offDiag _ hab.symm,
    bayesOptCoordScore_def]

private lemma sum_mul_reverseRateMatrix_concreteScore [Fintype V] [DecidableEq V]
    (Q : Matrix (Fin d → V) (Fin d → V) ℝ) (q : (Fin d → V) → ℝ)
    (hq : ∀ y, q y ≠ 0) (x : Fin d → V) :
    (∑ y : Fin d → V, q y * reverseRateMatrix Q (concreteScore q) y x) =
      (-∑ y : Fin d → V, q y * Q y x) + q x * ∑ y : Fin d → V, Q x y := by
  rw [← add_sum_erase univ _ (mem_univ x), reverseRateMatrix_diag]
  have hdiag : q x * (-∑ z ∈ univ.erase x, Q z x * concreteScore q z x) =
      -∑ z ∈ univ.erase x, q z * Q z x := by
    rw [mul_neg, mul_sum]; congr 1; refine sum_congr rfl fun z _ ↦ ?_
    rw [concreteScore_def]; field_simp [hq x]
  have hoff : (∑ y ∈ univ.erase x, q y * reverseRateMatrix Q (concreteScore q) y x) =
      ∑ y ∈ univ.erase x, q x * Q x y := by
    refine sum_congr rfl fun y hy ↦ ?_
    rw [reverseRateMatrix_offDiag _ _ (ne_of_mem_erase hy), concreteScore_def]
    field_simp [hq y]
  rw [hdiag, hoff, ← mul_sum, ← add_sum_erase univ (fun y ↦ q y * Q y x) (mem_univ x),
    ← add_sum_erase univ (fun y ↦ Q x y) (mem_univ x)]
  ring

/-- Time-clamped unconditional true reverse generator on $[0, \infty)$ corresponding to
forward time $\max(u, T - \max(0, s)) \in [u, T]$ (`setting.tex`, line 60). -/
@[expose] def trueReverseGen [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) (q0 : (Fin d → V) → ℝ) (u T s : ℝ) :
    Matrix (Fin d → V) (Fin d → V) ℝ :=
  let t := max u (T - max 0 s)
  let qt := forwardMarginal q0 (fun _ : Fin d ↦ NormedSpace.exp (t • coordRateMatrix qtok))
  reverseRateMatrix (productRateMatrix d qtok) (concreteScore qt)

/-- Definitional unfolding of `trueReverseGen`. -/
lemma trueReverseGen_def [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) (q0 : (Fin d → V) → ℝ) (u T s : ℝ) :
    trueReverseGen qtok q0 u T s =
      reverseRateMatrix (productRateMatrix d qtok)
        (concreteScore (forwardMarginal q0
          (fun _ : Fin d ↦ NormedSpace.exp (max u (T - max 0 s) • coordRateMatrix qtok)))) := rfl

@[simp, grind =]
lemma trueReverseGen_apply [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) (q0 : (Fin d → V) → ℝ) (u T s : ℝ) (x y : Fin d → V) :
    trueReverseGen qtok q0 u T s x y =
      reverseRateMatrix (productRateMatrix d qtok)
        (concreteScore (forwardMarginal q0
          (fun _ : Fin d ↦ NormedSpace.exp (max u (T - max 0 s) • coordRateMatrix qtok))))
        x y := rfl

private lemma continuousOn_forwardMarginal_exp [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) (q0 : (Fin d → V) → ℝ) (x : Fin d → V) :
    Continuous (fun r : ℝ ↦
      forwardMarginal q0 (fun _ : Fin d ↦ NormedSpace.exp (r • coordRateMatrix qtok)) x) := by
  simp_rw [forwardMarginal_def, productTransition_apply]
  refine continuous_finsetSum _ fun x0 _ ↦ continuous_const.mul ?_
  refine continuous_finsetProd _ fun i _ ↦ ?_
  open scoped Matrix.Norms.Operator in
  exact (continuous_apply_apply (x0 i) (x i)).comp (Matrix.continuous_exp_smul _)

private lemma isLocallyIntegrableGenerator_of_continuous_pos_score [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) (hqtok : ∀ a b : V, a ≠ b → 0 ≤ qtok a b)
    (tmap : ℝ → ℝ) (htmap_cont : Continuous tmap) {u ℓ : ℝ} (huℓ : u ≤ ℓ)
    (htmap_mem : ∀ s : ℝ, tmap s ∈ Set.Icc u ℓ)
    (sFun : ℝ → (Fin d → V) → (Fin d → V) → ℝ)
    (hs_cont : ∀ x y : Fin d → V, ContinuousOn (fun r ↦ sFun r x y) (Set.Icc u ℓ))
    (hs_nn : ∀ r ∈ Set.Icc u ℓ, ∀ x y : Fin d → V, x ≠ y → 0 ≤ sFun r y x) :
    Matrix.IsLocallyIntegrableGenerator
      (fun s : ℝ ↦ reverseRateMatrix (productRateMatrix d qtok) (sFun (tmap s))) := by
  let _ := huℓ
  let Q := productRateMatrix d qtok
  have hQ_off : ∀ x y : Fin d → V, x ≠ y → 0 ≤ Q x y :=
    (isRateMatrix_productRateMatrix d hqtok).1
  have hcont_r : ContinuousOn (fun r : ℝ ↦ reverseRateMatrix Q (sFun r)) (Set.Icc u ℓ) := by
    open scoped Matrix.Norms.Elementwise in
    refine continuousOn_pi.mpr fun x ↦ continuousOn_pi.mpr fun y ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp_rw [reverseRateMatrix_diag]
      exact (continuousOn_sum_finset _ _ _ fun z _ ↦ continuousOn_const.mul (hs_cont z x)).neg
    · simp_rw [reverseRateMatrix_offDiag _ _ hxy]
      exact continuousOn_const.mul (hs_cont y x)
  have hmeas : Measurable (fun s : ℝ ↦ reverseRateMatrix Q (sFun (tmap s))) := by
    open scoped Matrix.Norms.Elementwise in
    exact (continuousOn_univ.mp (hcont_r.comp htmap_cont.continuousOn
      fun r _ ↦ htmap_mem r)).measurable
  have hgen : ∀ s : ℝ, 0 ≤ s → (reverseRateMatrix Q (sFun (tmap s))).IsMarkovGenerator := by
    intro s _
    refine ⟨Matrix.isMetzler_iff.mpr fun x y hxy ↦ ?_, fun x ↦ ?_⟩
    · rw [reverseRateMatrix_offDiag _ _ hxy]
      exact mul_nonneg (hQ_off y x hxy.symm) (hs_nn (tmap s) (htmap_mem s) x y hxy)
    · rw [← add_sum_erase univ _ (mem_univ x), reverseRateMatrix_diag]
      have hoff : (∑ y ∈ univ.erase x, reverseRateMatrix Q (sFun (tmap s)) x y) =
          ∑ y ∈ univ.erase x, Q y x * sFun (tmap s) y x :=
        sum_congr rfl fun y hy ↦ reverseRateMatrix_offDiag _ _ (ne_of_mem_erase hy).symm
      linarith
  have htot_cont : ContinuousOn (fun r : ℝ ↦ Matrix.totalOffDiagRate (reverseRateMatrix Q (sFun r)))
      (Set.Icc u ℓ) :=
    continuousOn_sum_finset _ _ _ fun x _ ↦ continuousOn_sum_finset _ _ _ fun y hy ↦ by
      have hxy : x ≠ y := (ne_of_mem_erase hy).symm
      simp_rw [reverseRateMatrix_offDiag _ _ hxy]
      change ContinuousOn (fun r ↦ productRateMatrix d qtok y x * sFun r y x) (Set.Icc u ℓ)
      exact continuousOn_const.mul (hs_cont y x)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn htot_cont
  refine Matrix.isLocallyIntegrableGenerator_of_bounded hmeas hgen (C := C) fun s _ ↦ ?_
  exact (le_abs_self _).trans (hC (tmap s) (htmap_mem s))

/-- Local integrability of `trueReverseGen`. -/
theorem isLocallyIntegrableGenerator_trueReverseGen [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) (hqtok : ∀ a b : V, a ≠ b → 0 ≤ qtok a b)
    (q0 : (Fin d → V) → ℝ) {u T : ℝ} (huT : u ≤ T)
    (hq_pos : ∀ r ∈ Set.Icc u T, ∀ x : Fin d → V,
      0 < forwardMarginal q0 (fun _ : Fin d ↦ NormedSpace.exp (r • coordRateMatrix qtok)) x) :
    Matrix.IsLocallyIntegrableGenerator (trueReverseGen qtok q0 u T) := by
  have htmap_cont : Continuous (fun s : ℝ ↦ max u (T - max 0 s)) :=
    continuous_const.max (continuous_const.sub (continuous_const.max continuous_id))
  have htmap_mem : ∀ s : ℝ, max u (T - max 0 s) ∈ Set.Icc u T := fun s ↦
    ⟨le_max_left _ _, max_le huT (sub_le_self T (le_max_left 0 s))⟩
  have hs_cont : ∀ x y : Fin d → V, ContinuousOn (fun r ↦ concreteScore (forwardMarginal q0
      (fun _ : Fin d ↦ NormedSpace.exp (r • coordRateMatrix qtok))) x y) (Set.Icc u T) :=
    fun x y ↦ ContinuousOn.div
      ((continuousOn_forwardMarginal_exp qtok q0 x).continuousOn)
      ((continuousOn_forwardMarginal_exp qtok q0 y).continuousOn)
      (fun r hr ↦ (hq_pos r hr y).ne')
  have hs_nn : ∀ r ∈ Set.Icc u T, ∀ x y : Fin d → V, x ≠ y →
      0 ≤ concreteScore (forwardMarginal q0
        (fun _ : Fin d ↦ NormedSpace.exp (r • coordRateMatrix qtok))) y x :=
    fun r hr x y _ ↦ div_nonneg (hq_pos r hr y).le (hq_pos r hr x).le
  rw [show trueReverseGen qtok q0 u T = _ from funext (trueReverseGen_def qtok q0 u T)]
  exact isLocallyIntegrableGenerator_of_continuous_pos_score
    qtok hqtok _ htmap_cont huT htmap_mem _ hs_cont hs_nn

/-- **Reverse-process marginal identity (`setting.tex`, line 62)**:
evolving $q_T$ along $s \in [0, T - u]$ under the time-reversed generator `trueReverseGen`
recovers the forward marginal $q_{T - s}$ identically. -/
theorem reverseProcess_markovFlow_eq_forwardMarginal [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) (hqtok : ∀ a b : V, a ≠ b → 0 ≤ qtok a b)
    (q0 : (Fin d → V) → ℝ) {u T : ℝ} (huT : u ≤ T)
    (hq_pos : ∀ r ∈ Set.Icc u T, ∀ x : Fin d → V,
      0 < forwardMarginal q0 (fun _ : Fin d ↦ NormedSpace.exp (r • coordRateMatrix qtok)) x)
    {s : ℝ} (hs : s ∈ Set.Icc 0 (T - u)) (x : Fin d → V) :
    let q : ℝ → (Fin d → V) → ℝ := fun r ↦
      forwardMarginal q0 (fun _ : Fin d ↦ NormedSpace.exp (r • coordRateMatrix qtok))
    Matrix.markovFlow (trueReverseGen qtok q0 u T) (WithLp.toLp 2 (q T)) s x = q (T - s) x := by
  intro q
  have hΔ : 0 ≤ T - u := sub_nonneg.mpr huT
  have hgen := isLocallyIntegrableGenerator_trueReverseGen qtok hqtok q0 huT hq_pos
  let η : ℝ → EuclideanSpace ℝ (Fin d → V) := fun r ↦ WithLp.toLp 2 (q (T - r))
  let η' : ℝ → EuclideanSpace ℝ (Fin d → V) := fun r ↦
    WithLp.toLp 2 (fun z ↦ ∑ y : Fin d → V, η r y * trueReverseGen qtok q0 u T r y z)
  have hderiv : ∀ r ∈ Set.Icc 0 (T - u), HasDerivAt η (η' r) r := by
    intro r hr
    have hr_mem : T - r ∈ Set.Icc u T := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hclamp : max u (T - max 0 r) = T - r := by
      rw [max_eq_right hr.1, max_eq_right hr_mem.1]
    have hcoord : ∀ z : Fin d → V, HasDerivAt (fun τ ↦ q (T - τ) z) (η' r z) r := by
      intro z
      have hsub : HasDerivAt (fun τ : ℝ ↦ T - τ) (-1) r := by
        simpa using (hasDerivAt_id r).const_sub T
      have hfm := (hasDerivAt_forwardMarginal (fun _ : Fin d ↦ coordRateMatrix qtok) q0 (T - r)
        z).comp r hsub
      rw [indepRateMatrix_const] at hfm
      refine hfm.congr_deriv ?_
      dsimp only [η', η]
      simp_rw [trueReverseGen_apply, hclamp]
      have hsum := sum_mul_reverseRateMatrix_concreteScore (productRateMatrix d qtok)
        (q (T - r)) (fun y ↦ (hq_pos (T - r) hr_mem y).ne') z
      rw [productRateMatrix_row_sum, mul_zero, add_zero] at hsum
      rw [hsum]; dsimp only [q]; ring
    exact (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin d → V ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_pi.mpr hcoord)
  have hcont_η : Continuous η :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun z ↦
      (continuousOn_forwardMarginal_exp qtok q0 z).comp (continuous_const.sub continuous_id))
  have hcont_η' : ContinuousOn η' (Set.Icc 0 (T - u)) := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun z ↦ ?_)
    refine continuousOn_sum_finset _ _ _ fun y _ ↦ ?_
    refine ((PiLp.continuous_apply 2 _ y).comp hcont_η).continuousOn.mul ?_
    have hclamp_cont : Continuous (fun r : ℝ ↦ max u (T - max 0 r)) :=
      continuous_const.max (continuous_const.sub (continuous_const.max continuous_id))
    have hclamp_mem : ∀ r ∈ Set.Icc 0 (T - u), max u (T - max 0 r) ∈ Set.Icc u T := fun r _ ↦
      ⟨le_max_left _ _, max_le huT (sub_le_self T (le_max_left 0 r))⟩
    by_cases hyz : y = z
    · subst hyz
      simp_rw [trueReverseGen_apply, reverseRateMatrix_diag]
      refine (continuousOn_sum_finset _ _ _ fun w _ ↦ continuousOn_const.mul ?_).neg
      exact ContinuousOn.div
        ((continuousOn_forwardMarginal_exp qtok q0 w).comp hclamp_cont).continuousOn
        ((continuousOn_forwardMarginal_exp qtok q0 y).comp hclamp_cont).continuousOn
        (fun r hr ↦ (hq_pos _ (hclamp_mem r hr) y).ne')
    · simp_rw [trueReverseGen_apply, reverseRateMatrix_offDiag _ _ hyz]
      refine continuousOn_const.mul (ContinuousOn.div
        ((continuousOn_forwardMarginal_exp qtok q0 z).comp hclamp_cont).continuousOn
        ((continuousOn_forwardMarginal_exp qtok q0 y).comp hclamp_cont).continuousOn
        (fun r hr ↦ (hq_pos _ (hclamp_mem r hr) y).ne'))
  have hac := absolutelyContinuousOnInterval_of_hasDerivAt hΔ hderiv hcont_η'
  have hη0 : η 0 = WithLp.toLp 2 (q T) := by ext z; simp [η]
  have heq := Matrix.eqOn_markovFlow_of_ac hgen hΔ hac hη0
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr; exact hderiv r hr)
  exact (congrFun (congrArg WithLp.ofLp (heq hs)) x).symm

/-- **Bridge derivative lemma for `twoTimeJoint`**:
for $P_r = \exp(r \, \mathrm{coordRateMatrix}(\mathcal{Q}))$ and $q_t = q_0 P_t$, whenever
$q_{\ell - s}(y) \neq 0$ for all $y$, the two-time joint function
$r \mapsto \mathrm{twoTimeJoint}(q_{\ell - r}, P_r)(x, x_\ell)$ has derivative at $s$ equal to
$\sum_y \mathrm{twoTimeJoint}(q_{\ell - s}, P_s)(y, x_\ell) \,
\mathrm{reverseRateMatrix}(\mathrm{productRateMatrix}\, d\, \mathcal{Q},
\mathrm{concreteScore}(q_{\ell - s}))(y, x)$. -/
theorem hasDerivAt_twoTimeJoint_reverse [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) (q0 : (Fin d → V) → ℝ) (ℓ s : ℝ) (x xEll : Fin d → V)
    (hq_ne : ∀ y : Fin d → V,
      forwardMarginal q0 (fun _ : Fin d ↦ NormedSpace.exp ((ℓ - s) • coordRateMatrix qtok)) y ≠ 0) :
    let P : ℝ → Matrix V V ℝ := fun r ↦ NormedSpace.exp (r • coordRateMatrix qtok)
    let q : ℝ → (Fin d → V) → ℝ := fun r ↦ forwardMarginal q0 (fun _ ↦ P r)
    HasDerivAt (fun r ↦ twoTimeJoint (q (ℓ - r)) (fun _ ↦ P r) x xEll)
      (∑ y : Fin d → V, twoTimeJoint (q (ℓ - s)) (fun _ ↦ P s) y xEll *
        reverseRateMatrix (productRateMatrix d qtok) (concreteScore (q (ℓ - s))) y x) s := by
  intro P q
  let Q := productRateMatrix d qtok
  have hsub : HasDerivAt (fun r : ℝ ↦ ℓ - r) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub ℓ
  have hq_d : HasDerivAt (fun r ↦ q (ℓ - r) x) (-∑ y : Fin d → V, q (ℓ - s) y * Q y x) s := by
    have h := (hasDerivAt_forwardMarginal (fun _ : Fin d ↦ coordRateMatrix qtok) q0 (ℓ - s)
      x).comp s hsub
    rw [indepRateMatrix_const] at h
    exact h.congr_deriv (by simp [q, P, Q])
  have hP_eq : ∀ r : ℝ, productTransition (fun _ : Fin d ↦ P r) = NormedSpace.exp (r • Q) :=
    fun r ↦ by dsimp only [P, Q]; rw [← indepRateMatrix_const, productTransition_exp_eq_exp]
  have hP_d : HasDerivAt (fun r ↦ productTransition (fun _ : Fin d ↦ P r) x xEll)
      (∑ y : Fin d → V, Q x y * productTransition (fun _ : Fin d ↦ P s) y xEll) s := by
    have h := hasDerivAt_exp_smul_left_apply Q s x xEll
    refine (h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ by rw [hP_eq r])).congr_deriv ?_
    rw [Matrix.mul_apply]; refine sum_congr rfl fun y _ ↦ ?_; rw [hP_eq s]
  have hprod := hq_d.mul hP_d
  refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
    simp [twoTimeJoint_def])).congr_deriv ?_
  symm
  rw [← add_sum_erase univ _ (mem_univ x), reverseRateMatrix_diag]
  have hq_ne' : ∀ y : Fin d → V, q (ℓ - s) y ≠ 0 := hq_ne
  have hdiag : twoTimeJoint (q (ℓ - s)) (fun _ ↦ P s) x xEll *
      (-∑ z ∈ univ.erase x, Q z x * concreteScore (q (ℓ - s)) z x) =
      (-∑ z ∈ univ.erase x, q (ℓ - s) z * Q z x) * productTransition (fun _ ↦ P s) x xEll := by
    rw [twoTimeJoint_def, mul_neg, mul_sum, neg_mul, sum_mul]
    congr 1; refine sum_congr rfl fun z _ ↦ ?_
    rw [concreteScore_def]; field_simp [hq_ne' x]
  have hoff : (∑ y ∈ univ.erase x, twoTimeJoint (q (ℓ - s)) (fun _ ↦ P s) y xEll *
      reverseRateMatrix Q (concreteScore (q (ℓ - s))) y x) =
      q (ℓ - s) x * ∑ y ∈ univ.erase x, Q x y * productTransition (fun _ ↦ P s) y xEll := by
    rw [mul_sum]; refine sum_congr rfl fun y hy ↦ ?_
    rw [twoTimeJoint_def, reverseRateMatrix_offDiag _ _ (ne_of_mem_erase hy), concreteScore_def]
    field_simp [hq_ne' y]
  rw [hdiag, hoff, ← add_sum_erase univ (fun y ↦ q (ℓ - s) y * Q y x) (mem_univ x),
    ← add_sum_erase univ (fun y ↦ Q x y * productTransition (fun _ ↦ P s) y xEll) (mem_univ x)]
  ring

end ReverseProcessBridges

/-! ### 2. Concrete Samplers and Markov Flow Equivalence (Proposition 1) -/

section ConcreteSamplers

variable {V : Type*} {d : ℕ}

/-- Time-clamped approximate reverse generator on $[0, \infty)$ for step $[u, \ell]$ conditioned
on $x_\ell$: evaluates the denoiser score at $\max(u, \ell - \max(0, s)) \in [u, \ell]$. -/
@[expose] def clampedReverseGen [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → V) → V → ℝ)
    (u ℓ : ℝ) (xEll : Fin d → V) (s : ℝ) : Matrix (Fin d → V) (Fin d → V) ℝ :=
  let t := max u (ℓ - max 0 s)
  reverseRateMatrix (productRateMatrix d qtok)
    (estScore (fun i _ b ↦
      ∑ c : V, p0Hat i (eraseCoord xEll i) c * NormedSpace.exp (t • coordRateMatrix qtok) c b))

/-- Definitional unfolding of `clampedReverseGen`. -/
lemma clampedReverseGen_def [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → V) → V → ℝ)
    (u ℓ : ℝ) (xEll : Fin d → V) (s : ℝ) :
    clampedReverseGen qtok p0Hat u ℓ xEll s =
      reverseRateMatrix (productRateMatrix d qtok)
        (estScore (fun i _ b ↦ ∑ c : V, p0Hat i (eraseCoord xEll i) c *
          NormedSpace.exp (max u (ℓ - max 0 s) • coordRateMatrix qtok) c b)) := rfl

@[simp, grind =]
lemma clampedReverseGen_apply [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → V) → V → ℝ)
    (u ℓ : ℝ) (xEll : Fin d → V) (s : ℝ) (x y : Fin d → V) :
    clampedReverseGen qtok p0Hat u ℓ xEll s x y =
      reverseRateMatrix (productRateMatrix d qtok)
        (estScore (fun i _ b ↦ ∑ c : V, p0Hat i (eraseCoord xEll i) c *
          NormedSpace.exp (max u (ℓ - max 0 s) • coordRateMatrix qtok) c b)) x y := rfl

theorem isLocallyIntegrableGenerator_clampedReverseGen [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) (hqtok : ∀ a b : V, a ≠ b → 0 ≤ qtok a b)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → V) → V → ℝ)
    {u ℓ : ℝ} (huℓ : u ≤ ℓ) (xEll : Fin d → V)
    (hpHat_pos : ∀ r ∈ Set.Icc u ℓ, ∀ (i : Fin d) (b : V),
      0 < ∑ c : V, p0Hat i (eraseCoord xEll i) c *
        NormedSpace.exp (r • coordRateMatrix qtok) c b) :
    Matrix.IsLocallyIntegrableGenerator (clampedReverseGen qtok p0Hat u ℓ xEll) := by
  let pHat : ℝ → (i : Fin d) → V → ℝ := fun r i b ↦
    ∑ c : V, p0Hat i (eraseCoord xEll i) c * NormedSpace.exp (r • coordRateMatrix qtok) c b
  let sFun : ℝ → (Fin d → V) → (Fin d → V) → ℝ := fun r y x ↦
    estScore (fun i _ ↦ pHat r i) y x
  have hpHat_cont : ∀ i b, Continuous (fun r : ℝ ↦ pHat r i b) := fun i b ↦
    continuous_finsetSum _ fun c _ ↦ continuous_const.mul (by
      open scoped Matrix.Norms.Operator in
      exact (continuous_apply_apply c b).comp (Matrix.continuous_exp_smul _))
  have hs_cont : ∀ y x : Fin d → V, ContinuousOn (fun r ↦ sFun r y x) (Set.Icc u ℓ) := by
    intro y x; dsimp only [sFun]
    by_cases hyx : y = x
    · subst hyx; simp_rw [estScore_self]; exact continuousOn_const
    · simp_rw [estScore_def, ite_eq_right hyx]
      refine continuousOn_sum_finset _ _ _ fun i _ ↦ ?_
      split_ifs with herase
      · simp_rw [estCoordScore_apply]
        exact (hpHat_cont i (y i)).continuousOn.div (hpHat_cont i (x i)).continuousOn
          fun r hr ↦ (hpHat_pos r hr i (x i)).ne'
      · exact continuousOn_const
  have hs_nn : ∀ r ∈ Set.Icc u ℓ, ∀ x y : Fin d → V, x ≠ y → 0 ≤ sFun r y x := by
    intro r hr x y hxy; dsimp only [sFun]; rw [estScore_def, ite_eq_right hxy.symm]
    refine sum_nonneg fun i _ ↦ ?_
    split_ifs
    · exact div_nonneg (hpHat_pos r hr i (y i)).le (hpHat_pos r hr i (x i)).le
    · exact le_rfl
  have htmap_cont : Continuous (fun s : ℝ ↦ max u (ℓ - max 0 s)) :=
    continuous_const.max (continuous_const.sub (continuous_const.max continuous_id))
  have htmap_mem : ∀ s : ℝ, max u (ℓ - max 0 s) ∈ Set.Icc u ℓ := fun s ↦
    ⟨le_max_left _ _, max_le huℓ (sub_le_self ℓ (le_max_left 0 s))⟩
  have h := isLocallyIntegrableGenerator_of_continuous_pos_score qtok hqtok
    _ htmap_cont huℓ htmap_mem sFun hs_cont hs_nn
  dsimp only [sFun, pHat] at h
  rwa [show clampedReverseGen qtok p0Hat u ℓ xEll = _
    from funext (clampedReverseGen_def qtok p0Hat u ℓ xEll)]

/-- General one-step Markov flow equivalence for `clampedReverseGen` using `prop_sampler`. -/
theorem samplerParallelKernel_eq_markovFlow [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) (hqtok : ∀ a b : V, a ≠ b → 0 ≤ qtok a b)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → V) → V → ℝ)
    {u ℓ : ℝ} (huℓ : u ≤ ℓ) (xEll : Fin d → V)
    (hpHat_pos : ∀ r ∈ Set.Icc u ℓ, ∀ (i : Fin d) (b : V),
      0 < ∑ c : V, p0Hat i (eraseCoord xEll i) c *
        NormedSpace.exp (r • coordRateMatrix qtok) c b)
    (xU : Fin d → V) :
    let P : ℝ → Fin d → Matrix V V ℝ := fun r _ ↦ NormedSpace.exp (r • coordRateMatrix qtok)
    let pHat : ℝ → (i : Fin d) → ({j : Fin d // j ≠ i} → V) → V → ℝ :=
      fun r i zMinus b ↦ ∑ c : V, p0Hat i zMinus c * P r i c b
    let μ : Fin d → (Fin d → V) → V → ℝ := fun i z b ↦
      coordBayesKernel (P (ℓ - u) i) (pHat u i (eraseCoord z i))
        (pHat ℓ i (eraseCoord z i)) (z i) b
    samplerParallelKernel μ xEll xU =
      Matrix.markovFlow (clampedReverseGen qtok p0Hat u ℓ xEll)
        (WithLp.toLp 2 (fun x ↦ if x = xEll then 1 else 0)) (ℓ - u) xU := by
  intro P pHat μ
  have hΔ : 0 ≤ ℓ - u := sub_nonneg.mpr huℓ
  have hℓ_mem : ℓ ∈ Set.Icc u ℓ := Set.right_mem_Icc.mpr huℓ
  have hpℓ_ne : ∀ i : Fin d, pHat ℓ i (eraseCoord xEll i) (xEll i) ≠ 0 := fun i ↦
    (hpHat_pos ℓ hℓ_mem i (xEll i)).ne'
  have hgen := isLocallyIntegrableGenerator_clampedReverseGen qtok hqtok p0Hat huℓ xEll hpHat_pos
  let μ_traj : ℝ → Fin d → (Fin d → V) → V → ℝ := fun t i z b ↦
    coordBayesKernel (P (ℓ - (ℓ - t)) i)
      (pHat (ℓ - t) i (eraseCoord z i)) (pHat ℓ i (eraseCoord z i)) (z i) b
  let η : ℝ → EuclideanSpace ℝ (Fin d → V) := fun s ↦
    WithLp.toLp 2 (fun x ↦ samplerParallelKernel (μ_traj (0 + s)) xEll x)
  obtain ⟨hprop1, hprop2, hprop3⟩ := prop_sampler qtok p0Hat ℓ u ℓ xEll hpℓ_ne
  let QHat := clampedReverseGen qtok p0Hat u ℓ xEll
  have hderiv : ∀ s ∈ Set.Icc 0 (ℓ - u),
      HasDerivAt η (WithLp.toLp 2 (fun x ↦ ∑ y : Fin d → V, η s y * QHat s y x)) s := by
    intro s hs
    have hs_mem : ℓ - s ∈ Set.Icc u ℓ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hclamp : max u (ℓ - max 0 s) = ℓ - s := by
      rw [max_eq_right hs.1, max_eq_right hs_mem.1]
    have hshift : HasDerivAt (fun r : ℝ ↦ 0 + r) 1 s := by
      simpa using (hasDerivAt_id s).const_add 0
    have hpos' : ∀ i b, pHat (ℓ - (0 + s)) i (eraseCoord xEll i) b ≠ 0 := fun i b ↦ by
      rw [zero_add]; exact (hpHat_pos (ℓ - s) hs_mem i b).ne'
    have hcoord : ∀ x : Fin d → V,
        HasDerivAt (fun r ↦ η r x) (∑ y : Fin d → V, η s y * QHat s y x) s := by
      intro x
      have hd := (hprop1 (0 + s) x hpos').comp s hshift
      refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
        dsimp only [η, μ_traj, P, pHat]; rfl)).congr_deriv ?_
      dsimp only [η, μ_traj, QHat, P, pHat]
      simp only [hclamp, zero_add, mul_one, clampedReverseGen_apply]
    exact (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin d → V ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_pi.mpr hcoord)
  have hcont_η : ContinuousOn η (Set.Icc 0 (ℓ - u)) :=
    fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  have hcont_rhs : ContinuousOn
      (fun s : ℝ ↦ WithLp.toLp 2 (fun x : Fin d → V ↦ ∑ y : Fin d → V, η s y * QHat s y x))
      (Set.Icc 0 (ℓ - u)) := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun x ↦ ?_)
    refine continuousOn_sum_finset _ _ _ fun y _ ↦
      ((PiLp.continuous_apply 2 _ y).comp_continuousOn hcont_η).mul ?_
    have hclamp_cont : Continuous (fun s : ℝ ↦ max u (ℓ - max 0 s)) :=
      continuous_const.max (continuous_const.sub (continuous_const.max continuous_id))
    have hclamp_mem : ∀ s ∈ Set.Icc 0 (ℓ - u), max u (ℓ - max 0 s) ∈ Set.Icc u ℓ := fun s _ ↦
      ⟨le_max_left _ _, max_le huℓ (sub_le_self ℓ (le_max_left 0 s))⟩
    have hp_cont : ∀ i b, Continuous (fun r : ℝ ↦ pHat r i (eraseCoord xEll i) b) := fun i b ↦
      continuous_finsetSum _ fun c _ ↦ continuous_const.mul (by
        open scoped Matrix.Norms.Operator in
        exact (continuous_apply_apply c b).comp (Matrix.continuous_exp_smul _))
    by_cases hyx : y = x
    · subst hyx
      simp_rw [QHat, clampedReverseGen_apply, reverseRateMatrix_diag]
      refine (continuousOn_sum_finset _ _ _ fun z _ ↦ continuousOn_const.mul ?_).neg
      by_cases hzy : z = y
      · subst hzy; simp [continuousOn_const]
      · simp_rw [estScore_def, ite_eq_right hzy]
        refine continuousOn_sum_finset _ _ _ fun i _ ↦ ?_
        split_ifs
        · simp_rw [estCoordScore_apply]
          exact ((hp_cont i (z i)).comp hclamp_cont).continuousOn.div
            ((hp_cont i (y i)).comp hclamp_cont).continuousOn
            (fun s hs ↦ (hpHat_pos _ (hclamp_mem s hs) i (y i)).ne')
        · exact continuousOn_const
    · simp_rw [QHat, clampedReverseGen_apply, reverseRateMatrix_offDiag _ _ hyx]
      refine continuousOn_const.mul ?_
      simp_rw [estScore_def, ite_eq_right (Ne.symm hyx)]
      refine continuousOn_sum_finset _ _ _ fun i _ ↦ ?_
      split_ifs
      · simp_rw [estCoordScore_apply]
        exact ((hp_cont i (x i)).comp hclamp_cont).continuousOn.div
          ((hp_cont i (y i)).comp hclamp_cont).continuousOn
          (fun s hs ↦ (hpHat_pos _ (hclamp_mem s hs) i (y i)).ne')
      · exact continuousOn_const
  have hac := absolutelyContinuousOnInterval_of_hasDerivAt hΔ hderiv hcont_rhs
  have hη0 : η 0 = WithLp.toLp 2 (fun x ↦ if x = xEll then 1 else 0) := by
    ext x; dsimp only [η, μ_traj, P, pHat]
    rw [← hprop2 x]; simp only [add_zero, sub_self, sub_zero]
  have heq := Matrix.eqOn_markovFlow_of_ac hgen hΔ hac hη0
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; exact hderiv s hs)
  have hAt := congrFun (congrArg WithLp.ofLp (heq ⟨hΔ, le_rfl⟩)) xU
  have hAt' : η (ℓ - u) xU = samplerParallelKernel μ xEll xU := by
    rw [samplerParallelKernel_apply]
    dsimp only [η, μ_traj, μ, P, pHat]; rw [zero_add]; exact hprop3 xU
  exact hAt'.symm.trans hAt

/-- Multi-step Markov pushforward corresponding to general `xEll`-dependent reverse generators
`Q_piece k xEll` over grid $t_0 \le t_1 \le \dots$. -/
@[expose] def ctmcMultiStepFlow [Fintype V] [DecidableEq V]
    (p0 : (Fin d → V) → ℝ)
    (Q_piece : ℕ → (Fin d → V) → ℝ → Matrix (Fin d → V) (Fin d → V) ℝ)
    (t : ℕ → ℝ) : ℕ → (Fin d → V) → ℝ
  | 0 => p0
  | k + 1 => fun xU ↦ ∑ xEll : Fin d → V,
      ctmcMultiStepFlow p0 Q_piece t k xEll *
        Matrix.markovFlow (Q_piece k xEll)
          (WithLp.toLp 2 (fun x ↦ if x = xEll then 1 else 0)) (t (k + 1) - t k) xU

@[simp, grind =]
lemma ctmcMultiStepFlow_zero [Fintype V] [DecidableEq V]
    (p0 : (Fin d → V) → ℝ)
    (Q_piece : ℕ → (Fin d → V) → ℝ → Matrix (Fin d → V) (Fin d → V) ℝ)
    (t : ℕ → ℝ) :
    ctmcMultiStepFlow p0 Q_piece t 0 = p0 := rfl

@[simp, grind =]
lemma ctmcMultiStepFlow_succ [Fintype V] [DecidableEq V]
    (p0 : (Fin d → V) → ℝ)
    (Q_piece : ℕ → (Fin d → V) → ℝ → Matrix (Fin d → V) (Fin d → V) ℝ)
    (t : ℕ → ℝ) (k : ℕ) (xU : Fin d → V) :
    ctmcMultiStepFlow p0 Q_piece t (k + 1) xU = ∑ xEll : Fin d → V,
      ctmcMultiStepFlow p0 Q_piece t k xEll *
        Matrix.markovFlow (Q_piece k xEll)
          (WithLp.toLp 2 (fun x ↦ if x = xEll then 1 else 0)) (t (k + 1) - t k) xU := rfl

private lemma markovFlow_sum_dirac [Fintype V] [DecidableEq V]
    (Q : ℝ → Matrix (Fin d → V) (Fin d → V) ℝ) (pEll : (Fin d → V) → ℝ) (xU : Fin d → V) (s : ℝ) :
    ∑ xEll : Fin d → V, pEll xEll *
        Matrix.markovFlow Q (WithLp.toLp 2 (fun x ↦ if x = xEll then 1 else 0)) s xU =
      Matrix.markovFlow Q (WithLp.toLp 2 pEll) s xU := by
  have hlin : WithLp.toLp 2 pEll =
      ∑ xEll : Fin d → V,
        pEll xEll • WithLp.toLp 2 (fun x : Fin d → V ↦ if x = xEll then 1 else 0) := by
    ext z; rw [PiLp.toLp_apply]
    have hsum_apply :
        (∑ xEll : Fin d → V,
          pEll xEll • WithLp.toLp 2 (fun x : Fin d → V ↦ if x = xEll then (1 : ℝ) else 0)) z =
        ∑ xEll : Fin d → V, pEll xEll * (if z = xEll then (1 : ℝ) else 0) := by
      induction (univ : Finset (Fin d → V)) using Finset.induction_on with
      | empty => simp
      | @insert a t ha iht =>
        rw [sum_insert ha, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul,
          sum_insert ha, iht]
    rw [hsum_apply, sum_eq_single z]
    · simp
    · intro xEll _ hne; simp [Ne.symm hne]
    · simp
  rw [hlin]
  induction (univ : Finset (Fin d → V)) using Finset.induction_on with
  | empty =>
    have h0 : (0 : EuclideanSpace ℝ (Fin d → V)) =
        (0 : ℝ) • WithLp.toLp 2 (fun _ : Fin d → V ↦ (0 : ℝ)) +
        (0 : ℝ) • WithLp.toLp 2 (fun _ : Fin d → V ↦ (0 : ℝ)) := by simp
    change (0 : ℝ) = Matrix.markovFlow Q (∑ xEll ∈ (∅ : Finset (Fin d → V)), _) s xU
    rw [sum_empty, h0, Matrix.markovFlow_linear]; simp
  | @insert a t ha iht =>
    have hlin_ins := Matrix.markovFlow_linear Q (pEll a) 1
      (WithLp.toLp 2 (fun x : Fin d → V ↦ if x = a then 1 else 0))
      (∑ xEll ∈ t, pEll xEll • WithLp.toLp 2 (fun x : Fin d → V ↦ if x = xEll then 1 else 0)) s
    simp only [one_smul] at hlin_ins
    rw [sum_insert ha, sum_insert ha, hlin_ins, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, iht]

/-- Concrete single-coordinate sampling kernel of Algorithm 1 for the uniform forward process
(`setting.tex`, lines 189–192). -/
@[expose] def uniformSamplerKernel (S : ℕ) (u ℓ : ℝ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → Fin S) → Fin S → ℝ) :
    Fin d → (Fin d → Fin S) → Fin S → ℝ :=
  fun i z b ↦ uniformSamplingDist S u ℓ (p0Hat i (eraseCoord z i)) (z i) b

/-- Definitional unfolding of `uniformSamplerKernel`. -/
lemma uniformSamplerKernel_def (S : ℕ) (u ℓ : ℝ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → Fin S) → Fin S → ℝ) :
    uniformSamplerKernel S u ℓ p0Hat =
      fun i z b ↦ uniformSamplingDist S u ℓ (p0Hat i (eraseCoord z i)) (z i) b := rfl

@[simp, grind =]
lemma uniformSamplerKernel_apply (S : ℕ) (u ℓ : ℝ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → Fin S) → Fin S → ℝ)
    (i : Fin d) (z : Fin d → Fin S) (b : Fin S) :
    uniformSamplerKernel S u ℓ p0Hat i z b =
      uniformSamplingDist S u ℓ (p0Hat i (eraseCoord z i)) (z i) b := rfl

/-- Identification of `uniformSamplerKernel` with `coordBayesKernel` when `p0Hat` sums to $1$. -/
theorem uniformSamplerKernel_eq_coordBayesKernel (S : ℕ) (u ℓ : ℝ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → Fin S) → Fin S → ℝ)
    (hp0 : ∀ i zMinus, ∑ c : Fin S, p0Hat i zMinus c = 1)
    (i : Fin d) (z : Fin d → Fin S) (b : Fin S) :
    uniformSamplerKernel S u ℓ p0Hat i z b =
      coordBayesKernel (uniformTransition S (ℓ - u))
        (fun a ↦ ∑ c : Fin S, p0Hat i (eraseCoord z i) c * uniformTransition S u c a)
        (fun a ↦ ∑ c : Fin S, p0Hat i (eraseCoord z i) c * uniformTransition S ℓ c a)
        (z i) b := by
  rw [uniformSamplerKernel_apply, uniformSamplingDist_def, coordBayesKernel_apply,
    uniformCondProb_eq_from_zero S u (hp0 i (eraseCoord z i)) b,
    uniformCondProb_eq_from_zero S ℓ (hp0 i (eraseCoord z i)) (z i), uniformTransition_apply]
  ring

theorem uniformSamplerKernel_nonneg (S : ℕ) {u ℓ : ℝ} (hu : 0 ≤ u) (huℓ : u ≤ ℓ)
    {p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → Fin S) → Fin S → ℝ}
    (hp0_nn : ∀ i zMinus c, 0 ≤ p0Hat i zMinus c)
    (hp0_sum : ∀ i zMinus, ∑ c : Fin S, p0Hat i zMinus c = 1)
    (i : Fin d) (z : Fin d → Fin S) (b : Fin S) :
    0 ≤ uniformSamplerKernel S u ℓ p0Hat i z b := by
  rw [uniformSamplerKernel_eq_coordBayesKernel S u ℓ p0Hat hp0_sum i z b]
  exact coordBayesKernel_nonneg (uniformTransition_nonneg S (sub_nonneg.mpr huℓ) b (z i))
    (sum_nonneg fun c _ ↦ mul_nonneg (hp0_nn i (eraseCoord z i) c)
      (uniformTransition_nonneg S hu c b))
    (sum_nonneg fun c _ ↦ mul_nonneg (hp0_nn i (eraseCoord z i) c)
      (uniformTransition_nonneg S (hu.trans huℓ) c (z i)))

theorem sum_uniformSamplerKernel (S : ℕ) [NeZero S] (u ℓ : ℝ)
    {p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → Fin S) → Fin S → ℝ}
    (hp0_sum : ∀ i zMinus, ∑ c : Fin S, p0Hat i zMinus c = 1)
    (i : Fin d) (z : Fin d → Fin S)
    (hden : p0Hat i (eraseCoord z i) (z i) * Real.exp (-ℓ) +
      (1 - Real.exp (-ℓ)) / (S : ℝ) ≠ 0) :
    ∑ b : Fin S, uniformSamplerKernel S u ℓ p0Hat i z b = 1 :=
  (uniformSamplingDist_eq_and_sum S u ℓ (hp0_sum i (eraseCoord z i)) (z i) hden).2

/-- **Proposition 1 (1-step conditional flow equivalence, uniform process)**:
for the uniform forward process, `samplerParallelKernel (uniformSamplerKernel ...)` equals
`Matrix.markovFlow` of `clampedReverseGen (uniformQtok S)` starting at $\delta_{x_\ell}$. -/
theorem samplerParallelKernel_eq_markovFlow_uniform (S : ℕ) [NeZero S] {u ℓ : ℝ} (huℓ : u ≤ ℓ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → Fin S) → Fin S → ℝ)
    (hp0_sum : ∀ i zMinus, ∑ c : Fin S, p0Hat i zMinus c = 1) (xEll : Fin d → Fin S)
    (hpHat_pos : ∀ r ∈ Set.Icc u ℓ, ∀ (i : Fin d) (b : Fin S),
      0 < ∑ c : Fin S, p0Hat i (eraseCoord xEll i) c * uniformTransition S r c b)
    (xU : Fin d → Fin S) :
    samplerParallelKernel (uniformSamplerKernel S u ℓ p0Hat) xEll xU =
      Matrix.markovFlow (clampedReverseGen (uniformQtok S) p0Hat u ℓ xEll)
        (WithLp.toLp 2 (fun x ↦ if x = xEll then 1 else 0)) (ℓ - u) xU := by
  have hp_exp : ∀ r ∈ Set.Icc u ℓ, ∀ (i : Fin d) (b : Fin S),
      0 < ∑ c : Fin S, p0Hat i (eraseCoord xEll i) c *
        NormedSpace.exp (r • coordRateMatrix (uniformQtok S)) c b := by
    intro r hr i b; simp_rw [← uniformTransition_eq_exp]; exact hpHat_pos r hr i b
  have hpar := samplerParallelKernel_eq_markovFlow (uniformQtok S)
    (fun a b _ ↦ uniformQtok_nonneg S a b) p0Hat huℓ xEll hp_exp xU
  refine Eq.trans ?_ hpar
  rw [samplerParallelKernel_apply, samplerParallelKernel_apply]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [uniformSamplerKernel_eq_coordBayesKernel S u ℓ p0Hat hp0_sum i xEll (xU i)]
  simp_rw [uniformTransition_eq_exp]

/-- **Proposition 1 (1-step distribution flow equivalence, uniform process, factorized denoiser)**:
when the denoiser depends only on coordinate $i$, `samplerStepDist` equals `Matrix.markovFlow`
directly on `WithLp.toLp 2 pEll`. -/
theorem samplerStepDist_eq_markovFlow_uniform (S : ℕ) [NeZero S] {u ℓ : ℝ} (huℓ : u ≤ ℓ)
    (pEll : (Fin d → Fin S) → ℝ)
    (p0Hat : Fin d → Fin S → ℝ)
    (hp0_sum : ∀ i, ∑ c : Fin S, p0Hat i c = 1)
    (hpHat_pos : ∀ r ∈ Set.Icc u ℓ, ∀ (i : Fin d) (b : Fin S),
      0 < ∑ c : Fin S, p0Hat i c * uniformTransition S r c b)
    (xU : Fin d → Fin S) :
    samplerStepDist pEll (uniformSamplerKernel S u ℓ (fun i _ ↦ p0Hat i)) xU =
      Matrix.markovFlow
        (clampedReverseGen (uniformQtok S) (fun i _ ↦ p0Hat i) u ℓ (fun _ ↦ 0))
        (WithLp.toLp 2 pEll) (ℓ - u) xU := by
  rw [samplerStepDist_def]
  have hterm : ∀ xEll : Fin d → Fin S,
      samplerParallelKernel (uniformSamplerKernel S u ℓ (fun i _ ↦ p0Hat i)) xEll xU =
      Matrix.markovFlow
        (clampedReverseGen (uniformQtok S) (fun i _ ↦ p0Hat i) u ℓ (fun _ ↦ 0))
        (WithLp.toLp 2 (fun x ↦ if x = xEll then 1 else 0)) (ℓ - u) xU := by
    intro xEll
    have hpar := samplerParallelKernel_eq_markovFlow_uniform S huℓ (fun i _ ↦ p0Hat i)
      (fun i _ ↦ hp0_sum i) xEll (fun r hr i b ↦ hpHat_pos r hr i b) xU
    rwa [show clampedReverseGen (uniformQtok S) (fun i _ ↦ p0Hat i) u ℓ xEll =
      clampedReverseGen (uniformQtok S) (fun i _ ↦ p0Hat i) u ℓ (fun _ ↦ 0) by rfl] at hpar
  simp_rw [hterm]
  exact markovFlow_sum_dirac _ pEll xU (ℓ - u)

/-- **Proposition 1 (multi-step flow equivalence, uniform process)**:
both in general (`ctmcMultiStepFlow`) and for coordinate-factorized denoisers via
`concatPieceGenerator` and `SamplerFlow.samplerMultiStepDist_eq_markovFlow`. -/
theorem samplerMultiStepDist_eq_ctmcMultiStepFlow_uniform (S : ℕ) [NeZero S]
    (T : ℝ) (t : ℕ → ℝ) (ht_mono : ∀ k : ℕ, t k ≤ t (k + 1))
    (p0 : (Fin d → Fin S) → ℝ)
    (p0Hat : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → Fin S) → Fin S → ℝ)
    (hp0_sum : ∀ k i zMinus, ∑ c : Fin S, p0Hat k i zMinus c = 1)
    (hpHat_pos : ∀ k, ∀ r ∈ Set.Icc (T - t (k + 1)) (T - t k),
      ∀ (xEll : Fin d → Fin S) (i : Fin d) (b : Fin S),
        0 < ∑ c : Fin S, p0Hat k i (eraseCoord xEll i) c * uniformTransition S r c b)
    (k : ℕ) (x : Fin d → Fin S) :
    let μ := fun m ↦ uniformSamplerKernel S (T - t (m + 1)) (T - t m) (p0Hat m)
    let Q_piece := fun m xEll ↦
      clampedReverseGen (uniformQtok S) (p0Hat m) (T - t (m + 1)) (T - t m) xEll
    samplerMultiStepDist p0 μ k x = ctmcMultiStepFlow p0 Q_piece t k x := by
  intro μ Q_piece
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [samplerMultiStepDist_succ, samplerStepDist_def, ctmcMultiStepFlow_succ]
    refine sum_congr rfl fun xEll _ ↦ ?_
    rw [ih xEll]
    congr 1
    have hpar := samplerParallelKernel_eq_markovFlow_uniform S (sub_le_sub_left (ht_mono k) T)
      (p0Hat k) (hp0_sum k) xEll (fun r hr i b ↦ hpHat_pos k r hr xEll i b) x
    rwa [show (T - t k) - (T - t (k + 1)) = t (k + 1) - t k by ring] at hpar

theorem samplerMultiStepDist_eq_markovFlow_uniform (S : ℕ) [NeZero S]
    (T : ℝ) (t : ℕ → ℝ) (ht0 : t 0 = 0) (ht_mono : ∀ k : ℕ, t k ≤ t (k + 1))
    (p0 : (Fin d → Fin S) → ℝ) (p0Hat : ℕ → Fin d → Fin S → ℝ)
    (hp0_sum : ∀ k i, ∑ c : Fin S, p0Hat k i c = 1)
    (hpHat_pos : ∀ k, ∀ r ∈ Set.Icc (T - t (k + 1)) (T - t k),
      ∀ (i : Fin d) (b : Fin S), 0 < ∑ c : Fin S, p0Hat k i c * uniformTransition S r c b)
    (k : ℕ) :
    let μ := fun m ↦ uniformSamplerKernel S (T - t (m + 1)) (T - t m) (fun i _ ↦ p0Hat m i)
    let Q_piece := fun m ↦
      clampedReverseGen (uniformQtok S) (fun i _ ↦ p0Hat m i) (T - t (m + 1)) (T - t m)
        (fun _ ↦ 0)
    Matrix.IsLocallyIntegrableGenerator (concatPieceGenerator Q_piece t k) ∧
      ∀ x : Fin d → Fin S,
        samplerMultiStepDist p0 μ k x =
          Matrix.markovFlow (concatPieceGenerator Q_piece t k) (WithLp.toLp 2 p0) (t k) x := by
  intro μ Q_piece
  refine samplerMultiStepDist_eq_markovFlow p0 μ t ht0 ht_mono Q_piece (fun m ↦ ?_)
    (fun m xEll xU ↦ ?_) k
  · refine isLocallyIntegrableGenerator_clampedReverseGen (uniformQtok S)
      (fun a b _ ↦ uniformQtok_nonneg S a b) (fun i _ ↦ p0Hat m i)
      (sub_le_sub_left (ht_mono m) T) (fun _ ↦ 0) ?_
    intro r hr i b; simp_rw [← uniformTransition_eq_exp]; exact hpHat_pos m r hr i b
  · have hpar := samplerParallelKernel_eq_markovFlow_uniform S (sub_le_sub_left (ht_mono m) T)
      (fun i _ ↦ p0Hat m i) (fun i _ ↦ hp0_sum m i) xEll (fun r hr i b ↦ hpHat_pos m r hr i b)
      xU
    have hdiff : (T - t m) - (T - t (m + 1)) = t (m + 1) - t m := by ring
    rwa [hdiff] at hpar

/-- Concrete single-coordinate sampling kernel of Algorithm 1 for the remasking process
(`setting.tex`, lines 176 and 194–198, and `appendix/remasking.tex`, lines 88–130). -/
@[expose] def remaskSamplerKernel (S : ℕ) (pM u ℓ : ℝ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ) :
    Fin d → (Fin d → RemaskState S) → RemaskState S → ℝ :=
  fun i z b ↦
    coordBayesKernel (remaskTransition S pM (ℓ - u))
      (estTimeCondProb (remaskTokenLift (p0Hat i (eraseCoord z i))) (remaskNu S pM u) u)
      (estTimeCondProb (remaskTokenLift (p0Hat i (eraseCoord z i))) (remaskNu S pM ℓ) ℓ)
      (z i) b

/-- Definitional unfolding of `remaskSamplerKernel`. -/
lemma remaskSamplerKernel_def (S : ℕ) (pM u ℓ : ℝ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ) :
    remaskSamplerKernel S pM u ℓ p0Hat =
      fun i z b ↦
        coordBayesKernel (remaskTransition S pM (ℓ - u))
          (estTimeCondProb (remaskTokenLift (p0Hat i (eraseCoord z i))) (remaskNu S pM u) u)
          (estTimeCondProb (remaskTokenLift (p0Hat i (eraseCoord z i))) (remaskNu S pM ℓ) ℓ)
          (z i) b := rfl

@[simp, grind =]
lemma remaskSamplerKernel_apply (S : ℕ) (pM u ℓ : ℝ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (i : Fin d) (z : Fin d → RemaskState S) (b : RemaskState S) :
    remaskSamplerKernel S pM u ℓ p0Hat i z b =
      coordBayesKernel (remaskTransition S pM (ℓ - u))
        (estTimeCondProb (remaskTokenLift (p0Hat i (eraseCoord z i))) (remaskNu S pM u) u)
        (estTimeCondProb (remaskTokenLift (p0Hat i (eraseCoord z i))) (remaskNu S pM ℓ) ℓ)
        (z i) b := rfl

/-- Normalization relation between `remaskSamplerKernel` and `remaskSamplingWeight`. -/
theorem remaskSamplerKernel_eq_div_samplingWeight (S : ℕ) (pM u ℓ : ℝ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (i : Fin d) (z : Fin d → RemaskState S) (b : RemaskState S) :
    remaskSamplerKernel S pM u ℓ p0Hat i z b =
      remaskSamplingWeight S pM u (ℓ - u) (p0Hat i (eraseCoord z i)) (z i) b /
        estTimeCondProb (remaskTokenLift (p0Hat i (eraseCoord z i))) (remaskNu S pM ℓ) ℓ (z i) := by
  rw [remaskSamplerKernel_apply, coordBayesKernel_apply, remaskSamplingWeight_def,
    estTimeCondProb_apply]
  cases b <;> rfl

/-- Specialization of `remaskSamplerKernel` at $p_M = 1$ and $x_\ell^i = \mathrm{MASK}$ to
`maskSamplingDist` (`setting.tex`, lines 194–198). -/
theorem remaskSamplerKernel_eq_maskSamplingDist (S : ℕ) {u ℓ : ℝ} (hu : u ≠ 0) (hℓ : ℓ ≠ 0)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (i : Fin d) {z : Fin d → RemaskState S} (hz : z i = .mask) (b : RemaskState S) :
    remaskSamplerKernel S 1 u ℓ p0Hat i z b =
      maskSamplingDist S u ℓ (p0Hat i (eraseCoord z i)) b := by
  rw [remaskSamplerKernel_eq_div_samplingWeight, hz, estTimeCondProb_apply, remaskTokenLift_mask,
    zero_mul, zero_add, (remaskNu_of_pM_eq_one S hℓ).2.2, one_mul]
  exact maskSamplingDist_eq_div S hu (p0Hat i (eraseCoord z i)) b

private lemma estTimeCondProb_remask_eq_sum_tokenLift (S : ℕ) (pM : ℝ) {r : ℝ} (hr : r ≠ 0)
    {p0 : Fin S → ℝ} (hp0 : ∑ c : Fin S, p0 c = 1) (b : RemaskState S) :
    estTimeCondProb (remaskTokenLift p0) (remaskNu S pM r) r b =
      ∑ c : RemaskState S, remaskTokenLift p0 c * remaskTransition S pM r c b := by
  rw [sum_remaskState]
  simp only [remaskTokenLift_remask, remaskTokenLift_mask, zero_mul, add_zero,
    remaskTokenLift_token]
  rw [estTimeCondProb_apply, remaskCondProb_eq_from_zero S pM hr hp0 b]
  cases b <;> simp [remaskTokenLift_token, remaskTokenLift_mask, remaskTokenLift_remask]

/-- Identification of `remaskSamplerKernel` with `coordBayesKernel` when $u, \ell \neq 0$ and
`p0Hat` sums to $1$. -/
theorem remaskSamplerKernel_eq_coordBayesKernel (S : ℕ) (pM : ℝ) {u ℓ : ℝ} (hu : u ≠ 0)
    (hℓ : ℓ ≠ 0) (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0 : ∀ i zMinus, ∑ c : Fin S, p0Hat i zMinus c = 1)
    (i : Fin d) (z : Fin d → RemaskState S) (b : RemaskState S) :
    remaskSamplerKernel S pM u ℓ p0Hat i z b =
      coordBayesKernel (remaskTransition S pM (ℓ - u))
        (fun a ↦ ∑ c : RemaskState S,
          remaskTokenLift (p0Hat i (eraseCoord z i)) c * remaskTransition S pM u c a)
        (fun a ↦ ∑ c : RemaskState S,
          remaskTokenLift (p0Hat i (eraseCoord z i)) c * remaskTransition S pM ℓ c a)
        (z i) b := by
  rw [remaskSamplerKernel_apply]
  congr 1
  · ext a; exact estTimeCondProb_remask_eq_sum_tokenLift S pM hu (hp0 i (eraseCoord z i)) a
  · ext a; exact estTimeCondProb_remask_eq_sum_tokenLift S pM hℓ (hp0 i (eraseCoord z i)) a

theorem remaskSamplerKernel_nonneg (S : ℕ) [NeZero S] {pM u ℓ : ℝ}
    (hp0 : 0 ≤ pM) (hp1 : pM ≤ 1) (hu : 0 < u) (huℓ : u ≤ ℓ)
    {p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ}
    (hp0_nn : ∀ i zMinus c, 0 ≤ p0Hat i zMinus c)
    (hp0_sum : ∀ i zMinus, ∑ c : Fin S, p0Hat i zMinus c = 1)
    (i : Fin d) (z : Fin d → RemaskState S) (b : RemaskState S) :
    0 ≤ remaskSamplerKernel S pM u ℓ p0Hat i z b := by
  have hℓ : 0 < ℓ := hu.trans_le huℓ
  rw [remaskSamplerKernel_eq_coordBayesKernel S pM hu.ne' hℓ.ne' p0Hat hp0_sum i z b]
  have hgen : (coordRateMatrix (remaskQtok S pM)).IsMarkovGenerator :=
    isRateMatrix_iff_isMarkovGenerator.mp (isRateMatrix_coordRateMatrix
      (fun a b _ ↦ remaskQtok_nonneg S hp0 hp1 a b))
  have hP_nn : ∀ r ≥ 0, ∀ a c, 0 ≤ remaskTransition S pM r a c := fun r hr a c ↦ by
    rw [remaskTransition_eq_exp S hp1 r]
    exact (Matrix.isStochasticMatrix_exp_smul hgen hr).nonneg a c
  exact coordBayesKernel_nonneg (hP_nn (ℓ - u) (sub_nonneg.mpr huℓ) b (z i))
    (sum_nonneg fun c _ ↦ mul_nonneg (remaskTokenLift_nonneg (hp0_nn i (eraseCoord z i)) c)
      (hP_nn u hu.le c b))
    (sum_nonneg fun c _ ↦ mul_nonneg (remaskTokenLift_nonneg (hp0_nn i (eraseCoord z i)) c)
      (hP_nn ℓ hℓ.le c (z i)))

theorem sum_remaskSamplerKernel (S : ℕ) [NeZero S] {pM u ℓ : ℝ} (hp1 : pM ≤ 1)
    (hu : u ≠ 0) (hℓ : ℓ ≠ 0)
    {p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ}
    (hp0_sum : ∀ i zMinus, ∑ c : Fin S, p0Hat i zMinus c = 1)
    (i : Fin d) (z : Fin d → RemaskState S)
    (hden : estTimeCondProb (remaskTokenLift (p0Hat i (eraseCoord z i)))
      (remaskNu S pM ℓ) ℓ (z i) ≠ 0) :
    ∑ b : RemaskState S, remaskSamplerKernel S pM u ℓ p0Hat i z b = 1 := by
  simp_rw [remaskSamplerKernel_eq_coordBayesKernel S pM hu hℓ p0Hat hp0_sum i z]
  have hden' : (∑ c : RemaskState S,
      remaskTokenLift (p0Hat i (eraseCoord z i)) c * remaskTransition S pM ℓ c (z i)) ≠ 0 := by
    rwa [← estTimeCondProb_remask_eq_sum_tokenLift S pM hℓ (hp0_sum i (eraseCoord z i)) (z i)]
  have hck : (∑ c : RemaskState S,
      remaskTokenLift (p0Hat i (eraseCoord z i)) c * remaskTransition S pM ℓ c (z i)) =
      ∑ b : RemaskState S,
        (∑ c : RemaskState S,
          remaskTokenLift (p0Hat i (eraseCoord z i)) c * remaskTransition S pM u c b) *
        remaskTransition S pM (ℓ - u) b (z i) := by
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun c _ ↦ ?_
    simp_rw [mul_assoc, ← mul_sum]
    congr 1
    rw [← Matrix.mul_apply, remaskTransition_mul S hp1 u (ℓ - u), add_sub_cancel]
  exact sum_coordBayesKernel hck hden'

/-- **Proposition 1 (1-step conditional flow equivalence, remasking process)**:
for the remasking process ($0 \le p_M < 1$, $0 < u \le \ell$),
`samplerParallelKernel (remaskSamplerKernel ...)` equals `Matrix.markovFlow` of
`clampedReverseGen (remaskQtok S pM)` starting at $\delta_{x_\ell}$. (For $p_M = 1$ on the
reachable $(S + 1)$-state alphabet `Option (Fin S)`, see
`samplerParallelKernel_eq_markovFlow_mask` and `samplerMultiStepDist_eq_markovFlow_mask`.) -/
theorem samplerParallelKernel_eq_markovFlow_remask (S : ℕ) [NeZero S] {pM u ℓ : ℝ}
    (hp0 : 0 ≤ pM) (hp1 : pM < 1) (hu : 0 < u) (huℓ : u ≤ ℓ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0_sum : ∀ i zMinus, ∑ c : Fin S, p0Hat i zMinus c = 1) (xEll : Fin d → RemaskState S)
    (hpHat_pos : ∀ r ∈ Set.Icc u ℓ, ∀ (i : Fin d) (b : RemaskState S),
      0 < ∑ c : RemaskState S,
        remaskTokenLift (p0Hat i (eraseCoord xEll i)) c * remaskTransition S pM r c b)
    (xU : Fin d → RemaskState S) :
    samplerParallelKernel (remaskSamplerKernel S pM u ℓ p0Hat) xEll xU =
      Matrix.markovFlow
        (clampedReverseGen (remaskQtok S pM) (fun i zMinus ↦ remaskTokenLift (p0Hat i zMinus))
          u ℓ xEll)
        (WithLp.toLp 2 (fun x ↦ if x = xEll then 1 else 0)) (ℓ - u) xU := by
  have hℓ : 0 < ℓ := hu.trans_le huℓ
  have hp_exp : ∀ r ∈ Set.Icc u ℓ, ∀ (i : Fin d) (b : RemaskState S),
      0 < ∑ c : RemaskState S, remaskTokenLift (p0Hat i (eraseCoord xEll i)) c *
        NormedSpace.exp (r • coordRateMatrix (remaskQtok S pM)) c b := by
    intro r hr i b; simp_rw [← remaskTransition_eq_exp S hp1.le]; exact hpHat_pos r hr i b
  have hpar := samplerParallelKernel_eq_markovFlow (remaskQtok S pM)
    (fun a b _ ↦ remaskQtok_nonneg S hp0 hp1.le a b)
    (fun i zMinus ↦ remaskTokenLift (p0Hat i zMinus)) huℓ xEll hp_exp xU
  refine Eq.trans ?_ hpar
  rw [samplerParallelKernel_apply, samplerParallelKernel_apply]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [remaskSamplerKernel_eq_coordBayesKernel S pM hu.ne' hℓ.ne' p0Hat hp0_sum i xEll (xU i)]
  simp_rw [remaskTransition_eq_exp S hp1.le]

/-- **Proposition 1 (1-step distribution flow equivalence, remasking, factorized denoiser)**:
when the denoiser depends only on coordinate $i$ ($0 \le p_M < 1$), `samplerStepDist` equals
`Matrix.markovFlow` directly on `WithLp.toLp 2 pEll`. -/
theorem samplerStepDist_eq_markovFlow_remask (S : ℕ) [NeZero S] {pM u ℓ : ℝ}
    (hp0 : 0 ≤ pM) (hp1 : pM < 1) (hu : 0 < u) (huℓ : u ≤ ℓ)
    (pEll : (Fin d → RemaskState S) → ℝ) (p0Hat : Fin d → Fin S → ℝ)
    (hp0_sum : ∀ i, ∑ c : Fin S, p0Hat i c = 1)
    (hpHat_pos : ∀ r ∈ Set.Icc u ℓ, ∀ (i : Fin d) (b : RemaskState S),
      0 < ∑ c : RemaskState S, remaskTokenLift (p0Hat i) c * remaskTransition S pM r c b)
    (xU : Fin d → RemaskState S) :
    samplerStepDist pEll (remaskSamplerKernel S pM u ℓ (fun i _ ↦ p0Hat i)) xU =
      Matrix.markovFlow
        (clampedReverseGen (remaskQtok S pM) (fun i _ ↦ remaskTokenLift (p0Hat i))
          u ℓ (fun _ ↦ .mask))
        (WithLp.toLp 2 pEll) (ℓ - u) xU := by
  rw [samplerStepDist_def]
  have hterm : ∀ xEll : Fin d → RemaskState S,
      samplerParallelKernel (remaskSamplerKernel S pM u ℓ (fun i _ ↦ p0Hat i)) xEll xU =
      Matrix.markovFlow
        (clampedReverseGen (remaskQtok S pM) (fun i _ ↦ remaskTokenLift (p0Hat i))
          u ℓ (fun _ ↦ .mask))
        (WithLp.toLp 2 (fun x ↦ if x = xEll then 1 else 0)) (ℓ - u) xU := by
    intro xEll
    have hpar := samplerParallelKernel_eq_markovFlow_remask S hp0 hp1 hu huℓ
      (fun i _ ↦ p0Hat i) (fun i _ ↦ hp0_sum i) xEll (fun r hr i b ↦ hpHat_pos r hr i b) xU
    rwa [show clampedReverseGen (remaskQtok S pM)
        (fun i _ ↦ remaskTokenLift (p0Hat i)) u ℓ xEll =
      clampedReverseGen (remaskQtok S pM)
        (fun i _ ↦ remaskTokenLift (p0Hat i)) u ℓ (fun _ ↦ .mask) by rfl] at hpar
  simp_rw [hterm]
  exact markovFlow_sum_dirac _ pEll xU (ℓ - u)

/-- **Proposition 1 (multi-step flow equivalence, remasking process, $0 \le p_M < 1$)**:
both in general (`ctmcMultiStepFlow`) and for coordinate-factorized denoisers via
`concatPieceGenerator` and `SamplerFlow.samplerMultiStepDist_eq_markovFlow`. -/
theorem samplerMultiStepDist_eq_ctmcMultiStepFlow_remask (S : ℕ) [NeZero S] (pM : ℝ)
    (hp0 : 0 ≤ pM) (hp1 : pM < 1)
    (T : ℝ) (t : ℕ → ℝ) (ht_mono : ∀ k : ℕ, t k ≤ t (k + 1))
    (p0 : (Fin d → RemaskState S) → ℝ)
    (p0Hat : ℕ → (i : Fin d) → ({j : Fin d // j ≠ i} → RemaskState S) → Fin S → ℝ)
    (hp0_sum : ∀ k i zMinus, ∑ c : Fin S, p0Hat k i zMinus c = 1)
    (N : ℕ) (ht_lt : ∀ k < N, t (k + 1) < T)
    (hpHat_pos : ∀ k, ∀ r ∈ Set.Icc (T - t (k + 1)) (T - t k),
      ∀ (xEll : Fin d → RemaskState S) (i : Fin d) (b : RemaskState S),
        0 < ∑ c : RemaskState S,
          remaskTokenLift (p0Hat k i (eraseCoord xEll i)) c * remaskTransition S pM r c b)
    {k : ℕ} (hk : k ≤ N) (x : Fin d → RemaskState S) :
    let μ := fun m ↦ remaskSamplerKernel S pM (T - t (m + 1)) (T - t m) (p0Hat m)
    let Q_piece := fun m xEll ↦
      clampedReverseGen (remaskQtok S pM) (fun i zMinus ↦ remaskTokenLift (p0Hat m i zMinus))
        (T - t (m + 1)) (T - t m) xEll
    samplerMultiStepDist p0 μ k x = ctmcMultiStepFlow p0 Q_piece t k x := by
  intro μ Q_piece
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [samplerMultiStepDist_succ, samplerStepDist_def, ctmcMultiStepFlow_succ]
    refine sum_congr rfl fun xEll _ ↦ ?_
    rw [ih (Nat.le_of_succ_le hk) xEll]
    congr 1
    have hu : 0 < T - t (k + 1) := sub_pos.mpr (ht_lt k hk)
    have hpar := samplerParallelKernel_eq_markovFlow_remask S hp0 hp1 hu
      (sub_le_sub_left (ht_mono k) T) (p0Hat k) (hp0_sum k) xEll
      (fun r hr i b ↦ hpHat_pos k r hr xEll i b) x
    rwa [show (T - t k) - (T - t (k + 1)) = t (k + 1) - t k by ring] at hpar

theorem samplerMultiStepDist_eq_markovFlow_remask (S : ℕ) [NeZero S] (pM : ℝ)
    (hp0 : 0 ≤ pM) (hp1 : pM < 1)
    (T : ℝ) (t : ℕ → ℝ) (ht0 : t 0 = 0) (ht_mono : ∀ k : ℕ, t k ≤ t (k + 1))
    (p0 : (Fin d → RemaskState S) → ℝ) (p0Hat : ℕ → Fin d → Fin S → ℝ)
    (hp0_sum : ∀ k i, ∑ c : Fin S, p0Hat k i c = 1)
    (N : ℕ) (ht_lt : ∀ k < N, t (k + 1) < T)
    (hpHat_pos : ∀ k, ∀ r ∈ Set.Icc (T - t (k + 1)) (T - t k),
      ∀ (i : Fin d) (b : RemaskState S),
        0 < ∑ c : RemaskState S, remaskTokenLift (p0Hat k i) c * remaskTransition S pM r c b)
    {k : ℕ} (hk : k ≤ N) :
    let μ := fun m ↦ remaskSamplerKernel S pM (T - t (m + 1)) (T - t m) (fun i _ ↦ p0Hat m i)
    let Q_piece := fun m ↦
      clampedReverseGen (remaskQtok S pM) (fun i _ ↦ remaskTokenLift (p0Hat m i))
        (T - t (m + 1)) (T - t m) (fun _ ↦ .mask)
    Matrix.IsLocallyIntegrableGenerator (concatPieceGenerator Q_piece t k) ∧
      ∀ x : Fin d → RemaskState S,
        samplerMultiStepDist p0 μ k x =
          Matrix.markovFlow (concatPieceGenerator Q_piece t k) (WithLp.toLp 2 p0) (t k) x := by
  intro μ Q_piece
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine ⟨?_, fun x ↦ ?_⟩
    · refine isLocallyIntegrableGenerator_clampedReverseGen (remaskQtok S pM)
        (fun a b _ ↦ remaskQtok_nonneg S hp0 hp1.le a b)
        (fun i _ ↦ remaskTokenLift (p0Hat 0 i))
        (sub_le_sub_left (ht_mono 0) T) (fun _ ↦ .mask) ?_
      intro r hr i b; simp_rw [← remaskTransition_eq_exp S hp1.le]; exact hpHat_pos 0 r hr i b
    · rw [concatPieceGenerator_zero, ht0, Matrix.markovFlow_zero]; rfl
  · have hN_pos : 0 < N := lt_of_lt_of_le hk_pos hk
    let μ' : ℕ → Fin d → (Fin d → RemaskState S) → RemaskState S → ℝ :=
      fun m ↦ if m < N then μ m else fun i z b ↦ if b = z i then 1 else 0
    let Q' : ℕ → ℝ → Matrix (Fin d → RemaskState S) (Fin d → RemaskState S) ℝ :=
      fun m ↦ if m < N then Q_piece m else fun _ ↦ 0
    have hmain := samplerMultiStepDist_eq_markovFlow p0 μ' t ht0 ht_mono Q' (fun m ↦ ?_)
      (fun m xEll xU ↦ ?_) k
    · have hQ_eq : ∀ m ≤ N, concatPieceGenerator Q' t m = concatPieceGenerator Q_piece t m := by
        intro m hm
        induction m with
        | zero => simp [concatPieceGenerator_zero, Q', hN_pos]
        | succ m ihm =>
          simp only [concatPieceGenerator_succ, ihm (Nat.le_of_succ_le hm), Q']
          congr 1; exact ite_eq_left_iff.mpr fun h ↦ absurd hm h
      have hμ_eq : ∀ m ≤ N, samplerMultiStepDist p0 μ' m = samplerMultiStepDist p0 μ m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [samplerMultiStepDist_succ, ihm (Nat.le_of_succ_le hm), μ']
          congr 1; exact ite_eq_left_iff.mpr fun h ↦ absurd hm h
      rw [hQ_eq k hk, hμ_eq k hk] at hmain
      exact hmain
    · dsimp only [Q']; split_ifs with hm
      · refine isLocallyIntegrableGenerator_clampedReverseGen (remaskQtok S pM)
          (fun a b _ ↦ remaskQtok_nonneg S hp0 hp1.le a b)
          (fun i _ ↦ remaskTokenLift (p0Hat m i))
          (sub_le_sub_left (ht_mono m) T) (fun _ ↦ .mask) ?_
        intro r hr i b
        simp_rw [← remaskTransition_eq_exp S hp1.le]; exact hpHat_pos m r hr i b
      · exact Matrix.isLocallyIntegrableGenerator_const Matrix.isMarkovGenerator_zero
    · dsimp only [μ', Q']; split_ifs with hm
      · have hu : 0 < T - t (m + 1) := sub_pos.mpr (ht_lt m hm)
        have hpar := samplerParallelKernel_eq_markovFlow_remask S hp0 hp1 hu
          (sub_le_sub_left (ht_mono m) T) (fun i _ ↦ p0Hat m i) (fun i _ ↦ hp0_sum m i) xEll
          (fun r hr i b ↦ hpHat_pos m r hr i b) xU
        rwa [show (T - t m) - (T - t (m + 1)) = t (m + 1) - t m by ring] at hpar
      · rw [Matrix.markovFlow_apply,
          Matrix.markovEvolution_const Matrix.isMarkovGenerator_zero le_rfl
            (sub_nonneg.mpr (ht_mono m)), sub_zero, smul_zero, NormedSpace.exp_zero]
        by_cases hEq : xU = xEll
        · subst hEq; simp [samplerParallelKernel_apply]
        · obtain ⟨i, hi⟩ := Function.ne_iff.mp hEq
          have hlhs : samplerParallelKernel (fun i z b ↦ if b = z i then (1 : ℝ) else 0) xEll xU =
              0 := by
            rw [samplerParallelKernel_apply]
            exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
          rw [hlhs]; symm
          exact sum_eq_zero fun y _ ↦ by
            by_cases hy : y = xEll
            · subst hy; simp [Matrix.one_apply_ne (Ne.symm hEq)]
            · simp [hy]

end ConcreteSamplers

end Papers.arxiv_2608_23554
