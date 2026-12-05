module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Berret, Frédéric Jean,
   "Stochastic Optimal Feedforward-Feedback Control for Partially Observable Sensorimotor
   Systems", arXiv:2603.04994 (v1), https://arxiv.org/abs/2603.04994. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_04994.ProblemFormulation
public import Papers.arxiv_2603_04994.RiccatiAndLyapunov

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic

/-!
# Backward Control Matrix Riccati Equations, Trace Integration by Parts, and Cost Functionals

This module completes the continuous-time matrix ODE, linear-algebraic, and deterministic cost
functional infrastructure for partially observable stochastic optimal feedforward-feedback control
under standard Lean axioms:

1. Backward LQG control matrix differential Riccati equation
   `S' = -Aᵀ S - S A - S Φ S + Q`, `S(T) = -Q_ψ`, constructed via time reversal `τ ↦ T - τ` from
   the forward filtering Riccati ODE `Papers.«arxiv-2603.04994».IsForwardRiccatiSolOn`, preserving
   symmetry and negative semidefiniteness `(-S(t)).PosSemidef`, with global existence and
   uniqueness.
2. Matrix trace product integration by parts for absolutely continuous matrix trajectories on
   `[0, T]`.
3. Symmetric state-space dimension formulas `Module.finrank ℝ (SymmMatrix n) = n * (n + 1) / 2`,
   `Module.finrank ℝ (AugmentedSymmState n) = n * (n + 2)` (giving `168` at `n = 12`), and the
   explicit linear equivalence `AugmentedSymmState n ≃ₗ[ℝ] (Fin (n * (n + 2)) → ℝ)`.
4. Statistical-linearization deterministic cost functionals `deltaJ`, `statLinApproxCost`, and
   `approxOptimalCost`, together with their decompositions into the deterministic nominal Bolza
   path cost `QuadraticBolzaCost.pathCost` and the covariance-driven LQG cost terms.

## Main declarations

* `Papers.«arxiv-2603.04994».riccatiControlRHS`,
  `Papers.«arxiv-2603.04994».IsControlRiccatiSolOn`,
  `Papers.«arxiv-2603.04994».controlRiccatiSol`,
  `Papers.«arxiv-2603.04994».exists_isControlRiccatiSolOn`,
  `Papers.«arxiv-2603.04994».IsControlRiccatiSolOn.neg_posSemidef`.
* `Papers.«arxiv-2603.04994».trace_mul_sub_eq_intervalIntegral`.
* `Papers.«arxiv-2603.04994».SymmMatrix`, `Papers.«arxiv-2603.04994».AugmentedSymmState`,
  `Papers.«arxiv-2603.04994».finrank_symmMatrix`,
  `Papers.«arxiv-2603.04994».finrank_augmentedSymmState`,
  `Papers.«arxiv-2603.04994».augmentedSymmStateEquiv`.
* `Papers.«arxiv-2603.04994».deltaJ`,
  `Papers.«arxiv-2603.04994».statLinApproxCost`,
  `Papers.«arxiv-2603.04994».statLinApproxCost_eq_pathCost_add_deltaJ`,
  `Papers.«arxiv-2603.04994».approxOptimalCost`,
  `Papers.«arxiv-2603.04994».approxOptimalCost_eq_pathCost_add`.

## Source correspondence

* `draft_natcompsci.tex`:
  backward LQG Riccati equation, trace integration by parts in the proof of Theorem 2, symmetric
  state-space dimension `n + n(n + 1) = n(n + 2)` (`168` at `n = 12` in the planar reaching arm
  model), and statistical-linearization cost functionals `\Delta J`, `\mathcal{J}_{app}`, and
  `\mathcal{J}^*_{app}`.
-/

@[expose] public section

namespace Papers.arxiv_2603_04994

open Filter Function Matrix MeasureTheory Set
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise NNReal Topology

private lemma norm_matrix_mul_le' {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    ‖A * B‖ ≤ (Fintype.card n : ℝ) * ‖A‖ * ‖B‖ := by
  rw [Matrix.norm_le_iff (by positivity)]
  intro i k
  rw [Matrix.mul_apply, Real.norm_eq_abs]
  calc |∑ j : n, A i j * B j k|
      ≤ ∑ j : n, |A i j * B j k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : n, ‖A‖ * ‖B‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
        exact mul_le_mul (Matrix.norm_apply_le_norm A) (Matrix.norm_apply_le_norm B)
          (norm_nonneg _) (norm_nonneg _)
    _ = (Fintype.card n : ℝ) * ‖A‖ * ‖B‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma continuous_matrix_mul' {m n p : Type*} [Fintype n] :
    Continuous (fun q : Matrix m n ℝ × Matrix n p ℝ ↦ q.1 * q.2) :=
  continuous_matrix fun i k ↦ by
    simp only [Matrix.mul_apply]
    refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
    exact Continuous.mul
      (f := fun q : Matrix m n ℝ × Matrix n p ℝ ↦ q.1 i j)
      (g := fun q : Matrix m n ℝ × Matrix n p ℝ ↦ q.2 j k)
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst))
      ((continuous_apply k).comp ((continuous_apply j).comp continuous_snd))

private lemma continuous_matrix_transpose' {m n : Type*} :
    Continuous (Matrix.transpose : Matrix m n ℝ → Matrix n m ℝ) :=
  continuous_matrix fun i j ↦ (continuous_apply i).comp (continuous_apply j)

private def continuousLinearMap_apply' {m n : Type*} (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  { toLinearMap :=
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    cont := (continuous_apply j).comp (continuous_apply i) }

private def continuousLinearMap_trace' (n : Type*) [Fintype n] :
    Matrix n n ℝ →L[ℝ] ℝ :=
  { toLinearMap := Matrix.traceLinearMap n ℝ ℝ
    cont := continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_apply i).comp (continuous_apply i) }

private lemma integrableOn_matrix_mul_continuousOn' {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] {A : ℝ → Matrix m n ℝ} {P : ℝ → Matrix n p ℝ} {T : ℝ}
    (hA : IntegrableOn A (Icc 0 T)) (hP : ContinuousOn P (Icc 0 T)) :
    IntegrableOn (fun s ↦ A s * P s) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hP
  refine ((Integrable.norm hA).const_mul ((Fintype.card n : ℝ) * max M 0)).mono'
    (continuous_matrix_mul'.comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.prodMk (hP.aestronglyMeasurable measurableSet_Icc))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have h1 := mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0))
    (by positivity : 0 ≤ (Fintype.card n : ℝ) * ‖A s‖)
  exact (norm_matrix_mul_le' _ _).trans (by linarith)

private lemma integrableOn_continuousOn_mul_matrix' {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] {P : ℝ → Matrix m n ℝ} {A : ℝ → Matrix n p ℝ} {T : ℝ}
    (hP : ContinuousOn P (Icc 0 T)) (hA : IntegrableOn A (Icc 0 T)) :
    IntegrableOn (fun s ↦ P s * A s) (Icc 0 T) := by
  have hAT : IntegrableOn (fun s ↦ (A s)ᵀ) (Icc 0 T) :=
    (Integrable.norm hA).mono'
      (continuous_matrix_transpose'.comp_aestronglyMeasurable hA.aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ by rw [Matrix.norm_transpose])
  have hPT : ContinuousOn (fun s ↦ (P s)ᵀ) (Icc 0 T) :=
    continuous_matrix_transpose'.comp_continuousOn hP
  have hprod := integrableOn_matrix_mul_continuousOn' hAT hPT
  have htr : IntegrableOn (fun s ↦ ((A s)ᵀ * (P s)ᵀ)ᵀ) (Icc 0 T) :=
    (Integrable.norm hprod).mono'
      (continuous_matrix_transpose'.comp_aestronglyMeasurable hprod.aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ by rw [Matrix.norm_transpose])
  refine htr.congr_fun (fun s _ ↦ ?_) measurableSet_Icc
  simp [transpose_mul]

private lemma integrableOn_riccatiControlRHS_of_continuousOn {ι : Type*} [Fintype ι]
    {A Φ Q S : ℝ → Matrix ι ι ℝ} {T : ℝ}
    (hA : IntegrableOn A (Icc 0 T)) (hΦ : IntegrableOn Φ (Icc 0 T))
    (hQ : IntegrableOn Q (Icc 0 T)) (hS : ContinuousOn S (Icc 0 T)) :
    IntegrableOn (fun s ↦ -(A s)ᵀ * S s - S s * A s - S s * Φ s * S s + Q s) (Icc 0 T) := by
  have hAT : IntegrableOn (fun s ↦ -(A s)ᵀ) (Icc 0 T) :=
    (Integrable.norm hA).mono'
      ((continuous_neg.comp continuous_matrix_transpose').comp_aestronglyMeasurable
        hA.aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ by rw [norm_neg, Matrix.norm_transpose])
  have hSΦ := integrableOn_continuousOn_mul_matrix' hS hΦ
  have hSΦS := integrableOn_matrix_mul_continuousOn' hSΦ hS
  exact (((integrableOn_matrix_mul_continuousOn' hAT hS).sub
    (integrableOn_continuousOn_mul_matrix' hS hA)).sub hSΦS).add hQ

/-! ### 1. Continuous-Time Backward LQG Control Matrix Differential Riccati Equation -/

section BackwardRiccati

variable {ι : Type*} [Fintype ι]

/-- Right-hand side `-Aᵀ * S - S * A - S * Φ * S + Q` of the continuous-time backward LQG
control matrix differential Riccati equation `S' = -Aᵀ S - S A - S Φ S + Q`, `S(T) = -Q_ψ`. -/
def riccatiControlRHS (A Φ Q S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  -Aᵀ * S - S * A - S * Φ * S + Q

/-- Definitional unfolding of `riccatiControlRHS`. -/
theorem riccatiControlRHS_def (A Φ Q S : Matrix ι ι ℝ) :
    riccatiControlRHS A Φ Q S = -Aᵀ * S - S * A - S * Φ * S + Q := rfl

@[simp, grind =]
theorem riccatiControlRHS_apply (A Φ Q S : Matrix ι ι ℝ) (i j : ι) :
    riccatiControlRHS A Φ Q S i j =
      (-Aᵀ * S) i j - (S * A) i j - (S * Φ * S) i j + Q i j := rfl

/-- Time-reversal identity relating `riccatiControlRHS` to `riccatiFilterRHS` under `S = -P`:
`riccatiControlRHS A Φ Q (-P) = riccatiFilterRHS Aᵀ Φ Q P`. -/
theorem riccatiControlRHS_neg (A Φ Q P : Matrix ι ι ℝ) :
    riccatiControlRHS A Φ Q (-P) = riccatiFilterRHS Aᵀ Φ Q P := by
  simp only [riccatiControlRHS_def, riccatiFilterRHS_def, Matrix.neg_mul, Matrix.mul_neg,
    transpose_transpose, neg_neg, sub_neg_eq_add]

/-- `riccatiControlRHS A Φ Q S` is symmetric whenever `Φ`, `Q`, and `S` are symmetric. -/
theorem isSymm_riccatiControlRHS {A Φ Q S : Matrix ι ι ℝ}
    (hΦ : Φ.IsSymm) (hQ : Q.IsSymm) (hS : S.IsSymm) :
    (riccatiControlRHS A Φ Q S).IsSymm := by
  simp only [riccatiControlRHS_def, Matrix.IsSymm, transpose_add, transpose_sub, transpose_mul,
    transpose_neg, transpose_transpose, Matrix.neg_mul, hS.eq, hΦ.eq, hQ.eq, Matrix.mul_assoc]
  abel

/-- Predicate asserting that `S : ℝ → Matrix ι ι ℝ` is a backward Carathéodory solution on
`[0, T]` of the LQG control Riccati equation `S' = -Aᵀ S - S A - S Φ S + Q` with terminal value
`S T = -Q_ψ`. -/
def IsControlRiccatiSolOn (A Φ Q : ℝ → Matrix ι ι ℝ) (Q_ψ : Matrix ι ι ℝ) (T : ℝ)
    (S : ℝ → Matrix ι ι ℝ) : Prop :=
  AbsolutelyContinuousOnInterval S 0 T ∧ S T = -Q_ψ ∧
    ∀ t ∈ Icc 0 T, S t = -Q_ψ - ∫ s in t..T, riccatiControlRHS (A s) (Φ s) (Q s) (S s)

/-- Definitional unfolding of `IsControlRiccatiSolOn`. -/
theorem isControlRiccatiSolOn_def (A Φ Q : ℝ → Matrix ι ι ℝ) (Q_ψ : Matrix ι ι ℝ) (T : ℝ)
    (S : ℝ → Matrix ι ι ℝ) :
    IsControlRiccatiSolOn A Φ Q Q_ψ T S =
      (AbsolutelyContinuousOnInterval S 0 T ∧ S T = -Q_ψ ∧
        ∀ t ∈ Icc 0 T, S t = -Q_ψ - ∫ s in t..T, riccatiControlRHS (A s) (Φ s) (Q s) (S s)) :=
  rfl

@[simp, grind =]
theorem isControlRiccatiSolOn_iff (A Φ Q : ℝ → Matrix ι ι ℝ) (Q_ψ : Matrix ι ι ℝ) (T : ℝ)
    (S : ℝ → Matrix ι ι ℝ) :
    IsControlRiccatiSolOn A Φ Q Q_ψ T S ↔
      AbsolutelyContinuousOnInterval S 0 T ∧ S T = -Q_ψ ∧
        ∀ t ∈ Icc 0 T, S t = -Q_ψ - ∫ s in t..T, riccatiControlRHS (A s) (Φ s) (Q s) (S s) :=
  Iff.rfl

/-- Continuity of any solution of `IsControlRiccatiSolOn` on `[0, T]`. -/
theorem IsControlRiccatiSolOn.continuousOn {A Φ Q : ℝ → Matrix ι ι ℝ} {Q_ψ : Matrix ι ι ℝ}
    {T : ℝ} {S : ℝ → Matrix ι ι ℝ} (hT : 0 ≤ T) (hS : IsControlRiccatiSolOn A Φ Q Q_ψ T S) :
    ContinuousOn S (Icc 0 T) := by
  have h := hS.1.continuousOn
  rw [uIcc_of_le hT] at h
  exact h

private lemma measurePreserving_sub_left_restrict_Icc' (a b : ℝ) :
    MeasurePreserving (fun τ ↦ a + b - τ)
      (volume.restrict (Icc a b)) (volume.restrict (Icc a b)) := by
  have hpre : (fun τ ↦ a + b - τ) ⁻¹' Icc a b = Icc a b := by
    ext τ; simp only [mem_preimage, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (a + b)).restrict_preimage
    (s := Icc a b) measurableSet_Icc
  rwa [hpre] at hmp

private lemma mem_uIoc_sub_left_iff (T a b z : ℝ) :
    z ∈ uIoc (T - a) (T - b) ↔ T - max a b < z ∧ z ≤ T - min a b := by
  rcases le_total a b with hab | hab
  · have hsub : T - b ≤ T - a := by linarith
    rw [uIoc, min_eq_right hsub, max_eq_left hsub, max_eq_right hab, min_eq_left hab, mem_Ioc]
  · have hsub : T - a ≤ T - b := by linarith
    rw [uIoc, min_eq_left hsub, max_eq_right hsub, max_eq_left hab, min_eq_right hab, mem_Ioc]

private lemma absolutelyContinuousOnInterval_comp_sub_left {E : Type*} [PseudoMetricSpace E]
    {x : ℝ → E} {T : ℝ} (hT : 0 ≤ T) (hx : AbsolutelyContinuousOnInterval x 0 T) :
    AbsolutelyContinuousOnInterval (fun τ ↦ x (T - τ)) 0 T := by
  rw [absolutelyContinuousOnInterval_iff] at hx ⊢
  intro ε hε
  obtain ⟨δ, hδ, hspec⟩ := hx ε hε
  refine ⟨δ, hδ, fun E hE hlen ↦ ?_⟩
  let E' : ℕ × (ℕ → ℝ × ℝ) := (E.1, fun i ↦ (T - (E.2 i).1, T - (E.2 i).2))
  have hE' : E' ∈ AbsolutelyContinuousOnInterval.disjWithin 0 T := by
    refine ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · obtain ⟨ha, hb⟩ := hE.1 i hi
      rw [uIcc_of_le hT] at ha hb ⊢
      exact ⟨⟨by linarith [ha.2], by linarith [ha.1]⟩, ⟨by linarith [hb.2], by linarith [hb.1]⟩⟩
    · change Disjoint (uIoc (E'.2 i).1 (E'.2 i).2) (uIoc (E'.2 j).1 (E'.2 j).2)
      rw [Set.disjoint_left]
      intro z hzi hzj
      rw [mem_uIoc_sub_left_iff] at hzi hzj
      let w := min (max (E.2 i).1 (E.2 i).2) (max (E.2 j).1 (E.2 j).2)
      have hwi : w ∈ uIoc (E.2 i).1 (E.2 i).2 :=
        ⟨lt_min (by linarith) (by linarith), min_le_left _ _⟩
      have hwj : w ∈ uIoc (E.2 j).1 (E.2 j).2 :=
        ⟨lt_min (by linarith) (by linarith), min_le_right _ _⟩
      exact Set.disjoint_left.mp (hE.2 hi hj hij) hwi hwj
  have hdist_sub (a b : ℝ) : dist (T - a) (T - b) = dist a b := by
    simp only [Real.dist_eq, show (T - a) - (T - b) = -(a - b) by ring, abs_neg]
  have hlen' : ∑ i ∈ Finset.range E'.1, dist (E'.2 i).1 (E'.2 i).2 < δ := by
    simpa only [E', hdist_sub] using hlen
  exact hspec E' hE' hlen'

/-- Time-reversal equivalence: `S` solves `IsControlRiccatiSolOn A Φ Q Q_ψ T` iff
`P(τ) = -S(T - τ)` solves `IsForwardRiccatiSolOn (fun τ ↦ (A (T - τ))ᵀ) (fun τ ↦ Φ (T - τ))
(fun τ ↦ Q (T - τ)) Q_ψ T`. -/
theorem isControlRiccatiSolOn_iff_isForwardRiccatiSolOn {A Φ Q : ℝ → Matrix ι ι ℝ}
    {Q_ψ : Matrix ι ι ℝ} {T : ℝ} (hT : 0 ≤ T) {S : ℝ → Matrix ι ι ℝ} :
    IsControlRiccatiSolOn A Φ Q Q_ψ T S ↔
      IsForwardRiccatiSolOn (fun τ ↦ (A (T - τ))ᵀ) (fun τ ↦ Φ (T - τ)) (fun τ ↦ Q (T - τ))
        Q_ψ T (fun τ ↦ -S (T - τ)) := by
  constructor
  · rintro ⟨hSac, hST, hSeq⟩
    have hPac : AbsolutelyContinuousOnInterval (fun τ ↦ -S (T - τ)) 0 T :=
      (absolutelyContinuousOnInterval_comp_sub_left hT hSac).neg
    refine ⟨hPac, by simp only [sub_zero, hST, neg_neg], fun τ hτ ↦ ?_⟩
    have hTτ : T - τ ∈ Icc 0 T := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hneg : -S (T - τ) =
        Q_ψ + ∫ s in (T - τ)..T, riccatiControlRHS (A s) (Φ s) (Q s) (S s) := by
      rw [hSeq (T - τ) hTτ]; abel
    have hrev : (∫ s in (T - τ)..T, riccatiControlRHS (A s) (Φ s) (Q s) (S s)) =
        ∫ u in (0 : ℝ)..τ, riccatiControlRHS (A (T - u)) (Φ (T - u)) (Q (T - u)) (S (T - u)) := by
      simpa only [sub_zero] using
        (intervalIntegral.integral_comp_sub_left
          (fun s ↦ riccatiControlRHS (A s) (Φ s) (Q s) (S s)) T (a := 0) (b := τ)).symm
    dsimp only
    rw [hneg, hrev]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with u _
    have h := riccatiControlRHS_neg (A (T - u)) (Φ (T - u)) (Q (T - u)) (-S (T - u))
    simpa only [neg_neg] using h
  · rintro ⟨hPac, hP0, hPeq⟩
    have hSac : AbsolutelyContinuousOnInterval S 0 T := by
      have h1 := (absolutelyContinuousOnInterval_comp_sub_left hT hPac).neg
      refine h1.congr fun t _ ↦ ?_
      simp only [Pi.neg_apply, sub_sub_cancel, neg_neg]
    have hST : S T = -Q_ψ := by
      have h0 := congrArg Neg.neg hP0
      simpa only [sub_zero, neg_neg] using h0
    refine ⟨hSac, hST, fun t ht ↦ ?_⟩
    have hTt : T - t ∈ Icc 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hPt := congrArg Neg.neg (hPeq (T - t) hTt)
    simp only [sub_sub_cancel, neg_neg, neg_add_rev] at hPt
    have hrev : (∫ u in (0 : ℝ)..(T - t),
          riccatiFilterRHS (A (T - u))ᵀ (Φ (T - u)) (Q (T - u)) (-S (T - u))) =
        ∫ s in t..T, riccatiControlRHS (A s) (Φ s) (Q s) (S s) := by
      have hcongr : (∫ u in (0 : ℝ)..(T - t),
            riccatiFilterRHS (A (T - u))ᵀ (Φ (T - u)) (Q (T - u)) (-S (T - u))) =
          ∫ u in (0 : ℝ)..(T - t),
            riccatiControlRHS (A (T - u)) (Φ (T - u)) (Q (T - u)) (S (T - u)) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with u _
        have h := riccatiControlRHS_neg (A (T - u)) (Φ (T - u)) (Q (T - u)) (-S (T - u))
        simpa only [neg_neg] using h.symm
      rw [hcongr]
      simpa only [sub_sub_cancel, sub_zero] using
        intervalIntegral.integral_comp_sub_left
          (fun s ↦ riccatiControlRHS (A s) (Φ s) (Q s) (S s)) T (a := 0) (b := T - t)
    rw [hPt, hrev]; abel

/-- Named global backward Carathéodory solution of the LQG control Riccati equation
`S' = -Aᵀ S - S A - S Φ S + Q`, `S(T) = -Q_ψ` on `[0, T]` when `0 ≤ T`, `A, Φ, Q ∈ L¹`,
`Q_ψ.PosSemidef`, and `Φ(t), Q(t)` are a.e. positive semidefinite. -/
noncomputable def controlRiccatiSol (A Φ Q : ℝ → Matrix ι ι ℝ) (Q_ψ : Matrix ι ι ℝ) (T : ℝ) :
    ℝ → Matrix ι ι ℝ :=
  fun t ↦ -(forwardRiccatiSol (fun τ ↦ (A (T - τ))ᵀ) (fun τ ↦ Φ (T - τ)) (fun τ ↦ Q (T - τ))
    Q_ψ T (T - t))

@[simp, grind =]
theorem controlRiccatiSol_terminal (A Φ Q : ℝ → Matrix ι ι ℝ) (Q_ψ : Matrix ι ι ℝ) (T : ℝ) :
    controlRiccatiSol A Φ Q Q_ψ T T = -Q_ψ := by
  simp only [controlRiccatiSol, sub_self, forwardRiccatiSol_zero]

private lemma integrableOn_comp_sub_left {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {T : ℝ} (hf : IntegrableOn f (Icc 0 T)) :
    IntegrableOn (fun τ ↦ f (T - τ)) (Icc 0 T) := by
  have hmp := measurePreserving_sub_left_restrict_Icc' 0 T
  change Integrable (f ∘ fun τ ↦ T - τ) (volume.restrict (Icc 0 T))
  simpa only [zero_add] using hmp.integrable_comp_of_integrable hf

private lemma integrableOn_transpose_comp_sub_left {A : ℝ → Matrix ι ι ℝ} {T : ℝ}
    (hA : IntegrableOn A (Icc 0 T)) :
    IntegrableOn (fun τ ↦ (A (T - τ))ᵀ) (Icc 0 T) :=
  (Integrable.norm (integrableOn_comp_sub_left hA)).mono'
    (continuous_matrix_transpose'.comp_aestronglyMeasurable
      (integrableOn_comp_sub_left hA).aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ by rw [Matrix.norm_transpose])

private lemma ae_comp_sub_left {p : ℝ → Prop} {T : ℝ}
    (hp : ∀ᵐ t ∂volume.restrict (Icc 0 T), p t) :
    ∀ᵐ τ ∂volume.restrict (Icc 0 T), p (T - τ) := by
  have hmp := measurePreserving_sub_left_restrict_Icc' 0 T
  simpa only [zero_add] using hmp.quasiMeasurePreserving.ae hp

/-- `controlRiccatiSol A Φ Q Q_ψ T` solves `IsControlRiccatiSolOn A Φ Q Q_ψ T` under the standard
LQG positivity hypotheses. -/
theorem isControlRiccatiSolOn_controlRiccatiSol {A Φ Q : ℝ → Matrix ι ι ℝ} {Q_ψ : Matrix ι ι ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hA : IntegrableOn A (Icc 0 T)) (hΦ : IntegrableOn Φ (Icc 0 T))
    (hQ : IntegrableOn Q (Icc 0 T)) (hQ_ψ : Q_ψ.PosSemidef)
    (hΦ_psd : ∀ᵐ t ∂volume.restrict (Icc 0 T), (Φ t).PosSemidef)
    (hQ_psd : ∀ᵐ t ∂volume.restrict (Icc 0 T), (Q t).PosSemidef) :
    IsControlRiccatiSolOn A Φ Q Q_ψ T (controlRiccatiSol A Φ Q Q_ψ T) := by
  have hfwd := isForwardRiccatiSolOn_forwardRiccatiSol hT (integrableOn_transpose_comp_sub_left hA)
    (integrableOn_comp_sub_left hΦ) (integrableOn_comp_sub_left hQ) hQ_ψ
    (ae_comp_sub_left hΦ_psd) (ae_comp_sub_left hQ_psd)
  refine (isControlRiccatiSolOn_iff_isForwardRiccatiSolOn hT).mpr ?_
  simpa only [controlRiccatiSol, neg_neg, sub_sub_cancel] using hfwd

/-- **Uniqueness for `IsControlRiccatiSolOn` on `[0, T]`.** -/
theorem IsControlRiccatiSolOn.eqOn {A Φ Q : ℝ → Matrix ι ι ℝ} {Q_ψ : Matrix ι ι ℝ} {T : ℝ}
    {S₁ S₂ : ℝ → Matrix ι ι ℝ} (hT : 0 ≤ T) (hA : IntegrableOn A (Icc 0 T))
    (hΦ : IntegrableOn Φ (Icc 0 T)) (hQ : IntegrableOn Q (Icc 0 T))
    (h₁ : IsControlRiccatiSolOn A Φ Q Q_ψ T S₁) (h₂ : IsControlRiccatiSolOn A Φ Q Q_ψ T S₂) :
    EqOn S₁ S₂ (Icc 0 T) := by
  have hP₁ := (isControlRiccatiSolOn_iff_isForwardRiccatiSolOn hT).mp h₁
  have hP₂ := (isControlRiccatiSolOn_iff_isForwardRiccatiSolOn hT).mp h₂
  have heq := hP₁.eqOn hT (integrableOn_transpose_comp_sub_left hA)
    (integrableOn_comp_sub_left hΦ) (integrableOn_comp_sub_left hQ) hP₂
  intro t ht
  have hTt : T - t ∈ Icc 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa only [sub_sub_cancel, neg_inj] using heq hTt

/-- **Symmetry preservation for the backward LQG control Riccati equation.** -/
theorem IsControlRiccatiSolOn.isSymm {A Φ Q : ℝ → Matrix ι ι ℝ} {Q_ψ : Matrix ι ι ℝ} {T : ℝ}
    {S : ℝ → Matrix ι ι ℝ} (hT : 0 ≤ T) (hA : IntegrableOn A (Icc 0 T))
    (hΦ : IntegrableOn Φ (Icc 0 T)) (hQ : IntegrableOn Q (Icc 0 T)) (hQ_ψ : Q_ψ.IsSymm)
    (hΦ_symm : ∀ᵐ t ∂volume.restrict (Icc 0 T), (Φ t).IsSymm)
    (hQ_symm : ∀ᵐ t ∂volume.restrict (Icc 0 T), (Q t).IsSymm)
    (hS : IsControlRiccatiSolOn A Φ Q Q_ψ T S) :
    ∀ t ∈ Icc 0 T, (S t).IsSymm := by
  have hP := (isControlRiccatiSolOn_iff_isForwardRiccatiSolOn hT).mp hS
  have hPsymm := hP.isSymm hT (integrableOn_transpose_comp_sub_left hA)
    (integrableOn_comp_sub_left hΦ) (integrableOn_comp_sub_left hQ) hQ_ψ
    (ae_comp_sub_left hΦ_symm) (ae_comp_sub_left hQ_symm)
  intro t ht
  have hTt : T - t ∈ Icc 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsym := hPsymm (T - t) hTt
  simp only [sub_sub_cancel, Matrix.IsSymm, transpose_neg] at hsym ⊢
  exact neg_inj.mp hsym

/-- **Negative semidefiniteness preservation for the backward LQG control Riccati equation.**
When `Q_ψ.PosSemidef` and `Φ(t), Q(t)` are a.e. positive semidefinite on `[0, T]`, every solution
satisfies `(-S t).PosSemidef` for all `t ∈ [0, T]`. -/
theorem IsControlRiccatiSolOn.neg_posSemidef {A Φ Q : ℝ → Matrix ι ι ℝ} {Q_ψ : Matrix ι ι ℝ}
    {T : ℝ} {S : ℝ → Matrix ι ι ℝ} (hT : 0 ≤ T) (hA : IntegrableOn A (Icc 0 T))
    (hΦ : IntegrableOn Φ (Icc 0 T)) (hQ : IntegrableOn Q (Icc 0 T)) (hQ_ψ : Q_ψ.PosSemidef)
    (hΦ_psd : ∀ᵐ t ∂volume.restrict (Icc 0 T), (Φ t).PosSemidef)
    (hQ_psd : ∀ᵐ t ∂volume.restrict (Icc 0 T), (Q t).PosSemidef)
    (hS : IsControlRiccatiSolOn A Φ Q Q_ψ T S) :
    ∀ t ∈ Icc 0 T, (-S t).PosSemidef := by
  have hP := (isControlRiccatiSolOn_iff_isForwardRiccatiSolOn hT).mp hS
  have hPpsd := hP.posSemidef hT (integrableOn_transpose_comp_sub_left hA)
    (integrableOn_comp_sub_left hΦ) (integrableOn_comp_sub_left hQ) hQ_ψ
    (ae_comp_sub_left hΦ_psd) (ae_comp_sub_left hQ_psd)
  intro t ht
  have hTt : T - t ∈ Icc 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa only [sub_sub_cancel] using hPpsd (T - t) hTt

/-- **Global non-blow-up existence and negative semidefiniteness for the backward LQG control
matrix differential Riccati equation on `[0, T]`.** -/
theorem exists_isControlRiccatiSolOn {A Φ Q : ℝ → Matrix ι ι ℝ} {Q_ψ : Matrix ι ι ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hA : IntegrableOn A (Icc 0 T)) (hΦ : IntegrableOn Φ (Icc 0 T))
    (hQ : IntegrableOn Q (Icc 0 T)) (hQ_ψ : Q_ψ.PosSemidef)
    (hΦ_psd : ∀ᵐ t ∂volume.restrict (Icc 0 T), (Φ t).PosSemidef)
    (hQ_psd : ∀ᵐ t ∂volume.restrict (Icc 0 T), (Q t).PosSemidef) :
    ∃ S : ℝ → Matrix ι ι ℝ,
      IsControlRiccatiSolOn A Φ Q Q_ψ T S ∧ ∀ t ∈ Icc 0 T, (-S t).PosSemidef := by
  have hsol := isControlRiccatiSolOn_controlRiccatiSol hT hA hΦ hQ hQ_ψ hΦ_psd hQ_psd
  exact ⟨controlRiccatiSol A Φ Q Q_ψ T, hsol, hsol.neg_posSemidef hT hA hΦ hQ hQ_ψ hΦ_psd hQ_psd⟩

/-- Almost-everywhere differentiability of a backward control Riccati Carathéodory solution. -/
theorem IsControlRiccatiSolOn.ae_hasDerivAt {A Φ Q : ℝ → Matrix ι ι ℝ} {Q_ψ : Matrix ι ι ℝ}
    {T : ℝ} {S : ℝ → Matrix ι ι ℝ} (hT : 0 ≤ T) (hA : IntegrableOn A (Icc 0 T))
    (hΦ : IntegrableOn Φ (Icc 0 T)) (hQ : IntegrableOn Q (Icc 0 T))
    (hS : IsControlRiccatiSolOn A Φ Q Q_ψ T S) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt S (riccatiControlRHS (A t) (Φ t) (Q t) (S t)) t := by
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right hT
    (integrableOn_riccatiControlRHS_of_continuousOn hA hΦ hQ (hS.continuousOn hT))).mpr
      fun t ht ↦ by rw [hS.2.1]; exact hS.2.2 t ht).2

end BackwardRiccati

/-! ### 2. Matrix Trace Integration by Parts -/

section TraceIntegrationByParts

variable {ι : Type*} [Fintype ι]

/-- **Matrix trace product integration by parts on `[0, T]`.**
If `X` and `Y` are absolutely continuous matrix functions on `[0, T]` with a.e. derivatives `dX`
and `dY` on `[0, T]`, then
`(X T * Y T).trace - (X 0 * Y 0).trace = ∫ t in (0 : ℝ)..T, (dX t * Y t + X t * dY t).trace`. -/
theorem trace_mul_sub_eq_intervalIntegral {X dX Y dY : ℝ → Matrix ι ι ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hX : AbsolutelyContinuousOnInterval X 0 T)
    (hY : AbsolutelyContinuousOnInterval Y 0 T)
    (hdX : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt X (dX t) t)
    (hdY : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt Y (dY t) t) :
    (X T * Y T).trace - (X 0 * Y 0).trace =
      ∫ t in (0 : ℝ)..T, (dX t * Y t + X t * dY t).trace := by
  let trProd : Matrix ι ι ℝ × Matrix ι ι ℝ → ℝ := fun p ↦ (p.1 * p.2).trace
  have htrProd_smooth : ContDiff ℝ 1 trProd := by
    simp only [trProd, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ContDiff.mul ?_ ?_
    · exact ((continuousLinearMap_apply' i j).comp
        (ContinuousLinearMap.fst ℝ (Matrix ι ι ℝ) (Matrix ι ι ℝ))).contDiff
    · exact ((continuousLinearMap_apply' j i).comp
        (ContinuousLinearMap.snd ℝ (Matrix ι ι ℝ) (Matrix ι ι ℝ))).contDiff
  let φ : ℝ → ℝ := fun t ↦ (X t * Y t).trace
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 T :=
    (hX.prodMk hY).comp_of_contDiffAt (φ := trProd) fun _ _ ↦ htrProd_smooth.contDiffAt
  have hφ_deriv_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      deriv φ t = (dX t * Y t + X t * dY t).trace := by
    filter_upwards [hdX, hdY] with t htX htY
    have hX_entry (i j : ι) : HasDerivAt (fun r ↦ X r i j) (dX t i j) t :=
      (continuousLinearMap_apply' i j).hasFDerivAt.comp_hasDerivAt t htX
    have hY_entry (i j : ι) : HasDerivAt (fun r ↦ Y r i j) (dY t i j) t :=
      (continuousLinearMap_apply' i j).hasFDerivAt.comp_hasDerivAt t htY
    have hsum_hd : HasDerivAt (fun r ↦ ∑ i : ι, ∑ j : ι, X r i j * Y r j i)
        (∑ i : ι, ∑ j : ι, (dX t i j * Y t j i + X t i j * dY t j i)) t :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        (hX_entry i j).mul (hY_entry j i)
    have hφ_hd : HasDerivAt φ (dX t * Y t + X t * dY t).trace t := by
      refine (hsum_hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp only [Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.mul_apply,
        Finset.sum_add_distrib]
    exact hφ_hd.deriv
  calc (X T * Y T).trace - (X 0 * Y 0).trace
      = φ T - φ 0 := rfl
    _ = ∫ t in (0 : ℝ)..T, deriv φ t := (hφ_ac.integral_deriv_eq_sub).symm
    _ = ∫ t in (0 : ℝ)..T, (dX t * Y t + X t * dY t).trace := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hφ_deriv_ae] with t ht htu
        rw [uIoc_of_le hT] at htu
        exact ht ⟨htu.1.le, htu.2⟩

end TraceIntegrationByParts

/-! ### 3. Symmetric Matrix State-Space Dimensions -/

section SymmetricDimensions

/-- Type of `n × n` real symmetric matrices realized as `selfAdjoint.submodule ℝ (Matrix (Fin n)
(Fin n) ℝ)`. -/
abbrev SymmMatrix (n : ℕ) : Type :=
  selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)

/-- Augmented state space `(ℝⁿ, SymmMatrix n, SymmMatrix n)` for `(x̄, Σ, P)` in the statistical
linearization optimal control problem. -/
abbrev AugmentedSymmState (n : ℕ) : Type :=
  (Fin n → ℝ) × SymmMatrix n × SymmMatrix n

private lemma card_upperTriangle (n : ℕ) :
    Fintype.card { ij : Fin n × Fin n // ij.1 ≤ ij.2 } = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    let e : { ij : Fin (k + 1) × Fin (k + 1) // ij.1 ≤ ij.2 } ≃
        { ij : Fin k × Fin k // ij.1 ≤ ij.2 } ⊕ Fin (k + 1) :=
      { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦
          if hj : j.val < k then
            Sum.inl ⟨⟨⟨i.val, Nat.lt_of_le_of_lt hij hj⟩, ⟨j.val, hj⟩⟩, hij⟩
          else
            Sum.inr i
        invFun := fun s ↦ match s with
          | Sum.inl ⟨⟨i, j⟩, hij⟩ => ⟨⟨i.castSucc, j.castSucc⟩, hij⟩
          | Sum.inr i => ⟨⟨i, Fin.last k⟩, Fin.le_last i⟩
        left_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by
          dsimp only
          split_ifs with hj
          · ext <;> simp
          · have hjk : j.val = k :=
              Nat.le_antisymm (Nat.lt_succ_iff.mp j.isLt) (Nat.le_of_not_lt hj)
            have hjlast : j = Fin.last k := Fin.ext hjk
            subst hjlast
            rfl
        right_inv := fun s ↦ by
          cases s with
          | inl p =>
            rcases p with ⟨⟨i, j⟩, hij⟩
            dsimp only
            rw [dite_eq_left (by simpa only [Fin.val_castSucc] using j.isLt)]
            simp
          | inr i =>
            dsimp only
            rw [dite_eq_right (by simp)] }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, ih]
    have h1 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
    have h2 : 2 * ((k + 1) * (k + 1 + 1) / 2) = (k + 1) * (k + 1 + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (k + 1)).two_dvd
    have h3 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    omega

/-- Dimension of the space of `n × n` real symmetric matrices: `n * (n + 1) / 2`. -/
theorem finrank_symmMatrix (n : ℕ) :
    Module.finrank ℝ (SymmMatrix n) = n * (n + 1) / 2 := by
  have heq := (TauCeti.symmetricCoordinates n).toLinearEquiv
  rw [heq.finrank_eq, Module.finrank_fintype_fun_eq_card]
  exact card_upperTriangle n

/-- Total real dimension of the augmented statistical-linearization state `(x̄, Σ, P)` of
dimension `n`: `n + n(n + 1)/2 + n(n + 1)/2 = n(n + 2)`. -/
theorem finrank_augmentedSymmState (n : ℕ) :
    Module.finrank ℝ (AugmentedSymmState n) = n * (n + 2) := by
  change Module.finrank ℝ ((Fin n → ℝ) × SymmMatrix n × SymmMatrix n) = n * (n + 2)
  rw [Module.finrank_prod, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, finrank_symmMatrix]
  have h1 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
  have h2 : n + n * (n + 1) = n * (n + 2) := by ring
  omega

/-- Explicit linear equivalence `AugmentedSymmState n ≃ₗ[ℝ] (Fin (n * (n + 2)) → ℝ)`. -/
noncomputable def augmentedSymmStateEquiv (n : ℕ) :
    AugmentedSymmState n ≃ₗ[ℝ] (Fin (n * (n + 2)) → ℝ) :=
  LinearEquiv.ofFinrankEq (AugmentedSymmState n) (Fin (n * (n + 2)) → ℝ)
    (by rw [finrank_augmentedSymmState, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])

/-- Numerical sanity check from the 2-DOF 6-muscle planar reaching arm model (`n = 12`, total
augmented state dimension `12 * 14 = 168`). -/
theorem finrank_augmentedSymmState_twelve :
    Module.finrank ℝ (AugmentedSymmState 12) = 168 := by
  rw [finrank_augmentedSymmState]

end SymmetricDimensions

/-! ### 4. Statistical-Linearization Cost Functionals -/

section CostFunctionals

variable {n m p : ℕ}

private lemma integrableOn_continuousOn_mul_real {c g : ℝ → ℝ} {T : ℝ}
    (hc : ContinuousOn c (Icc 0 T)) (hg : IntegrableOn g (Icc 0 T)) :
    IntegrableOn (fun t ↦ c t * g t) (Icc 0 T) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ((Integrable.norm hg).const_mul (max B 0)).mono'
    ((hc.aestronglyMeasurable measurableSet_Icc).mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hB t ht).trans (le_max_left B 0)) (norm_nonneg _)

/-- Interval integrability on `0..T` of the instantaneous running cost `cost.runningCost t (x t)
(u t)` for a regular quadratic Bolza cost, continuous state trajectory `x`, and `L²` control
`u`. -/
theorem intervalIntegrable_runningCost {cost : QuadraticBolzaCost n m} {T : ℝ}
    {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    (hT : 0 ≤ T) (hcost : cost.IsRegularOn T)
    (hx : ContinuousOn x (Icc 0 T)) (hu : MemOpenLoopL2 T u) :
    IntervalIntegrable (fun t ↦ cost.runningCost t (x t) (u t)) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  have huR : IntegrableOn (fun t ↦ u t ⬝ᵥ (cost.R t *ᵥ u t)) (Icc 0 T) := by
    have hpt : (fun t ↦ u t ⬝ᵥ (cost.R t *ᵥ u t)) =
        fun t ↦ ∑ i : Fin m, ∑ j : Fin m, cost.R t i j * (u t i * u t j) := by
      ext t
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt]
    refine integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ ?_
    have hRij : ContinuousOn (fun t ↦ cost.R t i j) (Icc 0 T) :=
      (continuous_id.matrix_elem i j).comp_continuousOn hcost.1
    have huij : IntegrableOn (fun t ↦ u t i * u t j) (Icc 0 T) := by
      change Integrable (fun t ↦ u t i * u t j) (volume.restrict (Icc 0 T))
      rw [← horizonMeasure_def]
      exact (hu i).integrable_mul (hu j)
    exact integrableOn_continuousOn_mul_real hRij huij
  have hxQ_cont : ContinuousOn
      (fun t ↦ x t ⬝ᵥ (cost.Q t *ᵥ x t) + cost.q t ⬝ᵥ x t) (Icc 0 T) := by
    have hpt : (fun t ↦ x t ⬝ᵥ (cost.Q t *ᵥ x t) + cost.q t ⬝ᵥ x t) =
        fun t ↦ (∑ i : Fin n, ∑ j : Fin n, x t i * (cost.Q t i j * x t j)) +
          ∑ i : Fin n, cost.q t i * x t i := by
      ext t
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hpt]
    refine ContinuousOn.add
      (continuousOn_finsetSum Finset.univ fun i _ ↦
        continuousOn_finsetSum Finset.univ fun j _ ↦
          ((continuous_apply i).comp_continuousOn hx).mul
            (((continuous_id.matrix_elem i j).comp_continuousOn hcost.2.1).mul
              ((continuous_apply j).comp_continuousOn hx)))
      (continuousOn_finsetSum Finset.univ fun i _ ↦
        ((continuous_apply i).comp_continuousOn hcost.2.2.1).mul
          ((continuous_apply i).comp_continuousOn hx))
  have hxQ : IntegrableOn (fun t ↦ x t ⬝ᵥ (cost.Q t *ᵥ x t) + cost.q t ⬝ᵥ x t) (Icc 0 T) :=
    hxQ_cont.integrableOn_Icc
  have hru : IntegrableOn (fun t ↦ cost.r t ⬝ᵥ u t) (Icc 0 T) := by
    have hpt : (fun t ↦ cost.r t ⬝ᵥ u t) = fun t ↦ ∑ j : Fin m, cost.r t j * u t j :=
      funext fun _ ↦ rfl
    rw [hpt]
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    have hrj : ContinuousOn (fun t ↦ cost.r t j) (Icc 0 T) :=
      (continuous_apply j).comp_continuousOn hcost.2.2.2.1
    have huj : IntegrableOn (fun t ↦ u t j) (Icc 0 T) := by
      change Integrable (fun t ↦ u t j) (volume.restrict (Icc 0 T))
      rw [← horizonMeasure_def]
      exact (hu j).integrable one_le_two
    exact integrableOn_continuousOn_mul_real hrj huj
  have hsum := (huR.add hxQ).add hru
  refine hsum.congr_fun (fun t _ ↦ ?_) measurableSet_Icc
  simp only [Pi.add_apply, QuadraticBolzaCost.runningCost_apply]
  ring

/-- Interval integrability on `0..T` of `t ↦ ((L t)ᵀ * R t * L t * Sgm t).trace` for continuous
`R`, `Sgm` on `[0, T]` and `L²` feedback gain `L`. -/
theorem intervalIntegrable_trace_gain_quad {T : ℝ}
    {R : ℝ → Matrix (Fin m) (Fin m) ℝ} {L : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {Sgm : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hT : 0 ≤ T) (hR : ContinuousOn R (Icc 0 T)) (hL : MemGainL2 T L)
    (hSgm : ContinuousOn Sgm (Icc 0 T)) :
    IntervalIntegrable (fun t ↦ ((L t)ᵀ * R t * L t * Sgm t).trace) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  have hpt : (fun t ↦ ((L t)ᵀ * R t * L t * Sgm t).trace) =
      fun t ↦ ∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin m, ∑ a : Fin m,
        (R t a b * Sgm t j i) * (L t a i * L t b j) := by
    ext t
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hpt]
  refine integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦
        integrable_finsetSum Finset.univ fun a _ ↦ ?_
  have hc : ContinuousOn (fun t ↦ R t a b * Sgm t j i) (Icc 0 T) :=
    ((continuous_id.matrix_elem a b).comp_continuousOn hR).mul
      ((continuous_id.matrix_elem j i).comp_continuousOn hSgm)
  have hLL : IntegrableOn (fun t ↦ L t a i * L t b j) (Icc 0 T) := by
    change Integrable (fun t ↦ L t a i * L t b j) (volume.restrict (Icc 0 T))
    rw [← horizonMeasure_def]
    exact (hL a i).integrable_mul (hL b j)
  exact integrableOn_continuousOn_mul_real hc hLL

/-- Covariance-driven linear-quadratic cost increment
$$\Delta J = \mathrm{tr}\bigl(Q_\psi (\Sigma(T) + P(T))\bigr) +
  \int_0^T \Bigl(\mathrm{tr}\bigl(L(t)^\top R(t) L(t) \Sigma(t)\bigr) +
    \mathrm{tr}\bigl(Q(t)(\Sigma(t) + P(t))\bigr)\Bigr)\,dt$$
associated with feedback gain $L$, filtering error covariance $P$, and estimator covariance
$\Sigma$. -/
noncomputable def deltaJ (cost : QuadraticBolzaCost n m) (T : ℝ)
    (L : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (P Sgm : ℝ → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (cost.Q_ψ * (Sgm T + P T)).trace +
    ∫ t in (0 : ℝ)..T, (((L t)ᵀ * cost.R t * L t * Sgm t).trace +
      (cost.Q t * (Sgm t + P t)).trace)

/-- Definitional unfolding of `deltaJ`. -/
theorem deltaJ_def (cost : QuadraticBolzaCost n m) (T : ℝ)
    (L : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (P Sgm : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    deltaJ cost T L P Sgm =
      (cost.Q_ψ * (Sgm T + P T)).trace +
        ∫ t in (0 : ℝ)..T, (((L t)ᵀ * cost.R t * L t * Sgm t).trace +
          (cost.Q t * (Sgm t + P t)).trace) := rfl

/-- Statistical-linearization approximated Bolza cost
$\mathcal{J}_{\mathrm{app}}(u^{\mathrm{ol}}, L)$ obtained by substituting the nominal mean
$m^{\mathrm{ol}}$ for both state and estimator means, $\Sigma + P$ for the state covariance, and
$\Sigma$ for the estimator covariance in `quadraticMomentCost`. -/
noncomputable def statLinApproxCost (cost : QuadraticBolzaCost n m) (T : ℝ)
    (m_ol : ℝ → Fin n → ℝ) (u_ol : ℝ → Fin m → ℝ)
    (L : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (P Sgm : ℝ → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  quadraticMomentCost cost T u_ol L m_ol m_ol m_ol (fun t ↦ Sgm t + P t) Sgm

/-- Definitional unfolding of `statLinApproxCost`. -/
theorem statLinApproxCost_def (cost : QuadraticBolzaCost n m) (T : ℝ)
    (m_ol : ℝ → Fin n → ℝ) (u_ol : ℝ → Fin m → ℝ)
    (L : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (P Sgm : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    statLinApproxCost cost T m_ol u_ol L P Sgm =
      quadraticMomentCost cost T u_ol L m_ol m_ol m_ol (fun t ↦ Sgm t + P t) Sgm := rfl

/-- **Decomposition of the statistical-linearization cost into nominal path cost plus
$\Delta J$.**
For $0 \le T$, regular quadratic Bolza cost `cost`, open-loop control $u^{\mathrm{ol}} \in
\mathcal{L}^2([0, T])$, feedback gain $L \in \mathcal{L}_M^2([0, T])$, and continuous trajectories
$m^{\mathrm{ol}}, P, \Sigma$ on $[0, T]$,
$$\mathcal{J}_{\mathrm{app}}(u^{\mathrm{ol}}, L) = J(m^{\mathrm{ol}}, u^{\mathrm{ol}}) +
  \Delta J(u^{\mathrm{ol}}, L).$$ -/
theorem statLinApproxCost_eq_pathCost_add_deltaJ
    {cost : QuadraticBolzaCost n m} {T : ℝ} {m_ol : ℝ → Fin n → ℝ}
    {u_ol : ℝ → Fin m → ℝ} {L : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {P Sgm : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hT : 0 ≤ T) (hcost : cost.IsRegularOn T)
    (hu : MemOpenLoopL2 T u_ol) (hL : MemGainL2 T L)
    (hm_ol : ContinuousOn m_ol (Icc 0 T))
    (hP : ContinuousOn P (Icc 0 T)) (hSgm : ContinuousOn Sgm (Icc 0 T)) :
    statLinApproxCost cost T m_ol u_ol L P Sgm =
      cost.pathCost T m_ol u_ol + deltaJ cost T L P Sgm := by
  have hRun_int : IntervalIntegrable (fun t ↦ cost.runningCost t (m_ol t) (u_ol t)) volume 0 T :=
    intervalIntegrable_runningCost hT hcost hm_ol hu
  have hGain_int : IntervalIntegrable
      (fun t ↦ ((L t)ᵀ * cost.R t * L t * Sgm t).trace) volume 0 T :=
    intervalIntegrable_trace_gain_quad hT hcost.1 hL hSgm
  have hState_cont : ContinuousOn (fun t ↦ (cost.Q t * (Sgm t + P t)).trace) (Icc 0 T) :=
    (continuousLinearMap_trace' (Fin n)).continuous.comp_continuousOn
      (continuous_matrix_mul'.comp_continuousOn (hcost.2.1.prodMk (hSgm.add hP)))
  have hState_int : IntervalIntegrable
      (fun t ↦ (cost.Q t * (Sgm t + P t)).trace) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hState_cont.integrableOn_Icc
  have hDelta_int := hGain_int.add hState_int
  rw [statLinApproxCost_def, quadraticMomentCost_def, QuadraticBolzaCost.pathCost_apply,
    QuadraticBolzaCost.terminalCost_apply, deltaJ_def]
  have hcongr : (∫ t in (0 : ℝ)..T,
        ((u_ol t + L t *ᵥ (m_ol t - m_ol t)) ⬝ᵥ
            (cost.R t *ᵥ (u_ol t + L t *ᵥ (m_ol t - m_ol t))) +
          ((L t)ᵀ * cost.R t * L t * Sgm t).trace +
          m_ol t ⬝ᵥ (cost.Q t *ᵥ m_ol t) + (cost.Q t * (Sgm t + P t)).trace +
          cost.q t ⬝ᵥ m_ol t + cost.r t ⬝ᵥ u_ol t +
          cost.r t ⬝ᵥ (L t *ᵥ (m_ol t - m_ol t)))) =
      ∫ t in (0 : ℝ)..T, (cost.runningCost t (m_ol t) (u_ol t) +
        (((L t)ᵀ * cost.R t * L t * Sgm t).trace + (cost.Q t * (Sgm t + P t)).trace)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [sub_self, mulVec_zero, add_zero, dotProduct_zero,
      QuadraticBolzaCost.runningCost_apply]
    ring
  rw [hcongr, intervalIntegral.integral_add hRun_int hDelta_int]
  ring

/-- Deterministic equivalent optimal cost functional
$$\mathcal{J}^*_{\mathrm{app}}(u^{\mathrm{ol}}) = \psi(m^{\mathrm{ol}}(T)) +
  \mathrm{tr}(Q_\psi P(T)) + \int_0^T \Bigl(\ell(t, m^{\mathrm{ol}}(t), u^{\mathrm{ol}}(t)) +
    \mathrm{tr}\bigl(Q(t) P(t) - P(t) C(t)^\top (H(t) H(t)^\top)^{-1} C(t) P(t) S(t)\bigr)
  \Bigr)\,dt$$
on the augmented deterministic trajectory $(m^{\mathrm{ol}}, P, S)$. -/
noncomputable def approxOptimalCost (cost : QuadraticBolzaCost n m) (T : ℝ)
    (m_ol : ℝ → Fin n → ℝ) (u_ol : ℝ → Fin m → ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (H : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (P S : ℝ → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  cost.terminalCost (m_ol T) + (cost.Q_ψ * P T).trace +
    ∫ t in (0 : ℝ)..T, (cost.runningCost t (m_ol t) (u_ol t) +
      (cost.Q t * P t - P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t * S t).trace)

/-- Definitional unfolding of `approxOptimalCost`. -/
theorem approxOptimalCost_def (cost : QuadraticBolzaCost n m) (T : ℝ)
    (m_ol : ℝ → Fin n → ℝ) (u_ol : ℝ → Fin m → ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (H : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (P S : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    approxOptimalCost cost T m_ol u_ol C H P S =
      cost.terminalCost (m_ol T) + (cost.Q_ψ * P T).trace +
        ∫ t in (0 : ℝ)..T, (cost.runningCost t (m_ol t) (u_ol t) +
          (cost.Q t * P t - P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t * S t).trace) := rfl

/-- Decomposition of `approxOptimalCost` into `cost.pathCost T m_ol u_ol` plus the LQG Riccati
trace functional whenever both running integrands are interval integrable on `0..T`. -/
theorem approxOptimalCost_eq_pathCost_add_of_intervalIntegrable
    {cost : QuadraticBolzaCost n m} {T : ℝ} {m_ol : ℝ → Fin n → ℝ}
    {u_ol : ℝ → Fin m → ℝ} {C : ℝ → Matrix (Fin p) (Fin n) ℝ}
    {H : ℝ → Matrix (Fin p) (Fin p) ℝ} {P S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hRun : IntervalIntegrable (fun t ↦ cost.runningCost t (m_ol t) (u_ol t)) volume 0 T)
    (hLQG : IntervalIntegrable (fun t ↦
      (cost.Q t * P t - P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t * S t).trace) volume 0 T) :
    approxOptimalCost cost T m_ol u_ol C H P S =
      cost.pathCost T m_ol u_ol + ((cost.Q_ψ * P T).trace +
        ∫ t in (0 : ℝ)..T,
          (cost.Q t * P t - P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t * S t).trace) := by
  rw [approxOptimalCost_def, QuadraticBolzaCost.pathCost_apply,
    intervalIntegral.integral_add hRun hLQG]
  ring

/-- **Decomposition of `approxOptimalCost` into nominal path cost plus optimal LQG cost.**
Under `0 ≤ T`, Hypothesis $(H)$, $u^{\mathrm{ol}} \in \mathcal{L}^2([0, T])$, continuous
trajectories $m^{\mathrm{ol}}, C, H, P, S$ on $[0, T]$, and pointwise invertibility of $H(t)$ on
$[0, T]$, `approxOptimalCost` splits as `cost.pathCost T m_ol u_ol` plus the optimal LQG trace
cost. -/
theorem approxOptimalCost_eq_pathCost_add
    {cost : QuadraticBolzaCost n m} {T : ℝ} {m_ol : ℝ → Fin n → ℝ}
    {u_ol : ℝ → Fin m → ℝ} {C : ℝ → Matrix (Fin p) (Fin n) ℝ}
    {H : ℝ → Matrix (Fin p) (Fin p) ℝ} {P S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hT : 0 ≤ T) (hcost : cost.IsRegularOn T)
    (hu : MemOpenLoopL2 T u_ol) (hm_ol : ContinuousOn m_ol (Icc 0 T))
    (hC : ContinuousOn C (Icc 0 T)) (hH : ContinuousOn H (Icc 0 T))
    (hH_unit : ∀ t ∈ Icc 0 T, IsUnit (H t))
    (hP : ContinuousOn P (Icc 0 T)) (hS : ContinuousOn S (Icc 0 T)) :
    approxOptimalCost cost T m_ol u_ol C H P S =
      cost.pathCost T m_ol u_ol + ((cost.Q_ψ * P T).trace +
        ∫ t in (0 : ℝ)..T,
          (cost.Q t * P t - P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t * S t).trace) := by
  refine approxOptimalCost_eq_pathCost_add_of_intervalIntegrable
    (intervalIntegrable_runningCost hT hcost hm_ol hu) ?_
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  have hHH_cont : ContinuousOn (fun t ↦ H t * (H t)ᵀ) (Icc 0 T) :=
    continuous_matrix_mul'.comp_continuousOn
      (hH.prodMk (continuous_matrix_transpose'.comp_continuousOn hH))
  have hHH_inv_cont : ContinuousOn (fun t ↦ (H t * (H t)ᵀ)⁻¹) (Icc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict] at hHH_cont ⊢
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    have hdet : (H x.1 * (H x.1)ᵀ).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
        ((posDef_mul_transpose_self_of_isUnit (hH_unit x.1 x.2)).isUnit))
    exact hHH_cont.continuousAt.matrix_inv hdet
  have hCT : ContinuousOn (fun t ↦ (C t)ᵀ) (Icc 0 T) :=
    continuous_matrix_transpose'.comp_continuousOn hC
  have hQP : ContinuousOn (fun t ↦ cost.Q t * P t) (Icc 0 T) :=
    continuous_matrix_mul'.comp_continuousOn (hcost.2.1.prodMk hP)
  have h1 : ContinuousOn (fun t ↦ P t * (C t)ᵀ) (Icc 0 T) :=
    continuous_matrix_mul'.comp_continuousOn (hP.prodMk hCT)
  have h2 : ContinuousOn (fun t ↦ P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹) (Icc 0 T) :=
    continuous_matrix_mul'.comp_continuousOn (h1.prodMk hHH_inv_cont)
  have h3 : ContinuousOn (fun t ↦ P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t) (Icc 0 T) :=
    continuous_matrix_mul'.comp_continuousOn (h2.prodMk hC)
  have h4 : ContinuousOn (fun t ↦ P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t) (Icc 0 T) :=
    continuous_matrix_mul'.comp_continuousOn (h3.prodMk hP)
  have h5 : ContinuousOn
      (fun t ↦ P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t * S t) (Icc 0 T) :=
    continuous_matrix_mul'.comp_continuousOn (h4.prodMk hS)
  exact ((continuousLinearMap_trace' (Fin n)).continuous.comp_continuousOn
    (hQP.sub h5)).integrableOn_Icc

end CostFunctionals

end Papers.arxiv_2603_04994
