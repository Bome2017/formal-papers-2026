module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Elena Magnanini, "Spatial
   Coagulation Systems with Mercer Kernels: Replicator Dynamics and Gelation",
   arXiv:2606.22967v1, https://arxiv.org/abs/2606.22967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22967.Defs
public import PaperLib.Analysis.Coagulation.Replicator

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Moment Conservation, Second-Moment ODEs, and Recursive Duhamel Representation

This module formalizes the first half of Section 3 (`\label{sec:results}`, `main.tex` lines
395--452) and its proofs in Section 4 (`\label{sec:proofs}`, `main.tex` lines 836--1022) of
Ivan Kryven and Elena Magnanini, *Spatial Coagulation Systems with Mercer Kernels: Replicator
Dynamics and Gelation* (`arXiv:2606.22967v1`), on canonical `Coagulation.*` carriers and
`PreGelationSystem` trajectories:

1. **Moment conservation and second-moment ODEs**: first-moment
   monotonicity without `(A1)`, Tonelli identities and absolute derivative bound, sitewise and
   global mass conservation, local and global second-moment ODEs, strict derivative positivity
   and strict
   monotonicity when $G > 0$ (`main.tex` lines 450--452), and third- and fourth-moment Grönwall
   propagation.
2. **Triangular ODEs, Duhamel recursion, uniqueness, and Borel--Tanner closed form**: local
depletion rate $p(x)$, triangular source
   $g_k(x, t)$, triangular linear ODE,
   recursive Duhamel and monomer decay formulas, pure-integral formula for
   $k \ge 2$ under monodisperse initial data, agreement with `Coagulation.spatialRecSeq`,
   uniqueness on $[0, T_1)$ and $[0, t_{\mathrm{gel}})$, and Borel--Tanner specialization when
   $p(x) \equiv \bar{p}$.

## Main declarations

* `Papers.arxiv_2606_22967.summable_and_tsum_mul_abs_derivWithin_le`,
  `Papers.arxiv_2606_22967.hasSum_mul_spatialCoagRHS_zero`,
  `localMoment_one_eq_monodisperse`: `\label{eq:abs-der-bound}`, and `\label{eq:consm1}`.
* `Papers.arxiv_2606_22967.hasDerivWithinAt_localMoment_two_of_justification`,
  `Papers.arxiv_2606_22967.hasDerivWithinAt_globalMoment_two_of_justification`,
  `Papers.arxiv_2606_22967.strictMonoOn_globalMoment_two_of_posKernel`:
  `\label{eq:m2-local-prop}`, and strict monotonicity when $G > 0$.
* `Papers.arxiv_2606_22967.derivWithin_add_mul_localDepletionRate_eq`,
  `Papers.arxiv_2606_22967.lam_eq_duhamel_of_conditionA1`,
  `Papers.arxiv_2606_22967.lam_eq_pure_integral_of_monodisperse`,
  `Papers.arxiv_2606_22967.PreGelationSystem.borelTanner_closed_form`:
  `\label{eq:triangular-thm}`, and Borel--Tanner closed form.

## Source correspondence

* `\label{prop:moment-equations}`, `\label{consm1}`
  (`main.tex:400-411`, `450-452`, `836-969`): Section 3.1 and Section 3.3 declarations.
* `\label{thm:spatial-multiplicative}`,
  `\label{lambdak}` (`main.tex:416-446`, `980-1022`): Section 3.2 and Section 3.3 declarations.

## Formalization Notes

None in this module. (Under normalized monodisperse initial data `\eqref{IC}`,
`PreGelationSystem.moment_two_evolution` derives `(A1)` and `(A2)` automatically; the unbundled
general-data ODE theorems take `HasMomentJustification`, matching `main.tex:925` with bundled
size-series control.)
-/

@[expose] public section

namespace Papers.arxiv_2606_22967

open Coagulation Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Section 3.1: Moment Conservation, Tonelli Bounds, and Second-Moment ODEs -/

section MomentEquations

variable {S : Type*}

/-- Without `(A1)`, any classical solution with nonnegative kernel and finite initial mass has
finite, nonincreasing local and global first moments on $[0, T_1)$. -/
theorem first_moments_le_init {G : S → S → ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : ∀ x y, 0 ≤ G x y)
    (hIC1 : globalMomentENN lam 1 0 < ⊤) {t : ℝ} (ht : t ∈ Ico 0 T₁) :
    (∀ x : S, localMomentENN lam 1 x t < ⊤ ∧ localMoment lam 1 x t ≤ localMoment lam 1 x 0) ∧
      globalMomentENN lam 1 t < ⊤ ∧ globalMoment lam 1 t ≤ globalMoment lam 1 0 :=
  ⟨fun x ↦ localMoment_one_le_init hsol hG (fun y ↦ ENNReal.lt_top_of_tsum_ne_top hIC1.ne y) ht x,
    globalMoment_one_le_init hsol hG hIC1 ht⟩

private lemma spatialCoagGain_nonneg {G : S → S → ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : ∀ x y, 0 ≤ G x y)
    {t : ℝ} (ht : t ∈ Ico 0 T₁) (i : ℕ+) (x : S) : 0 ≤ spatialCoagGain G lam t i x := by
  rw [spatialCoagGain_def]
  exact tsum_nonneg fun y ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (by positivity) (by positivity)) (hG x y)) (hsol.1 t ht j x))
    (hsol.1 t ht (i - j) y)

private lemma spatialCoagLoss_nonneg {G : S → S → ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : ∀ x y, 0 ≤ G x y)
    {t : ℝ} (ht : t ∈ Ico 0 T₁) (i : ℕ+) (x : S) : 0 ≤ spatialCoagLoss G lam t i x := by
  rw [spatialCoagLoss_def]
  exact mul_nonneg (mul_nonneg (by positivity) (hsol.1 t ht i x))
    (tsum_nonneg fun y ↦ tsum_nonneg fun j ↦
      mul_nonneg (mul_nonneg (by positivity) (hG x y)) (hsol.1 t ht j y))

private lemma tendsto_finsetSum {ι α : Type*} {l : Filter α} (U : Finset ι) {f : ι → α → ℝ}
    {g : ι → ℝ} (hf : ∀ i ∈ U, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ U, f i a) l (𝓝 (∑ i ∈ U, g i)) := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simpa [Finset.sum_insert hi] using (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Tonelli convolution identity (`main.tex` lines 852--866 and 903--912) for the mass-weighted
coagulation gain series under `(A1)`. -/
theorem hasSum_mul_spatialCoagGain {G : S → S → ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : ∀ x y, 0 ≤ G x y)
    (hA1 : HasConditionA1 G lam T₁) {t : ℝ} (ht : t ∈ Ico 0 T₁) (x : S) :
    HasSum (fun i : ℕ+ ↦ ((i : ℕ) : ℝ) * spatialCoagGain G lam t i x)
      (∑' y : S, G x y * localMoment lam 2 x t * localMoment lam 1 y t) := by
  let f : ℕ+ → ℝ := fun i ↦ ((i : ℕ) : ℝ) * spatialCoagGain G lam t i x
  let L : ℝ := ∑' y : S, G x y * localMoment lam 2 x t * localMoment lam 1 y t
  have hf_nn (i : ℕ+) : 0 ≤ f i :=
    mul_nonneg (by positivity) (spatialCoagGain_nonneg hsol hG ht i x)
  have hy_sum : Summable fun y : S ↦ G x y * localMoment lam 2 x t * localMoment lam 1 y t :=
    ((hA1.2.2 x).hasSum ht).summable
  have hm2_sum : Summable fun j : ℕ+ ↦ ((j : ℕ) : ℝ) ^ 2 * lam t j x :=
    (localMomentENN_lt_top_iff (fun j ↦ hsol.1 t ht j x)).1 (hA1.1 t ht x).2
  have hm1_sum (y : S) : Summable fun z : ℕ+ ↦ ((z : ℕ) : ℝ) * lam t z y := by
    simpa only [pow_one] using
      (localMomentENN_lt_top_iff (fun z ↦ hsol.1 t ht z y)).1 (hA1.1 t ht y).1
  have hnn_term (y : S) (j z : ℕ+) :
      0 ≤ ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam t j x * lam t z y :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
      (hG x y)) (hsol.1 t ht j x)) (hsol.1 t ht z y)
  have hpart_eq (N : ℕ+) : ∑ i ∈ Finset.Icc (1 : ℕ+) N, f i =
      ∑' y : S, ∑ j ∈ Finset.Icc (1 : ℕ+) N,
        ∑ z ∈ (Finset.Icc (1 : ℕ+) N).filter (fun z : ℕ+ ↦ j + z ≤ N),
          ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam t j x * lam t z y := by
    simpa [f] using sum_Icc_pow_mul_spatialCoagGain hsol ht (m := 1) le_rfl N x
  have hterm_le (N : ℕ+) (y : S) :
      (∑ j ∈ Finset.Icc (1 : ℕ+) N,
        ∑ z ∈ (Finset.Icc (1 : ℕ+) N).filter (fun z : ℕ+ ↦ j + z ≤ N),
          ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam t j x * lam t z y) ≤
        G x y * localMoment lam 2 x t * localMoment lam 1 y t := by
    refine (Finset.sum_le_sum
      (g := fun j : ℕ+ ↦ G x y * (((j : ℕ) : ℝ) ^ 2 * lam t j x) * localMoment lam 1 y t)
      fun j _ ↦ ?_).trans ?_
    · rw [show (∑ z ∈ (Finset.Icc (1 : ℕ+) N).filter (fun z : ℕ+ ↦ j + z ≤ N),
          ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam t j x * lam t z y) =
          G x y * (((j : ℕ) : ℝ) ^ 2 * lam t j x) *
            ∑ z ∈ (Finset.Icc (1 : ℕ+) N).filter (fun z : ℕ+ ↦ j + z ≤ N),
              ((z : ℕ) : ℝ) * lam t z y by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (hG x y) (mul_nonneg (by positivity) (hsol.1 t ht j x)))
      simpa only [localMoment_def, pow_one] using (hm1_sum y).sum_le_tsum _ fun z _ ↦
        mul_nonneg (by positivity) (hsol.1 t ht z y)
    · rw [← Finset.sum_mul, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hG x y))
        (localMoment_nonneg fun z ↦ hsol.1 t ht z y)
      rw [localMoment_def]
      exact hm2_sum.sum_le_tsum _ fun j _ ↦ mul_nonneg (by positivity) (hsol.1 t ht j x)
  have hpart_sum_y (N : ℕ+) : Summable fun y : S ↦ ∑ j ∈ Finset.Icc (1 : ℕ+) N,
      ∑ z ∈ (Finset.Icc (1 : ℕ+) N).filter (fun z : ℕ+ ↦ j + z ≤ N),
        ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam t j x * lam t z y :=
    Summable.of_nonneg_of_le (fun y ↦ Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun z _ ↦ hnn_term y j z) (hterm_le N) hy_sum
  have hpart_le (N : ℕ+) : ∑ i ∈ Finset.Icc (1 : ℕ+) N, f i ≤ L :=
    (hpart_eq N).trans_le ((hpart_sum_y N).tsum_le_tsum (hterm_le N) hy_sum)
  have hf_sum : Summable f := summable_pnat_of_sum_Icc_le hf_nn hpart_le
  have htsum_le : ∑' i : ℕ+, f i ≤ L :=
    le_of_tendsto (tendsto_sum_Icc_pnat_tsum hf_sum) (Eventually.of_forall hpart_le)
  have hL_le : L ≤ ∑' i : ℕ+, f i := by
    refine hy_sum.tsum_le_of_sum_le fun U ↦ ?_
    have hlim_U : Tendsto (fun M : ℕ+ ↦ ∑ y ∈ U, G x y *
        (∑ j ∈ Finset.Icc (1 : ℕ+) M, ((j : ℕ) : ℝ) ^ 2 * lam t j x) *
        (∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) * lam t z y))
        atTop (𝓝 (∑ y ∈ U, G x y * localMoment lam 2 x t * localMoment lam 1 y t)) :=
      tendsto_finsetSum U fun y _ ↦ (tendsto_const_nhds.mul
        (by simpa only [localMoment_def] using tendsto_sum_Icc_pnat_tsum hm2_sum)).mul
        (by simpa only [localMoment_def, pow_one] using
          tendsto_sum_Icc_pnat_tsum (hm1_sum y))
    refine le_of_tendsto hlim_U (Eventually.of_forall fun M ↦ ?_)
    have hbox_le (y : S) : G x y *
        (∑ j ∈ Finset.Icc (1 : ℕ+) M, ((j : ℕ) : ℝ) ^ 2 * lam t j x) *
        (∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) * lam t z y) ≤
        ∑ j ∈ Finset.Icc (1 : ℕ+) (M + M),
          ∑ z ∈ (Finset.Icc (1 : ℕ+) (M + M)).filter (fun z : ℕ+ ↦ j + z ≤ M + M),
            ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam t j x * lam t z y := by
      rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum, show
        (∑ j ∈ Finset.Icc (1 : ℕ+) M, G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M,
          ((j : ℕ) : ℝ) ^ 2 * lam t j x * (((z : ℕ) : ℝ) * lam t z y)) =
        ∑ j ∈ Finset.Icc (1 : ℕ+) M, ∑ z ∈ Finset.Icc (1 : ℕ+) M,
          ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) * G x y * lam t j x * lam t z y by
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      refine (Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum_of_subset_of_nonneg
        (fun z hz ↦ ?_) fun z _ _ ↦ hnn_term y j z).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦
          Finset.sum_nonneg fun z _ ↦ hnn_term y j z)
      · rw [Finset.mem_Icc] at hj hz
        exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hz.1, hz.2.trans (PNat.lt_add_right M M).le⟩,
          add_le_add hj.2 hz.2⟩
      · rw [Finset.mem_Icc] at hj ⊢; exact ⟨hj.1, hj.2.trans (PNat.lt_add_right M M).le⟩
    exact (Finset.sum_le_sum fun y _ ↦ hbox_le y).trans
      (((hpart_sum_y (M + M)).sum_le_tsum U fun y _ ↦ Finset.sum_nonneg fun j _ ↦
        Finset.sum_nonneg fun z _ ↦ hnn_term y j z).trans
        ((hpart_eq (M + M)).symm.trans_le (hf_sum.sum_le_tsum _ fun i _ ↦ hf_nn i)))
  change HasSum f L; rw [← le_antisymm htsum_le hL_le]; exact hf_sum.hasSum

/-- Tonelli factorization (`main.tex` lines 869--875) for the mass-weighted coagulation loss series
under `(A1)`. -/
theorem hasSum_mul_spatialCoagLoss {G : S → S → ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hA1 : HasConditionA1 G lam T₁)
    {t : ℝ} (ht : t ∈ Ico 0 T₁) (x : S) :
    HasSum (fun i : ℕ+ ↦ ((i : ℕ) : ℝ) * spatialCoagLoss G lam t i x)
      (∑' y : S, G x y * localMoment lam 2 x t * localMoment lam 1 y t) := by
  have hm2_hasSum : HasSum (fun i : ℕ+ ↦ ((i : ℕ) : ℝ) ^ 2 * lam t i x) (localMoment lam 2 x t) :=
    ((localMomentENN_lt_top_iff (fun i ↦ hsol.1 t ht i x)).1 (hA1.1 t ht x).2).hasSum
  have hy_eq (y : S) :
      (∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam t j y) = G x y * localMoment lam 1 y t := by
    have hm1_sum : Summable fun j : ℕ+ ↦ ((j : ℕ) : ℝ) * lam t j y := by
      simpa only [pow_one] using
        (localMomentENN_lt_top_iff (fun j ↦ hsol.1 t ht j y)).1 (hA1.1 t ht y).1
    rw [localMoment_def]; simp_rw [pow_one, ← hm1_sum.tsum_mul_left (G x y)]
    exact tsum_congr fun j ↦ by ring
  have hloss_term (i : ℕ+) : ((i : ℕ) : ℝ) * spatialCoagLoss G lam t i x =
      (((i : ℕ) : ℝ) ^ 2 * lam t i x) * ∑' y : S, G x y * localMoment lam 1 y t := by
    rw [spatialCoagLoss_def]; simp_rw [hy_eq]; ring
  have hprod : localMoment lam 2 x t * (∑' y : S, G x y * localMoment lam 1 y t) =
      ∑' y : S, G x y * localMoment lam 2 x t * localMoment lam 1 y t := by
    rw [← ((hsol.2.2.2.1 t ht x).congr hy_eq).tsum_mul_left (localMoment lam 2 x t)]
    exact tsum_congr fun y ↦ by ring
  simpa only [hloss_term, hprod] using
    hm2_hasSum.mul_right (∑' y : S, G x y * localMoment lam 1 y t)

/-- Absolute derivative series bound (`\label{eq:abs-der-bound}`, `main.tex` lines 877--885): under
`(A1)`, $\sum_{i \ge 1} i \lvert \frac{d}{dt}\lambda_t(i, x) \rvert \le
2 \sum_{y \in \mathcal{S}} G(x, y) m_2(x, t) m_1(y, t)$. -/
theorem summable_and_tsum_mul_abs_derivWithin_le {G : S → S → ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : ∀ x y, 0 ≤ G x y)
    (hA1 : HasConditionA1 G lam T₁) {t : ℝ} (ht : t ∈ Ico 0 T₁) (x : S) :
    Summable (fun i : ℕ+ ↦ ((i : ℕ) : ℝ) * |derivWithin (fun s ↦ lam s i x) (Ico 0 T₁) t|) ∧
      (∑' i : ℕ+, ((i : ℕ) : ℝ) * |derivWithin (fun s ↦ lam s i x) (Ico 0 T₁) t|) ≤
        2 * ∑' y : S, G x y * localMoment lam 2 x t * localMoment lam 1 y t := by
  have hmaj := (hasSum_mul_spatialCoagGain hsol hG hA1 ht x).add
    (hasSum_mul_spatialCoagLoss hsol hA1 ht x)
  have hle (i : ℕ+) :
      ((i : ℕ) : ℝ) * |derivWithin (fun s ↦ lam s i x) (Ico 0 T₁) t| ≤
        ((i : ℕ) : ℝ) * spatialCoagGain G lam t i x +
          ((i : ℕ) : ℝ) * spatialCoagLoss G lam t i x := by
    rw [(hsol.2.2.2.2 t ht i x).derivWithin (uniqueDiffOn_Ico 0 T₁ t ht),
      spatialCoagRHS_def, ← mul_add]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
      rw [abs_of_nonneg (spatialCoagGain_nonneg hsol hG ht i x),
        abs_of_nonneg (spatialCoagLoss_nonneg hsol hG ht i x)])) (by positivity)
  have hsum := hmaj.summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (by positivity) (abs_nonneg _)) hle
  refine ⟨hsum, (hsum.tsum_le_tsum hle hmaj.summable).trans_eq ?_⟩
  rw [hmaj.tsum_eq, two_mul]

/-- Exact cancellation of the mass-weighted Smoluchowski right-hand side
(`\label{eq:M1-derivative}`, `main.tex` lines 891--918):
$\sum_{i \ge 1} i \cdot \mathrm{RHS}_t(i, x) = 0$ on $[0, T_1)$. -/
theorem hasSum_mul_spatialCoagRHS_zero {G : S → S → ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : ∀ x y, 0 ≤ G x y)
    (hA1 : HasConditionA1 G lam T₁) {t : ℝ} (ht : t ∈ Ico 0 T₁) (x : S) :
    HasSum (fun i : ℕ+ ↦ ((i : ℕ) : ℝ) * spatialCoagRHS G lam t i x) 0 := by
  have hsub := (hasSum_mul_spatialCoagGain hsol hG hA1 ht x).sub
    (hasSum_mul_spatialCoagLoss hsol hA1 ht x)
  rw [sub_self] at hsub
  exact hsub.congr_fun fun i ↦ by rw [spatialCoagRHS_def, mul_sub]

/-- Local and global first-moment conservation under `(A1)` (`\label{prop:moment-equations}`,
`main.tex` lines 401--405 and 915--918). -/
theorem moment_one_conservation {G : S → S → ℝ} {B : ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤) (hA1 : HasConditionA1 G lam T₁) :
    (∀ t ∈ Ico 0 T₁, ∀ x : S, localMoment lam 1 x t = localMoment lam 1 x 0 ∧
      HasDerivWithinAt (localMoment lam 1 x) 0 (Ico 0 T₁) t) ∧
    (∀ t ∈ Ico 0 T₁, globalMoment lam 1 t = globalMoment lam 1 0 ∧
      HasDerivWithinAt (globalMoment lam 1) 0 (Ico 0 T₁) t) := by
  have hloc : ∀ s ∈ Ico 0 T₁, ∀ x : S, localMoment lam 1 x s = localMoment lam 1 x 0 :=
    fun s hs x ↦ localMoment_one_eq_init hsol hG hIC1 hA1 hs x
  have hglob : ∀ s ∈ Ico 0 T₁, globalMoment lam 1 s = globalMoment lam 1 0 :=
    fun s hs ↦ by simp only [globalMoment_def, hloc s hs]
  exact ⟨fun t ht x ↦ ⟨hloc t ht x, (hasDerivWithinAt_const t (Ico 0 T₁) _).congr
      (fun s hs ↦ hloc s hs x) (hloc t ht x)⟩,
    fun t ht ↦ ⟨hglob t ht, (hasDerivWithinAt_const t (Ico 0 T₁) _).congr
      (fun s hs ↦ hglob s hs) (hglob t ht)⟩⟩

/-- Monodisperse first-moment conservation (`\label{prop:moment-equations}`, `main.tex` lines
402--405 and 919--923): $m_1(x, t) = \lambda_0(1, x)$ and
$M_1(t) = 1$ on $[0, T_1)$. -/
theorem localMoment_one_eq_monodisperse {G : S → S → ℝ} {B : ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC : IsMonodisperseIC (lam 0)) (hA1 : HasConditionA1 G lam T₁)
    {t : ℝ} (ht : t ∈ Ico 0 T₁) :
    (∀ x : S, localMoment lam 1 x t = lam 0 1 x) ∧ globalMoment lam 1 t = 1 := by
  have hcons := moment_one_conservation hsol hG
    ((hIC.globalMomentENN_eq_one 1).trans_lt ENNReal.one_lt_top) hA1
  exact ⟨fun x ↦ (hcons.1 t ht x).1.trans (hIC.localMoment_eq 1 x),
    (hcons.2 t ht).1.trans (hIC.globalMoment_eq_one 1)⟩

/-- Local second-moment ODE (`\label{prop:moment-equations}`,
`main.tex` line 408 and lines 925--967) and continuity under `HasMomentJustification`. -/
theorem hasDerivWithinAt_localMoment_two_of_justification {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤) (hJ : HasMomentJustification G lam T₁) :
    (∀ x : S, ContinuousOn (localMoment lam 2 x) (Ico 0 T₁)) ∧
      ∀ t ∈ Ico 0 T₁, ∀ x : S, HasDerivWithinAt (localMoment lam 2 x)
        (localMoment lam 2 x t * ∑' y : S, G x y * localMoment lam 2 y t) (Ico 0 T₁) t := by
  rcases (hasMomentJustification_def G lam T₁).1 hJ with ⟨_, hA1, hA2_pair⟩
  rcases (hasConditionA2_def G lam T₁).1 hA2_pair with ⟨hA2, hSize⟩
  exact ⟨fun x ↦ continuousOn_localMoment_two hsol hG hIC1 hA1 hA2 hSize x,
    fun _ ht x ↦ hasDerivWithinAt_localMoment_two hsol hG hIC1 hA1 hA2 hSize x ht⟩

/-- Global second-moment ODE (`\label{prop:moment-equations}`,
`main.tex` line 409 and lines 967--969), continuity, monotonicity, and positivity
$M_2(t) \ge M_2(0) > 0$ under `HasMomentJustification`. -/
theorem hasDerivWithinAt_globalMoment_two_of_justification {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤) (hJ : HasMomentJustification G lam T₁) :
    ContinuousOn (globalMoment lam 2) (Ico 0 T₁) ∧
      MonotoneOn (globalMoment lam 2) (Ico 0 T₁) ∧
      (∀ t ∈ Ico 0 T₁, HasDerivWithinAt (globalMoment lam 2)
        (∑' x : S, ∑' y : S, G x y * localMoment lam 2 x t * localMoment lam 2 y t)
        (Ico 0 T₁) t) ∧
      (0 < globalMoment lam 2 0 → ∀ t ∈ Ico 0 T₁,
        globalMoment lam 2 0 ≤ globalMoment lam 2 t ∧ 0 < globalMoment lam 2 t) := by
  rcases (hasMomentJustification_def G lam T₁).1 hJ with ⟨hT₁, hA1, hA2_pair⟩
  rcases (hasConditionA2_def G lam T₁).1 hA2_pair with ⟨hA2, hSize⟩
  have hmono := monotoneOn_globalMoment_two hsol hG hIC1 hA1 hA2 hSize
  exact ⟨continuousOn_globalMoment_two hsol hG hIC1 hA1 hA2 hSize, hmono,
    fun _ ht ↦ hasDerivWithinAt_globalMoment_two hsol hG hIC1 hA1 hA2 hSize ht,
    fun hpos t ht ↦ ⟨hmono ⟨le_rfl, hT₁⟩ ht ht.1, hpos.trans_le (hmono ⟨le_rfl, hT₁⟩ ht ht.1)⟩⟩

/-- Strict positivity of the global second-moment derivative and strict monotonicity of $M_2(t)$
when the spatial kernel is strictly positive (`main.tex` lines 450--452). -/
theorem strictMonoOn_globalMoment_two_of_posKernel {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG_pos : IsBoundedPosKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤) (hJ : HasMomentJustification G lam T₁)
    (hM2_pos : 0 < globalMoment lam 2 0) :
    (∀ t ∈ Ico 0 T₁,
      0 < ∑' x : S, ∑' y : S, G x y * localMoment lam 2 x t * localMoment lam 2 y t) ∧
      StrictMonoOn (globalMoment lam 2) (Ico 0 T₁) := by
  have hG := hG_pos.isBoundedNonnegKernel
  rcases (hasMomentJustification_def G lam T₁).1 hJ with ⟨_, _, hA2_pair⟩
  rcases (hasConditionA2_def G lam T₁).1 hA2_pair with ⟨hA2, _⟩
  have hglob := hasDerivWithinAt_globalMoment_two_of_justification hsol hG hIC1 hJ
  have hrhs_pos : ∀ t ∈ Ico 0 T₁,
      0 < ∑' x : S, ∑' y : S, G x y * localMoment lam 2 x t * localMoment lam 2 y t := by
    intro t ht
    have hM2_t_pos : 0 < globalMoment lam 2 t := (hglob.2.2.2 hM2_pos t ht).2
    have hnn_t : ∀ i z, 0 ≤ lam t i z := hsol.1 t ht
    have hm2_sum := ((globalMomentENN_lt_top_iff hnn_t).1 (hA2.1 t ht)).2
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, 0 < localMoment lam 2 x₀ t := by
      by_contra hnone; push Not at hnone
      have hzero : ∀ z : S, localMoment lam 2 z t = 0 :=
        fun z ↦ le_antisymm (hnone z) (localMoment_nonneg fun i ↦ hnn_t i z)
      simp [globalMoment_def, hzero] at hM2_t_pos
    have hy_sum (x : S) := ((hA2.2.2 x).hasSum ht).summable
    have hx_le (x : S) : (∑' y : S, G x y * localMoment lam 2 x t * localMoment lam 2 y t) ≤
        B * globalMoment lam 2 t * localMoment lam 2 x t := by
      have h1 := (hy_sum x).tsum_le_tsum
        (fun y ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hG.le x y)
          (localMoment_nonneg fun i ↦ hnn_t i x)) (localMoment_nonneg fun i ↦ hnn_t i y))
        (hm2_sum.mul_left (B * localMoment lam 2 x t))
      rw [hm2_sum.tsum_mul_left, ← globalMoment_def] at h1; linarith
    have hx_sum := Summable.of_nonneg_of_le (fun x ↦ tsum_nonneg fun y ↦ mul_nonneg
      (mul_nonneg (hG.nonneg x y) (localMoment_nonneg fun i ↦ hnn_t i x))
      (localMoment_nonneg fun i ↦ hnn_t i y)) hx_le (hm2_sum.mul_left (B * globalMoment lam 2 t))
    exact (mul_pos (mul_pos (hG_pos.pos x₀ x₀) hx₀) hx₀).trans_le
      (((hy_sum x₀).le_tsum x₀ fun y _ ↦ mul_nonneg (mul_nonneg (hG.nonneg x₀ y)
        (localMoment_nonneg fun i ↦ hnn_t i x₀)) (localMoment_nonneg fun i ↦ hnn_t i y)).trans
        (hx_sum.le_tsum x₀ fun x _ ↦ tsum_nonneg fun y ↦ mul_nonneg (mul_nonneg (hG.nonneg x y)
          (localMoment_nonneg fun i ↦ hnn_t i x)) (localMoment_nonneg fun i ↦ hnn_t i y)))
  refine ⟨hrhs_pos, strictMonoOn_of_deriv_pos (convex_Ico 0 T₁) hglob.1 fun t ht_int ↦ ?_⟩
  rw [interior_Ico] at ht_int
  have ht : t ∈ Ico 0 T₁ := Ioo_subset_Ico_self ht_int
  rw [((hglob.2.2.1 t ht).hasDerivAt (Ico_mem_nhds ht_int.1 ht_int.2)).deriv]
  exact hrhs_pos t ht

/-- Third-moment Grönwall propagation under `HasConditionA2`: if $M_3(0) < \infty$, then $M_3(t)$
remains finite on $[0, T_1)$ and satisfies
$M_3(t) \le M_3(0) \exp\bigl(3 B \int_0^t M_2(s)\,ds\bigr)$. -/
theorem globalMoment_three_propagation {G : S → S → ℝ} {B : ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤) (hIC3 : globalMomentENN lam 3 0 < ⊤)
    (hA2 : HasConditionA2 G lam T₁) {t : ℝ} (ht : t ∈ Ico 0 T₁) :
    globalMomentENN lam 3 t < ⊤ ∧ globalMoment lam 3 t ≤
      globalMoment lam 3 0 * Real.exp (3 * B * ∫ s in 0..t, globalMoment lam 2 s) :=
  let ⟨h2, _⟩ := (hasConditionA2_def G lam T₁).1 hA2
  globalMomentENN_three_le hsol hG hIC1 hIC3 h2.1 h2.2.1 ht

/-- Fourth-moment Grönwall propagation under `HasConditionA2`: if $M_4(0) < \infty$, then $M_4(t)$
remains finite on $[0, T_1)$ and satisfies
$M_4(t) \le M_4(0) \exp\bigl(7 B \int_0^t M_2(s)\,ds\bigr)$. -/
theorem globalMoment_four_propagation {G : S → S → ℝ} {B : ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤) (hIC4 : globalMomentENN lam 4 0 < ⊤)
    (hA2 : HasConditionA2 G lam T₁) {t : ℝ} (ht : t ∈ Ico 0 T₁) :
    globalMomentENN lam 4 t < ⊤ ∧ globalMoment lam 4 t ≤
      globalMoment lam 4 0 * Real.exp (7 * B * ∫ s in 0..t, globalMoment lam 2 s) :=
  let ⟨h2, _⟩ := (hasConditionA2_def G lam T₁).1 hA2
  globalMomentENN_four_le hsol hG hIC1 hIC4 h2.1 h2.2.1 ht

end MomentEquations

/-! ### Section 3.2: Triangular Linear ODEs, Duhamel Representation, and Uniqueness -/

section RecursiveRepresentation

variable {S : Type*}

/-- Under normalized monodisperse initial data, `Coagulation.localDepletionRate`
coincides with `Coagulation.spatialRecDepletion` and
$p(x) = \sum_{y \in \mathcal{S}} \lambda_0(1, y) G(x, y)$ (`main.tex` line 425). -/
theorem localDepletionRate_eq_monodisperse (G : S → S → ℝ) {lam : ℝ → ℕ+ → S → ℝ}
    (hIC : IsMonodisperseIC (lam 0)) (x : S) :
    localDepletionRate G lam x = spatialRecDepletion G (lam 0) x ∧
      localDepletionRate G lam x = ∑' y : S, lam 0 1 y * G x y := by
  have h1 : localDepletionRate G lam x = spatialRecDepletion G (lam 0) x := by
    simp only [localDepletionRate_def, spatialRecDepletion_def, hIC.localMoment_eq 1]
  exact ⟨h1, (h1.trans (spatialRecDepletion_def G (lam 0) x)).trans
    (tsum_congr fun y ↦ mul_comm (G x y) (lam 0 1 y))⟩

/-- Simplification of the coagulation loss term to $k p(x) \lambda_t(k, x)$ (`main.tex` lines
984--993) under `(A1)`. -/
theorem spatialCoagLoss_eq_mul_localDepletionRate {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤) (hA1 : HasConditionA1 G lam T₁)
    {t : ℝ} (ht : t ∈ Ico 0 T₁) (k : ℕ+) (x : S) :
    spatialCoagLoss G lam t k x = ((k : ℕ) : ℝ) * localDepletionRate G lam x * lam t k x := by
  have hp : (∑' y : S, ∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam t j y) =
      localDepletionRate G lam x := by
    rw [localDepletionRate_def]
    refine tsum_congr fun y ↦ ?_
    have hm1 : Summable fun j : ℕ+ ↦ ((j : ℕ) : ℝ) * lam t j y := by
      simpa only [pow_one] using
        (localMomentENN_lt_top_iff (fun j ↦ hsol.1 t ht j y)).1 (hA1.1 t ht y).1
    rw [← localMoment_one_eq_init hsol hG hIC1 hA1 ht y, localMoment_def]
    simp_rw [pow_one, ← hm1.tsum_mul_left (G x y)]
    exact tsum_congr fun j ↦ by ring
  rw [spatialCoagLoss_def, hp]; ring

/-- Non-homogeneous linear triangular ODE (`\label{thm:spatial-multiplicative}`, `main.tex`
lines 419--422 and 1011--1013) and homogeneous monomer ODE
($k = 1$, `main.tex` line 1003) on $[0, T_1)$. -/
theorem derivWithin_add_mul_localDepletionRate_eq {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤) (hA1 : HasConditionA1 G lam T₁)
    {t : ℝ} (ht : t ∈ Ico 0 T₁) (x : S) :
    (∀ k : ℕ+,
      HasDerivWithinAt (fun s ↦ lam s k x)
        (triangularSource G lam t k x - ((k : ℕ) : ℝ) * localDepletionRate G lam x * lam t k x)
        (Ico 0 T₁) t ∧
      derivWithin (fun s ↦ lam s k x) (Ico 0 T₁) t +
        ((k : ℕ) : ℝ) * localDepletionRate G lam x * lam t k x = triangularSource G lam t k x) ∧
    HasDerivWithinAt (fun s ↦ lam s 1 x) (-(localDepletionRate G lam x * lam t 1 x))
      (Ico 0 T₁) t ∧
    derivWithin (fun s ↦ lam s 1 x) (Ico 0 T₁) t + localDepletionRate G lam x * lam t 1 x = 0 := by
  have hk (k : ℕ+) := hasDerivWithinAt_add_mul_localDepletionRate hsol hG hIC1 hA1 ht k x
  have hdk (k : ℕ+) := (hk k).derivWithin (uniqueDiffOn_Ico 0 T₁ t ht)
  refine ⟨fun k ↦ ⟨hk k, by linarith [hdk k]⟩, by simpa [triangularSource_one] using hk 1, ?_⟩
  have h1 := hdk 1
  simp only [PNat.val_ofNat, Nat.cast_one, one_mul, triangularSource_one, zero_sub] at h1
  linarith

/-- Recursive Duhamel formula (`\label{thm:spatial-multiplicative}`,
`main.tex` lines 435--445) and monomer exponential decay (`main.tex` line 1007) under `(A1)`. -/
theorem lam_eq_duhamel_of_conditionA1 {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤) (hA1 : HasConditionA1 G lam T₁)
    {t : ℝ} (ht : t ∈ Ico 0 T₁) (x : S) :
    lam t 1 x = lam 0 1 x * Real.exp (-(t * localDepletionRate G lam x)) ∧
      ∀ k : ℕ+, lam t k x =
        Real.exp (-((k : ℕ) : ℝ) * t * localDepletionRate G lam x) *
          (lam 0 k x + ∫ s in 0..t,
            Real.exp (((k : ℕ) : ℝ) * s * localDepletionRate G lam x) *
              triangularSource G lam s k x) :=
  ⟨eq_exp_neg_mul_init_one hsol hG hIC1 hA1 ht x,
    fun k ↦ eq_exp_neg_mul_integral_triangularSource hsol hG hIC1 hA1 ht k x⟩

/-- Pure-integral recursive Duhamel formula for $k \ge 2$ (`main.tex` lines 1014--1021) and
agreement with `Coagulation.spatialRecSeq` under normalized monodisperse initial data and `(A1)`. -/
theorem lam_eq_pure_integral_of_monodisperse {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC : IsMonodisperseIC (lam 0)) (hA1 : HasConditionA1 G lam T₁)
    {t : ℝ} (ht : t ∈ Ico 0 T₁) (x : S) :
    (∀ k : ℕ+, 2 ≤ k → lam t k x =
      Real.exp (-((k : ℕ) : ℝ) * t * localDepletionRate G lam x) *
        ∫ s in 0..t, Real.exp (((k : ℕ) : ℝ) * s * localDepletionRate G lam x) *
          triangularSource G lam s k x) ∧
      ∀ k : ℕ+, lam t k x = spatialRecSeq G (lam 0) t k x := by
  have hIC1 := (hIC.globalMomentENN_eq_one 1).trans_lt ENNReal.one_lt_top
  refine ⟨fun k hk ↦ ?_,
    fun k ↦ eq_spatialRecSeq_of_isSpatialCoagSol hG hIC hsol hA1 (fun _ _ ↦ rfl) ht k x⟩
  rw [eq_exp_neg_mul_integral_triangularSource hsol hG hIC1 hA1 ht k x,
    hIC.eq_zero_of_two_le hk x, zero_add]

/-- Uniqueness of classical solutions on $[0, T_1)$ under `(A1)`. -/
theorem spatialCoagSol_unique_on_Ico {G : S → S → ℝ} {B : ℝ}
    {lam₁ lam₂ : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol₁ : IsSpatialCoagSol G lam₁ T₁) (hsol₂ : IsSpatialCoagSol G lam₂ T₁)
    (hG : IsBoundedNonnegKernel G B) (hIC1 : globalMomentENN lam₁ 1 0 < ⊤)
    (hA1₁ : HasConditionA1 G lam₁ T₁) (hA1₂ : HasConditionA1 G lam₂ T₁)
    (h0 : ∀ k x, lam₁ 0 k x = lam₂ 0 k x) :
    ∀ t ∈ Ico 0 T₁, ∀ k x, lam₁ t k x = lam₂ t k x :=
  eqOn_of_isSpatialCoagSol_eqOn_zero hsol₁ hsol₂ hG hIC1 hA1₁ hA1₂ h0

/-- Uniqueness of classical solutions on the full pre-gelation interval $[0, t_{\mathrm{gel}})$
under `(A1)`. -/
theorem spatialCoagSol_unique_lt_gelationTime {G : S → S → ℝ} {B : ℝ}
    {lam₁ lam₂ : ℝ → ℕ+ → S → ℝ}
    (hsol₁ : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam₁ → IsSpatialCoagSol G lam₁ T₁)
    (hsol₂ : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam₁ → IsSpatialCoagSol G lam₂ T₁)
    (hG : IsBoundedNonnegKernel G B) (hIC1 : globalMomentENN lam₁ 1 0 < ⊤)
    (hA1₁ : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam₁ → HasConditionA1 G lam₁ T₁)
    (hA1₂ : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ < gelationTime lam₁ → HasConditionA1 G lam₂ T₁)
    (h0 : ∀ k x, lam₁ 0 k x = lam₂ 0 k x) :
    ∀ t ∈ preGelInterval (gelationTime lam₁), ∀ k x, lam₁ t k x = lam₂ t k x := fun _ ht k x ↦
  let ⟨ht0, ht_lt⟩ := preGelInterval_def (gelationTime lam₁) ▸ ht
  eqOn_of_isSpatialCoagSol_lt_gelationTime hsol₁ hsol₂ hG hIC1 hA1₁ hA1₂ h0 ht0 ht_lt k x

/-- Explicit Borel--Tanner specialization on $[0, T_1)$ when $p(x) \equiv \bar{p}$. -/
theorem lam_eq_borelTannerSol_of_const_depletion {G : S → S → ℝ} {B pbar : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC : IsMonodisperseIC (lam 0)) (hA1 : HasConditionA1 G lam T₁)
    (hp : ∀ x : S, localDepletionRate G lam x = pbar)
    {t : ℝ} (ht : t ∈ Ico 0 T₁) (k : ℕ+) (x : S) :
    lam t k x = borelTannerSol (lam 0) pbar t k x := by
  have hp_rec : ∀ z : S, spatialRecDepletion G (lam 0) z = pbar := fun z ↦
    (localDepletionRate_eq_monodisperse G hIC z).1.symm.trans (hp z)
  rw [(lam_eq_pure_integral_of_monodisperse hsol hG hIC hA1 ht x).2 k]
  exact spatialRecSeq_eq_borelTannerSol hG hIC.nonneg
    (fun _ z hi ↦ hIC.eq_zero_of_two_le hi z) hIC.hasSum_global hp_rec ht.1 k x

end RecursiveRepresentation

/-! ### Section 3.3: Pre-Gelation Trajectory API on $[0, t_{\mathrm{gel}})$ -/

section PreGelationAPI

private lemma not_tendsto_atTop_of_le_on_Ioo {f : ℝ → ℝ} {T : ℝ} (C : ℝ) (hT : 0 < T)
    (htend : Tendsto f (𝓝[<] T) atTop) (hbdd : ∀ s ∈ Ioo 0 T, f s ≤ C) : False := by
  have hev : ∀ᶠ s in 𝓝[<] T, f s ≤ C := by
    filter_upwards [Ioo_mem_nhdsLT hT] with s hs using hbdd s hs
  have : NeBot (𝓝[<] T) := nhdsLT_neBot T
  obtain ⟨s, hs1, hs2⟩ := (hev.and (htend.eventually_ge_atTop (C + 1))).exists
  linarith

/-- Package helper extracting a pre-gelation sub-horizon $T_1 > t$ for
$t \in [0, t_{\mathrm{gel}})$. -/
theorem PreGelationSystem.exists_horizon {S : Type*} (sys : PreGelationSystem S)
    {t : ℝ} (ht : t ∈ preGelInterval (gelationTime sys.lam)) :
    ∃ T₁ : ℝ, 0 < T₁ ∧ t ∈ Ico 0 T₁ ∧ ENNReal.ofReal T₁ < gelationTime sys.lam := by
  rcases (preGelInterval_def (gelationTime sys.lam) ▸ ht) with ⟨ht0, ht_lt⟩
  obtain ⟨T₀, hT₀_lt, hT₀_fin⟩ := (lt_gelationTime_iff ht0).1 ht_lt
  have hT₀_pos : 0 < T₀ := ht0.trans_lt hT₀_lt
  exact ⟨(t + T₀) / 2, by linarith, ⟨ht0, by linarith⟩,
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hT₀_pos).2 (by linarith))
      (ofReal_le_gelationTime hT₀_pos hT₀_fin)⟩

/-- First-moment conservation along a `PreGelationSystem` on $[0, t_{\mathrm{gel}})$. -/
theorem PreGelationSystem.moment_one_conserved {S : Type*} (sys : PreGelationSystem S)
    {t : ℝ} (ht : t ∈ preGelInterval (gelationTime sys.lam)) :
    (∀ x : S, localMoment sys.lam 1 x t = localMoment sys.lam 1 x 0) ∧
      globalMoment sys.lam 1 t = globalMoment sys.lam 1 0 ∧
      (IsMonodisperseIC (sys.lam 0) →
        (∀ x : S, localMoment sys.lam 1 x t = sys.lam 0 1 x) ∧ globalMoment sys.lam 1 t = 1) := by
  obtain ⟨T₁, hT₁0, htIco, hT₁g⟩ := sys.exists_horizon ht
  have hcons := moment_one_conservation (sys.hsol T₁ hT₁0 hT₁g) sys.hG sys.hM1_init_fin
    (sys.hA1 T₁ hT₁0 hT₁g)
  exact ⟨fun x ↦ (hcons.1 t htIco x).1, (hcons.2 t htIco).1, fun hIC ↦
    localMoment_one_eq_monodisperse (sys.hsol T₁ hT₁0 hT₁g) sys.hG hIC
      (sys.hA1 T₁ hT₁0 hT₁g) htIco⟩

private lemma PreGelationSystem.moment_two_pointwise {S : Type*} (sys : PreGelationSystem S)
    {t : ℝ} (ht : t ∈ preGelInterval (gelationTime sys.lam)) :
    (∀ i x, 0 ≤ sys.lam t i x) ∧ globalMomentENN sys.lam 2 t < ⊤ ∧
      globalMoment sys.lam 2 0 ≤ globalMoment sys.lam 2 t ∧ 0 < globalMoment sys.lam 2 t ∧
      (∀ x : S, HasDerivWithinAt (localMoment sys.lam 2 x)
        (localMoment sys.lam 2 x t * ∑' y : S, sys.G x y * localMoment sys.lam 2 y t)
        (preGelInterval (gelationTime sys.lam)) t) ∧
      HasDerivWithinAt (globalMoment sys.lam 2)
        (∑' x : S, ∑' y : S, sys.G x y * localMoment sys.lam 2 x t * localMoment sys.lam 2 y t)
        (preGelInterval (gelationTime sys.lam)) t := by
  obtain ⟨T₁, hT₁0, htIco, hT₁g⟩ := sys.exists_horizon ht
  have hglob := hasDerivWithinAt_globalMoment_two_of_justification
    (sys.hsol T₁ hT₁0 hT₁g) sys.hG sys.hM1_init_fin (sys.hasMomentJustification hT₁0 hT₁g)
  exact ⟨(sys.hsol T₁ hT₁0 hT₁g).1 t htIco, (sys.hA2 T₁ hT₁0 hT₁g).1.1 t htIco,
    (hglob.2.2.2 sys.hM2_init_pos t htIco).1, (hglob.2.2.2 sys.hM2_init_pos t htIco).2,
    fun x ↦ hasDerivWithinAt_preGelInterval_of_Ico ht fun T hT_gt hT_lt ↦
      (hasDerivWithinAt_localMoment_two_of_justification
        (sys.hsol T (htIco.1.trans_lt hT_gt) hT_lt) sys.hG sys.hM1_init_fin
        (sys.hasMomentJustification (htIco.1.trans_lt hT_gt) hT_lt)).2 t ⟨htIco.1, hT_gt⟩ x,
    hasDerivWithinAt_preGelInterval_of_Ico ht fun T hT_gt hT_lt ↦
      (hasDerivWithinAt_globalMoment_two_of_justification
        (sys.hsol T (htIco.1.trans_lt hT_gt) hT_lt) sys.hG sys.hM1_init_fin
        (sys.hasMomentJustification (htIco.1.trans_lt hT_gt) hT_lt)).2.2.1 t ⟨htIco.1, hT_gt⟩⟩

/-- Local and global second-moment ODEs,
continuity, monotonicity, finiteness, and strict positivity on $[0, t_{\mathrm{gel}})$ for any
`PreGelationSystem`. -/
theorem PreGelationSystem.moment_two_evolution {S : Type*} (sys : PreGelationSystem S) :
    (∀ x : S, ContinuousOn (localMoment sys.lam 2 x) (preGelInterval (gelationTime sys.lam))) ∧
      ContinuousOn (globalMoment sys.lam 2) (preGelInterval (gelationTime sys.lam)) ∧
      MonotoneOn (globalMoment sys.lam 2) (preGelInterval (gelationTime sys.lam)) ∧
      ∀ t ∈ preGelInterval (gelationTime sys.lam),
        (∀ i x, 0 ≤ sys.lam t i x) ∧ globalMomentENN sys.lam 2 t < ⊤ ∧
        globalMoment sys.lam 2 0 ≤ globalMoment sys.lam 2 t ∧ 0 < globalMoment sys.lam 2 t ∧
        (∀ x : S, HasDerivWithinAt (localMoment sys.lam 2 x)
          (localMoment sys.lam 2 x t * ∑' y : S, sys.G x y * localMoment sys.lam 2 y t)
          (preGelInterval (gelationTime sys.lam)) t) ∧
        HasDerivWithinAt (globalMoment sys.lam 2)
          (∑' x : S, ∑' y : S, sys.G x y * localMoment sys.lam 2 x t * localMoment sys.lam 2 y t)
          (preGelInterval (gelationTime sys.lam)) t := by
  refine ⟨fun x _ ht ↦ ((sys.moment_two_pointwise ht).2.2.2.2.1 x).continuousWithinAt,
    fun _ ht ↦ (sys.moment_two_pointwise ht).2.2.2.2.2.continuousWithinAt,
    fun s hs t ht hst ↦ ?_, fun _ ht ↦ sys.moment_two_pointwise ht⟩
  obtain ⟨T₁, hT₁0, htIco, hT₁g⟩ := sys.exists_horizon ht
  exact (hasDerivWithinAt_globalMoment_two_of_justification (sys.hsol T₁ hT₁0 hT₁g) sys.hG
    sys.hM1_init_fin (sys.hasMomentJustification hT₁0 hT₁g)).2.1
    ⟨(preGelInterval_def _ ▸ hs).1, hst.trans_lt htIco.2⟩ htIco hst

/-- Third- and fourth-moment Grönwall propagation along a `PreGelationSystem` on
$[0, t_{\mathrm{gel}})$. -/
theorem PreGelationSystem.higher_moments_le {S : Type*} (sys : PreGelationSystem S)
    {t : ℝ} (ht : t ∈ preGelInterval (gelationTime sys.lam)) :
    (globalMomentENN sys.lam 3 0 < ⊤ →
      globalMomentENN sys.lam 3 t < ⊤ ∧ globalMoment sys.lam 3 t ≤
        globalMoment sys.lam 3 0 *
          Real.exp (3 * sys.B * ∫ s in 0..t, globalMoment sys.lam 2 s)) ∧
    (globalMomentENN sys.lam 4 0 < ⊤ →
      globalMomentENN sys.lam 4 t < ⊤ ∧ globalMoment sys.lam 4 t ≤
        globalMoment sys.lam 4 0 *
          Real.exp (7 * sys.B * ∫ s in 0..t, globalMoment sys.lam 2 s)) := by
  obtain ⟨T₁, hT₁0, htIco, hT₁g⟩ := sys.exists_horizon ht
  exact ⟨fun h3 ↦ globalMoment_three_propagation (sys.hsol T₁ hT₁0 hT₁g) sys.hG sys.hM1_init_fin
      h3 (sys.hA2 T₁ hT₁0 hT₁g) htIco,
    fun h4 ↦ globalMoment_four_propagation (sys.hsol T₁ hT₁0 hT₁g) sys.hG sys.hM1_init_fin
      h4 (sys.hA2 T₁ hT₁0 hT₁g) htIco⟩

/-- Recursive Duhamel formula, monomer exponential decay, and `spatialRecSeq`
agreement along a `PreGelationSystem` on $[0, t_{\mathrm{gel}})$. -/
theorem PreGelationSystem.duhamel_representation {S : Type*} (sys : PreGelationSystem S)
    {t : ℝ} (ht : t ∈ preGelInterval (gelationTime sys.lam)) (x : S) :
    sys.lam t 1 x = sys.lam 0 1 x * Real.exp (-(t * localDepletionRate sys.G sys.lam x)) ∧
      (∀ k : ℕ+, sys.lam t k x =
        Real.exp (-((k : ℕ) : ℝ) * t * localDepletionRate sys.G sys.lam x) *
          (sys.lam 0 k x + ∫ s in 0..t,
            Real.exp (((k : ℕ) : ℝ) * s * localDepletionRate sys.G sys.lam x) *
              triangularSource sys.G sys.lam s k x)) ∧
      (IsMonodisperseIC (sys.lam 0) →
        ∀ k : ℕ+, sys.lam t k x = spatialRecSeq sys.G (sys.lam 0) t k x) := by
  obtain ⟨T₁, hT₁0, htIco, hT₁g⟩ := sys.exists_horizon ht
  have hduh := lam_eq_duhamel_of_conditionA1 (sys.hsol T₁ hT₁0 hT₁g) sys.hG sys.hM1_init_fin
    (sys.hA1 T₁ hT₁0 hT₁g) htIco x
  exact ⟨hduh.1, hduh.2, fun hIC k ↦
    (lam_eq_pure_integral_of_monodisperse (sys.hsol T₁ hT₁0 hT₁g) sys.hG hIC
      (sys.hA1 T₁ hT₁0 hT₁g) htIco x).2 k⟩

/-- Any two `PreGelationSystem` trajectories sharing the same spatial kernel $G$ and initial
configuration $\lambda_0$ have identical gelation times and coincide on $[0, t_{\mathrm{gel}})$. -/
theorem PreGelationSystem.eq_of_init_eq {S : Type*} (sys₁ sys₂ : PreGelationSystem S)
    (hG_eq : sys₁.G = sys₂.G) (h0 : ∀ k x, sys₁.lam 0 k x = sys₂.lam 0 k x) :
    gelationTime sys₁.lam = gelationTime sys₂.lam ∧
      ∀ t ∈ preGelInterval (gelationTime sys₁.lam), ∀ k x, sys₁.lam t k x = sys₂.lam t k x := by
  have hno_lt : ∀ (a b : PreGelationSystem S),
      a.G = b.G → (∀ k x, a.lam 0 k x = b.lam 0 k x) →
      ¬(gelationTime a.lam < gelationTime b.lam) := by
    intro a b habG hab0 hlt
    have ha_top : gelationTime a.lam ≠ ⊤ := hlt.ne_top
    let T := (gelationTime a.lam).toReal
    have hT_pos : 0 < T := ENNReal.toReal_pos a.hgel_pos.ne' ha_top
    have ha_eq : ENNReal.ofReal T = gelationTime a.lam := ENNReal.ofReal_toReal ha_top
    obtain ⟨T₁, hT₁0, hTIco, hT₁g⟩ := b.exists_horizon ⟨hT_pos.le, ha_eq ▸ hlt⟩
    obtain ⟨C, hC⟩ := (b.hA2 T₁ hT₁0 hT₁g).1.2.1 T hTIco
    refine not_tendsto_atTop_of_le_on_Ioo C hT_pos (a.hblowup ha_top) fun s hs ↦ ?_
    have hs_a : ENNReal.ofReal s < gelationTime a.lam :=
      ha_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hT_pos).2 hs.2
    have hlam_s : ∀ k x, a.lam s k x = b.lam s k x := fun k x ↦
      eqOn_of_isSpatialCoagSol_lt_gelationTime a.hsol
        (fun T₀ hT₀0 hT₀g ↦ habG.symm ▸ b.hsol T₀ hT₀0 (hT₀g.trans hlt))
        a.hG a.hM1_init_fin a.hA1
        (fun T₀ hT₀0 hT₀g ↦ habG.symm ▸ b.hA1 T₀ hT₀0 (hT₀g.trans hlt)) hab0 hs.1.le hs_a k x
    have hm2_eq : globalMoment a.lam 2 s = globalMoment b.lam 2 s := by
      simp only [globalMoment_def, localMoment_def, hlam_s]
    exact hm2_eq ▸ hC ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩
  have hgel_eq : gelationTime sys₁.lam = gelationTime sys₂.lam :=
    le_antisymm (le_of_not_gt (hno_lt sys₂ sys₁ hG_eq.symm (fun k x ↦ (h0 k x).symm)))
      (le_of_not_gt (hno_lt sys₁ sys₂ hG_eq h0))
  exact ⟨hgel_eq, fun _ ht k x ↦
    let ⟨ht0, ht_lt⟩ := preGelInterval_def _ ▸ ht
    eqOn_of_isSpatialCoagSol_lt_gelationTime sys₁.hsol
      (fun T₀ hT₀0 hT₀g ↦ hG_eq.symm ▸ sys₂.hsol T₀ hT₀0 (hgel_eq ▸ hT₀g))
      sys₁.hG sys₁.hM1_init_fin sys₁.hA1
      (fun T₀ hT₀0 hT₀g ↦ hG_eq.symm ▸ sys₂.hA1 T₀ hT₀0 (hgel_eq ▸ hT₀g)) h0 ht0 ht_lt k x⟩

/-- Closed Borel--Tanner solution and exact gelation time along any `PreGelationSystem` with
normalized monodisperse initial data and spatially constant depletion rate $p(x) \equiv \bar{p}$. -/
theorem PreGelationSystem.borelTanner_closed_form {S : Type*} (sys : PreGelationSystem S)
    {pbar : ℝ} (hIC : IsMonodisperseIC (sys.lam 0))
    (hp : ∀ x : S, localDepletionRate sys.G sys.lam x = pbar) :
    (∀ t ∈ preGelInterval (gelationTime sys.lam), ∀ k x,
      sys.lam t k x = borelTannerSol (sys.lam 0) pbar t k x) ∧
    (∀ t ∈ preGelInterval (gelationTime sys.lam),
      globalMoment sys.lam 2 t = 1 / (1 - pbar * t)) ∧
    gelationTime sys.lam = (ENNReal.ofReal pbar)⁻¹ := by
  obtain ⟨x₀⟩ := hIC.nonempty
  have hp0 : 0 ≤ pbar := hp x₀ ▸ localDepletionRate_nonneg sys.hG.nonneg sys.hlam0_nonneg x₀
  have hp_rec : ∀ x : S, spatialRecDepletion sys.G (sys.lam 0) x = pbar := fun x ↦
    (localDepletionRate_eq_monodisperse sys.G hIC x).1.symm.trans (hp x)
  have hbt := borelTannerSol_isSpatialCoagSol sys.hG hIC.nonneg
    (fun _ z hi ↦ hIC.eq_zero_of_two_le hi z) hIC.hasSum_global hp0 hp_rec
  let tGel : ℝ≥0∞ := if 0 < pbar then ENNReal.ofReal pbar⁻¹ else ⊤
  have htGel_eq : tGel = (ENNReal.ofReal pbar)⁻¹ := by
    dsimp [tGel]; split_ifs with hp_pos
    · exact ENNReal.ofReal_inv_of_pos hp_pos
    · simp [le_antisymm (le_of_not_gt hp_pos) hp0]
  have hlam_eq : ∀ t ∈ preGelInterval (gelationTime sys.lam), ∀ k x,
      sys.lam t k x = borelTannerSol (sys.lam 0) pbar t k x := fun t ht k x ↦ by
    obtain ⟨T₁, hT₁0, htIco, hT₁g⟩ := sys.exists_horizon ht
    exact lam_eq_borelTannerSol_of_const_depletion (sys.hsol T₁ hT₁0 hT₁g) sys.hG hIC
      (sys.hA1 T₁ hT₁0 hT₁g) hp htIco k x
  have hgel_le : gelationTime sys.lam ≤ tGel := by
    by_contra hgt; push Not at hgt
    have hp_pos : 0 < pbar := by by_contra hnot; exact hgt.ne_top (by simp [tGel, hnot])
    have htGel_val : tGel = ENNReal.ofReal pbar⁻¹ := by simp [tGel, hp_pos]
    obtain ⟨T₁, hT₁0, hIco, hT₁g⟩ :=
      sys.exists_horizon ⟨(inv_pos.2 hp_pos).le, htGel_val ▸ hgt⟩
    obtain ⟨C, hC⟩ := (sys.hA2 T₁ hT₁0 hT₁g).1.2.1 pbar⁻¹ hIco
    refine not_tendsto_atTop_of_le_on_Ioo C (inv_pos.2 hp_pos) (hbt.2.2.2 hp_pos zero_lt_one)
      fun t ht ↦ ?_
    have ht_mem : t ∈ preGelInterval (gelationTime sys.lam) :=
      ⟨ht.1.le, ((ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hp_pos)).2 ht.2).trans
        (htGel_val ▸ hgt)⟩
    have hm2_eq :
        globalMoment (borelTannerSol (sys.lam 0) pbar) 2 t = globalMoment sys.lam 2 t := by
      simp only [globalMoment_def, localMoment_def, hlam_eq t ht_mem]
    exact hm2_eq.trans_le (hC ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩)
  have htGel_le : tGel ≤ gelationTime sys.lam := by
    by_contra hlt; push Not at hlt
    have hgel_ne_top : gelationTime sys.lam ≠ ⊤ := hlt.ne_top
    let T := (gelationTime sys.lam).toReal
    have hT_pos : 0 < T := ENNReal.toReal_pos sys.hgel_pos.ne' hgel_ne_top
    have hgel_val : ENNReal.ofReal T = gelationTime sys.lam := ENNReal.ofReal_toReal hgel_ne_top
    have hden_pos : 0 < 1 - pbar * T := by
      rcases hp0.eq_or_lt with rfl | hp_pos
      · simp
      · have hT_lt : T < pbar⁻¹ := (ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hp_pos)).1
          (by simpa [tGel, hp_pos] using (hgel_val ▸ hlt : ENNReal.ofReal T < tGel))
        have hmul : pbar * T < pbar * pbar⁻¹ := mul_lt_mul_of_pos_left hT_lt hp_pos
        rw [mul_inv_cancel₀ hp_pos.ne'] at hmul; linarith
    refine not_tendsto_atTop_of_le_on_Ioo (1 / (1 - pbar * T)) hT_pos
      (sys.hblowup hgel_ne_top) fun t ht ↦ ?_
    have ht_mem : t ∈ preGelInterval (gelationTime sys.lam) :=
      ⟨ht.1.le, hgel_val ▸ (ENNReal.ofReal_lt_ofReal_iff hT_pos).2 ht.2⟩
    have hm2_eq : globalMoment sys.lam 2 t = 1 / (1 - pbar * t) := by
      simpa only [globalMoment_def, localMoment_def, hlam_eq t ht_mem] using
        hbt.2.2.1 t ht.1.le (ht_mem.2.trans hlt)
    exact hm2_eq ▸ one_div_le_one_div_of_le hden_pos (by nlinarith [ht.2])
  have hgel_eq_tGel : gelationTime sys.lam = tGel := le_antisymm hgel_le htGel_le
  refine ⟨hlam_eq, fun t ht ↦ ?_, hgel_eq_tGel.trans htGel_eq⟩
  rcases (preGelInterval_def _ ▸ ht) with ⟨ht0, ht_lt⟩
  rw [hgel_eq_tGel] at ht_lt
  simpa only [globalMoment_def, localMoment_def, hlam_eq t ht] using hbt.2.2.1 t ht0 ht_lt

end PreGelationAPI

end Papers.arxiv_2606_22967
