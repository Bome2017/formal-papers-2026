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

public import Papers.arxiv_2608_23554.Sampler

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Controlled CTMC Flow Equivalence for Algorithm 1

This module establishes the one-step and multi-step controlled CTMC flow equivalence for
Algorithm 1 (`\label{alg:sampler}`, `setting.tex`, lines 208–249, and
`appendix/proofs_main.tex`, lines 86–145) of `arXiv:2608.23554v1`:

1. **One-step CTMC flow equivalence (`samplerStepDist_eq_markovFlow`)**: starting from a point mass
   $\delta_{x_\ell}$ and evolving over $[0, \ell - u]$ under the piecewise reverse generator
   $s \mapsto \widehat{Q}_{T - \ell + s}(\cdot, \cdot \mid x_\ell)$, the controlled Markov flow
   `Matrix.markovFlow` at $s = \ell - u$ equals `samplerParallelKernel`.
2. **Multi-step CTMC flow equivalence (`concatPieceGenerator`,
   `samplerMultiStepDist_eq_markovFlow`)**: splicing the interval generators along a discretization
   grid $0 = t_0 \le t_1 \le \dots \le t_N \le T$ via `Matrix.concatGenerator`, the $k$-step
   distribution `samplerMultiStepDist` coincides at every grid point $t_k$ with `Matrix.markovFlow`.

## Main declarations

- `Papers.arxiv_2608_23554.samplerStepDist_eq_markovFlow`: 1-step equivalence with
  `Matrix.markovFlow`.
- `Papers.arxiv_2608_23554.concatPieceGenerator`: recursive splicing of per-interval reverse
  generators via `Matrix.concatGenerator`.
- `Papers.arxiv_2608_23554.samplerMultiStepDist_eq_markovFlow`: $k$-step equivalence between
  `samplerMultiStepDist` and `Matrix.markovFlow`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_23554

open Finset BigOperators MeasureTheory

section FlowEquivalence

variable {d : ℕ} {V : Type*}

private lemma continuousOn_sum {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (S : Set α)
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    simp_rw [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- **One-step CTMC flow equivalence for Algorithm 1 (`\label{prop:sampler}`,
`appendix/proofs_main.tex`, lines 139–144)**:
starting from a point mass $\delta_{x_\ell}$ at time $0$ (representing reverse time $T - \ell$)
and evolving over $[0, \ell - u]$ under the time-inhomogeneous reverse generator
$s \mapsto \widehat{Q}_{T - \ell + s}(\cdot, \cdot \mid x_\ell)$, the controlled Markov flow
`Matrix.markovFlow` at $s = \ell - u$ equals the one-step parallel kernel
`samplerParallelKernel` of Algorithm 1. -/
theorem samplerStepDist_eq_markovFlow [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → V) → V → ℝ)
    (T u ℓ : ℝ) (huℓ : u ≤ ℓ) (xEll : Fin d → V)
    (hpℓ_ne : ∀ i : Fin d,
      (∑ c : V, p0Hat i (eraseCoord xEll i) c *
        NormedSpace.exp (ℓ • coordRateMatrix qtok) c (xEll i)) ≠ 0)
    (hgen : Matrix.IsLocallyIntegrableGenerator (fun s : ℝ ↦
      reverseRateMatrix (productRateMatrix d qtok)
        (estScore (fun i _ b ↦
          ∑ c : V, p0Hat i (eraseCoord xEll i) c *
            NormedSpace.exp ((ℓ - s) • coordRateMatrix qtok) c b))))
    (hpos : ∀ s ∈ Set.Icc 0 (ℓ - u), ∀ (i : Fin d) (b : V),
      (∑ c : V, p0Hat i (eraseCoord xEll i) c *
        NormedSpace.exp ((ℓ - s) • coordRateMatrix qtok) c b) ≠ 0)
    (xU : Fin d → V) :
    let P : ℝ → Fin d → Matrix V V ℝ := fun r _ ↦ NormedSpace.exp (r • coordRateMatrix qtok)
    let pHat : ℝ → (i : Fin d) → ({j : Fin d // j ≠ i} → V) → V → ℝ :=
      fun r i zMinus b ↦ ∑ c : V, p0Hat i zMinus c * P r i c b
    let μ : Fin d → (Fin d → V) → V → ℝ := fun i z b ↦
      coordBayesKernel (P (ℓ - u) i)
        (pHat u i (eraseCoord z i)) (pHat ℓ i (eraseCoord z i)) (z i) b
    let QHat_step : ℝ → Matrix (Fin d → V) (Fin d → V) ℝ := fun s ↦
      reverseRateMatrix (productRateMatrix d qtok)
        (estScore (fun i _ ↦ pHat (ℓ - s) i (eraseCoord xEll i)))
    let δ : EuclideanSpace ℝ (Fin d → V) :=
      WithLp.toLp 2 (fun x ↦ if x = xEll then 1 else 0)
    samplerParallelKernel μ xEll xU =
      Matrix.markovFlow QHat_step δ (ℓ - u) xU := by
  intro P pHat μ QHat_step δ
  have hΔ : 0 ≤ ℓ - u := sub_nonneg.mpr huℓ
  let μ_traj : ℝ → Fin d → (Fin d → V) → V → ℝ := fun t i z b ↦
    coordBayesKernel (P (ℓ - (T - t)) i)
      (pHat (T - t) i (eraseCoord z i)) (pHat ℓ i (eraseCoord z i)) (z i) b
  let η : ℝ → EuclideanSpace ℝ (Fin d → V) := fun s ↦
    WithLp.toLp 2 (fun x ↦ samplerParallelKernel (μ_traj (T - ℓ + s)) xEll x)
  obtain ⟨hprop1, hprop2, hprop3⟩ := prop_sampler qtok p0Hat T u ℓ xEll hpℓ_ne
  have hderiv : ∀ s ∈ Set.Icc 0 (ℓ - u),
      HasDerivAt η (WithLp.toLp 2 (fun x ↦ ∑ y : Fin d → V, η s y * QHat_step s y x)) s := by
    intro s hs
    have hshift : HasDerivAt (fun r : ℝ ↦ T - ℓ + r) 1 s := by
      simpa using (hasDerivAt_id s).const_add (T - ℓ)
    have hsub2 : T - (T - ℓ + s) = ℓ - s := by ring
    have hpos' : ∀ (i : Fin d) (b : V), pHat (T - (T - ℓ + s)) i (eraseCoord xEll i) b ≠ 0 := by
      intro i b
      rw [hsub2]
      exact hpos s hs i b
    have hcoord : ∀ x : Fin d → V,
        HasDerivAt (fun r ↦ η r x) (∑ y : Fin d → V, η s y * QHat_step s y x) s := by
      intro x
      have hd := (hprop1 (T - ℓ + s) x hpos').comp s hshift
      convert hd using 1
      · ext r; rfl
      · dsimp only [η, QHat_step, μ_traj, PiLp.toLp_apply, Function.comp_apply]
        rw [hsub2, mul_one]
    have hpi : HasDerivAt (fun r (x : Fin d → V) ↦ η r x)
        (fun x ↦ ∑ y : Fin d → V, η s y * QHat_step s y x) s :=
      hasDerivAt_pi.mpr hcoord
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d → V ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt
      s hpi)
  have hcont : ContinuousOn η (Set.Icc 0 (ℓ - u)) :=
    fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  have hac : AbsolutelyContinuousOnInterval η 0 (ℓ - u) := by
    have hcont_rhs : ContinuousOn
        (fun s : ℝ ↦ WithLp.toLp 2 (fun x : Fin d → V ↦ ∑ y : Fin d → V, η s y * QHat_step s y x))
        (Set.Icc 0 (ℓ - u)) := by
      refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun x ↦ ?_)
      refine continuousOn_sum _ _ _ fun y _ ↦ ?_
      have hηy : ContinuousOn (fun s : ℝ ↦ η s y) (Set.Icc 0 (ℓ - u)) :=
        (PiLp.continuous_apply 2 _ y).comp_continuousOn hcont
      refine hηy.mul ?_
      by_cases hyx : y = x
      · subst hyx
        simp_rw [QHat_step, reverseRateMatrix_diag]
        refine ContinuousOn.neg (continuousOn_sum _ _ _ fun z _ ↦ continuousOn_const.mul ?_)
        by_cases hzy : z = y
        · subst hzy; simp [continuousOn_const]
        · rw [show (fun s : ℝ ↦ estScore (fun i _ ↦ pHat (ℓ - s) i (eraseCoord xEll i)) z y) =
              fun s : ℝ ↦ ∑ i : Fin d,
                if eraseCoord y i = eraseCoord z i then
                  pHat (ℓ - s) i (eraseCoord xEll i) (z i) /
                    pHat (ℓ - s) i (eraseCoord xEll i) (y i)
                else 0 by
            ext s; rw [estScore_def]; simp only [hzy, ↓reduceIte, estCoordScore_apply]]
          refine continuousOn_sum _ _ _ fun i _ ↦ ?_
          split_ifs with herase
          · refine ContinuousOn.div ?_ ?_ (fun s hs ↦ hpos s hs i (y i))
            · refine continuousOn_sum _ _ _ fun c _ ↦ continuousOn_const.mul ?_
              open scoped Matrix.Norms.Operator in
              exact ((continuous_apply_apply c (z i)).comp
                ((Matrix.continuous_exp_smul (coordRateMatrix qtok)).comp
                  (continuous_const.sub continuous_id))).continuousOn
            · refine continuousOn_sum _ _ _ fun c _ ↦ continuousOn_const.mul ?_
              open scoped Matrix.Norms.Operator in
              exact ((continuous_apply_apply c (y i)).comp
                ((Matrix.continuous_exp_smul (coordRateMatrix qtok)).comp
                  (continuous_const.sub continuous_id))).continuousOn
          · exact continuousOn_const
      · simp_rw [QHat_step, reverseRateMatrix_offDiag _ _ hyx]
        refine continuousOn_const.mul ?_
        rw [show (fun s : ℝ ↦ estScore (fun i _ ↦ pHat (ℓ - s) i (eraseCoord xEll i)) x y) =
            fun s : ℝ ↦ ∑ i : Fin d,
              if eraseCoord y i = eraseCoord x i then
                pHat (ℓ - s) i (eraseCoord xEll i) (x i) /
                  pHat (ℓ - s) i (eraseCoord xEll i) (y i)
              else 0 by
          ext s; rw [estScore_def]; simp only [Ne.symm hyx, ↓reduceIte, estCoordScore_apply]]
        refine continuousOn_sum _ _ _ fun i _ ↦ ?_
        split_ifs with herase
        · refine ContinuousOn.div ?_ ?_ (fun s hs ↦ hpos s hs i (y i))
          · refine continuousOn_sum _ _ _ fun c _ ↦ continuousOn_const.mul ?_
            open scoped Matrix.Norms.Operator in
            exact ((continuous_apply_apply c (x i)).comp
              ((Matrix.continuous_exp_smul (coordRateMatrix qtok)).comp
                (continuous_const.sub continuous_id))).continuousOn
          · refine continuousOn_sum _ _ _ fun c _ ↦ continuousOn_const.mul ?_
            open scoped Matrix.Norms.Operator in
            exact ((continuous_apply_apply c (y i)).comp
              ((Matrix.continuous_exp_smul (coordRateMatrix qtok)).comp
                (continuous_const.sub continuous_id))).continuousOn
        · exact continuousOn_const
    refine ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hΔ hcont_rhs.integrableOn_Icc).mpr fun t ht ↦ ?_).1
    have hint_t : IntervalIntegrable
        (fun s : ℝ ↦ WithLp.toLp 2 (fun x : Fin d → V ↦ ∑ y : Fin d → V, η s y * QHat_step s y x))
        MeasureTheory.volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
      exact (hcont_rhs.mono (Set.Icc_subset_Icc_right ht.2)).integrableOn_Icc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hderiv s (Set.Icc_subset_Icc_right ht.2 (Set.uIcc_of_le ht.1 ▸ hs)))
      hint_t
    rw [hftc, add_sub_cancel]
  have hη0 : η 0 = δ := by
    ext x
    simp only [η, δ, add_zero]
    exact hprop2 x
  have heq := Matrix.eqOn_markovFlow_of_ac hgen hΔ hac hη0
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact hderiv s hs)
  have hAt := congrFun (congrArg WithLp.ofLp (heq ⟨hΔ, le_rfl⟩)) xU
  have hAt' : η (ℓ - u) xU = samplerParallelKernel μ xEll xU := by
    simp only [η, show T - ℓ + (ℓ - u) = T - u by ring]
    exact hprop3 xU
  exact hAt'.symm.trans hAt

/-- Recursive splicing of per-interval reverse generators $Q_{\mathrm{piece}}(0), \dots,
Q_{\mathrm{piece}}(k - 1)$ along grid times $t_0, t_1, \dots, t_{k-1}$ via
`Matrix.concatGenerator`. -/
def concatPieceGenerator [Fintype V] [DecidableEq V]
    (Q_piece : ℕ → ℝ → Matrix (Fin d → V) (Fin d → V) ℝ)
    (t : ℕ → ℝ) : ℕ → ℝ → Matrix (Fin d → V) (Fin d → V) ℝ
  | 0 => Q_piece 0
  | k + 1 => Matrix.concatGenerator (concatPieceGenerator Q_piece t k) (Q_piece k) (t k)

@[simp, grind =]
lemma concatPieceGenerator_zero [Fintype V] [DecidableEq V]
    (Q_piece : ℕ → ℝ → Matrix (Fin d → V) (Fin d → V) ℝ) (t : ℕ → ℝ) :
    concatPieceGenerator Q_piece t 0 = Q_piece 0 := rfl

@[simp, grind =]
lemma concatPieceGenerator_succ [Fintype V] [DecidableEq V]
    (Q_piece : ℕ → ℝ → Matrix (Fin d → V) (Fin d → V) ℝ) (t : ℕ → ℝ) (k : ℕ) :
    concatPieceGenerator Q_piece t (k + 1) =
      Matrix.concatGenerator (concatPieceGenerator Q_piece t k) (Q_piece k) (t k) :=
  rfl

/-- **Multi-step CTMC flow equivalence for Algorithm 1 (`\label{prop:sampler}`,
`setting.tex`, line 245, and `appendix/proofs_main.tex`, lines 142–145)**:
for any discretization grid $0 = t_0 \le t_1 \le \dots \le t_N \le T$, let
$Q_{\mathrm{piece}}(k)$ be the reverse generator on the $k$-th interval $[0, t_{k+1} - t_k]$
and $Q_{\mathrm{concat}} = \mathrm{concatPieceGenerator}(Q_{\mathrm{piece}}, t)$ be the spliced
piecewise generator. If the 1-step flow equivalence holds on each interval $k$, then the
$k$-step distribution `samplerMultiStepDist` of Algorithm 1 coincides at every grid time $t_k$
with `Matrix.markovFlow (Q_concat k) (WithLp.toLp 2 p0) t_k`. -/
theorem samplerMultiStepDist_eq_markovFlow [Fintype V] [DecidableEq V]
    (p0 : (Fin d → V) → ℝ)
    (μ : ℕ → Fin d → (Fin d → V) → V → ℝ)
    (t : ℕ → ℝ) (ht0 : t 0 = 0) (ht_mono : ∀ k : ℕ, t k ≤ t (k + 1))
    (Q_piece : ℕ → ℝ → Matrix (Fin d → V) (Fin d → V) ℝ)
    (hgen_piece : ∀ k : ℕ, Matrix.IsLocallyIntegrableGenerator (Q_piece k))
    (hstep : ∀ k (xEll xU : Fin d → V),
      samplerParallelKernel (μ k) xEll xU =
        Matrix.markovFlow (Q_piece k)
          (WithLp.toLp 2 (fun x ↦ if x = xEll then 1 else 0)) (t (k + 1) - t k) xU)
    (k : ℕ) :
    Matrix.IsLocallyIntegrableGenerator (concatPieceGenerator Q_piece t k) ∧
      ∀ x : Fin d → V,
        samplerMultiStepDist p0 μ k x =
          Matrix.markovFlow (concatPieceGenerator Q_piece t k) (WithLp.toLp 2 p0) (t k) x := by
  have ht_nonneg : ∀ m : ℕ, 0 ≤ t m := by
    intro m
    induction m with
    | zero => rw [ht0]
    | succ m ih => exact ih.trans (ht_mono m)
  induction k with
  | zero =>
    refine ⟨hgen_piece 0, fun x ↦ ?_⟩
    rw [concatPieceGenerator_zero, ht0, Matrix.markovFlow_zero]
    rfl
  | succ k ih =>
    rcases ih with ⟨hgen_k, hflow_k⟩
    have hgen_succ : Matrix.IsLocallyIntegrableGenerator (concatPieceGenerator Q_piece t (k + 1)) :=
      hgen_k.concatGenerator (hgen_piece k) (t k)
    refine ⟨hgen_succ, fun xU ↦ ?_⟩
    have hconcat_at_tk :
        Matrix.markovFlow (concatPieceGenerator Q_piece t (k + 1)) (WithLp.toLp 2 p0) (t k) =
          Matrix.markovFlow (concatPieceGenerator Q_piece t k) (WithLp.toLp 2 p0) (t k) := by
      ext z
      rw [concatPieceGenerator_succ, Matrix.markovFlow_concatGenerator hgen_k (hgen_piece k) _
        (ht_nonneg k) (ht_nonneg k), ite_eq_left_iff.mpr (fun hlt ↦ absurd le_rfl hlt)]
    have hshift :
        Matrix.markovFlow (concatPieceGenerator Q_piece t (k + 1)) (WithLp.toLp 2 p0) (t (k + 1)) =
          Matrix.markovFlow (Matrix.shiftGenerator (concatPieceGenerator Q_piece t (k + 1)) (t k))
            (Matrix.markovFlow (concatPieceGenerator Q_piece t (k + 1)) (WithLp.toLp 2 p0) (t k))
            (t (k + 1) - t k) := by
      have h := (Matrix.markovFlow_shiftGenerator hgen_succ (WithLp.toLp 2 p0)
        (ht_nonneg k) (sub_nonneg.mpr (ht_mono k))).symm
      rwa [add_sub_cancel] at h
    have hshift_eq :
        Matrix.markovFlow (Matrix.shiftGenerator (concatPieceGenerator Q_piece t (k + 1)) (t k))
          (Matrix.markovFlow (concatPieceGenerator Q_piece t (k + 1)) (WithLp.toLp 2 p0) (t k))
          (t (k + 1) - t k) =
        Matrix.markovFlow (Q_piece k)
          (Matrix.markovFlow (concatPieceGenerator Q_piece t k) (WithLp.toLp 2 p0) (t k))
          (t (k + 1) - t k) := by
      rw [hconcat_at_tk]
      set ηk := Matrix.markovFlow (concatPieceGenerator Q_piece t k) (WithLp.toLp 2 p0) (t k)
      have hΔ : 0 ≤ t (k + 1) - t k := sub_nonneg.mpr (ht_mono k)
      refine Matrix.eqOn_markovFlow_of_ac (hgen_piece k) hΔ
        (Matrix.absolutelyContinuousOnInterval_markovFlow
          (hgen_succ.shiftGenerator (ht_nonneg k)) ηk hΔ)
        (Matrix.markovFlow_zero _ _) ?_ ⟨hΔ, le_rfl⟩
      filter_upwards [Matrix.ae_hasDerivAt_markovFlow
        (hgen_succ.shiftGenerator (ht_nonneg k)) ηk hΔ,
        ae_restrict_mem measurableSet_Icc] with s hds hs
      have hgen_eq :
          Matrix.shiftGenerator (concatPieceGenerator Q_piece t (k + 1)) (t k) s =
            Q_piece k s := by
        have hle : t k ≤ t k + s := le_add_of_nonneg_right hs.1
        rw [Matrix.shiftGenerator_apply, concatPieceGenerator_succ,
          Matrix.concatGenerator_of_le _ _ hle]
        congr 1; ring
      convert hds using 2
      ext z
      rw [PiLp.toLp_apply, PiLp.toLp_apply, hgen_eq,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
      have hrow := ((hgen_piece k).isMarkovGenerator hs.1).row_sum z
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)] at hrow
      have hdiag : Q_piece k s z z = -∑ w ∈ univ.erase z, Q_piece k s z w := by linarith
      rw [hdiag]
      ring
    rw [samplerMultiStepDist_succ, samplerStepDist_def, hshift, hshift_eq]
    have hlin :
        Matrix.markovFlow (concatPieceGenerator Q_piece t k) (WithLp.toLp 2 p0) (t k) =
          ∑ xEll : Fin d → V, samplerMultiStepDist p0 μ k xEll •
            WithLp.toLp 2 (fun z ↦ if z = xEll then 1 else 0) := by
      ext z
      rw [PiLp.toLp_apply]
      have hsum_apply :
          (∑ xEll : Fin d → V, samplerMultiStepDist p0 μ k xEll •
            WithLp.toLp 2 (fun w : Fin d → V ↦ if w = xEll then (1 : ℝ) else 0)) z =
          ∑ xEll : Fin d → V, samplerMultiStepDist p0 μ k xEll *
            (if z = xEll then (1 : ℝ) else 0) := by
        induction (univ : Finset (Fin d → V)) using Finset.induction_on with
        | empty => simp
        | @insert a s ha ihs =>
          rw [sum_insert ha, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul,
            sum_insert ha, ihs]
      rw [hsum_apply, sum_eq_single z]
      · simp [hflow_k z]
      · intro xEll _ hne; simp [Ne.symm hne]
      · simp
    rw [hlin]
    have hflow_sum : ∀ s : Finset (Fin d → V),
        Matrix.markovFlow (Q_piece k)
          (∑ xEll ∈ s, samplerMultiStepDist p0 μ k xEll •
            WithLp.toLp 2 (fun z ↦ if z = xEll then 1 else 0))
          (t (k + 1) - t k) xU =
        ∑ xEll ∈ s, samplerMultiStepDist p0 μ k xEll *
          Matrix.markovFlow (Q_piece k)
            (WithLp.toLp 2 (fun z ↦ if z = xEll then 1 else 0))
            (t (k + 1) - t k) xU := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have h0 : (0 : EuclideanSpace ℝ (Fin d → V)) =
            (0 : ℝ) • WithLp.toLp 2 (fun _ : Fin d → V ↦ (0 : ℝ)) +
            (0 : ℝ) • WithLp.toLp 2 (fun _ : Fin d → V ↦ (0 : ℝ)) := by simp
        rw [sum_empty, h0, Matrix.markovFlow_linear]
        simp
      | @insert a s ha ihs =>
        rw [sum_insert ha, ← one_smul ℝ (∑ xEll ∈ s, _), Matrix.markovFlow_linear,
          PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, one_mul,
          sum_insert ha, ihs]
    rw [hflow_sum]
    refine sum_congr rfl fun xEll _ ↦ ?_
    rw [hstep k xEll xU]

end FlowEquivalence

end Papers.arxiv_2608_23554
