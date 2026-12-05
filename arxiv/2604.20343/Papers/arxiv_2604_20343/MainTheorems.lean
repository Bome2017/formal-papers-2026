module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Luo, "New inequalities for eigenvalues
   of the Dirichlet Laplacian on the hyperbolic space", arXiv:2604.20343,
   https://arxiv.org/abs/2604.20343. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20343.HyperbolicSpectrum
public import Papers.arxiv_2604_20343.UHSFrameOperators

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Main Eigenvalue Inequalities for the Dirichlet Laplacian on Hyperbolic Space

Formalizes Theorem 1 (`\ref{main thm1}`), Corollary 1, and Theorem 2 (`\ref{main thm2}`) of
Yong Luo, *New inequalities for eigenvalues of the Dirichlet Laplacian on the hyperbolic space*,
`arXiv:2604.20343` (`Luo-2026_V2.tex`), together with explicit
non-vacuity witnesses on bounded Euclidean balls inside `TauCeti.UpperHalfSpace`.

Throughout, `dirichletEigenvalue Jm Ω` is `0`-indexed (`dirichletEigenvalue Jm Ω i` corresponds
to `\lambda_{i+1}` in the paper), and `n = m + 1` is the dimension of the hyperbolic space
`TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m))`.

## Main declarations

* `theorem1_hyperbolic_eigenvalue_ineq`: Theorem 1 (`\ref{main thm1}`), bounding
  `\sum_{i=0}^{k-1} (\mu_k - \mu_i)^2` in terms of `\rho_{max} / \rho_{min}` and `(4 / (m + 1))`.
* `corollary1_hyperbolic_eigenvalue_ineq`: Corollary 1 (`\epsilon`-sharp Cheng inequality when
  `\rho_{max} / \rho_{min} \le 1 + \epsilon`).
* `theorem2_hyperbolic_eigenvalue_ineq`: Theorem 2 (`\ref{main thm2}`), `\epsilon`-sharp Cheng
  inequality using `arsinh (x_p / x_n)` under the coordinate-ratio bound.
* `witnessBallOpens`, `witness_theorem1`, `witness_corollary1`, `witness_theorem2_dim2`,
  `witness_theorem2_dim3`: concrete non-vacuity instantiations on genuine bounded domains in `ℍⁿ`.

## Source correspondence

* Theorem 1 (`\label{main thm1}`, `L108–113`, `L169–209`):
  `theorem1_hyperbolic_eigenvalue_ineq`.
* Corollary (`L115–120`): `corollary1_hyperbolic_eigenvalue_ineq`.
* Theorem 2 (`\label{main thm2}`, `L122–125`, `L213–291`):
  `theorem2_hyperbolic_eigenvalue_ineq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set TopologicalSpace TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace Papers.arxiv_2604_20343

section Theorem1AndCorollary1

variable {m : ℕ}

local notation "Em" => EuclideanSpace ℝ (Fin m)
local notation "Pm" => WithLp 2 (Em × ℝ)
local notation "Jm" => 𝓘(ℝ, Pm)

section
variable [MeasurableSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))]
  [BorelSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))]

private lemma integrable_toLp_sq_mul_height_sq {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em))))
    (w : SobolevH10 Jm Ω) :
    Integrable (fun x ↦ SobolevH10.toLp w x ^ 2 * TauCeti.UpperHalfSpace.height x ^ 2)
      (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) := by
  have _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  rcases (Ω : Set (TauCeti.UpperHalfSpace Em)).eq_empty_or_nonempty with hemp | _
  · have hzero : (fun x ↦ SobolevH10.toLp w x ^ 2 * TauCeti.UpperHalfSpace.height x ^ 2)
        =ᵐ[riemannianVolume Jm (TauCeti.UpperHalfSpace Em)] 0 := by
      filter_upwards [toLp_ae_eq_zero_of_notMem w] with x hx
      have hnot : x ∉ (Ω : Set (TauCeti.UpperHalfSpace Em)) := by rw [hemp]; exact id
      simp [hx hnot]
    exact (integrable_zero _ _ _).congr hzero.symm
  · have hm : AEStronglyMeasurable
        (fun x ↦ SobolevH10.toLp w x ^ 2 * TauCeti.UpperHalfSpace.height x ^ 2)
        (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
      ((Lp.stronglyMeasurable (SobolevH10.toLp w)).aestronglyMeasurable.pow 2).mul
        (contMDiff_height.continuous.pow 2).aestronglyMeasurable
    have hdom : Integrable (fun x ↦ tMax Ω ^ 2 * SobolevH10.toLp w x ^ 2)
        (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
      (((Lp.memLp (SobolevH10.toLp w)).norm.integrable_sq).congr
        (Eventually.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])).const_mul _
    refine hdom.mono' hm ?_
    filter_upwards [toLp_ae_eq_zero_of_notMem w] with x hx0
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    by_cases hx : x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em))
    · have hht : TauCeti.UpperHalfSpace.height x ^ 2 ≤ tMax Ω ^ 2 :=
        pow_le_pow_left₀ (TauCeti.UpperHalfSpace.height_pos x).le (height_le_tMax hcomp hx) 2
      have h1 := mul_le_mul_of_nonneg_left hht (sq_nonneg (SobolevH10.toLp w x))
      linarith
    · rw [hx0 hx, zero_pow two_ne_zero, zero_mul]
      positivity

private lemma tMin_sq_mul_massForm_le_integral_height_sq {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em))))
    (w : SobolevH10 Jm Ω) :
    tMin Ω ^ 2 * SobolevH10.massForm w w ≤
      ∫ x, SobolevH10.toLp w x ^ 2 * TauCeti.UpperHalfSpace.height x ^ 2
        ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) := by
  have _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  have h1 : tMin Ω ^ 2 * SobolevH10.massForm w w =
      ∫ x, tMin Ω ^ 2 * SobolevH10.toLp w x ^ 2
        ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) := by
    rw [SobolevH10.massForm_apply, L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial]
    ring
  have hi1 : Integrable (fun x ↦ tMin Ω ^ 2 * SobolevH10.toLp w x ^ 2)
      (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
    (((Lp.memLp (SobolevH10.toLp w)).norm.integrable_sq).congr
      (Eventually.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])).const_mul _
  have hi2 := integrable_toLp_sq_mul_height_sq hcomp w
  rw [h1]
  refine integral_mono_ae hi1 hi2 ?_
  filter_upwards [toLp_ae_eq_zero_of_notMem w] with x hx0
  by_cases hx : x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em))
  · have hht : tMin Ω ^ 2 ≤ TauCeti.UpperHalfSpace.height x ^ 2 := by
      have htmin_le := tMin_le_height hcomp hx
      rcases le_total 0 (tMin Ω) with ht0 | ht0
      · exact pow_le_pow_left₀ ht0 htmin_le 2
      · have hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty := ⟨x, hx⟩
        exact absurd (tMin_pos hne hcomp) (not_lt.mpr ht0)
    have hmul := mul_le_mul_of_nonneg_left hht (sq_nonneg (SobolevH10.toLp w x))
    linarith
  · rw [hx0 hx, zero_pow two_ne_zero, mul_zero, zero_mul]

end

/-- **Theorem 1** of Luo (`\ref{main thm1}`, `L108–113`, `L169–209`): for any nonempty bounded
open domain `Ω` in hyperbolic space `ℍ^{m+1}` (`n = m + 1`),
`∑_{i=0}^{k-1} (μ_k - μ_i)^2 ≤
  (ρ_{max}/ρ_{min}) (4 / (m + 1)) ∑_{i=0}^{k-1} (μ_k - μ_i)(μ_i - m^2/4)`. -/
theorem theorem1_hyperbolic_eigenvalue_ineq (Ω : Opens (TauCeti.UpperHalfSpace Em))
    [MeasurableSpace (TauCeti.UpperHalfSpace Em)] [BorelSpace (TauCeti.UpperHalfSpace Em)]
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty)
    (hbd : @Bornology.IsBounded _
      (TauCeti.MetricSpace.ofRiemannianMetric Jm
        (TauCeti.UpperHalfSpace Em)).toPseudoMetricSpace.toBornology
      (Ω : Set (TauCeti.UpperHalfSpace Em)))
    (k : ℕ) :
    ∑ i : Fin k, (dirichletEigenvalue Jm Ω k - dirichletEigenvalue Jm Ω i.1) ^ 2 ≤
      (rhoMax Ω / rhoMin Ω) * (4 / ((m : ℝ) + 1)) *
        ∑ i : Fin k, (dirichletEigenvalue Jm Ω k - dirichletEigenvalue Jm Ω i.1) *
          (dirichletEigenvalue Jm Ω i.1 - (m : ℝ) ^ 2 / 4) := by
  have _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  have hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em))) :=
    isCompact_closure_of_isBounded_uhs Ω hbd
  obtain ⟨u, μ, hμ_eq, _, hmono, _, hortho, heig, hcomp_all⟩ :=
    exists_hyperbolic_dirichlet_eigenbasis Ω hne hcomp
  have hμ_le : ∀ i : Fin k, μ i.1 ≤ μ k := fun i ↦ hmono i.2.le
  have hortho_fin : ∀ i j : Fin k,
      SobolevH10.massForm (u i.1) (u j.1) = if i = j then 1 else 0 := fun i j ↦ by
    simpa only [Fin.ext_iff] using hortho i.1 j.1
  have h_eig_fin : ∀ i : Fin k, ∀ v : SobolevH10 Jm Ω,
      SobolevH10.dirichletForm (u i.1) v = μ i.1 * SobolevH10.massForm (u i.1) v :=
    fun i v ↦ heig i.1 v
  have h_orth_compl_fin : ∀ v : SobolevH10 Jm Ω,
      (∀ i : Fin k, SobolevH10.massForm (u i.1) v = 0) →
      μ k * SobolevH10.massForm v v ≤ SobolevH10.dirichletForm v v :=
    hcomp_all k
  have htmin_pos : 0 < tMin Ω := tMin_pos hne hcomp
  have htmin_le_max : tMin Ω ≤ tMax Ω := tMin_le_tMax hne hcomp
  have hratio_ge_one : 1 ≤ rhoMax Ω / rhoMin Ω := by
    rw [rhoMax_div_rhoMin_eq, one_le_div (sq_pos_of_pos htmin_pos)]
    exact pow_le_pow_left₀ htmin_pos.le htmin_le_max 2
  have hcoord : ∀ p : Fin m,
      ∑ i : Fin k, (μ k - μ i.1) ^ 2 ≤
        (rhoMax Ω / rhoMin Ω) * 4 *
          ∑ i : Fin k, (μ k - μ i.1) * ‖uhsFrameHorizLp m Ω p (u i.1)‖ ^ 2 := fun p ↦ by
    have hcy := chengYang_ineq Ω hcomp hμ_le hortho_fin h_eig_fin h_orth_compl_fin
      (f := coordFun m p) ((contMDiff_coordFun m p).of_le (by simp))
    have hL : tMin Ω ^ 2 * ∑ i : Fin k, (μ k - μ i.1) ^ 2 ≤
        ∑ i : Fin k, (μ k - μ i.1) ^ 2 *
          ‖gradNormMul Ω hcomp ((contMDiff_coordFun m p).of_le (by simp)) (u i.1)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hm1 : SobolevH10.massForm (u i.1) (u i.1) = 1 := by simpa using hortho i.1 i.1
      have hge := tMin_sq_mul_massForm_le_integral_height_sq hcomp (u i.1)
      rw [hm1, mul_one, ← norm_sq_gradNormMul_coordFun_eq Ω hcomp p (u i.1)] at hge
      rw [mul_comm (tMin Ω ^ 2)]
      exact mul_le_mul_of_nonneg_left hge (sq_nonneg _)
    have hR : ∑ i : Fin k, (μ k - μ i.1) *
          ‖chengYangDiv Ω hcomp ((contMDiff_coordFun m p).of_le (by simp)) (u i.1)‖ ^ 2 ≤
        4 * tMax Ω ^ 2 *
          ∑ i : Fin k, (μ k - μ i.1) * ‖uhsFrameHorizLp m Ω p (u i.1)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hdiff_nn : 0 ≤ μ k - μ i.1 := sub_nonneg.mpr (hμ_le i)
      have hbd_c := norm_sq_chengYangDiv_coordFun_le Ω hcomp p
        (fun x hx ↦ height_le_tMax hcomp hx) (u i.1)
      have h1 := mul_le_mul_of_nonneg_left hbd_c hdiff_nn
      linarith
    have hcomb : tMin Ω ^ 2 * ∑ i : Fin k, (μ k - μ i.1) ^ 2 ≤
        4 * tMax Ω ^ 2 *
          ∑ i : Fin k, (μ k - μ i.1) * ‖uhsFrameHorizLp m Ω p (u i.1)‖ ^ 2 :=
      hL.trans (hcy.trans hR)
    have hdiv := div_le_div_of_nonneg_right hcomb (sq_pos_of_pos htmin_pos).le
    rw [mul_div_cancel_left₀ _ (sq_pos_of_pos htmin_pos).ne'] at hdiv
    refine hdiv.trans_eq ?_
    rw [rhoMax_div_rhoMin_eq]
    ring
  have hlog_raw :
      ∑ i : Fin k, (μ k - μ i.1) ^ 2 ≤
        4 * ∑ i : Fin k, (μ k - μ i.1) *
          (‖uhsFrameVertLp m Ω (u i.1)‖ ^ 2 - (m : ℝ) ^ 2 / 4) := by
    have hcy := chengYang_ineq Ω hcomp hμ_le hortho_fin h_eig_fin h_orth_compl_fin
      (f := logHeightFun m) ((contMDiff_logHeightFun m).of_le (by simp))
    have hL : ∑ i : Fin k, (μ k - μ i.1) ^ 2 =
        ∑ i : Fin k, (μ k - μ i.1) ^ 2 *
          ‖gradNormMul Ω hcomp ((contMDiff_logHeightFun m).of_le (by simp)) (u i.1)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hm1 : SobolevH10.massForm (u i.1) (u i.1) = 1 := by simpa using hortho i.1 i.1
      rw [norm_sq_gradNormMul_logHeightFun_eq, hm1, mul_one]
    have hR : ∑ i : Fin k, (μ k - μ i.1) *
          ‖chengYangDiv Ω hcomp ((contMDiff_logHeightFun m).of_le (by simp)) (u i.1)‖ ^ 2 =
        4 * ∑ i : Fin k, (μ k - μ i.1) *
          (‖uhsFrameVertLp m Ω (u i.1)‖ ^ 2 - (m : ℝ) ^ 2 / 4) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hm1 : SobolevH10.massForm (u i.1) (u i.1) = 1 := by simpa using hortho i.1 i.1
      rw [norm_sq_chengYangDiv_logHeightFun_eq, hm1, mul_one]
      ring
    exact hL.trans_le (hcy.trans_eq hR)
  have hlog :
      ∑ i : Fin k, (μ k - μ i.1) ^ 2 ≤
        (rhoMax Ω / rhoMin Ω) * 4 *
          ∑ i : Fin k, (μ k - μ i.1) *
            (‖uhsFrameVertLp m Ω (u i.1)‖ ^ 2 - (m : ℝ) ^ 2 / 4) := by
    have hsum_nn : 0 ≤ ∑ i : Fin k, (μ k - μ i.1) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hS_nn : 0 ≤ 4 * ∑ i : Fin k, (μ k - μ i.1) *
        (‖uhsFrameVertLp m Ω (u i.1)‖ ^ 2 - (m : ℝ) ^ 2 / 4) :=
      hsum_nn.trans hlog_raw
    have hmul : 1 * (4 * ∑ i : Fin k, (μ k - μ i.1) *
          (‖uhsFrameVertLp m Ω (u i.1)‖ ^ 2 - (m : ℝ) ^ 2 / 4)) ≤
        (rhoMax Ω / rhoMin Ω) * (4 * ∑ i : Fin k, (μ k - μ i.1) *
          (‖uhsFrameVertLp m Ω (u i.1)‖ ^ 2 - (m : ℝ) ^ 2 / 4)) :=
      mul_le_mul_of_nonneg_right hratio_ge_one hS_nn
    rw [one_mul] at hmul
    exact hlog_raw.trans (hmul.trans_eq (by ring))
  have hsum_p := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) ↦ hcoord p)
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_p
  have htot : ((m : ℝ) + 1) * ∑ i : Fin k, (μ k - μ i.1) ^ 2 ≤
      (rhoMax Ω / rhoMin Ω) * 4 *
        ∑ i : Fin k, (μ k - μ i.1) * (μ i.1 - (m : ℝ) ^ 2 / 4) := by
    have hadd := add_le_add hsum_p hlog
    have hlhs : (m : ℝ) * ∑ i : Fin k, (μ k - μ i.1) ^ 2 + ∑ i : Fin k, (μ k - μ i.1) ^ 2 =
        ((m : ℝ) + 1) * ∑ i : Fin k, (μ k - μ i.1) ^ 2 := by ring
    have hrhs_p : ∑ p : Fin m, (rhoMax Ω / rhoMin Ω) * 4 *
          ∑ i : Fin k, (μ k - μ i.1) * ‖uhsFrameHorizLp m Ω p (u i.1)‖ ^ 2 =
        (rhoMax Ω / rhoMin Ω) * 4 *
          ∑ i : Fin k, (μ k - μ i.1) * ∑ p : Fin m, ‖uhsFrameHorizLp m Ω p (u i.1)‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine congrArg ((rhoMax Ω / rhoMin Ω) * 4 * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [← Finset.mul_sum]
    have hrhs : (rhoMax Ω / rhoMin Ω) * 4 *
            ∑ i : Fin k, (μ k - μ i.1) * ∑ p : Fin m, ‖uhsFrameHorizLp m Ω p (u i.1)‖ ^ 2 +
          (rhoMax Ω / rhoMin Ω) * 4 *
            ∑ i : Fin k, (μ k - μ i.1) *
              (‖uhsFrameVertLp m Ω (u i.1)‖ ^ 2 - (m : ℝ) ^ 2 / 4) =
        (rhoMax Ω / rhoMin Ω) * 4 *
          ∑ i : Fin k, (μ k - μ i.1) * (μ i.1 - (m : ℝ) ^ 2 / 4) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine congrArg ((rhoMax Ω / rhoMin Ω) * 4 * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      have hpars := dirichletForm_eq_sum_norm_sq_uhsFrame Ω (u i.1)
      have hm1 : SobolevH10.massForm (u i.1) (u i.1) = 1 := by simpa using hortho i.1 i.1
      have hd : SobolevH10.dirichletForm (u i.1) (u i.1) = μ i.1 := by
        rw [heig i.1 (u i.1), hm1, mul_one]
      rw [hd] at hpars
      have hsplit : (∑ p : Fin m, ‖uhsFrameHorizLp m Ω p (u i.1)‖ ^ 2) +
            (‖uhsFrameVertLp m Ω (u i.1)‖ ^ 2 - (m : ℝ) ^ 2 / 4) =
          μ i.1 - (m : ℝ) ^ 2 / 4 := by
        linarith
      rw [← mul_add, hsplit]
    rw [hlhs] at hadd
    rw [hrhs_p] at hadd
    exact hadd.trans_eq hrhs
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hdiv := div_le_div_of_nonneg_right htot hm1_pos.le
  rw [mul_div_cancel_left₀ _ hm1_pos.ne'] at hdiv
  simp_rw [← hμ_eq]
  refine hdiv.trans_eq ?_
  ring

/-- **Corollary 1** of Luo (`L115–120`): if `Ω` is a nonempty bounded open domain in `ℍ^{m+1}`
satisfying `ρ_{max} / ρ_{min} ≤ 1 + ε`, then
`∑_{i=0}^{k-1} (μ_k - μ_i)^2 ≤ (4 (1 + ε) / (m + 1)) ∑_{i=0}^{k-1} (μ_k - μ_i)(μ_i - m^2/4)`. -/
theorem corollary1_hyperbolic_eigenvalue_ineq (Ω : Opens (TauCeti.UpperHalfSpace Em))
    [MeasurableSpace (TauCeti.UpperHalfSpace Em)] [BorelSpace (TauCeti.UpperHalfSpace Em)]
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty)
    (hbd : @Bornology.IsBounded _
      (TauCeti.MetricSpace.ofRiemannianMetric Jm
        (TauCeti.UpperHalfSpace Em)).toPseudoMetricSpace.toBornology
      (Ω : Set (TauCeti.UpperHalfSpace Em)))
    {ε : ℝ} (hε : rhoMax Ω / rhoMin Ω ≤ 1 + ε) (k : ℕ) :
    ∑ i : Fin k, (dirichletEigenvalue Jm Ω k - dirichletEigenvalue Jm Ω i.1) ^ 2 ≤
      (4 * (1 + ε) / ((m : ℝ) + 1)) *
        ∑ i : Fin k, (dirichletEigenvalue Jm Ω k - dirichletEigenvalue Jm Ω i.1) *
          (dirichletEigenvalue Jm Ω i.1 - (m : ℝ) ^ 2 / 4) := by
  have hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em))) :=
    isCompact_closure_of_isBounded_uhs Ω hbd
  obtain ⟨_, μ, hμ_eq, hbarta, hmono, _, _, _, _⟩ :=
    exists_hyperbolic_dirichlet_eigenbasis Ω hne hcomp
  have hsum_nn : 0 ≤ (4 / ((m : ℝ) + 1)) *
      ∑ i : Fin k, (dirichletEigenvalue Jm Ω k - dirichletEigenvalue Jm Ω i.1) *
        (dirichletEigenvalue Jm Ω i.1 - (m : ℝ) ^ 2 / 4) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    rw [← hμ_eq k, ← hμ_eq i.1]
    exact mul_nonneg (sub_nonneg.mpr (hmono i.2.le)) (sub_nonneg.mpr (hbarta i.1))
  have hmul := mul_le_mul_of_nonneg_right hε hsum_nn
  refine (theorem1_hyperbolic_eigenvalue_ineq Ω hne hbd k).trans ?_
  calc (rhoMax Ω / rhoMin Ω) * (4 / ((m : ℝ) + 1)) *
        ∑ i : Fin k, (dirichletEigenvalue Jm Ω k - dirichletEigenvalue Jm Ω i.1) *
          (dirichletEigenvalue Jm Ω i.1 - (m : ℝ) ^ 2 / 4)
      = (rhoMax Ω / rhoMin Ω) * ((4 / ((m : ℝ) + 1)) *
          ∑ i : Fin k, (dirichletEigenvalue Jm Ω k - dirichletEigenvalue Jm Ω i.1) *
            (dirichletEigenvalue Jm Ω i.1 - (m : ℝ) ^ 2 / 4)) := by ring
    _ ≤ (1 + ε) * ((4 / ((m : ℝ) + 1)) *
          ∑ i : Fin k, (dirichletEigenvalue Jm Ω k - dirichletEigenvalue Jm Ω i.1) *
            (dirichletEigenvalue Jm Ω i.1 - (m : ℝ) ^ 2 / 4)) := hmul
    _ = (4 * (1 + ε) / ((m : ℝ) + 1)) *
          ∑ i : Fin k, (dirichletEigenvalue Jm Ω k - dirichletEigenvalue Jm Ω i.1) *
            (dirichletEigenvalue Jm Ω i.1 - (m : ℝ) ^ 2 / 4) := by ring

end Theorem1AndCorollary1

section Theorem2

variable {m : ℕ}

local notation "Em" => EuclideanSpace ℝ (Fin m)
local notation "Pm" => WithLp 2 (Em × ℝ)
local notation "Jm" => 𝓘(ℝ, Pm)

section
variable [MeasurableSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))]
  [BorelSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))]

omit [MeasurableSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))]
  [BorelSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))] in
private lemma pointwise_young_arsinh {ε : ℝ} (hε : 0 < ε) (v x y : ℝ) :
    (1 + v ^ 2)⁻¹ * (x - v * y) ^ 2 ≤
      (1 + ε) * x ^ 2 + (1 + ε⁻¹) * (v ^ 2 / (1 + v ^ 2)) * y ^ 2 := by
  have hden : 0 < 1 + v ^ 2 := by positivity
  let a : ℝ := x / Real.sqrt (1 + v ^ 2)
  let b : ℝ := v * y / Real.sqrt (1 + v ^ 2)
  have hlhs : (1 + v ^ 2)⁻¹ * (x - v * y) ^ 2 = (a - b) ^ 2 := by
    dsimp only [a, b]
    rw [← sub_div, div_pow, Real.sq_sqrt hden.le, inv_mul_eq_div]
  have hyoung : (a - b) ^ 2 ≤ (1 + ε) * a ^ 2 + (1 + ε⁻¹) * b ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt ε * a + (Real.sqrt ε)⁻¹ * b) ^ 2 := sq_nonneg _
    have hsqrt : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    have hcan : Real.sqrt ε * (Real.sqrt ε)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hε).ne'
    have hid : (Real.sqrt ε * a + (Real.sqrt ε)⁻¹ * b) ^ 2 =
        (1 + ε) * a ^ 2 + (1 + ε⁻¹) * b ^ 2 - (a - b) ^ 2 := by
      calc (Real.sqrt ε * a + (Real.sqrt ε)⁻¹ * b) ^ 2
          = Real.sqrt ε ^ 2 * a ^ 2 + 2 * (Real.sqrt ε * (Real.sqrt ε)⁻¹) * (a * b) +
              ((Real.sqrt ε) ^ 2)⁻¹ * b ^ 2 := by ring
        _ = ε * a ^ 2 + 2 * 1 * (a * b) + ε⁻¹ * b ^ 2 := by rw [hsqrt, hcan]
        _ = (1 + ε) * a ^ 2 + (1 + ε⁻¹) * b ^ 2 - (a - b) ^ 2 := by ring
    linarith
  have ha2 : a ^ 2 ≤ x ^ 2 := by
    dsimp only [a]
    rw [div_pow, Real.sq_sqrt hden.le]
    exact div_le_self (sq_nonneg x) (by linarith [sq_nonneg v])
  have hb2 : b ^ 2 = (v ^ 2 / (1 + v ^ 2)) * y ^ 2 := by
    dsimp only [b]
    rw [div_pow, Real.sq_sqrt hden.le]
    ring
  rw [hlhs]
  refine hyoung.trans ?_
  rw [hb2]
  have h1 : (1 + ε) * a ^ 2 ≤ (1 + ε) * x ^ 2 :=
    mul_le_mul_of_nonneg_left ha2 (by positivity)
  linarith

omit [MeasurableSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))]
  [BorelSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))] in
private lemma param_bound_arsinh {ε : ℝ}
    (hm_eps : (m = 1 ∧ 0 < ε ∧ ε ≤ 1) ∨ (2 ≤ m ∧ 0 < ε ∧ ε ≤ 2))
    (A B : Fin m → ℝ) (hAnn : ∀ p, 0 ≤ A p) (hBnn : ∀ p, 0 ≤ B p)
    (hAB : ∀ p, A p + B p = 1) :
    ε * (m : ℝ) ^ 2 ≤ ∑ p : Fin m, ((m : ℝ) ^ 2 * A p + 2 * (m : ℝ) * B p) := by
  rcases hm_eps with ⟨rfl, _, hε1⟩ | ⟨hm2, _, hε2⟩
  · rw [Fin.sum_univ_one]
    simp only [Nat.cast_one, one_pow, one_mul, mul_one]
    have h0 := hAB 0
    have hB0 := hBnn 0
    linarith
  · have hm_ge : (2 : ℝ) * (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      nlinarith
    have hterm : ∀ p : Fin m, 2 * (m : ℝ) ≤ (m : ℝ) ^ 2 * A p + 2 * (m : ℝ) * B p := fun p ↦ by
      have h1 : 2 * (m : ℝ) * A p ≤ (m : ℝ) ^ 2 * A p :=
        mul_le_mul_of_nonneg_right hm_ge (hAnn p)
      have h2 : 2 * (m : ℝ) * (A p + B p) = 2 * (m : ℝ) := by rw [hAB p, mul_one]
      linarith
    have hsum : ∑ _p : Fin m, (2 * (m : ℝ)) ≤
        ∑ p : Fin m, ((m : ℝ) ^ 2 * A p + 2 * (m : ℝ) * B p) :=
      Finset.sum_le_sum fun p _ ↦ hterm p
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
    have hεm : ε * (m : ℝ) ^ 2 ≤ (m : ℝ) * (2 * (m : ℝ)) := by
      have hmn : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    exact hεm.trans hsum

omit [MeasurableSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))]
  [BorelSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))] in
private lemma sum_comm_mul_add {k : ℕ} (c b : Fin k → ℝ) (a : Fin m → Fin k → ℝ) :
    (∑ p : Fin m, ∑ i : Fin k, c i * a p i) + ∑ i : Fin k, c i * b i =
      ∑ i : Fin k, c i * ((∑ p : Fin m, a p i) + b i) := by
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, ← mul_add]

omit [MeasurableSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))]
  [BorelSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))] in
private lemma sum_arsinh_pointwise_alg (c₁ c₂ v : ℝ) (f₁ f₂ : Fin m → ℝ) :
    ∑ p : Fin m, (c₁ * f₁ p + c₂ * f₂ p * v) =
      c₁ * ∑ p : Fin m, f₁ p + c₂ * (∑ p : Fin m, f₂ p) * v := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_assoc]
  rw [← Finset.sum_mul]
  ring

private lemma integrable_arsinh_mixed_term (Ω : Opens (TauCeti.UpperHalfSpace Em)) (p : Fin m)
    (w : SobolevH10 Jm Ω) :
    Integrable (fun x ↦ (1 + ratioFun m p x ^ 2)⁻¹ *
        (uhsFrameHorizLp m Ω p w x - ratioFun m p x * uhsFrameVertLp m Ω w x) ^ 2)
      (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) := by
  have _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  have h1 : Integrable (fun x ↦ uhsFrameHorizLp m Ω p w x ^ 2)
      (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
    ((Lp.memLp (uhsFrameHorizLp m Ω p w)).norm.integrable_sq).congr
      (Eventually.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have h2 : Integrable (fun x ↦ uhsFrameVertLp m Ω w x ^ 2)
      (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
    ((Lp.memLp (uhsFrameVertLp m Ω w)).norm.integrable_sq).congr
      (Eventually.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have hm : AEStronglyMeasurable (fun x ↦ (1 + ratioFun m p x ^ 2)⁻¹ *
        (uhsFrameHorizLp m Ω p w x - ratioFun m p x * uhsFrameVertLp m Ω w x) ^ 2)
      (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) := by
    have hr : AEStronglyMeasurable (ratioFun m p)
        (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
      (contMDiff_ratioFun m p).continuous.aestronglyMeasurable
    have hr_inv : AEStronglyMeasurable (fun x ↦ (1 + ratioFun m p x ^ 2)⁻¹)
        (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
      (Continuous.inv₀ (continuous_const.add ((contMDiff_ratioFun m p).continuous.pow 2))
        fun x ↦ (by positivity : 0 < 1 + ratioFun m p x ^ 2).ne').aestronglyMeasurable
    have hH : AEStronglyMeasurable (fun x ↦ uhsFrameHorizLp m Ω p w x)
        (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
      (Lp.stronglyMeasurable (uhsFrameHorizLp m Ω p w)).aestronglyMeasurable
    have hV : AEStronglyMeasurable (fun x ↦ uhsFrameVertLp m Ω w x)
        (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
      (Lp.stronglyMeasurable (uhsFrameVertLp m Ω w)).aestronglyMeasurable
    exact hr_inv.mul ((hH.sub (hr.mul hV)).pow 2)
  refine ((h1.const_mul 2).add (h2.const_mul 2)).mono' hm (Eventually.of_forall fun x ↦ ?_)
  have hpt : (1 + ratioFun m p x ^ 2)⁻¹ *
        (uhsFrameHorizLp m Ω p w x - ratioFun m p x * uhsFrameVertLp m Ω w x) ^ 2 ≤
      2 * uhsFrameHorizLp m Ω p w x ^ 2 + 2 * uhsFrameVertLp m Ω w x ^ 2 := by
    have hY := pointwise_young_arsinh one_pos (ratioFun m p x)
      (uhsFrameHorizLp m Ω p w x) (uhsFrameVertLp m Ω w x)
    have hfrac : ratioFun m p x ^ 2 / (1 + ratioFun m p x ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [sq_nonneg (ratioFun m p x)]
    have hle : (1 + (1 : ℝ)⁻¹) * (ratioFun m p x ^ 2 / (1 + ratioFun m p x ^ 2)) *
        uhsFrameVertLp m Ω w x ^ 2 ≤ 2 * uhsFrameVertLp m Ω w x ^ 2 := by
      rw [inv_one, show (1 : ℝ) + 1 = 2 by norm_num]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hfrac) (sq_nonneg _)
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity)) (sq_nonneg _))]
  exact hpt

private lemma integrable_toLp_sq_mul_ratio_inv {Ω : Opens (TauCeti.UpperHalfSpace Em)} (p : Fin m)
    (w : SobolevH10 Jm Ω) :
    Integrable (fun x ↦ SobolevH10.toLp w x ^ 2 * (1 + ratioFun m p x ^ 2)⁻¹)
      (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) := by
  have _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  have h0 : Integrable (fun x ↦ SobolevH10.toLp w x ^ 2)
      (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
    ((Lp.memLp (SobolevH10.toLp w)).norm.integrable_sq).congr
      (Eventually.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have hcont : Continuous (fun x ↦ (1 + ratioFun m p x ^ 2)⁻¹) :=
    Continuous.inv₀ (continuous_const.add ((contMDiff_ratioFun m p).continuous.pow 2))
      fun x ↦ (by positivity : 0 < 1 + ratioFun m p x ^ 2).ne'
  have hm : AEStronglyMeasurable
      (fun x ↦ SobolevH10.toLp w x ^ 2 * (1 + ratioFun m p x ^ 2)⁻¹)
      (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
    ((Lp.stronglyMeasurable (SobolevH10.toLp w)).aestronglyMeasurable.pow 2).mul
      hcont.aestronglyMeasurable
  refine h0.mono' hm (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (by positivity)))]
  exact mul_le_of_le_one_right (sq_nonneg _)
    (inv_le_one_of_one_le₀ (by linarith [sq_nonneg (ratioFun m p x)]))

private lemma integrable_toLp_sq_mul_ratio_sq_div {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (p : Fin m) (w : SobolevH10 Jm Ω) :
    Integrable (fun x ↦ SobolevH10.toLp w x ^ 2 * (ratioFun m p x ^ 2 / (1 + ratioFun m p x ^ 2)))
      (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) := by
  have _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  have h0 : Integrable (fun x ↦ SobolevH10.toLp w x ^ 2)
      (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
    ((Lp.memLp (SobolevH10.toLp w)).norm.integrable_sq).congr
      (Eventually.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have hcont : Continuous (fun x ↦ ratioFun m p x ^ 2 / (1 + ratioFun m p x ^ 2)) :=
    ((contMDiff_ratioFun m p).continuous.pow 2).div
      (continuous_const.add ((contMDiff_ratioFun m p).continuous.pow 2))
      (fun _ ↦ by positivity)
  have hm : AEStronglyMeasurable
      (fun x ↦ SobolevH10.toLp w x ^ 2 * (ratioFun m p x ^ 2 / (1 + ratioFun m p x ^ 2)))
      (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
    ((Lp.stronglyMeasurable (SobolevH10.toLp w)).aestronglyMeasurable.pow 2).mul
      hcont.aestronglyMeasurable
  refine h0.mono' hm (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (by positivity))]
  have hfrac : ratioFun m p x ^ 2 / (1 + ratioFun m p x ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [sq_nonneg (ratioFun m p x)]
  exact mul_le_of_le_one_right (sq_nonneg _) hfrac

private lemma integral_uhsFrame_arsinh_bound (Ω : Opens (TauCeti.UpperHalfSpace Em)) {ε : ℝ}
    (hε : 0 < ε)
    (hratio : ∀ x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em)),
      ∑ p : Fin m, ratioFun m p x ^ 2 / (1 + ratioFun m p x ^ 2) ≤ ε ^ 2 / (1 + ε))
    (w : SobolevH10 Jm Ω) :
    ∑ p : Fin m, ∫ x, (1 + ratioFun m p x ^ 2)⁻¹ *
          (uhsFrameHorizLp m Ω p w x - ratioFun m p x * uhsFrameVertLp m Ω w x) ^ 2
        ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) ≤
      (1 + ε) * ∑ p : Fin m, ‖uhsFrameHorizLp m Ω p w‖ ^ 2 +
        ε * ‖uhsFrameVertLp m Ω w‖ ^ 2 := by
  have _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  have hi_mix : ∀ p : Fin m, Integrable (fun x ↦ (1 + ratioFun m p x ^ 2)⁻¹ *
        (uhsFrameHorizLp m Ω p w x - ratioFun m p x * uhsFrameVertLp m Ω w x) ^ 2)
      (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) := fun p ↦
    integrable_arsinh_mixed_term Ω p w
  have hi_H : ∀ p : Fin m, Integrable (fun x ↦ uhsFrameHorizLp m Ω p w x ^ 2)
      (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) := fun p ↦
    ((Lp.memLp (uhsFrameHorizLp m Ω p w)).norm.integrable_sq).congr
      (Eventually.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have hi_V : Integrable (fun x ↦ uhsFrameVertLp m Ω w x ^ 2)
      (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
    ((Lp.memLp (uhsFrameVertLp m Ω w)).norm.integrable_sq).congr
      (Eventually.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have hi_rhs : Integrable (fun x ↦
        (1 + ε) * ∑ p : Fin m, uhsFrameHorizLp m Ω p w x ^ 2 +
          ε * uhsFrameVertLp m Ω w x ^ 2)
      (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
    ((integrable_finsetSum Finset.univ fun p _ ↦ hi_H p).const_mul (1 + ε)).add
      (hi_V.const_mul ε)
  have hL : ∑ p : Fin m, ∫ x, (1 + ratioFun m p x ^ 2)⁻¹ *
          (uhsFrameHorizLp m Ω p w x - ratioFun m p x * uhsFrameVertLp m Ω w x) ^ 2
        ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) =
      ∫ x, ∑ p : Fin m, (1 + ratioFun m p x ^ 2)⁻¹ *
          (uhsFrameHorizLp m Ω p w x - ratioFun m p x * uhsFrameVertLp m Ω w x) ^ 2
        ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) :=
    (integral_finsetSum Finset.univ fun p _ ↦ hi_mix p).symm
  have hR : (1 + ε) * ∑ p : Fin m, ‖uhsFrameHorizLp m Ω p w‖ ^ 2 +
        ε * ‖uhsFrameVertLp m Ω w‖ ^ 2 =
      ∫ x, (1 + ε) * ∑ p : Fin m, uhsFrameHorizLp m Ω p w x ^ 2 +
          ε * uhsFrameVertLp m Ω w x ^ 2
        ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) := by
    have hH_eq : ∑ p : Fin m, ‖uhsFrameHorizLp m Ω p w‖ ^ 2 =
        ∫ x, ∑ p : Fin m, uhsFrameHorizLp m Ω p w x ^ 2
          ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) := by
      have hterm : ∀ p : Fin m, ‖uhsFrameHorizLp m Ω p w‖ ^ 2 =
          ∫ x, uhsFrameHorizLp m Ω p w x ^ 2
            ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) := fun p ↦ by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [Real.norm_eq_abs, sq_abs]
      simp_rw [hterm]
      exact (integral_finsetSum Finset.univ fun p _ ↦ hi_H p).symm
    have hV_eq : ‖uhsFrameVertLp m Ω w‖ ^ 2 =
        ∫ x, uhsFrameVertLp m Ω w x ^ 2 ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [Real.norm_eq_abs, sq_abs]
    rw [hH_eq, hV_eq, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_finsetSum Finset.univ fun p _ ↦ hi_H p).const_mul _)
        (hi_V.const_mul _)]
  rw [hL, hR]
  refine integral_mono_ae (integrable_finsetSum Finset.univ fun p _ ↦ hi_mix p) hi_rhs ?_
  filter_upwards [uhsFrameVertLp_ae_eq_zero_of_notMem Ω w] with x hV0
  have hY_sum : ∑ p : Fin m, (1 + ratioFun m p x ^ 2)⁻¹ *
        (uhsFrameHorizLp m Ω p w x - ratioFun m p x * uhsFrameVertLp m Ω w x) ^ 2 ≤
      (1 + ε) * ∑ p : Fin m, uhsFrameHorizLp m Ω p w x ^ 2 +
        (1 + ε⁻¹) * (∑ p : Fin m, ratioFun m p x ^ 2 / (1 + ratioFun m p x ^ 2)) *
          uhsFrameVertLp m Ω w x ^ 2 := by
    let f₁ : Fin m → ℝ := fun p ↦ uhsFrameHorizLp m Ω p w x ^ 2
    let f₂ : Fin m → ℝ := fun p ↦ ratioFun m p x ^ 2 / (1 + ratioFun m p x ^ 2)
    calc ∑ p : Fin m, (1 + ratioFun m p x ^ 2)⁻¹ *
          (uhsFrameHorizLp m Ω p w x - ratioFun m p x * uhsFrameVertLp m Ω w x) ^ 2
        ≤ ∑ p : Fin m, ((1 + ε) * f₁ p +
            (1 + ε⁻¹) * f₂ p * uhsFrameVertLp m Ω w x ^ 2) :=
          Finset.sum_le_sum fun p _ ↦ pointwise_young_arsinh hε (ratioFun m p x)
            (uhsFrameHorizLp m Ω p w x) (uhsFrameVertLp m Ω w x)
      _ = (1 + ε) * ∑ p : Fin m, f₁ p +
            (1 + ε⁻¹) * (∑ p : Fin m, f₂ p) * uhsFrameVertLp m Ω w x ^ 2 :=
          sum_arsinh_pointwise_alg (1 + ε) (1 + ε⁻¹) (uhsFrameVertLp m Ω w x ^ 2) f₁ f₂
  by_cases hx : x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em))
  · have hr_x := hratio x hx
    have hcoeff : (1 + ε⁻¹) * (∑ p : Fin m, ratioFun m p x ^ 2 / (1 + ratioFun m p x ^ 2)) ≤ ε := by
      have hid : (1 + ε⁻¹) * (ε ^ 2 / (1 + ε)) = ε := by
        have h1 : (1 + ε) ≠ 0 := by positivity
        field_simp [hε.ne', h1]
        ring
      exact (mul_le_mul_of_nonneg_left hr_x (by positivity)).trans_eq hid
    have htail : (1 + ε⁻¹) * (∑ p : Fin m, ratioFun m p x ^ 2 / (1 + ratioFun m p x ^ 2)) *
        uhsFrameVertLp m Ω w x ^ 2 ≤ ε * uhsFrameVertLp m Ω w x ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    linarith
  · have hvz : uhsFrameVertLp m Ω w x = 0 := hV0 hx
    have hzero_rhs : (1 + ε⁻¹) * (∑ p : Fin m, ratioFun m p x ^ 2 / (1 + ratioFun m p x ^ 2)) *
        uhsFrameVertLp m Ω w x ^ 2 = 0 := by
      rw [hvz]; ring
    have hzero_eps : ε * uhsFrameVertLp m Ω w x ^ 2 = 0 := by
      rw [hvz]; ring
    linarith

end

/-- **Theorem 2** of Luo (`\ref{main thm2}`, `L122–125`, `L213–291`): for `n = m + 1`, when
either `m = 1` (`n = 2`) with `0 < ε ≤ 1` or `2 ≤ m` (`n ≥ 3`) with `0 < ε ≤ 2`, if `Ω` is a
nonempty bounded open domain in `ℍ^{m+1}` satisfying
`∑_{p=0}^{m-1} (x_p / x_n)^2 / (1 + (x_p / x_n)^2) ≤ ε^2 / (1 + ε)` on `Ω`, then
`∑_{i=0}^{k-1} (μ_k - μ_i)^2 ≤ (4 (1 + ε) / (m + 1)) ∑_{i=0}^{k-1} (μ_k - μ_i)(μ_i - m^2/4)`. -/
theorem theorem2_hyperbolic_eigenvalue_ineq (Ω : Opens (TauCeti.UpperHalfSpace Em))
    [MeasurableSpace (TauCeti.UpperHalfSpace Em)] [BorelSpace (TauCeti.UpperHalfSpace Em)]
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty)
    (hbd : @Bornology.IsBounded _
      (TauCeti.MetricSpace.ofRiemannianMetric Jm
        (TauCeti.UpperHalfSpace Em)).toPseudoMetricSpace.toBornology
      (Ω : Set (TauCeti.UpperHalfSpace Em)))
    {ε : ℝ} (hm_eps : (m = 1 ∧ 0 < ε ∧ ε ≤ 1) ∨ (2 ≤ m ∧ 0 < ε ∧ ε ≤ 2))
    (hratio : ∀ x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em)),
      ∑ p : Fin m, ratioFun m p x ^ 2 / (1 + ratioFun m p x ^ 2) ≤ ε ^ 2 / (1 + ε))
    (k : ℕ) :
    ∑ i : Fin k, (dirichletEigenvalue Jm Ω k - dirichletEigenvalue Jm Ω i.1) ^ 2 ≤
      (4 * (1 + ε) / ((m : ℝ) + 1)) *
        ∑ i : Fin k, (dirichletEigenvalue Jm Ω k - dirichletEigenvalue Jm Ω i.1) *
          (dirichletEigenvalue Jm Ω i.1 - (m : ℝ) ^ 2 / 4) := by
  have _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  have hε_pos : 0 < ε := by rcases hm_eps with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact h
  have hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em))) :=
    isCompact_closure_of_isBounded_uhs Ω hbd
  obtain ⟨u, μ, hμ_eq, _, hmono, _, hortho, heig, hcomp_all⟩ :=
    exists_hyperbolic_dirichlet_eigenbasis Ω hne hcomp
  have hμ_le : ∀ i : Fin k, μ i.1 ≤ μ k := fun i ↦ hmono i.2.le
  have hortho_fin : ∀ i j : Fin k,
      SobolevH10.massForm (u i.1) (u j.1) = if i = j then 1 else 0 := fun i j ↦ by
    simpa only [Fin.ext_iff] using hortho i.1 j.1
  have h_eig_fin : ∀ i : Fin k, ∀ v : SobolevH10 Jm Ω,
      SobolevH10.dirichletForm (u i.1) v = μ i.1 * SobolevH10.massForm (u i.1) v :=
    fun i v ↦ heig i.1 v
  have h_orth_compl_fin : ∀ v : SobolevH10 Jm Ω,
      (∀ i : Fin k, SobolevH10.massForm (u i.1) v = 0) →
      μ k * SobolevH10.massForm v v ≤ SobolevH10.dirichletForm v v :=
    hcomp_all k
  have harsinh : ∀ p : Fin m,
      ∑ i : Fin k, (μ k - μ i.1) ^ 2 ≤
        ∑ i : Fin k, (μ k - μ i.1) *
          ‖chengYangDiv Ω hcomp ((contMDiff_arsinhRatioFun m p).of_le (by simp)) (u i.1)‖ ^ 2 :=
    fun p ↦ by
    have hcy := chengYang_ineq Ω hcomp hμ_le hortho_fin h_eig_fin h_orth_compl_fin
      (f := arsinhRatioFun m p) ((contMDiff_arsinhRatioFun m p).of_le (by simp))
    have hL : ∑ i : Fin k, (μ k - μ i.1) ^ 2 =
        ∑ i : Fin k, (μ k - μ i.1) ^ 2 *
          ‖gradNormMul Ω hcomp ((contMDiff_arsinhRatioFun m p).of_le (by simp)) (u i.1)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hm1 : SobolevH10.massForm (u i.1) (u i.1) = 1 := by simpa using hortho i.1 i.1
      rw [norm_sq_gradNormMul_arsinhRatioFun_eq, hm1, mul_one]
    exact hL.trans_le hcy
  have hlog :
      ∑ i : Fin k, (μ k - μ i.1) ^ 2 ≤
        ∑ i : Fin k, (μ k - μ i.1) *
          (4 * ‖uhsFrameVertLp m Ω (u i.1)‖ ^ 2 - (m : ℝ) ^ 2) := by
    have hcy := chengYang_ineq Ω hcomp hμ_le hortho_fin h_eig_fin h_orth_compl_fin
      (f := logHeightFun m) ((contMDiff_logHeightFun m).of_le (by simp))
    have hL : ∑ i : Fin k, (μ k - μ i.1) ^ 2 =
        ∑ i : Fin k, (μ k - μ i.1) ^ 2 *
          ‖gradNormMul Ω hcomp ((contMDiff_logHeightFun m).of_le (by simp)) (u i.1)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hm1 : SobolevH10.massForm (u i.1) (u i.1) = 1 := by simpa using hortho i.1 i.1
      rw [norm_sq_gradNormMul_logHeightFun_eq, hm1, mul_one]
    have hR : ∑ i : Fin k, (μ k - μ i.1) *
          ‖chengYangDiv Ω hcomp ((contMDiff_logHeightFun m).of_le (by simp)) (u i.1)‖ ^ 2 =
        ∑ i : Fin k, (μ k - μ i.1) *
          (4 * ‖uhsFrameVertLp m Ω (u i.1)‖ ^ 2 - (m : ℝ) ^ 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hm1 : SobolevH10.massForm (u i.1) (u i.1) = 1 := by simpa using hortho i.1 i.1
      rw [norm_sq_chengYangDiv_logHeightFun_eq, hm1, mul_one]
    exact hL.trans_le (hcy.trans_eq hR)
  have hsum_p := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) ↦ harsinh p)
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_p
  have hadd := add_le_add hsum_p hlog
  have hlhs : (m : ℝ) * ∑ i : Fin k, (μ k - μ i.1) ^ 2 + ∑ i : Fin k, (μ k - μ i.1) ^ 2 =
      ((m : ℝ) + 1) * ∑ i : Fin k, (μ k - μ i.1) ^ 2 := by ring
  have hterm_i : ∀ i : Fin k,
      (∑ p : Fin m, ‖chengYangDiv Ω hcomp ((contMDiff_arsinhRatioFun m p).of_le (by simp))
          (u i.1)‖ ^ 2) + (4 * ‖uhsFrameVertLp m Ω (u i.1)‖ ^ 2 - (m : ℝ) ^ 2) ≤
        4 * (1 + ε) * (μ i.1 - (m : ℝ) ^ 2 / 4) := fun i ↦ by
    let A : Fin m → ℝ := fun p ↦
      ∫ x, SobolevH10.toLp (u i.1) x ^ 2 * (ratioFun m p x ^ 2 / (1 + ratioFun m p x ^ 2))
        ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em)
    let B : Fin m → ℝ := fun p ↦
      ∫ x, SobolevH10.toLp (u i.1) x ^ 2 * (1 + ratioFun m p x ^ 2)⁻¹
        ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em)
    have hAnn : ∀ p : Fin m, 0 ≤ A p := fun p ↦
      integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (by positivity)
    have hBnn : ∀ p : Fin m, 0 ≤ B p := fun p ↦
      integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (by positivity))
    have hAB : ∀ p : Fin m, A p + B p = 1 := fun p ↦ by
      dsimp only [A, B]
      rw [← integral_add (integrable_toLp_sq_mul_ratio_sq_div p (u i.1))
        (integrable_toLp_sq_mul_ratio_inv p (u i.1))]
      have hsum_fn : (fun x ↦ SobolevH10.toLp (u i.1) x ^ 2 *
              (ratioFun m p x ^ 2 / (1 + ratioFun m p x ^ 2)) +
            SobolevH10.toLp (u i.1) x ^ 2 * (1 + ratioFun m p x ^ 2)⁻¹) =
          fun x ↦ SobolevH10.toLp (u i.1) x ^ 2 := by
        ext x
        have hd : 1 + ratioFun m p x ^ 2 ≠ 0 := by positivity
        field_simp [hd]
        ring
      rw [hsum_fn]
      have hm1 : SobolevH10.massForm (u i.1) (u i.1) = 1 := by simpa using hortho i.1 i.1
      rw [← hm1, SobolevH10.massForm_apply, L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [RCLike.inner_apply, conj_trivial]; ring
    have hpar := param_bound_arsinh hm_eps A B hAnn hBnn hAB
    have hexp : ∑ p : Fin m, ‖chengYangDiv Ω hcomp
          ((contMDiff_arsinhRatioFun m p).of_le (by simp)) (u i.1)‖ ^ 2 =
        4 * (∑ p : Fin m, ∫ x, (1 + ratioFun m p x ^ 2)⁻¹ *
            (uhsFrameHorizLp m Ω p (u i.1) x - ratioFun m p x * uhsFrameVertLp m Ω (u i.1) x) ^ 2
          ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) -
          ∑ p : Fin m, ((m : ℝ) ^ 2 * A p + 2 * (m : ℝ) * B p) := by
      simp_rw [norm_sq_chengYangDiv_arsinhRatioFun_eq]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hframe := integral_uhsFrame_arsinh_bound Ω hε_pos hratio (u i.1)
    have hpars := dirichletForm_eq_sum_norm_sq_uhsFrame Ω (u i.1)
    have hm1 : SobolevH10.massForm (u i.1) (u i.1) = 1 := by simpa using hortho i.1 i.1
    have hd : SobolevH10.dirichletForm (u i.1) (u i.1) = μ i.1 := by
      rw [heig i.1 (u i.1), hm1, mul_one]
    rw [hd] at hpars
    have h1 : 4 * (∑ p : Fin m, ∫ x, (1 + ratioFun m p x ^ 2)⁻¹ *
          (uhsFrameHorizLp m Ω p (u i.1) x - ratioFun m p x * uhsFrameVertLp m Ω (u i.1) x) ^ 2
        ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) +
        4 * ‖uhsFrameVertLp m Ω (u i.1)‖ ^ 2 ≤
        4 * (1 + ε) * μ i.1 := by
      have h4 := mul_le_mul_of_nonneg_left hframe (by norm_num : (0 : ℝ) ≤ 4)
      have hdir : 4 * ((1 + ε) * ∑ p : Fin m, ‖uhsFrameHorizLp m Ω p (u i.1)‖ ^ 2 +
            ε * ‖uhsFrameVertLp m Ω (u i.1)‖ ^ 2) + 4 * ‖uhsFrameVertLp m Ω (u i.1)‖ ^ 2 =
          4 * (1 + ε) * μ i.1 := by
        rw [hpars]
        ring
      linarith
    have h2 : (m : ℝ) ^ 2 * (1 + ε) ≤
        (m : ℝ) ^ 2 + ∑ p : Fin m, ((m : ℝ) ^ 2 * A p + 2 * (m : ℝ) * B p) := by
      linarith
    have hid : 4 * (1 + ε) * (μ i.1 - (m : ℝ) ^ 2 / 4) =
        4 * (1 + ε) * μ i.1 - (m : ℝ) ^ 2 * (1 + ε) := by
      ring
    rw [hexp, hid]
    linarith
  have htot : ((m : ℝ) + 1) * ∑ i : Fin k, (μ k - μ i.1) ^ 2 ≤
      4 * (1 + ε) * ∑ i : Fin k, (μ k - μ i.1) * (μ i.1 - (m : ℝ) ^ 2 / 4) := by
    let c : Fin k → ℝ := fun i ↦ μ k - μ i.1
    let a : Fin m → Fin k → ℝ := fun p i ↦
      ‖chengYangDiv Ω hcomp ((contMDiff_arsinhRatioFun m p).of_le (by simp)) (u i.1)‖ ^ 2
    let b : Fin k → ℝ := fun i ↦ 4 * ‖uhsFrameVertLp m Ω (u i.1)‖ ^ 2 - (m : ℝ) ^ 2
    have hrhs_swap : (∑ p : Fin m, ∑ i : Fin k, c i * a p i) + ∑ i : Fin k, c i * b i =
        ∑ i : Fin k, c i * ((∑ p : Fin m, a p i) + b i) :=
      sum_comm_mul_add c b a
    have hsum_le : ∑ i : Fin k, c i * ((∑ p : Fin m, a p i) + b i) ≤
        4 * (1 + ε) * ∑ i : Fin k, (μ k - μ i.1) * (μ i.1 - (m : ℝ) ^ 2 / 4) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 := mul_le_mul_of_nonneg_left (hterm_i i) (sub_nonneg.mpr (hμ_le i))
      linarith
    exact (hadd.trans_eq hrhs_swap).trans hsum_le |>.trans_eq' (by rw [hlhs])
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hdiv := div_le_div_of_nonneg_right htot hm1_pos.le
  rw [mul_div_cancel_left₀ _ hm1_pos.ne'] at hdiv
  simp_rw [← hμ_eq]
  refine hdiv.trans_eq ?_
  ring

end Theorem2

section NonVacuityWitnesses

/-- Open Euclidean ball inside `TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m))`, centered at
`(0, 2)` of radius `r`, providing genuine non-degenerate bounded domains for Theorems 1–2 and
Corollary 1. -/
def witnessBallOpens (m : ℕ) (r : ℝ) :
    Opens (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m))) :=
  ⟨TauCeti.UpperHalfSpace.coe ⁻¹' Metric.ball (WithLp.toLp 2 (0, (2 : ℝ))) r,
    Metric.isOpen_ball.preimage TauCeti.UpperHalfSpace.contMDiff_coe.continuous⟩

lemma witnessBallOpens_nonempty (m : ℕ) {r : ℝ} (hr : 0 < r) :
    (witnessBallOpens m r :
      Set (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))).Nonempty := by
  let p₀ : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) := WithLp.toLp 2 (0, (2 : ℝ))
  refine ⟨TauCeti.UpperHalfSpace.mk p₀ (by rw [WithLp.toLp_snd]; norm_num), ?_⟩
  change TauCeti.UpperHalfSpace.coe (TauCeti.UpperHalfSpace.mk p₀ _) ∈ Metric.ball p₀ r
  rw [TauCeti.UpperHalfSpace.coe_mk]
  exact Metric.mem_ball_self hr

lemma witnessBallOpens_isCompact_closure (m : ℕ) {r : ℝ} (hr1 : r ≤ 1) :
    IsCompact (closure (witnessBallOpens m r :
      Set (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m))))) := by
  let p₀ : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) := WithLp.toLp 2 (0, (2 : ℝ))
  have hsub : Metric.closedBall p₀ r ⊆
      {p : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) | 0 < p.snd} := by
    intro q hq
    rw [Metric.mem_closedBall, dist_eq_norm] at hq
    have hsnd : ‖(q - p₀).snd‖ ≤ ‖q - p₀‖ :=
      WithLp.norm_snd_le (EuclideanSpace ℝ (Fin m)) (q - p₀)
    have hq_snd : (q - p₀).snd = q.snd - 2 := by simp [p₀]
    rw [hq_snd, Real.norm_eq_abs, abs_le] at hsnd
    have hpos : 0 < q.snd := by linarith [hsnd.1, hq, hr1]
    exact hpos
  have hcl_sub : closure (witnessBallOpens m r :
        Set (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))) ⊆
      TauCeti.UpperHalfSpace.coe ⁻¹' Metric.closedBall p₀ r :=
    closure_minimal (fun _ hx ↦ Metric.ball_subset_closedBall hx)
      (Metric.isClosed_closedBall.preimage TauCeti.UpperHalfSpace.contMDiff_coe.continuous)
  have hcomp_pre : IsCompact ((TauCeti.UpperHalfSpace.coe :
      TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)) →
        WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) ⁻¹' Metric.closedBall p₀ r) := by
    rw [(TauCeti.isOpenEmbedding_upperHalfSpace_coe
      (E := EuclideanSpace ℝ (Fin m))).isInducing.isCompact_iff]
    have himg : TauCeti.UpperHalfSpace.coe ''
        ((TauCeti.UpperHalfSpace.coe :
          TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)) →
            WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) ⁻¹'
          Metric.closedBall p₀ r) = Metric.closedBall p₀ r := by
      ext q
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hq
        exact ⟨TauCeti.UpperHalfSpace.mk q (hsub hq), by simpa using hq,
          TauCeti.UpperHalfSpace.coe_mk q _⟩
    rw [himg]
    exact isCompact_closedBall p₀ r
  exact hcomp_pre.of_isClosed_subset isClosed_closure hcl_sub

lemma witnessBallOpens_isBounded (m : ℕ) {r : ℝ} (hr1 : r ≤ 1) :
    @Bornology.IsBounded _
      (TauCeti.MetricSpace.ofRiemannianMetric
        𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ))
        (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))).toPseudoMetricSpace.toBornology
      (witnessBallOpens m r :
        Set (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))) := by
  let _ : MetricSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m))) :=
    TauCeti.MetricSpace.ofRiemannianMetric
      𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ))
      (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))
  exact (witnessBallOpens_isCompact_closure m hr1).isBounded.subset subset_closure

lemma witnessBallOpens_height_bounds (m : ℕ) {r : ℝ}
    {x : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m))}
    (hx : x ∈ closure (witnessBallOpens m r :
      Set (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m))))) :
    2 - r ≤ TauCeti.UpperHalfSpace.height x ∧ TauCeti.UpperHalfSpace.height x ≤ 2 + r := by
  let p₀ : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) := WithLp.toLp 2 (0, (2 : ℝ))
  have hcl_sub : closure (witnessBallOpens m r :
        Set (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))) ⊆
      TauCeti.UpperHalfSpace.coe ⁻¹' Metric.closedBall p₀ r :=
    closure_minimal (fun _ h ↦ Metric.ball_subset_closedBall h)
      (Metric.isClosed_closedBall.preimage TauCeti.UpperHalfSpace.contMDiff_coe.continuous)
  have hx_ball : ((x : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) ∈ Metric.closedBall p₀ r) :=
    hcl_sub hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hx_ball
  have hsnd : ‖((x : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) - p₀).snd‖ ≤
      ‖(x : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) - p₀‖ :=
    WithLp.norm_snd_le (EuclideanSpace ℝ (Fin m))
      ((x : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) - p₀)
  have hdiff : ((x : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) - p₀).snd =
      TauCeti.UpperHalfSpace.height x - 2 := by
    simp [p₀, TauCeti.UpperHalfSpace.snd_coe]
  rw [hdiff, Real.norm_eq_abs, abs_le] at hsnd
  constructor <;> linarith [hsnd.1, hsnd.2]

lemma witnessBallOpens_coordFun_le (m : ℕ) {r : ℝ}
    {x : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m))}
    (hx : x ∈ (witnessBallOpens m r :
      Set (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m))))) (p : Fin m) :
    |coordFun m p x| ≤ r := by
  let p₀ : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) := WithLp.toLp 2 (0, (2 : ℝ))
  change (x : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) ∈ Metric.ball p₀ r at hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hfst : ‖((x : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) - p₀).fst‖ ≤
      ‖(x : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) - p₀‖ :=
    WithLp.norm_fst_le (EuclideanSpace ℝ (Fin m))
      ((x : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) - p₀)
  have hcomp : ‖(((x : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) - p₀).fst) p‖ ≤
      ‖((x : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) - p₀).fst‖ :=
    PiLp.norm_apply_le (((x : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) - p₀).fst) p
  have hcoord : (((x : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) - p₀).fst) p =
      coordFun m p x := by
    rw [coordFun_apply]
    simp [p₀]
  rw [hcoord, Real.norm_eq_abs] at hcomp
  linarith

lemma witnessBallOpens_ratio_bound (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {x : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m))}
    (hx : x ∈ (witnessBallOpens m r :
      Set (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m))))) :
    ∑ p : Fin m, ratioFun m p x ^ 2 / (1 + ratioFun m p x ^ 2) ≤ (m : ℝ) * (r / (2 - r)) ^ 2 := by
  have hht := witnessBallOpens_height_bounds m (subset_closure hx)
  have hht_pos : 0 < 2 - r := by linarith
  have hpt : ∀ p : Fin m, ratioFun m p x ^ 2 / (1 + ratioFun m p x ^ 2) ≤ (r / (2 - r)) ^ 2 := by
    intro p
    have hdiv_le : ratioFun m p x ^ 2 / (1 + ratioFun m p x ^ 2) ≤ ratioFun m p x ^ 2 :=
      div_le_self (sq_nonneg _) (by linarith [sq_nonneg (ratioFun m p x)])
    have hcoord := witnessBallOpens_coordFun_le m hx p
    have habs : |ratioFun m p x| ≤ r / (2 - r) := by
      rw [ratioFun_apply, abs_div, abs_of_pos (TauCeti.UpperHalfSpace.height_pos x)]
      exact div_le_div₀ hr0 hcoord hht_pos hht.1
    have hsq : ratioFun m p x ^ 2 ≤ (r / (2 - r)) ^ 2 := by
      rw [← sq_abs (ratioFun m p x)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact hdiv_le.trans hsq
  calc ∑ p : Fin m, ratioFun m p x ^ 2 / (1 + ratioFun m p x ^ 2)
      ≤ ∑ _p : Fin m, (r / (2 - r)) ^ 2 := Finset.sum_le_sum fun p _ ↦ hpt p
    _ = (m : ℝ) * (r / (2 - r)) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

lemma witnessBallOpens_rho_ratio_le_two (m : ℕ) :
    rhoMax (witnessBallOpens m (1 / 4)) / rhoMin (witnessBallOpens m (1 / 4)) ≤ 1 + (1 : ℝ) := by
  have hne := witnessBallOpens_nonempty m (by norm_num : (0 : ℝ) < 1 / 4)
  have hcomp := witnessBallOpens_isCompact_closure m (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hmin_ge : (((9 : ℝ) / 4) ^ 2)⁻¹ ≤ rhoMin (witnessBallOpens m (1 / 4)) := by
    rw [rhoMin_eq_sInf hne hcomp]
    refine le_csInf (hne.closure.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hhi := (witnessBallOpens_height_bounds m hx).2
    have hlo := (witnessBallOpens_height_bounds m hx).1
    have hsq : TauCeti.UpperHalfSpace.height x ^ 2 ≤ ((9 : ℝ) / 4) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    exact inv_anti₀ (sq_pos_of_pos (by linarith)) hsq
  have hmax_le : rhoMax (witnessBallOpens m (1 / 4)) ≤ (((7 : ℝ) / 4) ^ 2)⁻¹ := by
    rw [rhoMax_eq_sSup hne hcomp]
    refine csSup_le (hne.closure.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hlo := (witnessBallOpens_height_bounds m hx).1
    have hsq : ((7 : ℝ) / 4) ^ 2 ≤ TauCeti.UpperHalfSpace.height x ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    exact inv_anti₀ (by norm_num) hsq
  have hdiv : rhoMax (witnessBallOpens m (1 / 4)) / rhoMin (witnessBallOpens m (1 / 4)) ≤
      (((7 : ℝ) / 4) ^ 2)⁻¹ / (((9 : ℝ) / 4) ^ 2)⁻¹ :=
    div_le_div₀ (by positivity) hmax_le (by positivity) hmin_ge
  linarith

/-- Non-vacuity witness for Theorem 1 (`witnessBallOpens 1 (1/4) ⊆ ℍ²`). -/
theorem witness_theorem1 (k : ℕ) :
    let Ω := witnessBallOpens 1 (1 / 4)
    let J1 := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
    ∑ i : Fin k, (dirichletEigenvalue J1 Ω k - dirichletEigenvalue J1 Ω i.1) ^ 2 ≤
      (rhoMax Ω / rhoMin Ω) * (4 / ((1 : ℝ) + 1)) *
        ∑ i : Fin k, (dirichletEigenvalue J1 Ω k - dirichletEigenvalue J1 Ω i.1) *
          (dirichletEigenvalue J1 Ω i.1 - (1 : ℝ) ^ 2 / 4) := by
  simpa only [Nat.cast_one] using theorem1_hyperbolic_eigenvalue_ineq
    (witnessBallOpens 1 (1 / 4)) (witnessBallOpens_nonempty 1 (by norm_num))
    (witnessBallOpens_isBounded 1 (by norm_num)) k

/-- Non-vacuity witness for Corollary 1 (`witnessBallOpens 1 (1/4) ⊆ ℍ²` with `ε = 1`). -/
theorem witness_corollary1 (k : ℕ) :
    let Ω := witnessBallOpens 1 (1 / 4)
    let J1 := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
    ∑ i : Fin k, (dirichletEigenvalue J1 Ω k - dirichletEigenvalue J1 Ω i.1) ^ 2 ≤
      (4 * (1 + (1 : ℝ)) / ((1 : ℝ) + 1)) *
        ∑ i : Fin k, (dirichletEigenvalue J1 Ω k - dirichletEigenvalue J1 Ω i.1) *
          (dirichletEigenvalue J1 Ω i.1 - (1 : ℝ) ^ 2 / 4) := by
  simpa only [Nat.cast_one] using corollary1_hyperbolic_eigenvalue_ineq
    (witnessBallOpens 1 (1 / 4)) (witnessBallOpens_nonempty 1 (by norm_num))
    (witnessBallOpens_isBounded 1 (by norm_num)) (witnessBallOpens_rho_ratio_le_two 1) k

/-- Non-vacuity witness for Theorem 2 in dimension `n = 2` (`m = 1`, `witnessBallOpens 1 (1/2)`
with `ε = 1`). -/
theorem witness_theorem2_dim2 (k : ℕ) :
    let Ω := witnessBallOpens 1 (1 / 2)
    let J1 := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
    ∑ i : Fin k, (dirichletEigenvalue J1 Ω k - dirichletEigenvalue J1 Ω i.1) ^ 2 ≤
      (4 * (1 + (1 : ℝ)) / ((1 : ℝ) + 1)) *
        ∑ i : Fin k, (dirichletEigenvalue J1 Ω k - dirichletEigenvalue J1 Ω i.1) *
          (dirichletEigenvalue J1 Ω i.1 - (1 : ℝ) ^ 2 / 4) := by
  simpa only [Nat.cast_one] using theorem2_hyperbolic_eigenvalue_ineq
    (witnessBallOpens 1 (1 / 2)) (witnessBallOpens_nonempty 1 (by norm_num))
    (witnessBallOpens_isBounded 1 (by norm_num)) (ε := 1) (Or.inl ⟨rfl, by norm_num, le_rfl⟩)
    (fun x hx ↦ (witnessBallOpens_ratio_bound 1 (by norm_num) (by norm_num) hx).trans
      (by norm_num)) k

/-- Non-vacuity witness for Theorem 2 in dimension `n = 3` (`m = 2`, `witnessBallOpens 2 (1/2)`
with `ε = 1`). -/
theorem witness_theorem2_dim3 (k : ℕ) :
    let Ω := witnessBallOpens 2 (1 / 2)
    let J2 := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
    ∑ i : Fin k, (dirichletEigenvalue J2 Ω k - dirichletEigenvalue J2 Ω i.1) ^ 2 ≤
      (4 * (1 + (1 : ℝ)) / ((2 : ℝ) + 1)) *
        ∑ i : Fin k, (dirichletEigenvalue J2 Ω k - dirichletEigenvalue J2 Ω i.1) *
          (dirichletEigenvalue J2 Ω i.1 - (2 : ℝ) ^ 2 / 4) := by
  simpa only [Nat.cast_ofNat] using theorem2_hyperbolic_eigenvalue_ineq
    (witnessBallOpens 2 (1 / 2)) (witnessBallOpens_nonempty 2 (by norm_num))
    (witnessBallOpens_isBounded 2 (by norm_num)) (ε := 1)
    (Or.inr ⟨le_rfl, by norm_num, by norm_num⟩)
    (fun x hx ↦ (witnessBallOpens_ratio_bound 2 (by norm_num) (by norm_num) hx).trans
      (by norm_num)) k

end NonVacuityWitnesses

end Papers.arxiv_2604_20343

end
