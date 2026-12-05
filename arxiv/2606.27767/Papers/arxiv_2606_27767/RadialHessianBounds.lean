module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Pierre-Cyril
   Aubin-Frankowski, Youssef Mroueh, "Difference of Convex Programming in the Wasserstein Space
   with Applications to MMD Optimization", arXiv:2606.27767 (v1),
   https://arxiv.org/abs/2606.27767. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27767.TranslationInvariantMMD

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial Hessian Eigenvalue Bounds, Jordan Decomposition, and Strong Convexity

This module formalizes the 1D second-derivative Jordan decomposition for radial kernel profiles
(Section 4, Eq. (26); Appendix C.1, lines 260–273), the radial Hessian formula
$\nabla^2 \psi(z) = 2q'(\|z\|_2^2) I_d + 4q''(\|z\|_2^2) z z^\top$ and its eigenvalue sandwich
(Lemma 3 `\label{lem:radialhessian}`), sufficient conditions for convexity of radial profiles
(Lemma 4 `\label{lem:sufficient}`), and strong total convexity of the resulting MMD DC
decomposition (Corollary 1 `\label{pro:StrongConvexMMD}`) from Clément Bonet, Pierre-Cyril
Aubin-Frankowski, and Youssef Mroueh, *Difference of Convex Programming in the Wasserstein Space
with Applications to MMD Optimization* (`arXiv:2606.27767v1`).

## Main declarations

- **1D Jordan decomposition** (Eq. (26), Appendix C.1 line 261):
  `Papers.arxiv_2606_27767.jordanDecompPos`,
  `Papers.arxiv_2606_27767.jordanDecompNeg`,
  `Papers.arxiv_2606_27767.jordanDecomp_sub`,
  `Papers.arxiv_2606_27767.jordanDecomp_exp`.
- **Radial Hessian and eigenvalue bounds** (Eqs. (27), (34)–(36), Lemma 3):
  `Papers.arxiv_2606_27767.sqDiam`,
  `Papers.arxiv_2606_27767.radialLowerEigOn`,
  `Papers.arxiv_2606_27767.radialUpperEigOn`,
  `Papers.arxiv_2606_27767.radialHessianOp`,
  `Papers.arxiv_2606_27767.hasGradientAt_radial`,
  `Papers.arxiv_2606_27767.hasFDerivAt_radialGrad`,
  `Papers.arxiv_2606_27767.radialHessianOp_loewner_bounds`,
  `Papers.arxiv_2606_27767.radialHessianOp_opNorm_le`,
  `Papers.arxiv_2606_27767.lem_radialhessian`.
- **Convexity and strong total convexity** (Lemma 4, Corollary 1):
  `Papers.arxiv_2606_27767.strongConvexOn_radial_of_eig_ge`,
  `Papers.arxiv_2606_27767.lipschitz_radialGrad_of_opNorm_le`,
  `Papers.arxiv_2606_27767.lem_sufficient`,
  `Papers.arxiv_2606_27767.pro_StrongConvexMMD`.

## Source correspondence

From `neurips_2026.tex` and `appendix.tex`:
- Section 4 (Eqs. (26)–(27)), Appendix C.1 (Eqs. (34)–(36), Lemma 3 `\label{lem:radialhessian}`,
  Lemma 4 `\label{lem:sufficient}`, Corollary 1 `\label{pro:StrongConvexMMD}`, line 261),
  and Appendix E.4 (lines 940–969).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise Gradient InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2606_27767

/-! ### 1. 1D Second-Derivative Jordan Decomposition (Eq. (26), Appendix C.1 line 261) -/

section JordanDecomposition

/-- Positive part $q_+(x) = q(0) + (q'(0) + A)x + \int_0^x (x - t)\max(0, q''(t))\,dt$ in the
1D second-derivative Jordan decomposition (Section 4, Eq. (26)). -/
noncomputable def jordanDecompPos (q q' q'' : ℝ → ℝ) (A x : ℝ) : ℝ :=
  q 0 + (q' 0 + A) * x + ∫ t in (0 : ℝ)..x, (x - t) * max 0 (q'' t)

/-- Negative part $q_-(x) = A x - \int_0^x (x - t)\min(0, q''(t))\,dt$ in the
1D second-derivative Jordan decomposition (Section 4, Eq. (26)). -/
noncomputable def jordanDecompNeg (q'' : ℝ → ℝ) (A x : ℝ) : ℝ :=
  A * x - ∫ t in (0 : ℝ)..x, (x - t) * min 0 (q'' t)

/-- Exact reconstruction $q_+(x) - q_-(x) = q(x)$ for any $C^2$ function $q : \mathbb{R} \to
\mathbb{R}$ and any $A \in \mathbb{R}$ (Section 4, Eq. (26)). -/
theorem jordanDecomp_sub {q q' q'' : ℝ → ℝ}
    (hq : ∀ t : ℝ, HasDerivAt q (q' t) t)
    (hq' : ∀ t : ℝ, HasDerivAt q' (q'' t) t)
    (hq'' : Continuous q'') (A x : ℝ) :
    jordanDecompPos q q' q'' A x - jordanDecompNeg q'' A x = q x := by
  let F : ℝ → ℝ := fun t ↦ (x - t) * q' t + q t
  have hF : ∀ t : ℝ, HasDerivAt F ((x - t) * q'' t) t := fun t ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ x - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub x
    have hprod := hsub.mul (hq' t)
    convert hprod.add (hq t) using 1
    ring
  have hcont_pos : Continuous (fun t : ℝ ↦ (x - t) * max 0 (q'' t)) :=
    (continuous_const.sub continuous_id).mul (continuous_const.max hq'')
  have hcont_neg : Continuous (fun t : ℝ ↦ (x - t) * min 0 (q'' t)) :=
    (continuous_const.sub continuous_id).mul (continuous_const.min hq'')
  have hcont_all : Continuous (fun t : ℝ ↦ (x - t) * q'' t) :=
    (continuous_const.sub continuous_id).mul hq''
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
    (hcont_all.intervalIntegrable (μ := MeasureTheory.volume) 0 x)
  have hsum : (∫ t in (0 : ℝ)..x, (x - t) * max 0 (q'' t)) +
      ∫ t in (0 : ℝ)..x, (x - t) * min 0 (q'' t) =
      ∫ t in (0 : ℝ)..x, (x - t) * q'' t := by
    rw [← intervalIntegral.integral_add
      (hcont_pos.intervalIntegrable (μ := MeasureTheory.volume) 0 x)
      (hcont_neg.intervalIntegrable (μ := MeasureTheory.volume) 0 x)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hmm := max_add_min (0 : ℝ) (q'' t)
    calc (x - t) * max 0 (q'' t) + (x - t) * min 0 (q'' t)
        = (x - t) * (max 0 (q'' t) + min 0 (q'' t)) := by ring
      _ = (x - t) * q'' t := by rw [hmm, zero_add]
  have hFx : F x = q x := by simp [F]
  have hF0 : F 0 = x * q' 0 + q 0 := by simp [F]
  rw [jordanDecompPos, jordanDecompNeg]
  linarith [hftc, hsum, hFx, hF0]

/-- Jordan decomposition of $q(t) = e^{-\alpha t}$ ($\alpha > 0$) with $A = \alpha$ gives
$q_+(t) = e^{-\alpha t} + \alpha t$ and $q_-(t) = \alpha t$ (`appendix.tex`, line 261). -/
theorem jordanDecomp_exp {α : ℝ} (hα : 0 < α) (t : ℝ) :
    let q : ℝ → ℝ := fun s ↦ Real.exp (-α * s)
    let q' : ℝ → ℝ := fun s ↦ -α * Real.exp (-α * s)
    let q'' : ℝ → ℝ := fun s ↦ α ^ 2 * Real.exp (-α * s)
    jordanDecompPos q q' q'' α t = Real.exp (-α * t) + α * t ∧
      jordanDecompNeg q'' α t = α * t := by
  dsimp only
  have hmin : ∀ s : ℝ, (t - s) * min 0 (α ^ 2 * Real.exp (-α * s)) = 0 := fun s ↦ by
    have hnn : 0 ≤ α ^ 2 * Real.exp (-α * s) := by positivity
    rw [min_eq_left hnn, mul_zero]
  have hneg : jordanDecompNeg (fun s ↦ α ^ 2 * Real.exp (-α * s)) α t = α * t := by
    rw [jordanDecompNeg]
    have heq : (fun y : ℝ ↦ (t - y) * min 0 (α ^ 2 * Real.exp (-α * y))) = fun _ ↦ 0 :=
      funext hmin
    rw [heq, intervalIntegral.integral_zero, sub_zero]
  have hq : ∀ s : ℝ, HasDerivAt (fun u ↦ Real.exp (-α * u)) (-α * Real.exp (-α * s)) s :=
    fun s ↦ by
      have hd : HasDerivAt (fun u : ℝ ↦ -α * u) (-α) s := by
        simpa using (hasDerivAt_id s).const_mul (-α)
      convert (Real.hasDerivAt_exp (-α * s)).comp s hd using 1
      · ext u; simp [neg_mul]
      · ring
  have hq' : ∀ s : ℝ, HasDerivAt (fun u ↦ -α * Real.exp (-α * u))
      (α ^ 2 * Real.exp (-α * s)) s := fun s ↦ by
    convert (hq s).const_mul (-α) using 1
    ring
  have hq'' : Continuous (fun s : ℝ ↦ α ^ 2 * Real.exp (-α * s)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hsub := jordanDecomp_sub hq hq' hq'' α t
  refine ⟨?_, hneg⟩
  linarith [hα.le]

end JordanDecomposition

/-! ### 2. Radial Eigenvalue Bounds and Radial Hessian (Lemma 3 `\label{lem:radialhessian}`) -/

section RadialHessian

/-- Squared Euclidean diameter $\sup_{x, y \in \Omega} \|x - y\|_2^2$ of a subset
$\Omega \subseteq \mathbb{R}^d$. -/
noncomputable def sqDiam {d : ℕ} (Ω : Set (Euc d)) : ℝ :=
  sSup {s : ℝ | ∃ x ∈ Ω, ∃ y ∈ Ω, s = ‖x - y‖ ^ 2}

theorem sq_norm_sub_le_sqDiam {d : ℕ} {Ω : Set (Euc d)} (hΩ_comp : IsCompact Ω)
    {x y : Euc d} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ‖x - y‖ ^ 2 ≤ sqDiam Ω := by
  have hbdd : BddAbove {s : ℝ | ∃ u ∈ Ω, ∃ v ∈ Ω, s = ‖u - v‖ ^ 2} := by
    obtain ⟨R, hR⟩ := hΩ_comp.isBounded.subset_closedBall 0
    refine ⟨(2 * R) ^ 2, ?_⟩
    rintro s ⟨u, hu, v, hv, rfl⟩
    have hu' := hR hu
    have hv' := hR hv
    rw [Metric.mem_closedBall, dist_zero_right] at hu' hv'
    have htri : ‖u - v‖ ≤ 2 * R := by linarith [norm_sub_le u v]
    have hR0 : 0 ≤ R := (norm_nonneg u).trans hu'
    nlinarith [norm_nonneg (u - v)]
  exact le_csSup hbdd ⟨x, hx, y, hy, rfl⟩

theorem sqDiam_nonneg {d : ℕ} {Ω : Set (Euc d)} (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty) :
    0 ≤ sqDiam Ω := by
  obtain ⟨x, hx⟩ := hΩ_ne
  exact (sq_nonneg ‖x - x‖).trans (sq_norm_sub_le_sqDiam hΩ_comp hx hx)

/-- Minimum radial Hessian eigenvalue $\underline{\lambda}[q]$ over $s \in I$
(Eq. (27) / Eq. (34)): $\inf_{s \in I} \min\{2q'(s), 2q'(s) + 4s q''(s)\}$. -/
noncomputable def radialLowerEigOn (q' q'' : ℝ → ℝ) (I : Set ℝ) : ℝ :=
  sInf (Set.image (fun s : ℝ ↦ min (2 * q' s) (2 * q' s + 4 * s * q'' s)) I)

@[simp]
theorem radialLowerEigOn_def (q' q'' : ℝ → ℝ) (I : Set ℝ) :
    radialLowerEigOn q' q'' I =
      sInf (Set.image (fun s : ℝ ↦ min (2 * q' s) (2 * q' s + 4 * s * q'' s)) I) := by
  rw [radialLowerEigOn]

/-- Maximum radial Hessian eigenvalue $\overline{\Lambda}[q]$ over $s \in I$
(Eq. (27) / Eq. (34)): $\sup_{s \in I} \max\{2q'(s), 2q'(s) + 4s q''(s)\}$. -/
noncomputable def radialUpperEigOn (q' q'' : ℝ → ℝ) (I : Set ℝ) : ℝ :=
  sSup (Set.image (fun s : ℝ ↦ max (2 * q' s) (2 * q' s + 4 * s * q'' s)) I)

@[simp]
theorem radialUpperEigOn_def (q' q'' : ℝ → ℝ) (I : Set ℝ) :
    radialUpperEigOn q' q'' I =
      sSup (Set.image (fun s : ℝ ↦ max (2 * q' s) (2 * q' s + 4 * s * q'' s)) I) := by
  rw [radialUpperEigOn]

theorem radialLowerEigOn_le_of_mem {q' q'' : ℝ → ℝ} {I : Set ℝ}
    (hbdd : BddBelow (Set.image (fun s : ℝ ↦ min (2 * q' s) (2 * q' s + 4 * s * q'' s)) I))
    {s : ℝ} (hs : s ∈ I) :
    radialLowerEigOn q' q'' I ≤ min (2 * q' s) (2 * q' s + 4 * s * q'' s) :=
  csInf_le hbdd ⟨s, hs, rfl⟩

theorem le_radialUpperEigOn_of_mem {q' q'' : ℝ → ℝ} {I : Set ℝ}
    (hbdd : BddAbove (Set.image (fun s : ℝ ↦ max (2 * q' s) (2 * q' s + 4 * s * q'' s)) I))
    {s : ℝ} (hs : s ∈ I) :
    max (2 * q' s) (2 * q' s + 4 * s * q'' s) ≤ radialUpperEigOn q' q'' I :=
  le_csSup hbdd ⟨s, hs, rfl⟩

/-- Hessian linear operator $\nabla^2 \psi(z) = 2q'(\|z\|_2^2) I_d + 4q''(\|z\|_2^2) z z^\top$
of a radial function $\psi(z) = q(\|z\|_2^2)$ (Eq. (35), Appendix C.1 line 158). -/
noncomputable def radialHessianOp {d : ℕ} (q' q'' : ℝ) (z : Euc d) : Euc d →L[ℝ] Euc d :=
  (2 * q') • ContinuousLinearMap.id ℝ (Euc d) + (4 * q'') • ((innerSL ℝ z).smulRight z)

theorem radialHessianOp_apply {d : ℕ} (q' q'' : ℝ) (z h : Euc d) :
    radialHessianOp q' q'' z h = (2 * q') • h + (4 * q'' * ⟪z, h⟫) • z := by
  simp only [radialHessianOp, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]

theorem inner_radialHessianOp_self {d : ℕ} (q' q'' : ℝ) (z h : Euc d) :
    ⟪radialHessianOp q' q'' z h, h⟫ = 2 * q' * ‖h‖ ^ 2 + 4 * q'' * ⟪z, h⟫ ^ 2 := by
  rw [radialHessianOp_apply, inner_add_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  ring

/-- Gradient of a radial function $\psi(z) = q(\|z\|_2^2)$ is $\nabla \psi(z) = 2q'(\|z\|_2^2) z$
(Appendix E.4, line 942). -/
theorem hasGradientAt_radial {d : ℕ} {q : ℝ → ℝ} {q' : ℝ} {z : Euc d}
    (hq : HasDerivAt q q' (‖z‖ ^ 2)) :
    HasGradientAt (fun x : Euc d ↦ q (‖x‖ ^ 2)) ((2 * q') • z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp := hq.hasFDerivAt.comp z (hasFDerivAt_id z).norm_sq
  refine hcomp.congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real, id_eq]
  ring

/-- Fréchet derivative of the radial gradient $z \mapsto 2q'(\|z\|_2^2) z$ is the radial Hessian
$\nabla^2 \psi(z) = 2q'(\|z\|_2^2) I_d + 4q''(\|z\|_2^2) z z^\top$
(Appendix C.1, Eq. (35)). -/
theorem hasFDerivAt_radialGrad {d : ℕ} {q' : ℝ → ℝ} {q'' : ℝ} {z : Euc d}
    (hq' : HasDerivAt q' q'' (‖z‖ ^ 2)) :
    HasFDerivAt (fun x : Euc d ↦ (2 * q' (‖x‖ ^ 2)) • x)
      (radialHessianOp (q' (‖z‖ ^ 2)) q'' z) z := by
  have hscalar : HasFDerivAt (fun x : Euc d ↦ 2 * q' (‖x‖ ^ 2))
      ((4 * q'') • innerSL ℝ z) z := by
    have hcomp := (hq'.const_mul 2).hasFDerivAt.comp z (hasFDerivAt_id z).norm_sq
    refine hcomp.congr_fderiv ?_
    ext h
    simp only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, id_eq, smul_eq_mul]
    ring
  have hsmul := hscalar.smul (hasFDerivAt_id z)
  refine hsmul.congr_fderiv ?_
  ext h
  simp only [radialHessianOp_apply, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul]
  abel

/-- Loewner quadratic-form bounds $\min\{2q', 2q' + 4\|z\|_2^2 q''\} \|h\|_2^2 \le
\langle \nabla^2\psi(z) h, h \rangle \le \max\{2q', 2q' + 4\|z\|_2^2 q''\} \|h\|_2^2$
(Lemma 3 `\label{lem:radialhessian}`, Eq. (36)). -/
theorem radialHessianOp_loewner_bounds {d : ℕ} (q' q'' : ℝ) (z h : Euc d) :
    min (2 * q') (2 * q' + 4 * ‖z‖ ^ 2 * q'') * ‖h‖ ^ 2 ≤ ⟪radialHessianOp q' q'' z h, h⟫ ∧
      ⟪radialHessianOp q' q'' z h, h⟫ ≤ max (2 * q') (2 * q' + 4 * ‖z‖ ^ 2 * q'') * ‖h‖ ^ 2 := by
  rw [inner_radialHessianOp_self]
  have hcs : ⟪z, h⟫ ^ 2 ≤ ‖z‖ ^ 2 * ‖h‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm z h
    have h2 : |⟪z, h⟫| ^ 2 ≤ (‖z‖ * ‖h‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    nlinarith
  have hsq_nn : 0 ≤ ⟪z, h⟫ ^ 2 := sq_nonneg _
  by_cases hq'' : 0 ≤ q''
  · have hlo : 2 * q' * ‖h‖ ^ 2 ≤ 2 * q' * ‖h‖ ^ 2 + 4 * q'' * ⟪z, h⟫ ^ 2 := by nlinarith
    have hhi : 2 * q' * ‖h‖ ^ 2 + 4 * q'' * ⟪z, h⟫ ^ 2 ≤
        (2 * q' + 4 * ‖z‖ ^ 2 * q'') * ‖h‖ ^ 2 := by nlinarith
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg ‖h‖)).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖h‖))⟩
  · push Not at hq''
    have hlo : (2 * q' + 4 * ‖z‖ ^ 2 * q'') * ‖h‖ ^ 2 ≤
        2 * q' * ‖h‖ ^ 2 + 4 * q'' * ⟪z, h⟫ ^ 2 := by nlinarith
    have hhi : 2 * q' * ‖h‖ ^ 2 + 4 * q'' * ⟪z, h⟫ ^ 2 ≤ 2 * q' * ‖h‖ ^ 2 := by nlinarith
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg ‖h‖)).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ‖h‖))⟩

/-- Operator-norm bound $\|\nabla^2 \psi(z)\|_{\mathrm{op}} \le
\max\{|2q'|, |2q' + 4\|z\|_2^2 q''|\}$ via orthogonal radial/tangential decomposition
(Appendix C.1, line 213). -/
theorem radialHessianOp_opNorm_le {d : ℕ} (q' q'' : ℝ) (z : Euc d) :
    ‖radialHessianOp q' q'' z‖ ≤ max |2 * q'| |2 * q' + 4 * ‖z‖ ^ 2 * q''| := by
  let M := max |2 * q'| |2 * q' + 4 * ‖z‖ ^ 2 * q''|
  have hM : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun h ↦ ?_
  by_cases hz : z = 0
  · subst hz
    rw [radialHessianOp_apply, inner_zero_left, mul_zero, zero_smul, add_zero, norm_smul,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let u : Euc d := (1 / ‖z‖) • z
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hzn.ne']
    have hu_inner : ⟪u, u⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    let h_par : Euc d := ⟪u, h⟫ • u
    let h_perp : Euc d := h - h_par
    have horth : ⟪h_par, h_perp⟫ = 0 := by
      dsimp only [h_par, h_perp]
      rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right, inner_smul_right,
        hu_inner, mul_one, sub_self, mul_zero]
    have hsplit_h : h = h_par + h_perp := by simp [h_perp]
    have hpyth_h : ‖h‖ ^ 2 = ‖h_par‖ ^ 2 + ‖h_perp‖ ^ 2 := by
      calc ‖h‖ ^ 2 = ‖h_par + h_perp‖ ^ 2 := by rw [← hsplit_h]
        _ = ‖h_par‖ ^ 2 + 2 * ⟪h_par, h_perp⟫ + ‖h_perp‖ ^ 2 := norm_add_sq_real h_par h_perp
        _ = ‖h_par‖ ^ 2 + ‖h_perp‖ ^ 2 := by rw [horth]; ring
    have hz_u : z = ‖z‖ • u := by
      dsimp only [u]
      rw [smul_smul, mul_one_div_cancel hzn.ne', one_smul]
    have hOp_eq : radialHessianOp q' q'' z h =
        (2 * q' + 4 * ‖z‖ ^ 2 * q'') • h_par + (2 * q') • h_perp := by
      rw [radialHessianOp_apply]
      have h1 : (2 * q') • h = (2 * q') • h_par + (2 * q') • h_perp := by
        conv_lhs => rw [hsplit_h]
        rw [smul_add]
      have h2 : (4 * q'' * ⟪z, h⟫) • z = (4 * ‖z‖ ^ 2 * q'') • h_par := by
        calc (4 * q'' * ⟪z, h⟫) • z
            = (4 * q'' * ⟪‖z‖ • u, h⟫) • (‖z‖ • u) := by rw [← hz_u]
          _ = (4 * ‖z‖ ^ 2 * q'') • (⟪u, h⟫ • u) := by
              rw [inner_smul_left, RCLike.conj_to_real,
                smul_smul (4 * q'' * (‖z‖ * ⟪u, h⟫)) ‖z‖ u,
                smul_smul (4 * ‖z‖ ^ 2 * q'') ⟪u, h⟫ u]
              congr 1
              ring
      rw [h1, h2, add_comm ((2 * q') • h_par), add_assoc, ← add_smul, add_comm ((2 * q') • h_perp)]
    have horth_op : ⟪(2 * q' + 4 * ‖z‖ ^ 2 * q'') • h_par, (2 * q') • h_perp⟫ = 0 := by
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, horth, mul_zero]
    have hpyth_op : ‖radialHessianOp q' q'' z h‖ ^ 2 =
        (2 * q' + 4 * ‖z‖ ^ 2 * q'') ^ 2 * ‖h_par‖ ^ 2 + (2 * q') ^ 2 * ‖h_perp‖ ^ 2 := by
      simp only [hOp_eq, norm_add_sq_real, horth_op, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hM1 : (2 * q') ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
    have hM2 : (2 * q' + 4 * ‖z‖ ^ 2 * q'') ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
    have hsq_le : ‖radialHessianOp q' q'' z h‖ ^ 2 ≤ (M * ‖h‖) ^ 2 := by
      calc ‖radialHessianOp q' q'' z h‖ ^ 2
          = (2 * q' + 4 * ‖z‖ ^ 2 * q'') ^ 2 * ‖h_par‖ ^ 2 +
              (2 * q') ^ 2 * ‖h_perp‖ ^ 2 := hpyth_op
        _ ≤ M ^ 2 * ‖h_par‖ ^ 2 + M ^ 2 * ‖h_perp‖ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right hM2 (sq_nonneg _))
              (mul_le_mul_of_nonneg_right hM1 (sq_nonneg _))
        _ = M ^ 2 * (‖h_par‖ ^ 2 + ‖h_perp‖ ^ 2) := by ring
        _ = (M * ‖h‖) ^ 2 := by rw [← hpyth_h]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp hsq_le

/-- **Lemma 3 (`\label{lem:radialhessian}` — Radial Hessian Bounds)**: for $\psi(z) = q(\|z\|_2^2)$
with $q \in C^2$, its gradient is $\nabla\psi(z) = 2q'(\|z\|_2^2)z$, its Hessian is
$\nabla^2\psi(z) = 2q'(\|z\|_2^2)I_d + 4q''(\|z\|_2^2) z z^\top$, and on any subset $S$ with
$\{\|z\|_2^2 : z \in S\} \subseteq I$,
$\underline{\lambda}_I[q] I_d \preceq \nabla^2 \psi(z) \preceq \overline{\Lambda}_I[q] I_d$. -/
theorem lem_radialhessian {d : ℕ} {q q' q'' : ℝ → ℝ} {I : Set ℝ} {S : Set (Euc d)}
    (hq : ∀ s : ℝ, HasDerivAt q (q' s) s)
    (hq' : ∀ s : ℝ, HasDerivAt q' (q'' s) s)
    (hS_sub : ∀ z ∈ S, ‖z‖ ^ 2 ∈ I)
    (hbdd_lo : BddBelow (Set.image (fun s : ℝ ↦ min (2 * q' s) (2 * q' s + 4 * s * q'' s)) I))
    (hbdd_hi : BddAbove (Set.image (fun s : ℝ ↦ max (2 * q' s) (2 * q' s + 4 * s * q'' s)) I)) :
    (∀ z : Euc d, HasGradientAt (fun x : Euc d ↦ q (‖x‖ ^ 2)) ((2 * q' (‖z‖ ^ 2)) • z) z) ∧
      (∀ z : Euc d, HasFDerivAt (fun x : Euc d ↦ (2 * q' (‖x‖ ^ 2)) • x)
        (radialHessianOp (q' (‖z‖ ^ 2)) (q'' (‖z‖ ^ 2)) z) z) ∧
      (∀ z ∈ S, ∀ h : Euc d,
        radialLowerEigOn q' q'' I * ‖h‖ ^ 2 ≤
          ⟪radialHessianOp (q' (‖z‖ ^ 2)) (q'' (‖z‖ ^ 2)) z h, h⟫ ∧
        ⟪radialHessianOp (q' (‖z‖ ^ 2)) (q'' (‖z‖ ^ 2)) z h, h⟫ ≤
          radialUpperEigOn q' q'' I * ‖h‖ ^ 2) := by
  refine ⟨fun z ↦ hasGradientAt_radial (hq (‖z‖ ^ 2)),
    fun z ↦ hasFDerivAt_radialGrad (hq' (‖z‖ ^ 2)), fun z hz h ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := radialHessianOp_loewner_bounds (q' (‖z‖ ^ 2)) (q'' (‖z‖ ^ 2)) z h
  exact ⟨(mul_le_mul_of_nonneg_right (radialLowerEigOn_le_of_mem hbdd_lo (hS_sub z hz))
    (sq_nonneg ‖h‖)).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right (le_radialUpperEigOn_of_mem hbdd_hi (hS_sub z hz))
      (sq_nonneg ‖h‖))⟩

end RadialHessian

/-! ### 3. Strong Convexity & Lipschitz Gradient from Radial Hessian (Lemma 4, Corollary 1) -/

section RadialConvexityAndLip

/-- Any $C^2$ radial function $\psi(z) = q(\|z\|_2^2)$ whose radial Hessian eigenvalues satisfy
$\min\{2q'(\|z\|_2^2), 2q'(\|z\|_2^2) + 4\|z\|_2^2 q''(\|z\|_2^2)\} \ge \lambda$ on a convex
set $S \subseteq \mathbb{R}^d$ is $\lambda$-strongly convex on $S$. -/
theorem strongConvexOn_radial_of_eig_ge {d : ℕ} {S : Set (Euc d)} (hS : Convex ℝ S)
    {q q' q'' : ℝ → ℝ} {lam : ℝ}
    (hq : ∀ s : ℝ, HasDerivAt q (q' s) s)
    (hq' : ∀ s : ℝ, HasDerivAt q' (q'' s) s)
    (heig : ∀ z ∈ S,
      lam ≤ min (2 * q' (‖z‖ ^ 2)) (2 * q' (‖z‖ ^ 2) + 4 * ‖z‖ ^ 2 * q'' (‖z‖ ^ 2))) :
    StrongConvexOn S lam (fun z : Euc d ↦ q (‖z‖ ^ 2)) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let v : Euc d := y - x
  let γ : ℝ → Euc d := fun t ↦ x + t • v
  let φ : ℝ → ℝ := fun t ↦ q (‖γ t‖ ^ 2)
  let φ' : ℝ → ℝ := fun t ↦ ⟪(2 * q' (‖γ t‖ ^ 2)) • γ t, v⟫
  let φ'' : ℝ → ℝ := fun t ↦
    ⟪radialHessianOp (q' (‖γ t‖ ^ 2)) (q'' (‖γ t‖ ^ 2)) (γ t) v, v⟫
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    have h1 := ((hasDerivAt_id t).smul_const v).const_add x
    simpa [γ] using h1
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have hcomp := ((hasGradientAt_radial (hq (‖γ t‖ ^ 2))).hasFDerivAt).comp_hasDerivAt
      t (hγ_deriv t)
    simpa only [φ, φ', Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
  have hφ'_deriv : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t := fun t ↦ by
    have hgrad_t : HasDerivAt (fun s : ℝ ↦ (2 * q' (‖γ s‖ ^ 2)) • γ s)
        (radialHessianOp (q' (‖γ t‖ ^ 2)) (q'' (‖γ t‖ ^ 2)) (γ t) v) t :=
      (hasFDerivAt_radialGrad (hq' (‖γ t‖ ^ 2))).comp_hasDerivAt t (hγ_deriv t)
    have hinner := hgrad_t.inner ℝ (hasDerivAt_const t v)
    simpa only [φ', φ'', inner_zero_right, zero_add] using hinner
  let h : ℝ → ℝ := fun t ↦ φ t - (lam / 2) * t ^ 2 * ‖v‖ ^ 2
  let h' : ℝ → ℝ := fun t ↦ φ' t - lam * t * ‖v‖ ^ 2
  let h'' : ℝ → ℝ := fun t ↦ φ'' t - lam * ‖v‖ ^ 2
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t ↦ by
    have hp := ((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul ((lam / 2) * ‖v‖ ^ 2)
    convert (hφ_deriv t).sub hp using 1
    · ext s; simp only [h, Pi.sub_apply, Pi.mul_apply, id_eq]; ring
    · simp only [h', id_eq]; ring
  have hh'_deriv : ∀ t : ℝ, HasDerivAt h' (h'' t) t := fun t ↦ by
    have hl := (hasDerivAt_id t).const_mul (lam * ‖v‖ ^ 2)
    convert (hφ'_deriv t).sub hl using 1
    · ext s; simp only [h', Pi.sub_apply, id_eq]; ring
    · simp only [h'']; ring
  have hh_cvx : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) h := by
    refine convexOn_of_deriv2_nonneg (convex_Icc 0 1)
      (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hh_deriv t).differentiableAt.differentiableWithinAt)
      (fun t _ ↦ ?_)
      (fun t ht ↦ ?_)
    · have hderiv_eq : deriv h = h' := funext fun s ↦ (hh_deriv s).deriv
      rw [hderiv_eq]
      exact (hh'_deriv t).differentiableAt.differentiableWithinAt
    · have hderiv_eq : deriv h = h' := funext fun s ↦ (hh_deriv s).deriv
      have hderiv2_eq : deriv h' t = h'' t := (hh'_deriv t).deriv
      change 0 ≤ deriv (deriv h) t
      rw [hderiv_eq, hderiv2_eq]
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
      have hγ_mem : γ t ∈ S := by
        have hcomb : γ t = (1 - t) • x + t • y := by
          dsimp only [γ, v]; module
        rw [hcomb]
        exact hS hx hy (sub_nonneg.2 ht_icc.2) ht_icc.1 (sub_add_cancel 1 t)
      obtain ⟨hlo, _⟩ :=
        radialHessianOp_loewner_bounds (q' (‖γ t‖ ^ 2)) (q'' (‖γ t‖ ^ 2)) (γ t) v
      have hlam_le := mul_le_mul_of_nonneg_right (heig (γ t) hγ_mem) (sq_nonneg ‖v‖)
      dsimp only [h'', φ'']
      linarith
  have hcvx_pt := hh_cvx.2 (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
    ha hb hab
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hcvx_pt
  have hγb : γ b = a • x + b • y := by
    have ha_eq : a = 1 - b := by linarith
    dsimp only [γ, v]; rw [ha_eq]; module
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = y := by simp [γ, v]
  have hnorm_v : ‖v‖ = ‖x - y‖ := norm_sub_rev y x
  dsimp only [h, φ] at hcvx_pt
  rw [hγb, hγ0, hγ1, hnorm_v] at hcvx_pt
  have hab_eq : b - b ^ 2 = a * b := by
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]; ring
  change q (‖a • x + b • y‖ ^ 2) ≤
    a * q (‖x‖ ^ 2) + b * q (‖y‖ ^ 2) - a * b * (lam / 2 * ‖x - y‖ ^ 2)
  rw [← hab_eq]
  linarith [hcvx_pt]

/-- Global $L$-Lipschitz continuity of the radial gradient $\nabla\psi(z) = 2q'(\|z\|_2^2)z$
when $\|\nabla^2\psi(z)\|_{\mathrm{op}} \le L$ for all $z \in \mathbb{R}^d$. -/
theorem lipschitz_radialGrad_of_opNorm_le {d : ℕ} {q' q'' : ℝ → ℝ} {L : ℝ}
    (hq' : ∀ s : ℝ, HasDerivAt q' (q'' s) s)
    (hop : ∀ z : Euc d, ‖radialHessianOp (q' (‖z‖ ^ 2)) (q'' (‖z‖ ^ 2)) z‖ ≤ L) :
    ∀ x y : Euc d, ‖(2 * q' (‖x‖ ^ 2)) • x - (2 * q' (‖y‖ ^ 2)) • y‖ ≤ L * ‖x - y‖ := fun x y ↦ by
  have hdiff : Differentiable ℝ (fun z : Euc d ↦ (2 * q' (‖z‖ ^ 2)) • z) :=
    fun z ↦ (hasFDerivAt_radialGrad (hq' (‖z‖ ^ 2))).differentiableAt
  have hderiv_le : ∀ z : Euc d, ‖fderiv ℝ (fun u : Euc d ↦ (2 * q' (‖u‖ ^ 2)) • u) z‖ ≤ L :=
    fun z ↦ by
      rw [(hasFDerivAt_radialGrad (hq' (‖z‖ ^ 2))).fderiv]
      exact hop z
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z)
    (fun z _ ↦ hderiv_le z) (Set.mem_univ y) (Set.mem_univ x)

/-- **Lemma 4 (`\label{lem:sufficient}` — Sufficient Condition for Convexity)**: if $q \in C^2$
satisfies $q'(s) \ge 0$ and $q''(s) \ge 0$ for all $s \in I$, then $\underline{\lambda}_I[q] \ge 0$,
$\overline{\Lambda}_I[q] \ge \underline{\lambda}_I[q] \ge 0$, and $z \mapsto q(\|z\|_2^2)$ is
convex on any convex set $S$ with $\{\|z\|_2^2 : z \in S\} \subseteq I$
(`appendix.tex`, line 174). -/
theorem lem_sufficient {d : ℕ} {S : Set (Euc d)} (hS : Convex ℝ S)
    {q q' q'' : ℝ → ℝ} {I : Set ℝ} (hI_ne : I.Nonempty)
    (hq : ∀ s : ℝ, HasDerivAt q (q' s) s)
    (hq' : ∀ s : ℝ, HasDerivAt q' (q'' s) s)
    (hS_sub : ∀ z ∈ S, ‖z‖ ^ 2 ∈ I)
    (hq'_nn : ∀ s ∈ I, 0 ≤ q' s)
    (hq''_nn : ∀ s ∈ I, 0 ≤ q'' s)
    (hI_nn : ∀ s ∈ I, 0 ≤ s)
    (hbdd_hi : BddAbove (Set.image (fun s : ℝ ↦ max (2 * q' s) (2 * q' s + 4 * s * q'' s)) I)) :
    0 ≤ radialLowerEigOn q' q'' I ∧
      radialLowerEigOn q' q'' I ≤ radialUpperEigOn q' q'' I ∧
      ConvexOn ℝ S (fun z : Euc d ↦ q (‖z‖ ^ 2)) := by
  have hpt_nn : ∀ s ∈ I, 0 ≤ min (2 * q' s) (2 * q' s + 4 * s * q'' s) := fun s hs ↦ by
    have h1 : 0 ≤ 2 * q' s := by linarith [hq'_nn s hs]
    have h2 : 0 ≤ 4 * s * q'' s := by
      have hs0 := hI_nn s hs
      have hq0 := hq''_nn s hs
      positivity
    exact le_min h1 (by linarith)
  have hlo_nn : 0 ≤ radialLowerEigOn q' q'' I := by
    refine Real.sInf_nonneg ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hpt_nn s hs
  have hlo_le_hi : radialLowerEigOn q' q'' I ≤ radialUpperEigOn q' q'' I := by
    obtain ⟨s₀, hs₀⟩ := hI_ne
    have hbdd_lo : BddBelow (Set.image (fun s : ℝ ↦ min (2 * q' s) (2 * q' s + 4 * s * q'' s)) I) :=
      ⟨0, fun _ ⟨s, hs, h⟩ ↦ h ▸ hpt_nn s hs⟩
    calc radialLowerEigOn q' q'' I
        ≤ min (2 * q' s₀) (2 * q' s₀ + 4 * s₀ * q'' s₀) :=
          radialLowerEigOn_le_of_mem hbdd_lo hs₀
      _ ≤ max (2 * q' s₀) (2 * q' s₀ + 4 * s₀ * q'' s₀) :=
          min_le_max
      _ ≤ radialUpperEigOn q' q'' I :=
          le_radialUpperEigOn_of_mem hbdd_hi hs₀
  have hsc : StrongConvexOn S 0 (fun z : Euc d ↦ q (‖z‖ ^ 2)) :=
    strongConvexOn_radial_of_eig_ge hS hq hq' fun z hz ↦ hpt_nn _ (hS_sub z hz)
  have hcvx : ConvexOn ℝ S (fun z : Euc d ↦ q (‖z‖ ^ 2)) := by
    refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simpa using hsc.2 hx hy ha hb hab
  exact ⟨hlo_nn, hlo_le_hi, hcvx⟩

/-- **Corollary 1 (`\label{pro:StrongConvexMMD}` — Strong Convexity of DC Decomposition in
MMD)**: if $k(x, y) = q(\|x - y\|_2^2)$ with $q = q_+ - q_-$ where $q_\pm$ satisfy
$\lambda_\pm = \underline{\lambda}_I[q_\pm] \ge 0$ and $\Lambda_\pm = \overline{\Lambda}_I[q_\pm]
< \infty$ on a compact convex set $\Omega \subseteq \mathbb{R}^d$, then on $\mathcal{P}_2(\Omega)$,
$\mathcal{F}^+$ is $\lambda_-$-totally convex and $\mathcal{F}^-$ is $\lambda_+$-totally convex
(`appendix.tex`, line 183). -/
theorem pro_StrongConvexMMD {d : ℕ} {Ω : Set (Euc d)} (hΩ_conv : Convex ℝ Ω)
    {ν : P2 d} (hν : ν ∈ P2Supported Ω)
    {q qp q'p q''p qm q'm q''m : ℝ → ℝ} {I : Set ℝ}
    (hq : ∀ s : ℝ, q s = qp s - qm s)
    (hqp : ∀ s : ℝ, HasDerivAt qp (q'p s) s)
    (hq'p : ∀ s : ℝ, HasDerivAt q'p (q''p s) s)
    (hqm : ∀ s : ℝ, HasDerivAt qm (q'm s) s)
    (hq'm : ∀ s : ℝ, HasDerivAt q'm (q''m s) s)
    (hΩ_sub : ∀ z ∈ Ω - Ω, ‖z‖ ^ 2 ∈ I)
    (hlamp_nn : 0 ≤ radialLowerEigOn q'p q''p I)
    (hlamm_nn : 0 ≤ radialLowerEigOn q'm q''m I)
    (hbdd_lop : BddBelow (Set.image (fun s : ℝ ↦ min (2 * q'p s) (2 * q'p s + 4 * s * q''p s)) I))
    (hbdd_lom : BddBelow (Set.image (fun s : ℝ ↦ min (2 * q'm s) (2 * q'm s + 4 * s * q''m s)) I))
    {Lp Lm : ℝ} (hLp : 0 ≤ Lp) (hLm : 0 ≤ Lm)
    (hop_p : ∀ z : Euc d,
      ‖radialHessianOp (q'p (‖z‖ ^ 2)) (q''p (‖z‖ ^ 2)) z‖ ≤ Lp)
    (hop_m : ∀ z : Euc d,
      ‖radialHessianOp (q'm (‖z‖ ^ 2)) (q''m (‖z‖ ^ 2)) z‖ ≤ Lm) :
    let ψp : Euc d → ℝ := fun z ↦ qp (‖z‖ ^ 2)
    let ψm : Euc d → ℝ := fun z ↦ qm (‖z‖ ^ 2)
    (∀ μ : P2 d, tiMmdFp ψp ψm ν μ - tiMmdFm ψp ψm ν μ =
        mmdHalfSq (fun x y ↦ q (‖x - y‖ ^ 2)) ν μ) ∧
      IsTotallyConvexOn (P2Supported Ω) (radialLowerEigOn q'm q''m I) (tiMmdFp ψp ψm ν) ∧
      IsTotallyConvexOn (P2Supported Ω) (radialLowerEigOn q'p q''p I) (tiMmdFm ψp ψm ν) := by
  dsimp only
  let ψp : Euc d → ℝ := fun z ↦ qp (‖z‖ ^ 2)
  let ψm : Euc d → ℝ := fun z ↦ qm (‖z‖ ^ 2)
  have hp_grad : ∀ z : Euc d, HasGradientAt ψp ((2 * q'p (‖z‖ ^ 2)) • z) z :=
    fun z ↦ hasGradientAt_radial (hqp (‖z‖ ^ 2))
  have hm_grad : ∀ z : Euc d, HasGradientAt ψm ((2 * q'm (‖z‖ ^ 2)) • z) z :=
    fun z ↦ hasGradientAt_radial (hqm (‖z‖ ^ 2))
  have hp_cd : ContDiff ℝ 1 ψp := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun z ↦ (hp_grad z).differentiableAt, ?_⟩
    have hg_cont : Continuous (fun z : Euc d ↦ (2 * q'p (‖z‖ ^ 2)) • z) :=
      Differentiable.continuous fun z ↦ (hasFDerivAt_radialGrad (hq'p (‖z‖ ^ 2))).differentiableAt
    refine ((InnerProductSpace.toDual ℝ (Euc d)).continuous.comp hg_cont).congr fun z ↦ ?_
    exact ((hp_grad z).hasFDerivAt.fderiv).symm
  have hm_cd : ContDiff ℝ 1 ψm := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun z ↦ (hm_grad z).differentiableAt, ?_⟩
    have hg_cont : Continuous (fun z : Euc d ↦ (2 * q'm (‖z‖ ^ 2)) • z) :=
      Differentiable.continuous fun z ↦ (hasFDerivAt_radialGrad (hq'm (‖z‖ ^ 2))).differentiableAt
    refine ((InnerProductSpace.toDual ℝ (Euc d)).continuous.comp hg_cont).congr fun z ↦ ?_
    exact ((hm_grad z).hasFDerivAt.fderiv).symm
  have hp_lip : ∀ x y : Euc d, ‖∇ ψp x - ∇ ψp y‖ ≤ Lp * ‖x - y‖ := fun x y ↦ by
    rw [(hp_grad x).gradient, (hp_grad y).gradient]
    exact lipschitz_radialGrad_of_opNorm_le hq'p hop_p x y
  have hm_lip : ∀ x y : Euc d, ‖∇ ψm x - ∇ ψm y‖ ≤ Lm * ‖x - y‖ := fun x y ↦ by
    rw [(hm_grad x).gradient, (hm_grad y).gradient]
    exact lipschitz_radialGrad_of_opNorm_le hq'm hop_m x y
  have hp_sc : StrongConvexOn (Ω - Ω) (radialLowerEigOn q'p q''p I) ψp :=
    strongConvexOn_radial_of_eig_ge (hΩ_conv.sub hΩ_conv) hqp hq'p fun z hz ↦
      radialLowerEigOn_le_of_mem hbdd_lop (hΩ_sub z hz)
  have hm_sc : StrongConvexOn (Ω - Ω) (radialLowerEigOn q'm q''m I) ψm :=
    strongConvexOn_radial_of_eig_ge (hΩ_conv.sub hΩ_conv) hqm hq'm fun z hz ↦
      radialLowerEigOn_le_of_mem hbdd_lom (hΩ_sub z hz)
  exact prop_DC_radial_MMD_on hΩ_conv hν hlamp_nn hlamm_nn (fun z ↦ hq (‖z‖ ^ 2)) hp_cd hm_cd
    (fun z ↦ by simp) (fun z ↦ by simp) hLp hLm
    hp_lip hm_lip hp_sc hm_sc

end RadialConvexityAndLip

end Papers.arxiv_2606_27767
