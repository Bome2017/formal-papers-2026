module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Marc Jornet,
   "Characterizations of fractional operators via integral transforms", arXiv:2604.00714,
   https://arxiv.org/abs/2604.00714. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00714.Transmutation
public import Papers.arxiv_2604_00714.MultidimRLLp
public import Papers.arxiv_2604_00714.MultidimRLLpSpectral
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Transmuted Kernel and Fractional Integral Operators (Section 7)

This module continues the formalization of Section 7 of Daniel Cao Labora and Marc Jornet,
*"Characterizations of fractional operators via integral transforms"*
(`arXiv:2604.00714v2`, `formato_plano_sin_color.tex`, Section 7, lines 558–720), using only
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main contents

1. **Definition 7.7 and continuity sharpness counterexample**: Pointwise
   transmuted Riemann–Liouville integral (`transmutedRLIntegral`) and a discontinuous strictly
   increasing map (`counterexample_discontinuous_phi_rl_semigroup_fails`) showing that continuity
   of $\phi \in \Xi$ is essential for the semigroup law and transmutation identity.
2. **Lemma 7.5**: Isometric linear equivalences `compOpLpClosedEquiv` and
   `compOpLpOpenEquiv` for continuous $\phi \in \Xi$, operator-norm-one theorems
   (`lemma_7_5_opNorm_compOpLpClosedEquiv`, `lemma_7_5_opNorm_compOpLpOpenEquiv`), and the
   pullback constant-$1$ element `pullbackConstOne`.
3. **Theorem 7.6 (`\label{moci}` and `\label{th_prin}`)**: Fubini/Tonelli $\mathrm{L}^1$
   convolution bound (`integrableOn_and_integral_abs_kernelIntegral_le`), bounded linear operators
   `kernelIntegralOp` and `transmutedKernelIntegralOp`, a.e. coincidence with Definition 7.1
   (`coeFn_transmutedKernelIntegralOp`), and the transmutation relation with sharp norm bound
   (`theorem_7_6_transmutation_kernelIntegral`).
4. **Corollary 7.8**: Continuous transmuted Riemann–Liouville operator
   `transmutedRLOpOpen` on $\mathrm{L}^1((a, T), \mathrm{d}(\mathrm{volume} \circ \phi))$,
   transmutation relation and a.e. coincidence with `\label{hol}`
   (`corollary_7_8_transmutation_rl`), semigroup law (`transmutedRLOpOpen_add`), continuity on
   the positive orthant (`continuousOn_transmutedRLOpOpen_posOrthant`), and action on the
   constant-$1$ function (`transmutedRLOpOpen_pullbackConstOne`).
5. **Non-$C^1$ 2D joint non-vacuity witness** (`exists_non_c1_2d_transmutation_witness`): a
   continuous, componentwise strictly increasing, non-differentiable map on $[0, 1]^2$ jointly
   satisfying all hypotheses and conclusions of Lemma 7.5, Theorem 7.6, and Corollary 7.8.
-/

public section

namespace Papers.arxiv_2604_00714

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Definition 7.7 and Continuity Sharpness Counterexample -/

/-- **Definition 7.7 (pointwise transmuted Riemann–Liouville integral)**:
$I_{a,\phi}^\alpha f(t) = \frac{1}{\Gamma(\alpha)} \int_{[a, t]}
(\phi(t) - \phi(s))^{\alpha - 1} f(s)\,\mathrm{d}(\mu \circ \phi)(s)$. -/
noncomputable def transmutedRLIntegral {n : ℕ} (φ : (Fin n → ℝ) → (Fin n → ℝ))
    (μ : Measure (Fin n → ℝ)) (a T : Fin n → ℝ) (α : Fin n → ℝ)
    (f : (Fin n → ℝ) → ℝ) (t : Fin n → ℝ) : ℝ :=
  transmutedKernelIntegral φ μ a T (multidimRLKernel α) f t

/-- Unfolding equality for `transmutedRLIntegral`. -/
lemma transmutedRLIntegral_def {n : ℕ} (φ : (Fin n → ℝ) → (Fin n → ℝ))
    (μ : Measure (Fin n → ℝ)) (a T : Fin n → ℝ) (α : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) :
    transmutedRLIntegral φ μ a T α f =
      transmutedKernelIntegral φ μ a T (multidimRLKernel α) f := by rfl

/-- Factored Gamma form of `transmutedRLIntegral` matching equation `\label{hol}` verbatim. -/
lemma transmutedRLIntegral_eq {n : ℕ} (φ : (Fin n → ℝ) → (Fin n → ℝ))
    (μ : Measure (Fin n → ℝ)) (a T : Fin n → ℝ) (α : Fin n → ℝ)
    (f : (Fin n → ℝ) → ℝ) (t : Fin n → ℝ) :
    transmutedRLIntegral φ μ a T α f t =
      (∏ i : Fin n, (Real.Gamma (α i))⁻¹) *
        ∫ s in closedBox a t, (∏ i : Fin n, (φ t i - φ s i) ^ (α i - 1)) * f s
          ∂(pullbackBoxMeasure φ μ a T) := by
  rw [transmutedRLIntegral_def, transmutedKernelIntegral_apply, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_closedBox a t) fun s _ ↦ ?_
  rw [multidimRLKernel_apply]
  have hprod : ∏ i : Fin n, (φ t - φ s) i ^ (α i - 1) / Real.Gamma (α i) =
      (∏ i : Fin n, (Real.Gamma (α i))⁻¹) * ∏ i : Fin n, (φ t i - φ s i) ^ (α i - 1) := by
    simp only [div_eq_mul_inv, Pi.sub_apply, Finset.prod_mul_distrib, mul_comm]
  rw [hprod, mul_assoc]

private lemma setIntegral_fin1_Icc (c d : ℝ) (hcd : c ≤ d) (h : ℝ → ℝ) :
    ∫ s in closedBox (fun _ : Fin 1 ↦ c) (fun _ : Fin 1 ↦ d), h (s 0) =
      ∫ u in c..d, h u := by
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc c d =
      closedBox (fun _ : Fin 1 ↦ c) (fun _ : Fin 1 ↦ d) := by
    ext s; simp only [mem_preimage, MeasurableEquiv.funUnique_apply, mem_Icc, mem_closedBox_iff]
    exact ⟨fun h i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; exact h, fun h ↦ h 0⟩
  rw [← hpre]
  have hfun : ∫ s in (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc c d, h (s 0) =
      ∫ u in Icc c d, h u :=
    hmp.setIntegral_preimage_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding h (Icc c d)
  rw [hfun, intervalIntegral.integral_of_le hcd, integral_Icc_eq_integral_Ioc]

/-- **Sharpness counterexample for continuity in Corollary 7.8 and
Theorem 7.10**:
For the discontinuous strictly increasing jump map $\phi(t) = t$ ($t \le 1/2$),
$\phi(t) = t + 1$ ($t > 1/2$) on $[0, 1]$ with Lebesgue measure $\mu = \mathrm{volume}$, the
pointwise transmuted Riemann–Liouville integral satisfies
$I_{0,\phi}^1 (I_{0,\phi}^1 1)(1) = 1/2$, while $I_{0,\phi}^2 1(1) = 1 \neq 1/2$.
This confirms that the continuity hypothesis on $\phi \in \Xi$ is essential for the semigroup law
and transmutation identity in Corollary 7.8 and Theorem 7.10. -/
theorem counterexample_discontinuous_phi_rl_semigroup_fails :
    ∃ (φ : (Fin 1 → ℝ) → (Fin 1 → ℝ)),
      IsBoxStrictlyIncreasing (0 : Fin 1 → ℝ) (onesVec 1) φ ∧
      (∀ t ∈ closedBox (0 : Fin 1 → ℝ) (onesVec 1),
        transmutedRLIntegral φ volume (0 : Fin 1 → ℝ) (onesVec 1) (onesVec 1)
          (fun _ ↦ 1) t = t 0) ∧
      transmutedRLIntegral φ volume (0 : Fin 1 → ℝ) (onesVec 1) (onesVec 1)
        (transmutedRLIntegral φ volume (0 : Fin 1 → ℝ) (onesVec 1) (onesVec 1) (fun _ ↦ 1))
        (onesVec 1) = 1 / 2 ∧
      transmutedRLIntegral φ volume (0 : Fin 1 → ℝ) (onesVec 1) (onesVec 1 + onesVec 1)
        (fun _ ↦ 1) (onesVec 1) = 1 ∧
      transmutedRLIntegral φ volume (0 : Fin 1 → ℝ) (onesVec 1) (onesVec 1)
        (transmutedRLIntegral φ volume (0 : Fin 1 → ℝ) (onesVec 1) (onesVec 1) (fun _ ↦ 1))
        (onesVec 1) ≠
      transmutedRLIntegral φ volume (0 : Fin 1 → ℝ) (onesVec 1) (onesVec 1 + onesVec 1)
        (fun _ ↦ 1) (onesVec 1) := by
  have h1 : ∀ t ∈ closedBox (0 : Fin 1 → ℝ) (onesVec 1),
      transmutedRLIntegral jumpMap volume (0 : Fin 1 → ℝ) (onesVec 1) (onesVec 1)
        (fun _ ↦ 1) t = t 0 := by
    intro t ht
    rw [transmutedRLIntegral_def, transmutedKernelIntegral_apply, pullbackBoxMeasure_jumpMap_eq]
    have hsub : closedBox (0 : Fin 1 → ℝ) t ⊆ closedBox (0 : Fin 1 → ℝ) (onesVec 1) := by
      intro s hs
      rw [mem_closedBox_iff] at hs ht ⊢
      intro i; exact ⟨(hs i).1, (hs i).2.trans (ht i).2⟩
    rw [Measure.restrict_restrict (measurableSet_closedBox _ _), inter_eq_left.mpr hsub]
    simp_rw [multidimRLKernel_onesVec, mul_one]
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    have ht0 : (0 : ℝ) ≤ t 0 := (mem_closedBox_iff.mp ht 0).1
    have hbox : closedBox (0 : Fin 1 → ℝ) t =
        closedBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ t 0) := by
      ext s; simp only [mem_closedBox_iff]
      exact forall_congr' fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; rfl
    rw [hbox, volume_fin1_Icc 0 (t 0), sub_zero, ENNReal.toReal_ofReal ht0]
  have hbox01 : closedBox (0 : Fin 1 → ℝ) (onesVec 1) =
      closedBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    ext s; simp [mem_closedBox_iff, onesVec_apply]
  have h2 : transmutedRLIntegral jumpMap volume (0 : Fin 1 → ℝ) (onesVec 1) (onesVec 1)
      (transmutedRLIntegral jumpMap volume (0 : Fin 1 → ℝ) (onesVec 1) (onesVec 1) (fun _ ↦ 1))
      (onesVec 1) = 1 / 2 := by
    rw [transmutedRLIntegral_def, transmutedKernelIntegral_apply, pullbackBoxMeasure_jumpMap_eq,
      Measure.restrict_restrict (measurableSet_closedBox _ _), inter_self]
    have hcongr : ∫ s in closedBox (0 : Fin 1 → ℝ) (onesVec 1),
        multidimRLKernel (onesVec 1) (jumpMap (onesVec 1) - jumpMap s) *
          transmutedRLIntegral jumpMap volume (0 : Fin 1 → ℝ) (onesVec 1) (onesVec 1)
            (fun _ ↦ 1) s =
        ∫ s in closedBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)), s 0 := by
      rw [hbox01]
      refine setIntegral_congr_fun (measurableSet_closedBox _ _) fun s hs ↦ ?_
      rw [multidimRLKernel_onesVec, one_mul]
      exact h1 s (hbox01.symm ▸ hs)
    rw [hcongr, setIntegral_fin1_Icc 0 1 (by norm_num) (fun u ↦ u)]
    norm_num [integral_id]
  have h3 : transmutedRLIntegral jumpMap volume (0 : Fin 1 → ℝ) (onesVec 1)
      (onesVec 1 + onesVec 1) (fun _ ↦ 1) (onesVec 1) = 1 := by
    rw [transmutedRLIntegral_def, transmutedKernelIntegral_apply, pullbackBoxMeasure_jumpMap_eq,
      Measure.restrict_restrict (measurableSet_closedBox _ _), inter_self, hbox01]
    have hfun : ∫ s in closedBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)),
        multidimRLKernel (onesVec 1 + onesVec 1) (jumpMap (onesVec 1) - jumpMap s) * (1 : ℝ) =
        ∫ s in closedBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)),
          (2 - jumpMap1D (s 0)) := by
      refine setIntegral_congr_fun (measurableSet_closedBox _ _) fun s _ ↦ ?_
      rw [mul_one, multidimRLKernel_apply, Fin.prod_univ_one]
      have h2' : (onesVec 1 + onesVec 1) 0 = (2 : ℝ) := by simp [onesVec_apply]; norm_num
      have hG2 : Real.Gamma 2 = 1 := by
        rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
        norm_num
      rw [h2', hG2, div_one, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      simp [jumpMap_onesVec, jumpMap_apply]
    rw [hfun, setIntegral_fin1_Icc 0 1 (by norm_num) (fun u ↦ 2 - jumpMap1D u)]
    have hmono1 : IntervalIntegrable (fun u ↦ 2 - jumpMap1D u) volume 0 (1 / 2) :=
      intervalIntegrable_const.sub strictMono_jumpMap1D.monotone.intervalIntegrable
    have hmono2 : IntervalIntegrable (fun u ↦ 2 - jumpMap1D u) volume (1 / 2) 1 :=
      intervalIntegrable_const.sub strictMono_jumpMap1D.monotone.intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hmono1 hmono2]
    have hleft : ∫ u in (0 : ℝ)..(1 / 2), (2 - jumpMap1D u) =
        ∫ u in (0 : ℝ)..(1 / 2), (2 - u) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hu
      rw [jumpMap1D_apply, ite_eq_left_iff.mpr fun h ↦ absurd hu.2 h]
    have hright : ∫ u in (1 / 2 : ℝ)..1, (2 - jumpMap1D u) =
        ∫ u in (1 / 2 : ℝ)..1, (1 - u) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have hgt : ¬ u ≤ 1 / 2 := not_le.mpr hu.1
      rw [jumpMap1D_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hgt]
      ring
    have hl : ∫ u in (0 : ℝ)..(1 / 2), (2 - u) =
        (∫ _ in (0 : ℝ)..(1 / 2), (2 : ℝ)) - ∫ u in (0 : ℝ)..(1 / 2), u :=
      intervalIntegral.integral_sub intervalIntegrable_const (continuous_id.intervalIntegrable _ _)
    have hr : ∫ u in (1 / 2 : ℝ)..1, (1 - u) =
        (∫ _ in (1 / 2 : ℝ)..1, (1 : ℝ)) - ∫ u in (1 / 2 : ℝ)..1, u :=
      intervalIntegral.integral_sub intervalIntegrable_const (continuous_id.intervalIntegrable _ _)
    rw [hleft, hright, hl, hr]
    norm_num [integral_id]
  exact ⟨jumpMap, jumpMap_isBoxStrictlyIncreasing, h1, h2, h3, by rw [h2, h3]; norm_num⟩

/-! ### 2. Lemma 7.5: Isometric Composition Operator Equivalence $Q_\phi$ -/

private lemma measurePreserving_clampMap_closedBox_of_cont {n : ℕ} {a T : Fin n → ℝ}
    (haT : ∀ i, a i ≤ T i) {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : IsContinuousBoxStrictlyIncreasing a T φ) (μ : Measure (Fin n → ℝ)) :
    MeasurePreserving (clampMap φ haT) (pullbackBoxMeasure φ μ a T)
      (μ.restrict (closedBox (φ a) (φ T))) := by
  rw [← hφ.image_closedBox haT]
  exact measurePreserving_clampMap_pullbackBoxMeasure haT hφ.isBoxStrictlyIncreasing μ

private lemma measurePreserving_clampMap_openBox_of_cont {n : ℕ} {a T : Fin n → ℝ}
    (haT : ∀ i, a i ≤ T i) {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : IsContinuousBoxStrictlyIncreasing a T φ) (μ : Measure (Fin n → ℝ)) :
    MeasurePreserving (clampMap φ haT) (pullbackOpenBoxMeasure φ μ a T)
      (μ.restrict (openBox (φ a) (φ T))) := by
  rw [← hφ.image_openBox haT]
  exact measurePreserving_clampMap_pullbackOpenBoxMeasure haT hφ.isBoxStrictlyIncreasing μ

/-- **Lemma 7.5 (`\label{qp}`, closed-box version)**: for continuous $\phi \in \Xi$,
the composition operator $Q_\phi f = f \circ \phi$ is a linear isometry equivalence from
$\mathrm{L}^p([\phi(a), \phi(T)], \mu)$ onto $\mathrm{L}^p([a, T], \mu \circ \phi)$ with
inverse $Q_{\phi^{-1}}$. -/
noncomputable def compOpLpClosedEquiv {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i ≤ T i)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ)
    (μ : Measure (Fin n → ℝ)) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (μ.restrict (closedBox (φ a) (φ T))) ≃ₗᵢ[ℝ]
      Lp ℝ p (pullbackBoxMeasure φ μ a T) :=
  let fwd := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) (𝕜 := ℝ)
    (clampMap φ haT) (measurePreserving_clampMap_closedBox_of_cont haT hφ μ)
  let bwd := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) (𝕜 := ℝ)
    (boxInv φ a T) (measurePreserving_boxInv_closedBox haT hφ μ)
  { toLinearEquiv :=
      { toLinearMap := fwd.toLinearMap
        invFun := bwd
        left_inv := fun f ↦ by
          apply Lp.ext
          have h1 := Lp.coeFn_compMeasurePreserving (fwd f)
            (measurePreserving_boxInv_closedBox haT hφ μ)
          have h2 := Lp.coeFn_compMeasurePreserving f
            (measurePreserving_clampMap_closedBox_of_cont haT hφ μ)
          have h3 := (measurePreserving_boxInv_closedBox haT hφ μ).quasiMeasurePreserving.ae_eq_comp
            h2
          filter_upwards [h1, h3, ae_restrict_mem (measurableSet_closedBox (φ a) (φ T))]
            with y hy1 hy3 hyBox
          simp only [Function.comp_apply] at hy1 hy3
          change (Lp.compMeasurePreserving (boxInv φ a T)
            (measurePreserving_boxInv_closedBox haT hφ μ) (fwd f)) y = f y
          rw [hy1]
          change (Lp.compMeasurePreserving (clampMap φ haT)
            (measurePreserving_clampMap_closedBox_of_cont haT hφ μ) f) (boxInv φ a T y) = f y
          rw [hy3]
          have hinv_mem : boxInv φ a T y ∈ closedBox a T := by
            rw [← hφ.image_closedBox haT] at hyBox
            rcases hyBox with ⟨x, hx, rfl⟩
            rwa [boxInv_leftInv hφ.isBoxStrictlyIncreasing hx]
          rw [clampMap_eq_on_closedBox φ haT hinv_mem, boxInv_rightInv haT hφ hyBox]
        right_inv := fun g ↦ by
          apply Lp.ext
          have h1 := Lp.coeFn_compMeasurePreserving (bwd g)
            (measurePreserving_clampMap_closedBox_of_cont haT hφ μ)
          have h2 := Lp.coeFn_compMeasurePreserving g
            (measurePreserving_boxInv_closedBox haT hφ μ)
          have hqmp :=
            (measurePreserving_clampMap_closedBox_of_cont haT hφ μ).quasiMeasurePreserving
          have h3 := hqmp.ae_eq_comp h2
          filter_upwards [h1, h3,
            ae_mem_closedBox_pullbackBoxMeasure hφ.isBoxStrictlyIncreasing μ]
            with t ht1 ht3 htBox
          simp only [Function.comp_apply] at ht1 ht3
          change (Lp.compMeasurePreserving (clampMap φ haT)
            (measurePreserving_clampMap_closedBox_of_cont haT hφ μ) (bwd g)) t = g t
          rw [ht1]
          change (Lp.compMeasurePreserving (boxInv φ a T)
            (measurePreserving_boxInv_closedBox haT hφ μ) g) (clampMap φ haT t) = g t
          rw [ht3, clampMap_eq_on_closedBox φ haT htBox,
            boxInv_leftInv hφ.isBoxStrictlyIncreasing htBox] }
    norm_map' := fwd.norm_map' }

/-- Almost-everywhere evaluation of `compOpLpClosedEquiv`: $(Q_\phi f)(t) = f(\phi(t))$. -/
theorem coeFn_compOpLpClosedEquiv {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i ≤ T i)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ)
    (μ : Measure (Fin n → ℝ)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p (μ.restrict (closedBox (φ a) (φ T)))) :
    ∀ᵐ t ∂(pullbackBoxMeasure φ μ a T),
      compOpLpClosedEquiv haT hφ μ p f t = f (φ t) := by
  have h1 := Lp.coeFn_compMeasurePreserving f
    (measurePreserving_clampMap_closedBox_of_cont haT hφ μ)
  filter_upwards [h1, ae_mem_closedBox_pullbackBoxMeasure hφ.isBoxStrictlyIncreasing μ]
    with t ht htBox
  change (Lp.compMeasurePreserving (clampMap φ haT)
    (measurePreserving_clampMap_closedBox_of_cont haT hφ μ) f) t = f (φ t)
  rw [ht, Function.comp_apply, clampMap_eq_on_closedBox φ haT htBox]

/-- Almost-everywhere evaluation of the inverse `(compOpLpClosedEquiv ...).symm`:
$(Q_\phi^{-1} g)(y) = g(\phi^{-1}(y))$. -/
theorem coeFn_compOpLpClosedEquiv_symm {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i ≤ T i)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ)
    (μ : Measure (Fin n → ℝ)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : Lp ℝ p (pullbackBoxMeasure φ μ a T)) :
    ∀ᵐ y ∂(μ.restrict (closedBox (φ a) (φ T))),
      (compOpLpClosedEquiv haT hφ μ p).symm g y = g (boxInv φ a T y) :=
  Lp.coeFn_compMeasurePreserving g (measurePreserving_boxInv_closedBox haT hφ μ)

/-- **Lemma 7.5 (`\label{qp}`, open-box version)**: for continuous $\phi \in \Xi$,
$Q_\phi$ is a linear isometry equivalence from $\mathrm{L}^p((\phi(a), \phi(T)), \mu)$ onto
$\mathrm{L}^p((a, T), \mu \circ \phi)$ with inverse $Q_{\phi^{-1}}$. -/
noncomputable def compOpLpOpenEquiv {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i ≤ T i)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ)
    (μ : Measure (Fin n → ℝ)) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (μ.restrict (openBox (φ a) (φ T))) ≃ₗᵢ[ℝ]
      Lp ℝ p (pullbackOpenBoxMeasure φ μ a T) :=
  let fwd := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) (𝕜 := ℝ)
    (clampMap φ haT) (measurePreserving_clampMap_openBox_of_cont haT hφ μ)
  let bwd := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) (𝕜 := ℝ)
    (boxInv φ a T) (measurePreserving_boxInv_openBox haT hφ μ)
  { toLinearEquiv :=
      { toLinearMap := fwd.toLinearMap
        invFun := bwd
        left_inv := fun f ↦ by
          apply Lp.ext
          have h1 := Lp.coeFn_compMeasurePreserving (fwd f)
            (measurePreserving_boxInv_openBox haT hφ μ)
          have h2 := Lp.coeFn_compMeasurePreserving f
            (measurePreserving_clampMap_openBox_of_cont haT hφ μ)
          have hqmp := (measurePreserving_boxInv_openBox haT hφ μ).quasiMeasurePreserving
          have h3 := hqmp.ae_eq_comp h2
          filter_upwards [h1, h3, ae_restrict_mem (measurableSet_openBox (φ a) (φ T))]
            with y hy1 hy3 hyBox
          simp only [Function.comp_apply] at hy1 hy3
          change (Lp.compMeasurePreserving (boxInv φ a T)
            (measurePreserving_boxInv_openBox haT hφ μ) (fwd f)) y = f y
          rw [hy1]
          change (Lp.compMeasurePreserving (clampMap φ haT)
            (measurePreserving_clampMap_openBox_of_cont haT hφ μ) f) (boxInv φ a T y) = f y
          rw [hy3]
          have hyCl := openBox_subset_closedBox (φ a) (φ T) hyBox
          have hinv_mem : boxInv φ a T y ∈ closedBox a T := by
            rw [← hφ.image_closedBox haT] at hyCl
            rcases hyCl with ⟨x, hx, rfl⟩
            rwa [boxInv_leftInv hφ.isBoxStrictlyIncreasing hx]
          rw [clampMap_eq_on_closedBox φ haT hinv_mem, boxInv_rightInv haT hφ hyCl]
        right_inv := fun g ↦ by
          apply Lp.ext
          have h1 := Lp.coeFn_compMeasurePreserving (bwd g)
            (measurePreserving_clampMap_openBox_of_cont haT hφ μ)
          have h2 := Lp.coeFn_compMeasurePreserving g
            (measurePreserving_boxInv_openBox haT hφ μ)
          have hqmp :=
            (measurePreserving_clampMap_openBox_of_cont haT hφ μ).quasiMeasurePreserving
          have h3 := hqmp.ae_eq_comp h2
          filter_upwards [h1, h3, ae_mem_openBox_pullbackOpenBoxMeasure φ μ]
            with t ht1 ht3 htBox
          have htCl := openBox_subset_closedBox a T htBox
          simp only [Function.comp_apply] at ht1 ht3
          change (Lp.compMeasurePreserving (clampMap φ haT)
            (measurePreserving_clampMap_openBox_of_cont haT hφ μ) (bwd g)) t = g t
          rw [ht1]
          change (Lp.compMeasurePreserving (boxInv φ a T)
            (measurePreserving_boxInv_openBox haT hφ μ) g) (clampMap φ haT t) = g t
          rw [ht3, clampMap_eq_on_closedBox φ haT htCl,
            boxInv_leftInv hφ.isBoxStrictlyIncreasing htCl] }
    norm_map' := fwd.norm_map' }

/-- Almost-everywhere evaluation of `compOpLpOpenEquiv`: $(Q_\phi f)(t) = f(\phi(t))$. -/
theorem coeFn_compOpLpOpenEquiv {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i ≤ T i)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ)
    (μ : Measure (Fin n → ℝ)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p (μ.restrict (openBox (φ a) (φ T)))) :
    ∀ᵐ t ∂(pullbackOpenBoxMeasure φ μ a T),
      compOpLpOpenEquiv haT hφ μ p f t = f (φ t) := by
  have h1 := Lp.coeFn_compMeasurePreserving f
    (measurePreserving_clampMap_openBox_of_cont haT hφ μ)
  filter_upwards [h1, ae_mem_openBox_pullbackOpenBoxMeasure φ μ] with t ht htBox
  change (Lp.compMeasurePreserving (clampMap φ haT)
    (measurePreserving_clampMap_openBox_of_cont haT hφ μ) f) t = f (φ t)
  rw [ht, Function.comp_apply, clampMap_eq_on_closedBox φ haT (openBox_subset_closedBox a T htBox)]

/-- Almost-everywhere evaluation of `(compOpLpOpenEquiv ...).symm`:
$(Q_\phi^{-1} g)(y) = g(\phi^{-1}(y))$. -/
theorem coeFn_compOpLpOpenEquiv_symm {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i ≤ T i)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ)
    (μ : Measure (Fin n → ℝ)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : Lp ℝ p (pullbackOpenBoxMeasure φ μ a T)) :
    ∀ᵐ y ∂(μ.restrict (openBox (φ a) (φ T))),
      (compOpLpOpenEquiv haT hφ μ p).symm g y = g (boxInv φ a T y) :=
  Lp.coeFn_compMeasurePreserving g (measurePreserving_boxInv_openBox haT hφ μ)

/-- **Lemma 7.5 (`\label{qp}`, operator norm)**: on any nontrivial domain, $Q_\phi$ has operator
norm equal to $1$. -/
theorem lemma_7_5_opNorm_compOpLpClosedEquiv {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i ≤ T i)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ)
    (μ : Measure (Fin n → ℝ)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    [Nontrivial (Lp ℝ p (μ.restrict (closedBox (φ a) (φ T))))] :
    ‖(compOpLpClosedEquiv haT hφ μ p).toLinearIsometry.toContinuousLinearMap‖ = 1 :=
  (compOpLpClosedEquiv haT hφ μ p).toLinearIsometry.norm_toContinuousLinearMap

/-- Operator norm of `compOpLpOpenEquiv` equals $1$ on any nontrivial domain. -/
theorem lemma_7_5_opNorm_compOpLpOpenEquiv {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i ≤ T i)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ)
    (μ : Measure (Fin n → ℝ)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    [Nontrivial (Lp ℝ p (μ.restrict (openBox (φ a) (φ T))))] :
    ‖(compOpLpOpenEquiv haT hφ μ p).toLinearIsometry.toContinuousLinearMap‖ = 1 :=
  (compOpLpOpenEquiv haT hφ μ p).toLinearIsometry.norm_toContinuousLinearMap

/-- The constant-$1$ element of $\mathrm{L}^1((a, T), \mathrm{d}(\mathrm{volume} \circ \phi))$,
obtained as $Q_\phi(1)$. -/
noncomputable def pullbackConstOne {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i < T i)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ) :
    Lp ℝ 1 (pullbackOpenBoxMeasure φ volume a T) :=
  compOpLpOpenEquiv (fun i ↦ (haT i).le) hφ volume 1 (contToLp (hφ.lt_of_lt haT) 1 1)

/-- Unfolding equality for `pullbackConstOne`. -/
lemma pullbackConstOne_def {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i < T i)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ) :
    pullbackConstOne haT hφ =
      compOpLpOpenEquiv (fun i ↦ (haT i).le) hφ volume 1 (contToLp (hφ.lt_of_lt haT) 1 1) := by
  rfl

/-- `pullbackConstOne` is equal to $1$ almost everywhere with respect to
`pullbackOpenBoxMeasure φ volume a T`. -/
theorem coeFn_pullbackConstOne {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i < T i)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ) :
    ∀ᵐ t ∂(pullbackOpenBoxMeasure φ volume a T), pullbackConstOne haT hφ t = 1 := by
  have h1 := coeFn_compOpLpOpenEquiv (fun i ↦ (haT i).le) hφ volume 1
    (contToLp (hφ.lt_of_lt haT) 1 1)
  have h2 := coeFn_contToLp (hφ.lt_of_lt haT) 1 (1 : C(closedBox (φ a) (φ T), ℝ))
  have hmp := measurePreserving_clampMap_openBox_of_cont (fun i ↦ (haT i).le) hφ volume
  have h3 := hmp.quasiMeasurePreserving.ae_eq_comp h2
  filter_upwards [h1, h3, ae_mem_openBox_pullbackOpenBoxMeasure φ volume] with t ht1 ht3 htBox
  rw [pullbackConstOne_def, ht1,
    ← clampMap_eq_on_closedBox φ (fun i ↦ (haT i).le) (openBox_subset_closedBox a T htBox)]
  exact ht3

/-! ### 3. Theorem 7.6: Boundedness and Transmutation of General Kernel Integrals -/

private lemma isAddRightInvariant_of_left {n : ℕ} (μ : Measure (Fin n → ℝ))
    [μ.IsAddLeftInvariant] : μ.IsAddRightInvariant := by
  constructor
  intro y
  have h := map_add_left_eq_self μ y
  simpa [add_comm] using h

private lemma measurePreserving_shear_sub {n : ℕ} (μ : Measure (Fin n → ℝ))
    [SigmaFinite μ] [μ.IsAddLeftInvariant] :
    MeasurePreserving (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (p.1 - p.2, p.2))
      (μ.prod μ) (μ.prod μ) := by
  have := isAddRightInvariant_of_left μ
  have hmeas : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (p.1 - p.2, p.2)) :=
    (measurable_fst.sub measurable_snd).prodMk measurable_snd
  refine ⟨hmeas, ?_⟩
  ext A hA
  rw [Measure.map_apply hmeas hA, Measure.prod_apply_symm (hA.preimage hmeas),
    Measure.prod_apply_symm hA]
  refine lintegral_congr fun s ↦ ?_
  have hpre : (Prod.mk · s) ⁻¹' ((fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (p.1 - p.2, p.2)) ⁻¹' A) =
      (fun t ↦ t + (-s)) ⁻¹' ((Prod.mk · s) ⁻¹' A) := by
    ext t; simp [sub_eq_add_neg]
  rw [hpre]
  exact (measurePreserving_add_right μ (-s)).measure_preimage
    (hA.preimage measurable_prodMk_right).nullMeasurableSet

private lemma aestronglyMeasurable_kernel_sub {n : ℕ} {a T : Fin n → ℝ}
    {μ : Measure (Fin n → ℝ)} [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {K : (Fin n → ℝ) → ℝ} (hK : IntegrableOn K (closedBox 0 (T - a)) μ) :
    AEStronglyMeasurable
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        if ∀ i, p.2 i ≤ p.1 i then K (p.1 - p.2) else 0)
      ((μ.restrict (closedBox a T)).prod (μ.restrict (closedBox a T))) := by
  let S : Set ((Fin n → ℝ) × (Fin n → ℝ)) := {p | ∀ i, p.2 i ≤ p.1 i}
  have hS : MeasurableSet S := by
    have hS_eq : S = ⋂ i : Fin n, {p : (Fin n → ℝ) × (Fin n → ℝ) | p.2 i ≤ p.1 i} := by
      ext p; simp [S]
    rw [hS_eq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le ((measurable_pi_apply i).comp measurable_snd)
        ((measurable_pi_apply i).comp measurable_fst)
  have hK_ind : AEStronglyMeasurable ((closedBox 0 (T - a)).indicator K) μ :=
    (aestronglyMeasurable_indicator_iff (measurableSet_closedBox 0 (T - a))).mpr
      hK.aestronglyMeasurable
  have hcomp_prod : AEStronglyMeasurable
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (closedBox 0 (T - a)).indicator K (p.1 - p.2))
      (μ.prod μ) := by
    have h1 : AEStronglyMeasurable
        (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ (closedBox 0 (T - a)).indicator K q.1)
        (μ.prod μ) :=
      hK_ind.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact h1.comp_quasiMeasurePreserving
      (measurePreserving_shear_sub μ).quasiMeasurePreserving
  have hle : (μ.restrict (closedBox a T)).prod (μ.restrict (closedBox a T)) ≤ μ.prod μ := by
    rw [Measure.prod_restrict]
    exact Measure.restrict_le_self
  have hcomp_res : AEStronglyMeasurable
      (S.indicator fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (closedBox 0 (T - a)).indicator K (p.1 - p.2))
      ((μ.restrict (closedBox a T)).prod (μ.restrict (closedBox a T))) :=
    (hcomp_prod.mono_measure hle).indicator hS
  refine hcomp_res.congr ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem
    ((measurableSet_closedBox a T).prod (measurableSet_closedBox a T))] with p hp
  rcases hp with ⟨hp1, hp2⟩
  by_cases hle' : ∀ i, p.2 i ≤ p.1 i
  · have hmemS : p ∈ S := hle'
    have hdiff : p.1 - p.2 ∈ closedBox 0 (T - a) := by
      rw [mem_closedBox_iff]
      intro i
      have h1 := mem_closedBox_iff.mp hp1 i
      have h2 := mem_closedBox_iff.mp hp2 i
      exact ⟨sub_nonneg.mpr (hle' i), sub_le_sub h1.2 h2.1⟩
    rw [indicator_of_mem hmemS, indicator_of_mem hdiff,
      ite_eq_left_iff.mpr fun h ↦ absurd hle' h]
  · have hnotS : p ∉ S := hle'
    rw [indicator_of_notMem hnotS, ite_eq_right_iff.mpr fun h ↦ absurd h hle']

private lemma integrable_kernel_prod {n : ℕ} {a T : Fin n → ℝ}
    {μ : Measure (Fin n → ℝ)} [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {K g : (Fin n → ℝ) → ℝ}
    (hK : IntegrableOn K (closedBox 0 (T - a)) μ)
    (hg : IntegrableOn g (closedBox a T) μ) :
    let μB := μ.restrict (closedBox a T)
    let F : (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
      fun p ↦ if ∀ i, p.2 i ≤ p.1 i then K (p.1 - p.2) * g p.2 else 0
    Integrable F (μB.prod μB) ∧
      ∫⁻ p, ‖F p‖ₑ ∂(μB.prod μB) ≤
        (∫⁻ s, ‖g s‖ₑ ∂μB) * (∫⁻ τ in closedBox 0 (T - a), ‖K τ‖ₑ ∂μ) := by
  have := isAddRightInvariant_of_left μ
  dsimp only
  let μB := μ.restrict (closedBox a T)
  let F : (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
    fun p ↦ if ∀ i, p.2 i ≤ p.1 i then K (p.1 - p.2) * g p.2 else 0
  have hF_meas : AEStronglyMeasurable F (μB.prod μB) := by
    have hK_m := aestronglyMeasurable_kernel_sub hK
    have hg_m : AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ g p.2) (μB.prod μB) :=
      hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    refine (hK_m.mul hg_m).congr (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases h : ∀ i, p.2 i ≤ p.1 i <;> simp [F, h]
  have hlint_bound : ∫⁻ p, ‖F p‖ₑ ∂(μB.prod μB) ≤
      (∫⁻ s, ‖g s‖ₑ ∂μB) * (∫⁻ τ in closedBox 0 (T - a), ‖K τ‖ₑ ∂μ) := by
    rw [lintegral_prod_symm _ hF_meas.eNorm]
    have hinner : ∀ s ∈ closedBox a T,
        ∫⁻ t, ‖F (t, s)‖ₑ ∂μB ≤
          ‖g s‖ₑ * ∫⁻ τ in closedBox 0 (T - a), ‖K τ‖ₑ ∂μ := by
      intro s hs
      have hset : ∫⁻ t, ‖F (t, s)‖ₑ ∂μB =
          ∫⁻ t in closedBox s T, ‖K (t - s)‖ₑ * ‖g s‖ₑ ∂μ := by
        rw [show μB = μ.restrict (closedBox a T) from rfl,
          ← lintegral_indicator (measurableSet_closedBox a T),
          ← lintegral_indicator (measurableSet_closedBox s T)]
        refine lintegral_congr fun t ↦ ?_
        by_cases ht : t ∈ closedBox s T
        · have ht1 : t ∈ closedBox a T := by
            rw [mem_closedBox_iff] at ht hs ⊢
            exact fun i ↦ ⟨(hs i).1.trans (ht i).1, (ht i).2⟩
          have ht2 : ∀ i, s i ≤ t i := fun i ↦ (mem_closedBox_iff.mp ht i).1
          simp [F, ht, ht1, ht2]
        · rw [indicator_of_notMem ht]
          by_cases ht1 : t ∈ closedBox a T
          · have hnot : ¬ ∀ i, s i ≤ t i := by
              intro hst; apply ht
              rw [mem_closedBox_iff]; exact fun i ↦ ⟨hst i, (mem_closedBox_iff.mp ht1 i).2⟩
            simp [F, ht1, hnot]
          · simp [ht1]
      rw [hset, lintegral_mul_const' _ _ eNorm_ne_top, mul_comm]
      refine mul_le_mul_right ?_ ‖g s‖ₑ
      have hpre : (fun t : Fin n → ℝ ↦ t + (-s)) ⁻¹' closedBox 0 (T - s) = closedBox s T := by
        ext t; simp only [mem_preimage, mem_closedBox_iff, Pi.add_apply, Pi.neg_apply,
          Pi.zero_apply, Pi.sub_apply]
        exact forall_congr' fun i ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      have hshift : ∫⁻ t in closedBox s T, ‖K (t - s)‖ₑ ∂μ =
          ∫⁻ τ in closedBox 0 (T - s), ‖K τ‖ₑ ∂μ := by
        have hmp := measurePreserving_add_right μ (-s)
        have hcomp := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight (-s))
          (fun τ ↦ ‖K τ‖ₑ) (closedBox 0 (T - s))
        rw [hpre] at hcomp
        simpa only [sub_eq_add_neg] using hcomp
      rw [hshift]
      refine lintegral_mono_set fun τ hτ ↦ ?_
      rw [mem_closedBox_iff] at hτ hs ⊢
      intro i
      exact ⟨(hτ i).1, (hτ i).2.trans (sub_le_sub_left (hs i).1 (T i))⟩
    calc ∫⁻ s, ∫⁻ t, ‖F (t, s)‖ₑ ∂μB ∂μB
        ≤ ∫⁻ s, ‖g s‖ₑ * (∫⁻ τ in closedBox 0 (T - a), ‖K τ‖ₑ ∂μ) ∂μB := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem (measurableSet_closedBox a T)] with s hs
          exact hinner s hs
      _ = (∫⁻ s, ‖g s‖ₑ ∂μB) * (∫⁻ τ in closedBox 0 (T - a), ‖K τ‖ₑ ∂μ) :=
          lintegral_mul_const' _ _ hK.2.ne
  exact ⟨⟨hF_meas, lt_of_le_of_lt hlint_bound (ENNReal.mul_lt_top hg.2 hK.2)⟩, hlint_bound⟩

private lemma ae_integrableOn_kernel_mul {n : ℕ} {a T : Fin n → ℝ}
    {μ : Measure (Fin n → ℝ)} [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {K g : (Fin n → ℝ) → ℝ}
    (hK : IntegrableOn K (closedBox 0 (T - a)) μ)
    (hg : IntegrableOn g (closedBox a T) μ) :
    ∀ᵐ t ∂(μ.restrict (closedBox a T)),
      IntegrableOn (fun s ↦ K (t - s) * g s) (closedBox a t) μ := by
  have hF_int := (integrable_kernel_prod hK hg).1
  filter_upwards [hF_int.prod_right_ae, ae_restrict_mem (measurableSet_closedBox a T)]
    with t ht_int ht_mem
  have hsub : closedBox a t ⊆ closedBox a T := by
    intro s hs; rw [mem_closedBox_iff] at hs ht_mem ⊢
    exact fun i ↦ ⟨(hs i).1, (hs i).2.trans (ht_mem i).2⟩
  have hres : Integrable
      (fun s ↦ if ∀ i, s i ≤ t i then K (t - s) * g s else 0)
      (μ.restrict (closedBox a t)) :=
    ht_int.mono_measure (Measure.restrict_mono hsub le_rfl)
  refine hres.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_closedBox a t)] with s hs
  have hle : ∀ i, s i ≤ t i := fun i ↦ (mem_closedBox_iff.mp hs i).2
  exact ite_eq_left_iff.mpr fun h ↦ absurd hle h

/-- **Theorem 7.6 (`\label{moci}`, integrability and $\mathrm{L}^1$ norm bound for
$\phi = \mathrm{id}$)**:
for any translation-invariant $\sigma$-finite measure $\mu$, $K \in \mathrm{L}^1([0, T - a], \mu)$,
and $g \in \mathrm{L}^1([a, T], \mu)$, $I_a g$ is integrable on $[a, T]$ and satisfies
$\int_{[a, T]} |I_a g(t)|\,\mathrm{d}\mu(t) \le
\bigl(\int_{[a, T]} |g|\,\mathrm{d}\mu\bigr)\bigl(\int_{[0, T - a]} |K|\,\mathrm{d}\mu\bigr)$. -/
theorem integrableOn_and_integral_abs_kernelIntegral_le {n : ℕ} {a T : Fin n → ℝ}
    {μ : Measure (Fin n → ℝ)} [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {K g : (Fin n → ℝ) → ℝ}
    (hK : IntegrableOn K (closedBox 0 (T - a)) μ)
    (hg : IntegrableOn g (closedBox a T) μ) :
    IntegrableOn (kernelIntegral μ a K g) (closedBox a T) μ ∧
      (∫ t in closedBox a T, |kernelIntegral μ a K g t| ∂μ) ≤
        (∫ s in closedBox a T, |g s| ∂μ) * (∫ τ in closedBox 0 (T - a), |K τ| ∂μ) := by
  let μB := μ.restrict (closedBox a T)
  let F : (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
    fun p ↦ if ∀ i, p.2 i ≤ p.1 i then K (p.1 - p.2) * g p.2 else 0
  obtain ⟨hF_int, hlint_bound⟩ := integrable_kernel_prod hK hg
  have hslice_eq : ∀ t ∈ closedBox a T,
      (∫ s, F (t, s) ∂μB) = kernelIntegral μ a K g t := by
    intro t ht
    rw [kernelIntegral_apply]
    have hsub : closedBox a t ⊆ closedBox a T := by
      intro s hs; rw [mem_closedBox_iff] at hs ht ⊢
      exact fun i ↦ ⟨(hs i).1, (hs i).2.trans (ht i).2⟩
    have hEq_ind : ∀ s ∈ closedBox a T,
        F (t, s) = (closedBox a t).indicator (fun s ↦ K (t - s) * g s) s := by
      intro s hs
      by_cases hle : ∀ i, s i ≤ t i
      · have hmem : s ∈ closedBox a t :=
          mem_closedBox_iff.mpr fun i ↦ ⟨(mem_closedBox_iff.mp hs i).1, hle i⟩
        rw [indicator_of_mem hmem]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hle h
      · have hnot : s ∉ closedBox a t := by
          intro hmem; exact hle fun i ↦ (mem_closedBox_iff.mp hmem i).2
        rw [indicator_of_notMem hnot]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hle
    calc ∫ s, F (t, s) ∂μB
        = ∫ s in closedBox a T,
            (closedBox a t).indicator (fun s ↦ K (t - s) * g s) s ∂μ :=
          setIntegral_congr_fun (measurableSet_closedBox a T) hEq_ind
      _ = ∫ s in closedBox a T ∩ closedBox a t, K (t - s) * g s ∂μ :=
          setIntegral_indicator (measurableSet_closedBox a t)
      _ = ∫ s in closedBox a t, K (t - s) * g s ∂μ := by rw [inter_eq_right.mpr hsub]
  have hInt_slice : Integrable (fun t ↦ ∫ s, F (t, s) ∂μB) μB := hF_int.integral_prod_left
  have hInt : IntegrableOn (kernelIntegral μ a K g) (closedBox a T) μ :=
    hInt_slice.congr (by filter_upwards [ae_restrict_mem (measurableSet_closedBox a T)] with t ht
                         exact hslice_eq t ht)
  refine ⟨hInt, ?_⟩
  have hstep1 : ∫ t in closedBox a T, |kernelIntegral μ a K g t| ∂μ =
      ∫ t, ‖∫ s, F (t, s) ∂μB‖ ∂μB := by
    refine setIntegral_congr_fun (measurableSet_closedBox a T) fun t ht ↦ ?_
    rw [← hslice_eq t ht, Real.norm_eq_abs]
  have hstep2 : ∫ t, ‖∫ s, F (t, s) ∂μB‖ ∂μB ≤ ∫ t, ∫ s, ‖F (t, s)‖ ∂μB ∂μB :=
    integral_mono hInt_slice.norm hF_int.norm.integral_prod_left fun t ↦
      norm_integral_le_integral_norm _
  have hstep3 : ∫ t, ∫ s, ‖F (t, s)‖ ∂μB ∂μB = ∫ p, ‖F p‖ ∂(μB.prod μB) :=
    (integral_prod _ hF_int.norm).symm
  have htoReal : ∀ {α : Type} [MeasurableSpace α] {ν : Measure α} {h : α → ℝ},
      Integrable h ν → (∫ x, ‖h x‖ ∂ν) = (∫⁻ x, ‖h x‖ₑ ∂ν).toReal := by
    intro α _ ν h hh
    have hnn : 0 ≤ ∫ x, ‖h x‖ ∂ν := integral_nonneg fun _ ↦ norm_nonneg _
    rw [← ENNReal.toReal_ofReal hnn, ofReal_integral_norm_eq_lintegral_eNorm hh]
  calc ∫ t in closedBox a T, |kernelIntegral μ a K g t| ∂μ
      ≤ ∫ p, ‖F p‖ ∂(μB.prod μB) := by rw [hstep1, ← hstep3]; exact hstep2
    _ = (∫⁻ p, ‖F p‖ₑ ∂(μB.prod μB)).toReal := htoReal hF_int
    _ ≤ ((∫⁻ s, ‖g s‖ₑ ∂μB) * (∫⁻ τ in closedBox 0 (T - a), ‖K τ‖ₑ ∂μ)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hg.2.ne hK.2.ne) hlint_bound
    _ = (∫⁻ s, ‖g s‖ₑ ∂μB).toReal * (∫⁻ τ in closedBox 0 (T - a), ‖K τ‖ₑ ∂μ).toReal :=
        ENNReal.toReal_mul
    _ = (∫ s in closedBox a T, |g s| ∂μ) * (∫ τ in closedBox 0 (T - a), |K τ| ∂μ) := by
        rw [← htoReal hg.integrable, ← htoReal hK.integrable]
        simp_rw [Real.norm_eq_abs]

/-- Bounded linear kernel integral operator $I_a : \mathrm{L}^1([a, T], \mu) \to
\mathrm{L}^1([a, T], \mu)$ for a translation-invariant $\sigma$-finite measure $\mu$ and
$K \in \mathrm{L}^1([0, T - a], \mu)$. -/
noncomputable def kernelIntegralOp {n : ℕ} {a T : Fin n → ℝ}
    {μ : Measure (Fin n → ℝ)} [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {K : (Fin n → ℝ) → ℝ} (hK : IntegrableOn K (closedBox 0 (T - a)) μ) :
    Lp ℝ 1 (μ.restrict (closedBox a T)) →L[ℝ] Lp ℝ 1 (μ.restrict (closedBox a T)) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        (memLp_one_iff_integrable.mpr
          (integrableOn_and_integral_abs_kernelIntegral_le hK (L1.integrable_coeFn g)).1).toLp
          (kernelIntegral μ a K g)
      map_add' := fun g₁ g₂ ↦ by
        apply Lp.ext
        have h0 := (memLp_one_iff_integrable.mpr
          (integrableOn_and_integral_abs_kernelIntegral_le hK
            (L1.integrable_coeFn (g₁ + g₂))).1).coeFn_toLp
        have h1 := (memLp_one_iff_integrable.mpr
          (integrableOn_and_integral_abs_kernelIntegral_le hK
            (L1.integrable_coeFn g₁)).1).coeFn_toLp
        have h2 := (memLp_one_iff_integrable.mpr
          (integrableOn_and_integral_abs_kernelIntegral_le hK
            (L1.integrable_coeFn g₂)).1).coeFn_toLp
        have hadd := Lp.coeFn_add
          ((memLp_one_iff_integrable.mpr
            (integrableOn_and_integral_abs_kernelIntegral_le hK
              (L1.integrable_coeFn g₁)).1).toLp (kernelIntegral μ a K g₁))
          ((memLp_one_iff_integrable.mpr
            (integrableOn_and_integral_abs_kernelIntegral_le hK
              (L1.integrable_coeFn g₂)).1).toLp (kernelIntegral μ a K g₂))
        have hg_add := Lp.coeFn_add g₁ g₂
        have hint1 := ae_integrableOn_kernel_mul hK (L1.integrable_coeFn g₁)
        have hint2 := ae_integrableOn_kernel_mul hK (L1.integrable_coeFn g₂)
        filter_upwards [h0, h1, h2, hadd, hint1, hint2,
          ae_restrict_mem (measurableSet_closedBox a T)] with t ht0 ht1 ht2 htadd hi1 hi2 htBox
        rw [ht0, htadd, Pi.add_apply, ht1, ht2,
          kernelIntegral_apply, kernelIntegral_apply, kernelIntegral_apply]
        have hsub : closedBox a t ⊆ closedBox a T := by
          intro s hs; rw [mem_closedBox_iff] at hs htBox ⊢
          exact fun i ↦ ⟨(hs i).1, (hs i).2.trans (htBox i).2⟩
        have hle : μ.restrict (closedBox a t) ≤ μ.restrict (closedBox a T) :=
          Measure.restrict_mono hsub le_rfl
        have hg_ae : ∀ᵐ s ∂(μ.restrict (closedBox a t)),
            K (t - s) * (g₁ + g₂ : Lp ℝ 1 (μ.restrict (closedBox a T))) s =
              K (t - s) * g₁ s + K (t - s) * g₂ s := by
          filter_upwards [Measure.ae_le_iff_absolutelyContinuous.mpr
            hle.absolutelyContinuous hg_add] with s hs
          rw [hs, Pi.add_apply, mul_add]
        rw [integral_congr_ae hg_ae, integral_add hi1 hi2]
      map_smul' := fun c g ↦ by
        apply Lp.ext
        have h0 := (memLp_one_iff_integrable.mpr
          (integrableOn_and_integral_abs_kernelIntegral_le hK
            (L1.integrable_coeFn (c • g))).1).coeFn_toLp
        have h1 := (memLp_one_iff_integrable.mpr
          (integrableOn_and_integral_abs_kernelIntegral_le hK
            (L1.integrable_coeFn g)).1).coeFn_toLp
        have hsmul := Lp.coeFn_smul c
          ((memLp_one_iff_integrable.mpr
            (integrableOn_and_integral_abs_kernelIntegral_le hK
              (L1.integrable_coeFn g)).1).toLp (kernelIntegral μ a K g))
        have hg_smul := Lp.coeFn_smul c g
        filter_upwards [h0, h1, hsmul, ae_restrict_mem (measurableSet_closedBox a T)]
          with t ht0 ht1 htsmul htBox
        rw [ht0, RingHom.id_apply, htsmul, Pi.smul_apply, smul_eq_mul, ht1,
          kernelIntegral_apply, kernelIntegral_apply, ← integral_const_mul]
        have hsub : closedBox a t ⊆ closedBox a T := by
          intro s hs; rw [mem_closedBox_iff] at hs htBox ⊢
          exact fun i ↦ ⟨(hs i).1, (hs i).2.trans (htBox i).2⟩
        have hle : μ.restrict (closedBox a t) ≤ μ.restrict (closedBox a T) :=
          Measure.restrict_mono hsub le_rfl
        refine integral_congr_ae ?_
        filter_upwards [Measure.ae_le_iff_absolutelyContinuous.mpr hle.absolutelyContinuous hg_smul]
          with s hs
        rw [hs, Pi.smul_apply, smul_eq_mul]
        ring }
    (∫ τ in closedBox 0 (T - a), |K τ| ∂μ)
    (fun g ↦ by
      have hbound := (integrableOn_and_integral_abs_kernelIntegral_le hK (L1.integrable_coeFn g)).2
      have hcoe := (memLp_one_iff_integrable.mpr
        (integrableOn_and_integral_abs_kernelIntegral_le hK (L1.integrable_coeFn g)).1).coeFn_toLp
      rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
      have hlhs : ∫ t in closedBox a T,
          ‖((memLp_one_iff_integrable.mpr
            (integrableOn_and_integral_abs_kernelIntegral_le hK
              (L1.integrable_coeFn g)).1).toLp (kernelIntegral μ a K g) :
              (Fin n → ℝ) → ℝ) t‖ ∂μ =
          ∫ t in closedBox a T, |kernelIntegral μ a K g t| ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hcoe] with t ht
        rw [ht, Real.norm_eq_abs]
      change (∫ t in closedBox a T,
        ‖((memLp_one_iff_integrable.mpr
          (integrableOn_and_integral_abs_kernelIntegral_le hK
            (L1.integrable_coeFn g)).1).toLp (kernelIntegral μ a K g) :
            (Fin n → ℝ) → ℝ) t‖ ∂μ) ≤ _
      rw [hlhs, mul_comm]
      simpa only [Real.norm_eq_abs] using hbound)

/-- Almost-everywhere evaluation of `kernelIntegralOp`:
`(kernelIntegralOp hK g) t = kernelIntegral μ a K g t`. -/
theorem coeFn_kernelIntegralOp {n : ℕ} {a T : Fin n → ℝ}
    {μ : Measure (Fin n → ℝ)} [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {K : (Fin n → ℝ) → ℝ} (hK : IntegrableOn K (closedBox 0 (T - a)) μ)
    (g : Lp ℝ 1 (μ.restrict (closedBox a T))) :
    ∀ᵐ t ∂(μ.restrict (closedBox a T)),
      kernelIntegralOp hK g t = kernelIntegral μ a K g t :=
  (memLp_one_iff_integrable.mpr
    (integrableOn_and_integral_abs_kernelIntegral_le hK (L1.integrable_coeFn g)).1).coeFn_toLp

/-- **Theorem 7.6 (`\label{moci}`, operator norm)**:
$\|I_a\|_{\mathcal{L}(\mathrm{L}^1([a, T], \mu))} \le \int_{[0, T - a]} |K|\,\mathrm{d}\mu$. -/
theorem opNorm_kernelIntegralOp_le {n : ℕ} {a T : Fin n → ℝ}
    {μ : Measure (Fin n → ℝ)} [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {K : (Fin n → ℝ) → ℝ} (hK : IntegrableOn K (closedBox 0 (T - a)) μ) :
    ‖kernelIntegralOp hK‖ ≤ ∫ τ in closedBox 0 (T - a), |K τ| ∂μ :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ abs_nonneg _) _

/-- **Theorem 7.6 (`\label{th_prin}`, operator definition)**: the transmuted kernel integral
operator $I_{a,\phi} = Q_\phi \circ I_{\phi(a)} \circ Q_{\phi^{-1}}$ on
$\mathrm{L}^1([a, T], \mathrm{d}(\mu \circ \phi))$. -/
noncomputable def transmutedKernelIntegralOp {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i ≤ T i)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ)
    {μ : Measure (Fin n → ℝ)} [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {K : (Fin n → ℝ) → ℝ} (hK : IntegrableOn K (closedBox 0 (φ T - φ a)) μ) :
    Lp ℝ 1 (pullbackBoxMeasure φ μ a T) →L[ℝ] Lp ℝ 1 (pullbackBoxMeasure φ μ a T) :=
  (compOpLpClosedEquiv haT hφ μ 1).toLinearIsometry.toContinuousLinearMap.comp
    ((kernelIntegralOp hK).comp
      (compOpLpClosedEquiv haT hφ μ 1).symm.toLinearIsometry.toContinuousLinearMap)

/-- Unfolding equality for `transmutedKernelIntegralOp`. -/
lemma transmutedKernelIntegralOp_def {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i ≤ T i)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ)
    {μ : Measure (Fin n → ℝ)} [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {K : (Fin n → ℝ) → ℝ} (hK : IntegrableOn K (closedBox 0 (φ T - φ a)) μ) :
    transmutedKernelIntegralOp haT hφ hK =
      (compOpLpClosedEquiv haT hφ μ 1).toLinearIsometry.toContinuousLinearMap.comp
        ((kernelIntegralOp hK).comp
          (compOpLpClosedEquiv haT hφ μ 1).symm.toLinearIsometry.toContinuousLinearMap) := by rfl

/-- Almost-everywhere coincidence of `transmutedKernelIntegralOp` with the pointwise integral
`transmutedKernelIntegral` (Definition 7.1), establishing well-posedness on
$\mathrm{L}^1([a, T], \mathrm{d}(\mu \circ \phi))$. -/
theorem coeFn_transmutedKernelIntegralOp {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i ≤ T i)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ)
    {μ : Measure (Fin n → ℝ)} [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {K : (Fin n → ℝ) → ℝ} (hK : IntegrableOn K (closedBox 0 (φ T - φ a)) μ)
    (g : Lp ℝ 1 (pullbackBoxMeasure φ μ a T)) :
    ∀ᵐ t ∂(pullbackBoxMeasure φ μ a T),
      transmutedKernelIntegralOp haT hφ hK g t =
        transmutedKernelIntegral φ μ a T K g t := by
  let gInv := (compOpLpClosedEquiv haT hφ μ 1).symm g
  have h1 := coeFn_compOpLpClosedEquiv haT hφ μ 1 (kernelIntegralOp hK gInv)
  have h2 := coeFn_kernelIntegralOp hK gInv
  have hmp := measurePreserving_clampMap_closedBox_of_cont haT hφ μ
  have h2_pull := hmp.quasiMeasurePreserving.ae_eq_comp h2
  have hinv := coeFn_compOpLpClosedEquiv_symm haT hφ μ 1 g
  filter_upwards [h1, h2_pull, ae_mem_closedBox_pullbackBoxMeasure hφ.isBoxStrictlyIncreasing μ]
    with t ht1 ht2 htBox
  rw [transmutedKernelIntegralOp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  change compOpLpClosedEquiv haT hφ μ 1 (kernelIntegralOp hK gInv) t =
    transmutedKernelIntegral φ μ a T K g t
  rw [ht1]
  have hclamp : clampMap φ haT t = φ t := clampMap_eq_on_closedBox φ haT htBox
  have ht2' : kernelIntegralOp hK gInv (φ t) = kernelIntegral μ (φ a) K gInv (φ t) := by
    simpa only [Function.comp_apply, hclamp] using ht2
  rw [ht2', kernelIntegral_apply, transmutedKernelIntegral_apply]
  have hsub_img : closedBox (φ a) (φ t) ⊆ closedBox (φ a) (φ T) := by
    rw [← hφ.image_closedBox_sub htBox, ← hφ.image_closedBox haT]
    refine image_mono fun s hs ↦ ?_
    rw [mem_closedBox_iff] at hs htBox ⊢
    exact fun i ↦ ⟨(hs i).1, (hs i).2.trans (htBox i).2⟩
  have hle_img : μ.restrict (closedBox (φ a) (φ t)) ≤ μ.restrict (closedBox (φ a) (φ T)) :=
    Measure.restrict_mono hsub_img le_rfl
  have hcongr1 : ∫ y in closedBox (φ a) (φ t), K (φ t - y) * gInv y ∂μ =
      ∫ y in closedBox (φ a) (φ t), K (φ t - y) * g (boxInv φ a T y) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_le_iff_absolutelyContinuous.mpr hle_img.absolutelyContinuous hinv]
      with y hy
    rw [hy]
  rw [hcongr1, ← hφ.image_closedBox_sub htBox]
  have hsub_at : closedBox a t ⊆ closedBox a T := by
    intro s hs; rw [mem_closedBox_iff] at hs htBox ⊢
    exact fun i ↦ ⟨(hs i).1, (hs i).2.trans (htBox i).2⟩
  rw [setIntegral_pullbackBoxMeasure_eq hφ.isBoxStrictlyIncreasing μ
    (measurableSet_closedBox a t) hsub_at (fun y ↦ K (φ t - y) * g (boxInv φ a T y))]
  refine setIntegral_congr_fun (measurableSet_closedBox a t) fun s hs ↦ ?_
  rw [boxInv_leftInv hφ.isBoxStrictlyIncreasing (hsub_at hs)]

/-- **Theorem 7.6**: for continuous $\phi \in \Xi$,
translation-invariant $\sigma$-finite $\mu$ (in particular Lebesgue measure), and
$K \in \mathrm{L}^1([0, \phi(T) - \phi(a)], \mu)$, the transmuted kernel integral $I_{a,\phi}$ is
a well-posed bounded linear operator on $\mathrm{L}^1([a, T], \mathrm{d}(\mu \circ \phi))$
satisfying the transmutation identity
$I_{a,\phi} = Q_\phi \circ I_{\phi(a)} \circ Q_{\phi^{-1}}$, the sharp norm bound
$\|I_{a,\phi}\| \le \int_{[0, \phi(T) - \phi(a)]} |K|\,\mathrm{d}\mu$, and almost-everywhere
equality with Definition 7.1. -/
theorem theorem_7_6_transmutation_kernelIntegral {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i ≤ T i)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ)
    {μ : Measure (Fin n → ℝ)} [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {K : (Fin n → ℝ) → ℝ} (hK : IntegrableOn K (closedBox 0 (φ T - φ a)) μ) :
    transmutedKernelIntegralOp haT hφ hK =
        (compOpLpClosedEquiv haT hφ μ 1).toLinearIsometry.toContinuousLinearMap.comp
          ((kernelIntegralOp hK).comp
            (compOpLpClosedEquiv haT hφ μ 1).symm.toLinearIsometry.toContinuousLinearMap) ∧
      ‖transmutedKernelIntegralOp haT hφ hK‖ ≤ ∫ τ in closedBox 0 (φ T - φ a), |K τ| ∂μ ∧
      ∀ g : Lp ℝ 1 (pullbackBoxMeasure φ μ a T),
        ∀ᵐ t ∂(pullbackBoxMeasure φ μ a T),
          transmutedKernelIntegralOp haT hφ hK g t =
            transmutedKernelIntegral φ μ a T K g t := by
  refine ⟨transmutedKernelIntegralOp_def haT hφ hK, ?_,
    coeFn_transmutedKernelIntegralOp haT hφ hK⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ ↦ abs_nonneg _) fun g ↦ ?_
  rw [transmutedKernelIntegralOp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  change ‖compOpLpClosedEquiv haT hφ μ 1
      (kernelIntegralOp hK ((compOpLpClosedEquiv haT hφ μ 1).symm g))‖ ≤ _
  rw [(compOpLpClosedEquiv haT hφ μ 1).norm_map]
  calc ‖kernelIntegralOp hK ((compOpLpClosedEquiv haT hφ μ 1).symm g)‖
      ≤ ‖kernelIntegralOp hK‖ * ‖(compOpLpClosedEquiv haT hφ μ 1).symm g‖ :=
        (kernelIntegralOp hK).le_opNorm _
    _ = ‖kernelIntegralOp hK‖ * ‖g‖ := by
        rw [(compOpLpClosedEquiv haT hφ μ 1).symm.norm_map]
    _ ≤ (∫ τ in closedBox 0 (φ T - φ a), |K τ| ∂μ) * ‖g‖ :=
        mul_le_mul_of_nonneg_right (opNorm_kernelIntegralOp_le hK) (norm_nonneg g)

/-! ### 4. Corollary 7.8: Transmuted Riemann–Liouville Operator $I_{a,\phi}^\alpha$ -/

/-- **Corollary 7.8 (`\label{cor_indi}`, operator definition)**: the transmuted Riemann–Liouville
operator $I_{a,\phi}^\alpha = Q_\phi \circ I_{\phi(a)}^\alpha \circ Q_{\phi^{-1}}$ on
$\mathrm{L}^1((a, T), \mathrm{d}(\mathrm{volume} \circ \phi))$ for continuous $\phi \in \Xi$
and $\alpha \in [0, \infty)^n$. -/
noncomputable def transmutedRLOpOpen {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i < T i)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ)
    (α : Fin n → ℝ) (hα : ∀ i, 0 ≤ α i) :
    Lp ℝ 1 (pullbackOpenBoxMeasure φ volume a T) →L[ℝ]
      Lp ℝ 1 (pullbackOpenBoxMeasure φ volume a T) :=
  (compOpLpOpenEquiv (fun i ↦ (haT i).le) hφ volume 1).toLinearIsometry.toContinuousLinearMap.comp
    ((multidimRLLp (hφ.lt_of_lt haT) ENNReal.one_ne_top α hα).comp
      (compOpLpOpenEquiv (fun i ↦ (haT i).le)
        hφ volume 1).symm.toLinearIsometry.toContinuousLinearMap)

/-- Unfolding equality for `transmutedRLOpOpen`. -/
lemma transmutedRLOpOpen_def {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i < T i)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ)
    (α : Fin n → ℝ) (hα : ∀ i, 0 ≤ α i) :
    transmutedRLOpOpen haT hφ α hα =
      (compOpLpOpenEquiv (fun i ↦ (haT i).le)
          hφ volume 1).toLinearIsometry.toContinuousLinearMap.comp
        ((multidimRLLp (hφ.lt_of_lt haT) ENNReal.one_ne_top α hα).comp
          (compOpLpOpenEquiv (fun i ↦ (haT i).le)
            hφ volume 1).symm.toLinearIsometry.toContinuousLinearMap) := by
  rfl

private lemma coeFn_multidimRLLp_eq_kernelIntegral {n : ℕ} {a' T' : Fin n → ℝ}
    (haT' : ∀ i, a' i < T' i) {α : Fin n → ℝ} (hα : ∀ i, 0 < α i)
    (g : Lp ℝ 1 (volume.restrict (openBox a' T'))) :
    ∀ᵐ y ∂(volume.restrict (openBox a' T')),
      multidimRLLp haT' ENNReal.one_ne_top α (fun i ↦ (hα i).le) g y =
        kernelIntegral volume a' (multidimRLKernel α) g y := by
  have hK : IntegrableOn (multidimRLKernel α) (closedBox 0 (T' - a')) volume := by
    rw [IntegrableOn, ← volume_restrict_openBox_eq_closedBox 0 (T' - a')]
    exact integrableOn_multidimRLKernel hα
  have hEqM : volume.restrict (openBox a' T') = volume.restrict (closedBox a' T') :=
    volume_restrict_openBox_eq_closedBox a' T'
  have hInt_of_Lp : ∀ f : Lp ℝ 1 (volume.restrict (openBox a' T')),
      IntegrableOn f (closedBox a' T') volume := fun f ↦ by
    let u : (Fin n → ℝ) → ℝ := f
    change Integrable u (volume.restrict (closedBox a' T'))
    rw [← hEqM]
    exact L1.integrable_coeFn f
  have hMemLp : ∀ f : Lp ℝ 1 (volume.restrict (openBox a' T')),
      MemLp (kernelIntegral volume a' (multidimRLKernel α) f) 1
        (volume.restrict (openBox a' T')) := fun f ↦ by
    let u : (Fin n → ℝ) → ℝ := f
    change MemLp (kernelIntegral volume a' (multidimRLKernel α) u) 1
      (volume.restrict (openBox a' T'))
    rw [memLp_one_iff_integrable, hEqM]
    exact (integrableOn_and_integral_abs_kernelIntegral_le hK (hInt_of_Lp f)).1
  let B : Lp ℝ 1 (volume.restrict (openBox a' T')) →L[ℝ]
      Lp ℝ 1 (volume.restrict (openBox a' T')) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ (hMemLp f).toLp (kernelIntegral volume a' (multidimRLKernel α) f)
        map_add' := fun f₁ f₂ ↦ by
          apply Lp.ext
          have h0 := (hMemLp (f₁ + f₂)).coeFn_toLp
          have h1 := (hMemLp f₁).coeFn_toLp
          have h2 := (hMemLp f₂).coeFn_toLp
          have hadd := Lp.coeFn_add ((hMemLp f₁).toLp _) ((hMemLp f₂).toLp _)
          have hf_add : ((f₁ + f₂ : Lp ℝ 1 (volume.restrict (openBox a' T'))) : _ → ℝ) =ᵐ[
              volume.restrict (closedBox a' T')] (f₁ : _ → ℝ) + (f₂ : _ → ℝ) := by
            let u0 : (Fin n → ℝ) → ℝ := ⇑(f₁ + f₂)
            let u1 : (Fin n → ℝ) → ℝ := f₁
            let u2 : (Fin n → ℝ) → ℝ := f₂
            change u0 =ᵐ[volume.restrict (closedBox a' T')] u1 + u2
            rw [← hEqM]
            exact Lp.coeFn_add f₁ f₂
          have hi1 : ∀ᵐ t ∂(volume.restrict (openBox a' T')),
              IntegrableOn (fun s ↦ multidimRLKernel α (t - s) * f₁ s) (closedBox a' t) volume := by
            let u1 : (Fin n → ℝ) → ℝ := f₁
            change ∀ᵐ t ∂(volume.restrict (openBox a' T')),
              IntegrableOn (fun s ↦ multidimRLKernel α (t - s) * u1 s) (closedBox a' t) volume
            rw [hEqM]
            exact ae_integrableOn_kernel_mul hK (hInt_of_Lp f₁)
          have hi2 : ∀ᵐ t ∂(volume.restrict (openBox a' T')),
              IntegrableOn (fun s ↦ multidimRLKernel α (t - s) * f₂ s) (closedBox a' t) volume := by
            let u2 : (Fin n → ℝ) → ℝ := f₂
            change ∀ᵐ t ∂(volume.restrict (openBox a' T')),
              IntegrableOn (fun s ↦ multidimRLKernel α (t - s) * u2 s) (closedBox a' t) volume
            rw [hEqM]
            exact ae_integrableOn_kernel_mul hK (hInt_of_Lp f₂)
          filter_upwards [h0, h1, h2, hadd, hi1, hi2,
            ae_restrict_mem (measurableSet_openBox a' T')]
            with t ht0 ht1 ht2 htadd hti1 hti2 htOpen
          have htCl := openBox_subset_closedBox a' T' htOpen
          rw [ht0, htadd, Pi.add_apply, ht1, ht2,
            kernelIntegral_apply, kernelIntegral_apply, kernelIntegral_apply]
          have hsub : closedBox a' t ⊆ closedBox a' T' := by
            intro s hs; rw [mem_closedBox_iff] at hs htCl ⊢
            exact fun i ↦ ⟨(hs i).1, (hs i).2.trans (htCl i).2⟩
          have hle : volume.restrict (closedBox a' t) ≤ volume.restrict (closedBox a' T') :=
            Measure.restrict_mono hsub le_rfl
          have hf_ae : ∀ᵐ s ∂(volume.restrict (closedBox a' t)),
              multidimRLKernel α (t - s) * (f₁ + f₂ : Lp ℝ 1 _) s =
                multidimRLKernel α (t - s) * f₁ s + multidimRLKernel α (t - s) * f₂ s := by
            filter_upwards [Measure.ae_le_iff_absolutelyContinuous.mpr hle.absolutelyContinuous
              hf_add] with s hs
            rw [hs, Pi.add_apply, mul_add]
          rw [integral_congr_ae hf_ae, integral_add hti1 hti2]
        map_smul' := fun c f ↦ by
          apply Lp.ext
          have h0 := (hMemLp (c • f)).coeFn_toLp
          have h1 := (hMemLp f).coeFn_toLp
          have hsmul := Lp.coeFn_smul c ((hMemLp f).toLp _)
          have hf_smul : ((c • f : Lp ℝ 1 (volume.restrict (openBox a' T'))) : _ → ℝ) =ᵐ[
              volume.restrict (closedBox a' T')] c • (f : _ → ℝ) := by
            let u0 : (Fin n → ℝ) → ℝ := ⇑(c • f)
            let u1 : (Fin n → ℝ) → ℝ := f
            change u0 =ᵐ[volume.restrict (closedBox a' T')] c • u1
            rw [← hEqM]
            exact Lp.coeFn_smul c f
          filter_upwards [h0, h1, hsmul, ae_restrict_mem (measurableSet_openBox a' T')]
            with t ht0 ht1 htsmul htOpen
          have htCl := openBox_subset_closedBox a' T' htOpen
          rw [ht0, RingHom.id_apply, htsmul, Pi.smul_apply, smul_eq_mul, ht1,
            kernelIntegral_apply, kernelIntegral_apply, ← integral_const_mul]
          have hsub : closedBox a' t ⊆ closedBox a' T' := by
            intro s hs; rw [mem_closedBox_iff] at hs htCl ⊢
            exact fun i ↦ ⟨(hs i).1, (hs i).2.trans (htCl i).2⟩
          have hle : volume.restrict (closedBox a' t) ≤ volume.restrict (closedBox a' T') :=
            Measure.restrict_mono hsub le_rfl
          refine integral_congr_ae ?_
          filter_upwards [Measure.ae_le_iff_absolutelyContinuous.mpr hle.absolutelyContinuous
            hf_smul] with s hs
          rw [hs, Pi.smul_apply, smul_eq_mul]; ring }
      (∫ τ in closedBox 0 (T' - a'), |multidimRLKernel α τ| ∂volume)
      (fun f ↦ by
        have hbound := (integrableOn_and_integral_abs_kernelIntegral_le hK (hInt_of_Lp f)).2
        have hcoe := (hMemLp f).coeFn_toLp
        rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
        have hlhs : ∫ t in openBox a' T',
            ‖((hMemLp f).toLp (kernelIntegral volume a' (multidimRLKernel α) f) :
              (Fin n → ℝ) → ℝ) t‖ =
            ∫ t in closedBox a' T', |kernelIntegral volume a' (multidimRLKernel α) f t| := by
          let u : (Fin n → ℝ) → ℝ := kernelIntegral volume a' (multidimRLKernel α) f
          change ∫ t in openBox a' T',
              ‖((hMemLp f).toLp u : (Fin n → ℝ) → ℝ) t‖ =
            ∫ t in closedBox a' T', |u t|
          rw [← hEqM]
          refine integral_congr_ae ?_
          filter_upwards [hcoe] with t ht
          rw [ht, Real.norm_eq_abs]
        have hrhs : ∫ s in openBox a' T', ‖(f : (Fin n → ℝ) → ℝ) s‖ =
            ∫ s in closedBox a' T', |(f : (Fin n → ℝ) → ℝ) s| := by
          let u : (Fin n → ℝ) → ℝ := f
          change ∫ s in openBox a' T', ‖u s‖ = ∫ s in closedBox a' T', |u s|
          simp_rw [Real.norm_eq_abs]
          rw [hEqM]
        change (∫ t in openBox a' T',
          ‖((hMemLp f).toLp (kernelIntegral volume a' (multidimRLKernel α) f) :
            (Fin n → ℝ) → ℝ) t‖) ≤ _
        rw [hlhs, hrhs, mul_comm]
        exact hbound)
  have hEqOp : multidimRLLp haT' ENNReal.one_ne_top α (fun i ↦ (hα i).le) = B := by
    refine clm_eq_of_eq_on_contToLp haT' ENNReal.one_ne_top fun f ↦ ?_
    apply Lp.ext
    rw [multidimRLLp_contToLp]
    have hL := coeFn_contToLp haT' 1 (multidimRLCont haT' α (fun i ↦ (hα i).le) f)
    have hR : (B (contToLp haT' 1 f) : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (openBox a' T')]
        kernelIntegral volume a' (multidimRLKernel α) (contToLp haT' 1 f) :=
      (hMemLp (contToLp haT' 1 f)).coeFn_toLp
    have hf_coe : ((contToLp haT' 1 f : Lp ℝ 1 (volume.restrict (openBox a' T'))) : _ → ℝ) =ᵐ[
        volume.restrict (closedBox a' T')] clampExtendBounded haT' f := by
      let u : (Fin n → ℝ) → ℝ := contToLp haT' 1 f
      change u =ᵐ[volume.restrict (closedBox a' T')] clampExtendBounded haT' f
      rw [← hEqM]
      exact coeFn_contToLp haT' 1 f
    filter_upwards [hL, hR, ae_restrict_mem (measurableSet_openBox a' T')] with y hyL hyR hyOpen
    have hyCl := openBox_subset_closedBox a' T' hyOpen
    have hclamp_y : clampToClosedBox (fun j ↦ (haT' j).le) y = ⟨y, hyCl⟩ :=
      Subtype.ext (clampToClosedBox_eq_self (fun j ↦ (haT' j).le) hyCl)
    rw [hyL, hyR, hclamp_y,
      multidimRLCont_apply_eq_boxConv haT' hα f (clampExtendBounded haT' f)
        (clampExtendBounded_eq_on_closedBox haT' f) ⟨y, hyCl⟩,
      ← kernelIntegral_volume_eq_boxConv, kernelIntegral_apply, kernelIntegral_apply]
    have hsub : closedBox a' y ⊆ closedBox a' T' := by
      intro s hs; rw [mem_closedBox_iff] at hs hyCl ⊢
      exact fun i ↦ ⟨(hs i).1, (hs i).2.trans (hyCl i).2⟩
    have hle : volume.restrict (closedBox a' y) ≤ volume.restrict (closedBox a' T') :=
      Measure.restrict_mono hsub le_rfl
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_le_iff_absolutelyContinuous.mpr hle.absolutelyContinuous hf_coe]
      with s hs
    rw [hs]
  rw [hEqOp]
  exact (hMemLp g).coeFn_toLp

/-- **Corollary 7.8**: for continuous $\phi \in \Xi$,
the transmuted Riemann–Liouville operator $I_{a,\phi}^\alpha$ is a continuous linear operator on
$\mathrm{L}^1((a, T), \mathrm{d}(\mathrm{volume} \circ \phi))$ satisfying the transmutation
relation $I_{a,\phi}^\alpha = Q_\phi \circ I_{\phi(a)}^\alpha \circ Q_{\phi^{-1}}$, and for
$\alpha \in (0, \infty)^n$ it coincides almost everywhere with the pointwise integral
`transmutedRLIntegral`. -/
theorem corollary_7_8_transmutation_rl {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i < T i)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ)
    (α : Fin n → ℝ) (hα : ∀ i, 0 ≤ α i) :
    transmutedRLOpOpen haT hφ α hα =
        ((compOpLpOpenEquiv (fun i ↦ (haT i).le)
          hφ volume 1).toLinearIsometry.toContinuousLinearMap).comp
          ((multidimRLLp (hφ.lt_of_lt haT) ENNReal.one_ne_top α hα).comp
            (compOpLpOpenEquiv (fun i ↦ (haT i).le)
              hφ volume 1).symm.toLinearIsometry.toContinuousLinearMap) ∧
      ((∀ i, 0 < α i) →
        ∀ g : Lp ℝ 1 (pullbackOpenBoxMeasure φ volume a T),
          ∀ᵐ t ∂(pullbackOpenBoxMeasure φ volume a T),
            transmutedRLOpOpen haT hφ α hα g t =
              transmutedRLIntegral φ volume a T α g t) := by
  refine ⟨transmutedRLOpOpen_def haT hφ α hα, ?_⟩
  intro hα_pos g
  have hle_aT : ∀ i, a i ≤ T i := fun i ↦ (haT i).le
  let gInv := (compOpLpOpenEquiv hle_aT hφ volume 1).symm g
  have h1 := coeFn_compOpLpOpenEquiv hle_aT hφ volume 1
    (multidimRLLp (hφ.lt_of_lt haT) ENNReal.one_ne_top α hα gInv)
  have h2 := coeFn_multidimRLLp_eq_kernelIntegral (hφ.lt_of_lt haT) hα_pos gInv
  have hmp := measurePreserving_clampMap_openBox_of_cont hle_aT hφ volume
  have h2_pull := hmp.quasiMeasurePreserving.ae_eq_comp h2
  have hinv := coeFn_compOpLpOpenEquiv_symm hle_aT hφ volume 1 g
  have hinv_cl : ∀ᵐ y ∂(volume.restrict (closedBox (φ a) (φ T))),
      gInv y = g (boxInv φ a T y) := by
    rw [← volume_restrict_openBox_eq_closedBox (φ a) (φ T)]
    exact hinv
  filter_upwards [h1, h2_pull, ae_mem_openBox_pullbackOpenBoxMeasure φ volume]
    with t ht1 ht2 htOpen
  have htBox := openBox_subset_closedBox a T htOpen
  rw [transmutedRLOpOpen_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change compOpLpOpenEquiv hle_aT hφ volume 1
      (multidimRLLp (hφ.lt_of_lt haT) ENNReal.one_ne_top α hα gInv) t =
    transmutedRLIntegral φ volume a T α g t
  rw [ht1]
  have hclamp : clampMap φ hle_aT t = φ t := clampMap_eq_on_closedBox φ hle_aT htBox
  have ht2' : multidimRLLp (hφ.lt_of_lt haT) ENNReal.one_ne_top α hα gInv (φ t) =
      kernelIntegral volume (φ a) (multidimRLKernel α) gInv (φ t) := by
    simpa only [Function.comp_apply, hclamp] using ht2
  rw [ht2', kernelIntegral_apply, transmutedRLIntegral_def, transmutedKernelIntegral_apply]
  have hsub_img : closedBox (φ a) (φ t) ⊆ closedBox (φ a) (φ T) := by
    rw [← hφ.image_closedBox_sub htBox, ← hφ.image_closedBox hle_aT]
    refine image_mono fun s hs ↦ ?_
    rw [mem_closedBox_iff] at hs htBox ⊢
    exact fun i ↦ ⟨(hs i).1, (hs i).2.trans (htBox i).2⟩
  have hle_img : volume.restrict (closedBox (φ a) (φ t)) ≤
      volume.restrict (closedBox (φ a) (φ T)) :=
    Measure.restrict_mono hsub_img le_rfl
  have hcongr1 : ∫ y in closedBox (φ a) (φ t), multidimRLKernel α (φ t - y) * gInv y =
      ∫ y in closedBox (φ a) (φ t),
        multidimRLKernel α (φ t - y) * g (boxInv φ a T y) := by
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_le_iff_absolutelyContinuous.mpr hle_img.absolutelyContinuous hinv_cl]
      with y hy
    rw [hy]
  rw [hcongr1, ← hφ.image_closedBox_sub htBox]
  have hsub_at : closedBox a t ⊆ closedBox a T := by
    intro s hs; rw [mem_closedBox_iff] at hs htBox ⊢
    exact fun i ↦ ⟨(hs i).1, (hs i).2.trans (htBox i).2⟩
  rw [setIntegral_pullbackBoxMeasure_eq hφ.isBoxStrictlyIncreasing volume
    (measurableSet_closedBox a t) hsub_at
    (fun y ↦ multidimRLKernel α (φ t - y) * g (boxInv φ a T y))]
  refine setIntegral_congr_fun (measurableSet_closedBox a t) fun s hs ↦ ?_
  rw [boxInv_leftInv hφ.isBoxStrictlyIncreasing (hsub_at hs)]

/-- Semigroup law for the transmuted Riemann–Liouville operator:
$I_{a,\phi}^{\alpha + \beta} = I_{a,\phi}^\alpha \circ I_{a,\phi}^\beta$ for
$\alpha, \beta \in [0, \infty)^n$. -/
theorem transmutedRLOpOpen_add {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i < T i)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ)
    {α β : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i) :
    transmutedRLOpOpen haT hφ (α + β) (fun i ↦ add_nonneg (hα i) (hβ i)) =
      (transmutedRLOpOpen haT hφ α hα).comp (transmutedRLOpOpen haT hφ β hβ) := by
  apply ContinuousLinearMap.ext
  intro g
  simp only [transmutedRLOpOpen_def, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.symm_apply_apply]
  congr 1
  rw [← ContinuousLinearMap.comp_apply,
    multidimRLLp_comp (hφ.lt_of_lt haT) ENNReal.one_ne_top hα hβ]

/-- Operator-norm continuity of $\alpha \mapsto I_{a,\phi}^\alpha$ on the positive orthant
`posOrthant n`. -/
theorem continuousOn_transmutedRLOpOpen_posOrthant {n : ℕ} {a T : Fin n → ℝ}
    (haT : ∀ i, a i < T i) {φ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : IsContinuousBoxStrictlyIncreasing a T φ) :
    ContinuousOn
      (fun α : Fin n → ℝ ↦
        transmutedRLOpOpen haT hφ (fun j ↦ max (α j) 0) (fun _ ↦ le_max_right _ _))
      (posOrthant n) := by
  let e := compOpLpOpenEquiv (fun i ↦ (haT i).le) hφ volume 1
  let Q := e.toLinearIsometry.toContinuousLinearMap
  let Qinv := e.symm.toLinearIsometry.toContinuousLinearMap
  have hbase :=
    continuousOn_multidimRLLp_posOrthant (hφ.lt_of_lt haT) (p := 1) ENNReal.one_ne_top
  have hcomp_right : Continuous
      (fun A : Lp ℝ 1 (volume.restrict (openBox (φ a) (φ T))) →L[ℝ]
          Lp ℝ 1 (volume.restrict (openBox (φ a) (φ T))) ↦
        Q.comp (A.comp Qinv)) := by
    have h1 : Continuous
        (fun A : Lp ℝ 1 (volume.restrict (openBox (φ a) (φ T))) →L[ℝ]
            Lp ℝ 1 (volume.restrict (openBox (φ a) (φ T))) ↦ A.comp Qinv) :=
      ((ContinuousLinearMap.compL ℝ
        (Lp ℝ 1 (pullbackOpenBoxMeasure φ volume a T))
        (Lp ℝ 1 (volume.restrict (openBox (φ a) (φ T))))
        (Lp ℝ 1 (volume.restrict (openBox (φ a) (φ T))))).flip Qinv).continuous
    have h2 : Continuous
        (fun B : Lp ℝ 1 (pullbackOpenBoxMeasure φ volume a T) →L[ℝ]
            Lp ℝ 1 (volume.restrict (openBox (φ a) (φ T))) ↦ Q.comp B) :=
      (ContinuousLinearMap.compL ℝ _ _ _ Q).continuous
    exact h2.comp h1
  simpa only [Function.comp_def, transmutedRLOpOpen_def, e, Q, Qinv] using
    hcomp_right.comp_continuousOn hbase

/-- Conjugation of `transmutedRLOpOpen` evaluated on `pullbackConstOne`:
$Q_{\phi^{-1}} (I_{a,\phi}^\alpha 1) = I_{\phi(a)}^\alpha 1$. -/
theorem transmutedRLOpOpen_pullbackConstOne {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ i, a i < T i)
    {φ : (Fin n → ℝ) → (Fin n → ℝ)} (hφ : IsContinuousBoxStrictlyIncreasing a T φ)
    (α : Fin n → ℝ) (hα : ∀ i, 0 ≤ α i) :
    (compOpLpOpenEquiv (fun i ↦ (haT i).le) hφ volume 1).symm
        (transmutedRLOpOpen haT hφ α hα (pullbackConstOne haT hφ)) =
      multidimRLLp (hφ.lt_of_lt haT) ENNReal.one_ne_top α hα
        (contToLp (hφ.lt_of_lt haT) 1 1) := by
  simp only [transmutedRLOpOpen_def, pullbackConstOne_def, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.symm_apply_apply]

/-! ### 5. Non-$C^1$ 2D Joint Non-Vacuity Witness -/

/-- **Joint non-vacuity witness beyond the classical $C^1$ setting**: on $[0, 1]^2$, the piecewise
linear map $\phi(x)_i = x_i + \max(x_i - 1/2, 0)$ is continuous and coordinatewise strictly
increasing (`IsContinuousBoxStrictlyIncreasing`), is **not** differentiable at $(1/2, 1/2)$, and
jointly satisfies the transmutation relation, semigroup law, and continuity of
$\alpha \mapsto I_{0,\phi}^\alpha 1$ on $(0, \infty)^2$. -/
theorem exists_non_c1_2d_transmutation_witness :
    ∃ (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (hφ : IsContinuousBoxStrictlyIncreasing (0 : Fin 2 → ℝ) (onesVec 2) φ),
      ¬ DifferentiableAt ℝ φ (fun _ ↦ 1 / 2) ∧
      (∀ (α : Fin 2 → ℝ) (hα : ∀ i, 0 ≤ α i),
        transmutedRLOpOpen (a := 0) (T := onesVec 2)
          (fun _ ↦ by simp [onesVec_apply]) hφ α hα =
        (compOpLpOpenEquiv (fun _ ↦ by simp [onesVec_apply])
          hφ volume 1).toLinearIsometry.toContinuousLinearMap.comp
          ((multidimRLLp (hφ.lt_of_lt fun _ ↦ by simp [onesVec_apply])
            ENNReal.one_ne_top α hα).comp
            (compOpLpOpenEquiv (fun _ ↦ by simp [onesVec_apply])
              hφ volume 1).symm.toLinearIsometry.toContinuousLinearMap)) ∧
      (∀ (α β : Fin 2 → ℝ) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i),
        transmutedRLOpOpen (a := 0) (T := onesVec 2)
          (fun _ ↦ by simp [onesVec_apply]) hφ (α + β) (fun i ↦ add_nonneg (hα i) (hβ i)) =
        (transmutedRLOpOpen (a := 0) (T := onesVec 2)
          (fun _ ↦ by simp [onesVec_apply]) hφ α hα).comp
          (transmutedRLOpOpen (a := 0) (T := onesVec 2)
            (fun _ ↦ by simp [onesVec_apply]) hφ β hβ)) ∧
      ContinuousOn
        (fun α : Fin 2 → ℝ ↦
          transmutedRLOpOpen (a := 0) (T := onesVec 2)
            (fun _ ↦ by simp [onesVec_apply]) hφ
            (fun j ↦ max (α j) 0) (fun _ ↦ le_max_right _ _)
            (pullbackConstOne (fun _ ↦ by simp [onesVec_apply]) hφ))
        (posOrthant 2) := by
  let ψ : ℝ → ℝ := fun u ↦ u + max (u - 1 / 2) 0
  let φ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦ ψ (x i)
  have hψ_strict : StrictMono ψ := by
    intro u v huv
    have hmax : max (u - 1 / 2) 0 ≤ max (v - 1 / 2) 0 :=
      max_le_max_right 0 (sub_le_sub_right huv.le _)
    dsimp only [ψ]
    linarith
  have hψ_cont : Continuous ψ :=
    continuous_id.add ((continuous_id.sub continuous_const).max continuous_const)
  have hφ : IsContinuousBoxStrictlyIncreasing (0 : Fin 2 → ℝ) (onesVec 2) φ :=
    isContinuousBoxStrictlyIncreasing_iff.mpr
      ⟨fun _ ↦ ψ, fun _ _ ↦ rfl, fun _ ↦ hψ_strict.strictMonoOn _, fun _ ↦ hψ_cont.continuousOn⟩
  have hnot_diff : ¬ DifferentiableAt ℝ φ (fun _ ↦ (1 / 2 : ℝ)) := by
    intro hdiff
    let γ : ℝ → (Fin 2 → ℝ) := fun t _ ↦ 1 / 2 + t
    have hγ_diff : DifferentiableAt ℝ γ 0 :=
      differentiableAt_pi.mpr fun _ ↦ (differentiableAt_const _).add differentiableAt_id
    have hg_diff : DifferentiableAt ℝ (fun t : ℝ ↦ φ (γ t) 0) 0 := by
      have hγ0 : γ 0 = (fun _ ↦ (1 / 2 : ℝ)) := by ext i; simp [γ]
      have hdiff' : DifferentiableAt ℝ φ (γ 0) := hγ0.symm ▸ hdiff
      have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ φ (γ t)) 0 :=
        hdiff'.comp (0 : ℝ) hγ_diff
      exact (differentiableAt_pi.mp h1) 0
    let d := deriv (fun t : ℝ ↦ φ (γ t) 0) 0
    have hd : HasDerivAt (fun t : ℝ ↦ φ (γ t) 0) d 0 := hg_diff.hasDerivAt
    have hright : HasDerivWithinAt (fun t : ℝ ↦ φ (γ t) 0) 2 (Ioi 0) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) + 2 * t) 2 0 := by
        simpa [mul_one] using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_add (1 / 2 : ℝ)
      refine hlin.hasDerivWithinAt.congr ?_ ?_
      · intro t ht
        rw [mem_Ioi] at ht
        simp only [φ, γ, ψ, add_sub_cancel_left, max_eq_left ht.le]
        ring
      · simp [φ, γ, ψ]
    have hleft : HasDerivWithinAt (fun t : ℝ ↦ φ (γ t) 0) 1 (Iio 0) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) + t) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add (1 / 2 : ℝ)
      refine hlin.hasDerivWithinAt.congr ?_ ?_
      · intro t ht
        rw [mem_Iio] at ht
        simp only [φ, γ, ψ, add_sub_cancel_left, max_eq_right ht.le, add_zero]
      · simp [φ, γ, ψ]
    have hd2 : d = 2 :=
      (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
        (hright.derivWithin (uniqueDiffWithinAt_Ioi 0))
    have hd1 : d = 1 :=
      (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 0)).symm.trans
        (hleft.derivWithin (uniqueDiffWithinAt_Iio 0))
    linarith
  have h01 : ∀ i : Fin 2, (0 : Fin 2 → ℝ) i < onesVec 2 i := fun _ ↦ by simp [onesVec_apply]
  have hcont_eval : ContinuousOn
      (fun α : Fin 2 → ℝ ↦
        transmutedRLOpOpen h01 hφ (fun j ↦ max (α j) 0) (fun _ ↦ le_max_right _ _)
          (pullbackConstOne h01 hφ))
      (posOrthant 2) :=
    (ContinuousLinearMap.apply ℝ _ (pullbackConstOne h01 hφ)).continuous.comp_continuousOn
      (continuousOn_transmutedRLOpOpen_posOrthant h01 hφ)
  exact ⟨φ, hφ, hnot_diff,
    fun α hα ↦ transmutedRLOpOpen_def h01 hφ α hα,
    fun α β hα hβ ↦ transmutedRLOpOpen_add h01 hφ hα hβ,
    hcont_eval⟩

end Papers.arxiv_2604_00714
