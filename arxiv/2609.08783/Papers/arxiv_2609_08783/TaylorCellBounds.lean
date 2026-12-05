module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar Dobriban, Rajarshi Mukherjee, James
   M. Robins, Zixiao Wang, "Improved Variance Estimation in Homoskedastic Nonparametric
   Random-Design Regression via a Two-Scale Approach", arXiv:2609.08783v1,
   https://arxiv.org/abs/2609.08783. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.HighOrder.Taylor
public import Papers.arxiv_2609_08783.HolderClasses
public import Papers.arxiv_2609_08783.PolySpace
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear

/-!
# Multivariable Cell Taylor Bounds

Develops operator-norm Hölder bounds on `iteratedFDeriv`, multivariable Taylor value and gradient
remainder estimates on `unitCube d` for `f ∈ HolderBall β_b L U` (`β_b > 1`), membership of
pulled-back Taylor polynomials in `polyDegLeSubmodule d ℓ`, and the unified bounded-aspect cell
remainder estimate `cell_taylor_remainder_bounds`.

## Main declarations

* `Papers.«arxiv-2609.08783».norm_iteratedFDeriv_sub_le_of_memHolderBall`: operator-norm Hölder
  increment bound on `iteratedFDeriv`.
* `Papers.«arxiv-2609.08783».abs_sub_highOrderTaylorPoly_le_of_memHolderBall`: Taylor value
  remainder bound `|f x - T x₀ x| ≤ C L ‖x - x₀‖^β_b`.
* `Papers.«arxiv-2609.08783».norm_fderiv_sub_highOrderTaylorPoly_le_of_memHolderBall`: Taylor
  gradient remainder bound `‖∇f(x) - ∇T(x)‖ ≤ C L ‖x - x₀‖^(β_b - 1)`.
* `Papers.«arxiv-2609.08783».cell_taylor_remainder_bounds`: degree-`ℓ` cell Taylor expansion
  `T_Q ∈ polyDegLeSubmodule d ℓ` and remainder bounds `|r_Q u| ≤ C H^β_b` and
  `|r_Q u - r_Q v| ≤ C H^β_b ‖u - v‖` (`eq:appendix-taylor-remainder`, `m.tex:1169--1172`).

## Source correspondence

* `m.tex`, Appendix A.1 (`lem:pe-bias bound` proof, `eq:appendix-taylor-remainder`,
  lines 1161--1175): multivariable Taylor remainder and normalized gradient remainder bounds.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff NNReal Topology

namespace Papers.arxiv_2609_08783

private lemma iteratedFDeriv_congr_perm {d m ℓ : ℕ} (hm : m = ℓ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ (ℓ : ℕ) f x) (σ : Fin m ≃ Fin ℓ)
    (g₁ : Fin m → Fin d) (g₂ : Fin ℓ → Fin d) (hg : ∀ i, g₁ i = g₂ (σ i)) :
    iteratedFDeriv ℝ m f x (fun i => EuclideanSpace.single (g₁ i) (1 : ℝ)) =
      iteratedFDeriv ℝ ℓ f x (fun k => EuclideanSpace.single (g₂ k) (1 : ℝ)) := by
  subst hm
  have hfun : (fun i => EuclideanSpace.single (g₁ i) (1 : ℝ)) =
      (fun k => EuclideanSpace.single (g₂ k) (1 : ℝ)) ∘ σ := by
    ext i; simp [hg i]
  rw [hfun]
  exact Optimization.iteratedFDeriv_perm_eq (by simpa using hf) σ _

private lemma iteratedFDeriv_eq_partialDeriv_of_fiber {d ℓ : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ (ℓ : ℕ) f x) (r : Fin ℓ → Fin d) :
    let ν : Fin d → ℕ := fun j => (Finset.univ.filter fun k : Fin ℓ => r k = j).card
    iteratedFDeriv ℝ ℓ f x (fun k => EuclideanSpace.single (r k) (1 : ℝ)) = partialDeriv ν f x := by
  intro ν
  have hsum : ∑ j : Fin d, ν j = ℓ := by
    simpa [ν] using (Finset.card_eq_sum_card_fiberwise (f := r) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  let eqFiber (j : Fin d) : {k : Fin ℓ // r k = j} ≃ Fin (ν j) :=
    Fintype.equivFinOfCardEq (by simp only [ν, Fintype.card_subtype])
  let σ : Fin (∑ j : Fin d, ν j) ≃ Fin ℓ :=
    finSigmaFinEquiv.symm.trans
      ((Equiv.sigmaCongrRight fun j => (eqFiber j).symm).trans (Equiv.sigmaFiberEquiv r))
  have hmap : ∀ i : Fin (∑ j : Fin d, ν j), (finSigmaFinEquiv.symm i).1 = r (σ i) := by
    intro i
    exact (((eqFiber (finSigmaFinEquiv.symm i).1).symm (finSigmaFinEquiv.symm i).2).2).symm
  rw [partialDeriv_def, basisTuple_def]
  exact (iteratedFDeriv_congr_perm hsum hf σ (fun i => (finSigmaFinEquiv.symm i).1) r hmap).symm

/-- Operator-norm Hölder increment bound on `iteratedFDeriv ℝ (ellSmooth s) f` for
`f ∈ HolderBall s L U` on open `U`. -/
theorem norm_iteratedFDeriv_sub_le_of_memHolderBall {d : ℕ} {s L : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ HolderBall s L U) {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) (hy : y ∈ U) :
    ‖iteratedFDeriv ℝ (ellSmooth s) f x - iteratedFDeriv ℝ (ellSmooth s) f y‖ ≤
      (d ^ ellSmooth s : ℝ) * L * ‖x - y‖ ^ alphaSmooth s := by
  have hfB : MemHolderBall s L U f := mem_holderBall_iff.mp hf
  have hcdx : ContDiffAt ℝ (ellSmooth s : ℕ) f x := hfB.contDiffOn.contDiffAt (hU.mem_nhds hx)
  have hcdy : ContDiffAt ℝ (ellSmooth s : ℕ) f y := hfB.contDiffOn.contDiffAt (hU.mem_nhds hy)
  let M := iteratedFDeriv ℝ (ellSmooth s) f x - iteratedFDeriv ℝ (ellSmooth s) f y
  let b := fun _ : Fin (ellSmooth s) => EuclideanSpace.basisFun (Fin d) ℝ
  have hnorm : ‖M‖ ≤ ∑ r : Fin (ellSmooth s) → Fin d, ‖M fun k => b k (r k)‖ := by
    convert ContinuousMultilinearMap.opNorm_le_sum_norm_apply_orthonormalBasis M b
  refine hnorm.trans ?_
  have hterm : ∀ r : Fin (ellSmooth s) → Fin d,
      ‖M fun k => b k (r k)‖ ≤ L * ‖x - y‖ ^ alphaSmooth s := by
    intro r
    let ν : Fin d → ℕ := fun j => (Finset.univ.filter fun k : Fin (ellSmooth s) => r k = j).card
    have hν : ν ∈ multiIndexFinsetEq d (ellSmooth s) := by
      rw [mem_multiIndexFinsetEq_iff]
      simpa [ν] using (Finset.card_eq_sum_card_fiberwise (f := r) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    have hbx : (fun k => b k (r k)) = fun k => EuclideanSpace.single (r k) (1 : ℝ) := by
      ext k; simp [b, EuclideanSpace.basisFun_apply]
    rw [hbx]
    change |iteratedFDeriv ℝ (ellSmooth s) f x (fun k => EuclideanSpace.single (r k) 1) -
      iteratedFDeriv ℝ (ellSmooth s) f y (fun k => EuclideanSpace.single (r k) 1)| ≤ _
    rw [iteratedFDeriv_eq_partialDeriv_of_fiber hcdx r,
      iteratedFDeriv_eq_partialDeriv_of_fiber hcdy r]
    refine (abs_sub_partialDeriv_le_of_memHolderBall hf hν hx hy).trans ?_
    exact mul_le_mul_of_nonneg_right (holderSeminorm_le_of_memHolderBall hf)
      (Real.rpow_nonneg (norm_nonneg _) _)
  calc
    ∑ r : Fin (ellSmooth s) → Fin d, ‖M fun k => b k (r k)‖
        ≤ ∑ _r : Fin (ellSmooth s) → Fin d, L * ‖x - y‖ ^ alphaSmooth s :=
      Finset.sum_le_sum fun r _ => hterm r
    _ = (d ^ ellSmooth s : ℝ) * L * ‖x - y‖ ^ alphaSmooth s := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma rpow_ell_add_alpha {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) :
    r ^ (ellSmooth s) * r ^ alphaSmooth s = r ^ s := by
  by_cases hr0 : r = 0
  · subst hr0
    have hα : alphaSmooth s ≠ 0 := (alphaSmooth_pos hs).ne'
    have hs0 : s ≠ 0 := hs.ne'
    simp [Real.zero_rpow hα, Real.zero_rpow hs0]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    rw [← Real.rpow_natCast r (ellSmooth s), ← Real.rpow_add hr_pos]
    congr 1
    rw [alphaSmooth_def]
    ring

private lemma rpow_ell_pred_add_alpha {s r : ℝ} (hs : 1 < s) (hr : 0 ≤ r) :
    r ^ (ellSmooth s - 1) * r ^ alphaSmooth s = r ^ (s - 1) := by
  by_cases hr0 : r = 0
  · subst hr0
    have hα : alphaSmooth s ≠ 0 := (alphaSmooth_pos (by linarith)).ne'
    have hs1 : s - 1 ≠ 0 := by linarith
    simp [Real.zero_rpow hα, Real.zero_rpow hs1]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have h1 : 1 ≤ ellSmooth s := one_le_ellSmooth hs
    rw [← Real.rpow_natCast r (ellSmooth s - 1), ← Real.rpow_add hr_pos]
    congr 1
    have hcast : ((ellSmooth s - 1 : ℕ) : ℝ) = (ellSmooth s : ℝ) - 1 := by
      have : (ellSmooth s - 1) + 1 = ellSmooth s := Nat.sub_add_cancel h1
      have : ((ellSmooth s - 1 : ℕ) : ℝ) + 1 = (ellSmooth s : ℝ) := by exact_mod_cast this
      linarith
    rw [hcast, alphaSmooth_def]
    ring

private lemma integral_one_sub_pow_eq (q : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ q = 1 / ((q : ℝ) + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ => s ^ q) (1 : ℝ)]
  norm_num [integral_pow]

private lemma iteratedFDeriv_fderiv_apply_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U) {g : E → ℝ} :
    ∀ (j : ℕ), ContDiffOn ℝ (j + 1 : ℕ) g U → ∀ {x : E}, x ∈ U → ∀ u : E,
      iteratedFDeriv ℝ j (fun y => fderiv ℝ g y u) x = fderiv ℝ (iteratedFDeriv ℝ j g) x u := by
  intro j
  induction j with
  | zero =>
    intro _ x _ u
    ext m
    simp [iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.comp_fderiv]
  | succ j ih =>
    intro hg x hx u
    have hg_j : ContDiffOn ℝ (j + 1 : ℕ) g U := hg.of_le (by norm_cast; omega)
    have hg2 : ContDiffAt ℝ 2 (iteratedFDeriv ℝ j g) x :=
      (hg.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right (by norm_cast; omega)
    have hD : DifferentiableAt ℝ (fderiv ℝ (iteratedFDeriv ℝ j g)) x :=
      (hg2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hev : iteratedFDeriv ℝ j (fun y => fderiv ℝ g y u) =ᶠ[𝓝 x]
        fun y => fderiv ℝ (iteratedFDeriv ℝ j g) y u :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => ih hg_j hy u
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      hev.fderiv_eq]
    have hcomp := LinearIsometryEquiv.comp_fderiv (𝕜 := ℝ)
      (iso := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) ℝ).symm)
      (f := fderiv ℝ (iteratedFDeriv ℝ j g)) (x := x)
    rw [hcomp, ContinuousLinearMap.comp_apply]
    simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    congr 1
    ext w : 1
    have hclm : fderiv ℝ (fun y => fderiv ℝ (iteratedFDeriv ℝ j g) y u) x w =
        fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ j g)) x w u := by
      have h := fderiv_clm_apply hD (differentiableAt_const u)
      simpa using congrFun (congrArg DFunLike.coe h) w
    rw [hclm]
    exact hg2.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) w u

/-- Taylor value remainder bound on `unitCube d` for `f ∈ HolderBall β_b L U` (`β_b > 1`). -/
theorem abs_sub_highOrderTaylorPoly_le_of_memHolderBall {d : ℕ} {β_b L : ℝ}
    (hβ : 1 < β_b) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hKU : unitCube d ⊆ U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ HolderBall β_b L U)
    {x₀ x : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ unitCube d) (hx : x ∈ unitCube d) :
    |f x - Optimization.highOrderTaylorPoly f (ellSmooth β_b) x₀ x| ≤
      ((d ^ ellSmooth β_b : ℝ) / ((ellSmooth β_b).factorial : ℝ)) * L * ‖x - x₀‖ ^ β_b := by
  have hfB : MemHolderBall β_b L U f := mem_holderBall_iff.mp hf
  have hℓ : 1 ≤ ellSmooth β_b := one_le_ellSmooth hβ
  let q : ℕ := ellSmooth β_b - 1
  have hq : ellSmooth β_b = q + 1 := (Nat.sub_add_cancel hℓ).symm
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x₀ + t • (x - x₀) ∈ unitCube d := by
    intro t ht
    have hconv : (1 - t) • x₀ + t • x ∈ unitCube d :=
      convex_unitCube d hx₀ hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have heq : x₀ + t • (x - x₀) = (1 - t) • x₀ + t • x := by module
    rw [heq]
    exact hconv
  have hcd_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ (q + 1 : ℕ) f (x₀ + t • (x - x₀)) := by
    intro t ht
    have hcd := hfB.contDiffOn.contDiffAt (hU.mem_nhds (hKU (hseg t ht)))
    simpa [hq] using hcd
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (n := q) (x := x₀)
    (y := x - x₀) hcd_seg
  rw [add_sub_cancel] at htay
  have hpoly : Optimization.highOrderTaylorPoly f (q + 1) x₀ x =
      (∑ k ∈ Finset.range (q + 1),
          ((k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f x₀ (fun _ => x - x₀))) +
        ((q + 1).factorial : ℝ)⁻¹ *
          iteratedFDeriv ℝ (q + 1) f x₀ (fun _ => x - x₀) := by
    rw [Optimization.highOrderTaylorPoly_succ, Optimization.highOrderTaylorPoly_eq_sum_range]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_) ?_
    · simp [Optimization.iteratedDirectionalDeriv_def, one_div]
    · simp [Optimization.iteratedDirectionalDeriv_def, one_div]
  have hint_const : ((q.factorial : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
      (1 - t) ^ q • iteratedFDeriv ℝ (q + 1) f x₀ (fun _ => x - x₀)) =
      ((q + 1).factorial : ℝ)⁻¹ * iteratedFDeriv ℝ (q + 1) f x₀ (fun _ => x - x₀) := by
    rw [intervalIntegral.integral_smul_const, smul_eq_mul, smul_eq_mul, integral_one_sub_pow_eq,
      Nat.factorial_succ]
    push_cast
    field_simp
  have hcont_seg : ContinuousOn (fun t : ℝ => (1 - t) ^ q •
      iteratedFDeriv ℝ (q + 1) f (x₀ + t • (x - x₀)) (fun _ => x - x₀)) (Set.Icc 0 1) := by
    have hcd_q1 : ContDiffOn ℝ (q + 1 : ℕ) f U := by simpa [hq] using hfB.contDiffOn
    have hcd_on : ContinuousOn (iteratedFDeriv ℝ (q + 1) f) U :=
      ContinuousOn.continuousOn_iteratedFDeriv hcd_q1 hU le_rfl
    have hcomp : ContinuousOn (fun t : ℝ =>
        iteratedFDeriv ℝ (q + 1) f (x₀ + t • (x - x₀))) (Set.Icc 0 1) :=
      hcd_on.comp (by fun_prop) fun t ht => hKU (hseg t ht)
    have heval : ContinuousOn (fun t : ℝ =>
        iteratedFDeriv ℝ (q + 1) f (x₀ + t • (x - x₀)) (fun _ => x - x₀)) (Set.Icc 0 1) :=
      (ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin (q + 1) => EuclideanSpace ℝ (Fin d)) ℝ
        (fun _ => x - x₀)).continuous.comp_continuousOn hcomp
    exact ((continuous_const.sub continuous_id).pow q).continuousOn.smul heval
  have hdiff : f x - Optimization.highOrderTaylorPoly f (ellSmooth β_b) x₀ x =
      (q.factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ q *
        (iteratedFDeriv ℝ (q + 1) f (x₀ + t • (x - x₀)) (fun _ => x - x₀) -
          iteratedFDeriv ℝ (q + 1) f x₀ (fun _ => x - x₀)) := by
    rw [hq, htay, hpoly, ← hint_const, add_sub_add_left_eq_sub, smul_eq_mul, smul_eq_mul, ← mul_sub,
      ← intervalIntegral.integral_sub (hcont_seg.intervalIntegrable_of_Icc zero_le_one)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    refine congrArg _ (intervalIntegral.integral_congr fun t _ => ?_)
    simp [smul_eq_mul, mul_sub]
  rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hL_nn : 0 ≤ L := (holderNorm_nonneg β_b f U).trans hfB.norm_le
  have hbound : |∫ t in (0 : ℝ)..1, (1 - t) ^ q *
      (iteratedFDeriv ℝ (q + 1) f (x₀ + t • (x - x₀)) (fun _ => x - x₀) -
        iteratedFDeriv ℝ (q + 1) f x₀ (fun _ => x - x₀))| ≤
      ∫ t in (0 : ℝ)..1, (1 - t) ^ q * ((d ^ ellSmooth β_b : ℝ) * L * ‖x - x₀‖ ^ β_b) := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t ht => ?_)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) q)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.mpr ht.2) q)
    let D := iteratedFDeriv ℝ (q + 1) f (x₀ + t • (x - x₀)) - iteratedFDeriv ℝ (q + 1) f x₀
    have hD_eval : |iteratedFDeriv ℝ (q + 1) f (x₀ + t • (x - x₀)) (fun _ => x - x₀) -
        iteratedFDeriv ℝ (q + 1) f x₀ (fun _ => x - x₀)| = ‖D (fun _ => x - x₀)‖ := by
      simp [D, Real.norm_eq_abs]
    have hD_le : ‖D‖ ≤ (d ^ ellSmooth β_b : ℝ) * L * ‖t • (x - x₀)‖ ^ alphaSmooth β_b := by
      have hsub := norm_iteratedFDeriv_sub_le_of_memHolderBall hU hf
        (hKU (hseg t (Ioc_subset_Icc_self ht))) (hKU hx₀)
      rw [add_sub_cancel_left] at hsub
      dsimp only [D]
      rw [← hq]
      exact hsub
    have hnorm_t : ‖t • (x - x₀)‖ ^ alphaSmooth β_b ≤ ‖x - x₀‖ ^ alphaSmooth β_b := by
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ (alphaSmooth_pos (by linarith)).le
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hD_op : ‖D (fun _ => x - x₀)‖ ≤ ‖D‖ * ‖x - x₀‖ ^ (q + 1) := by
      simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        D.le_opNorm (fun _ : Fin (q + 1) => x - x₀)
    calc
      |iteratedFDeriv ℝ (q + 1) f (x₀ + t • (x - x₀)) (fun _ => x - x₀) -
          iteratedFDeriv ℝ (q + 1) f x₀ (fun _ => x - x₀)|
          = ‖D (fun _ => x - x₀)‖ := hD_eval
      _ ≤ ‖D‖ * ‖x - x₀‖ ^ (q + 1) := hD_op
      _ ≤ ((d ^ ellSmooth β_b : ℝ) * L * ‖t • (x - x₀)‖ ^ alphaSmooth β_b) *
            ‖x - x₀‖ ^ (q + 1) :=
          mul_le_mul_of_nonneg_right hD_le (pow_nonneg (norm_nonneg _) _)
      _ ≤ ((d ^ ellSmooth β_b : ℝ) * L * ‖x - x₀‖ ^ alphaSmooth β_b) *
            ‖x - x₀‖ ^ (q + 1) := by
          gcongr
      _ = (d ^ ellSmooth β_b : ℝ) * L * (‖x - x₀‖ ^ ellSmooth β_b *
            ‖x - x₀‖ ^ alphaSmooth β_b) := by
          rw [hq]; ring
      _ = (d ^ ellSmooth β_b : ℝ) * L * ‖x - x₀‖ ^ β_b := by
          rw [rpow_ell_add_alpha (by linarith) (norm_nonneg _)]
  have hRHS : ∫ t in (0 : ℝ)..1,
      (1 - t) ^ q * ((d ^ ellSmooth β_b : ℝ) * L * ‖x - x₀‖ ^ β_b) =
      ((d ^ ellSmooth β_b : ℝ) * L * ‖x - x₀‖ ^ β_b) * ((q : ℝ) + 1)⁻¹ := by
    rw [intervalIntegral.integral_mul_const, integral_one_sub_pow_eq, one_div, mul_comm]
  refine (mul_le_mul_of_nonneg_left (hbound.trans_eq hRHS)
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
  rw [hq, Nat.factorial_succ]
  push_cast
  field_simp

/-- Taylor gradient remainder bound on `unitCube d` for `f ∈ HolderBall β_b L U` (`β_b > 1`). -/
theorem norm_fderiv_sub_highOrderTaylorPoly_le_of_memHolderBall {d : ℕ} {β_b L : ℝ}
    (hβ : 1 < β_b) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hKU : unitCube d ⊆ U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ HolderBall β_b L U)
    {x₀ x : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ unitCube d) (hx : x ∈ unitCube d) :
    ‖fderiv ℝ f x - fderiv ℝ (Optimization.highOrderTaylorPoly f (ellSmooth β_b) x₀) x‖ ≤
      ((d ^ ellSmooth β_b : ℝ) / ((ellSmooth β_b - 1).factorial : ℝ)) * L *
        ‖x - x₀‖ ^ (β_b - 1) := by
  have hfB : MemHolderBall β_b L U f := mem_holderBall_iff.mp hf
  have hL_nn : 0 ≤ L := (holderNorm_nonneg β_b f U).trans hfB.norm_le
  have hℓ : 1 ≤ ellSmooth β_b := one_le_ellSmooth hβ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  change |fderiv ℝ f x u -
    fderiv ℝ (fun y => Optimization.highOrderTaylorPoly f (ellSmooth β_b) x₀ y) x u| ≤ _
  have hcd_x₀ : ContDiffAt ℝ (ellSmooth β_b : ℕ) f x₀ :=
    hfB.contDiffOn.contDiffAt (hU.mem_nhds (hKU hx₀))
  have hf_taylor := Optimization.fderiv_highOrderTaylorPoly_apply hcd_x₀ x u
  rcases eq_or_lt_of_le hℓ with h1 | hgt
  · have hα_eq : alphaSmooth β_b = β_b - 1 := by
      rw [alphaSmooth_def, ← h1]
      simp
    have hfd_eq : fderiv ℝ (fun y => Optimization.highOrderTaylorPoly f (ellSmooth β_b) x₀ y) x u =
        fderiv ℝ f x₀ u := by
      rw [hf_taylor, ← h1, Finset.range_one, Finset.sum_singleton]
      simp [iteratedFDeriv_one_apply]
    rw [hfd_eq, ← ContinuousLinearMap.sub_apply']
    have hnorm_sub : ‖fderiv ℝ f x - fderiv ℝ f x₀‖ ≤
        ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 f x₀‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
      have hv := (iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 f x₀).le_opNorm (fun _ => v)
      simpa [iteratedFDeriv_one_apply] using hv
    have h1_bound : ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 f x₀‖ ≤
        (d ^ ellSmooth β_b : ℝ) * L * ‖x - x₀‖ ^ alphaSmooth β_b := by
      rw [h1]
      exact norm_iteratedFDeriv_sub_le_of_memHolderBall hU hf (hKU hx) (hKU hx₀)
    calc
      |(fderiv ℝ f x - fderiv ℝ f x₀) u|
          ≤ ‖fderiv ℝ f x - fderiv ℝ f x₀‖ * ‖u‖ :=
        (fderiv ℝ f x - fderiv ℝ f x₀).le_opNorm u
      _ ≤ ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 f x₀‖ * ‖u‖ := by
        gcongr
      _ ≤ ((d ^ ellSmooth β_b : ℝ) * L * ‖x - x₀‖ ^ alphaSmooth β_b) * ‖u‖ := by
        gcongr
      _ = ((d ^ ellSmooth β_b : ℝ) / ((ellSmooth β_b - 1).factorial : ℝ)) * L *
            ‖x - x₀‖ ^ (β_b - 1) * ‖u‖ := by
        rw [← h1, hα_eq]
        simp
  · let r : ℕ := ellSmooth β_b - 2
    have hr : ellSmooth β_b - 1 = r + 1 :=
      (Nat.sub_add_cancel (by omega : 1 ≤ ellSmooth β_b - 1)).symm
    have hℓ_eq : ellSmooth β_b = r + 2 := by omega
    let h_u : EuclideanSpace ℝ (Fin d) → ℝ := fun y => fderiv ℝ f y u
    have hf_r2 : ContDiffOn ℝ (r + 2 : ℕ) f U := by
      simpa [hℓ_eq] using hfB.contDiffOn
    have h_u_cd : ContDiffOn ℝ (r + 1 : ℕ) h_u U :=
      (hf_r2.fderiv_of_isOpen hU (by norm_cast)).clm_apply contDiffOn_const
    have hf_deriv_poly :
        fderiv ℝ (fun y => Optimization.highOrderTaylorPoly f (ellSmooth β_b) x₀ y) x u =
          Optimization.highOrderTaylorPoly h_u (r + 1) x₀ x := by
      rw [hf_taylor, hℓ_eq, Optimization.highOrderTaylorPoly_eq_sum_range,
        show r + 1 + 1 = r + 2 from rfl]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < r + 2 := Finset.mem_range.mp hj
      have hf_j1 : ContDiffOn ℝ (j + 1 : ℕ) f U :=
        hf_r2.of_le (by exact_mod_cast Nat.succ_le_of_lt hj_lt)
      have hcomm := iteratedFDeriv_fderiv_apply_of_contDiffOn hU j hf_j1 (hKU hx₀) u
      have hupd : Function.update (fun _ : Fin (j + 1) => x - x₀) 0 u =
          Fin.cons u (fun _ : Fin j => x - x₀) := by
        ext k
        exact Fin.cases (by simp) (fun s => by simp [Fin.succ_ne_zero]) k
      rw [hupd, Optimization.iteratedDirectionalDeriv_def, hcomm, iteratedFDeriv_succ_apply_left]
      simp [one_div]
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x₀ + t • (x - x₀) ∈ unitCube d := by
      intro t ht
      have hconv : (1 - t) • x₀ + t • x ∈ unitCube d :=
        convex_unitCube d hx₀ hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have heq : x₀ + t • (x - x₀) = (1 - t) • x₀ + t • x := by module
      rwa [heq]
    have hcd_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (r + 1 : ℕ) h_u (x₀ + t • (x - x₀)) :=
      fun t ht => h_u_cd.contDiffAt (hU.mem_nhds (hKU (hseg t ht)))
    have htay := map_add_eq_sum_add_integral_iteratedFDeriv (f := h_u) (n := r) (x := x₀)
      (y := x - x₀) hcd_seg
    rw [add_sub_cancel] at htay
    have hpoly : Optimization.highOrderTaylorPoly h_u (r + 1) x₀ x =
        (∑ k ∈ Finset.range (r + 1),
            ((k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k h_u x₀ (fun _ => x - x₀))) +
          ((r + 1).factorial : ℝ)⁻¹ * iteratedFDeriv ℝ (r + 1) h_u x₀ (fun _ => x - x₀) := by
      rw [Optimization.highOrderTaylorPoly_succ, Optimization.highOrderTaylorPoly_eq_sum_range]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_) ?_
      · simp [Optimization.iteratedDirectionalDeriv_def, one_div]
      · simp [Optimization.iteratedDirectionalDeriv_def, one_div]
    have hint_const : ((r.factorial : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
        (1 - t) ^ r • iteratedFDeriv ℝ (r + 1) h_u x₀ (fun _ => x - x₀)) =
        ((r + 1).factorial : ℝ)⁻¹ * iteratedFDeriv ℝ (r + 1) h_u x₀ (fun _ => x - x₀) := by
      rw [intervalIntegral.integral_smul_const, smul_eq_mul, smul_eq_mul, integral_one_sub_pow_eq,
        Nat.factorial_succ]
      push_cast
      field_simp
    have hcont_seg : ContinuousOn (fun t : ℝ => (1 - t) ^ r •
        iteratedFDeriv ℝ (r + 1) h_u (x₀ + t • (x - x₀)) (fun _ => x - x₀)) (Set.Icc 0 1) := by
      have hcd_on : ContinuousOn (iteratedFDeriv ℝ (r + 1) h_u) U :=
        ContinuousOn.continuousOn_iteratedFDeriv h_u_cd hU le_rfl
      have hcomp : ContinuousOn (fun t : ℝ =>
          iteratedFDeriv ℝ (r + 1) h_u (x₀ + t • (x - x₀))) (Set.Icc 0 1) :=
        hcd_on.comp (by fun_prop) fun t ht => hKU (hseg t ht)
      have heval : ContinuousOn (fun t : ℝ =>
          iteratedFDeriv ℝ (r + 1) h_u (x₀ + t • (x - x₀)) (fun _ => x - x₀)) (Set.Icc 0 1) :=
        (ContinuousMultilinearMap.apply ℝ
          (fun _ : Fin (r + 1) => EuclideanSpace ℝ (Fin d)) ℝ
          (fun _ => x - x₀)).continuous.comp_continuousOn hcomp
      exact ((continuous_const.sub continuous_id).pow r).continuousOn.smul heval
    have hdiff : h_u x - Optimization.highOrderTaylorPoly h_u (r + 1) x₀ x =
        (r.factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ r *
          (iteratedFDeriv ℝ (r + 1) h_u (x₀ + t • (x - x₀)) (fun _ => x - x₀) -
            iteratedFDeriv ℝ (r + 1) h_u x₀ (fun _ => x - x₀)) := by
      rw [htay, hpoly, ← hint_const, add_sub_add_left_eq_sub, smul_eq_mul, smul_eq_mul, ← mul_sub,
        ← intervalIntegral.integral_sub (hcont_seg.intervalIntegrable_of_Icc zero_le_one)
          (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      refine congrArg _ (intervalIntegral.integral_congr fun t _ => ?_)
      simp [smul_eq_mul, mul_sub]
    rw [hf_deriv_poly]
    change |h_u x - Optimization.highOrderTaylorPoly h_u (r + 1) x₀ x| ≤ _
    rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hbound : |∫ t in (0 : ℝ)..1, (1 - t) ^ r *
        (iteratedFDeriv ℝ (r + 1) h_u (x₀ + t • (x - x₀)) (fun _ => x - x₀) -
          iteratedFDeriv ℝ (r + 1) h_u x₀ (fun _ => x - x₀))| ≤
        ∫ t in (0 : ℝ)..1,
          (1 - t) ^ r * ((d ^ ellSmooth β_b : ℝ) * L * ‖x - x₀‖ ^ (β_b - 1) * ‖u‖) := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Filter.Eventually.of_forall fun t ht => ?_)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) r)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.mpr ht.2) r)
      have hcomm_y := iteratedFDeriv_fderiv_apply_of_contDiffOn hU (r + 1) hf_r2
        (hKU (hseg t (Ioc_subset_Icc_self ht))) u
      have hcomm_0 := iteratedFDeriv_fderiv_apply_of_contDiffOn hU (r + 1) hf_r2 (hKU hx₀) u
      have hev_diff : iteratedFDeriv ℝ (r + 1) h_u (x₀ + t • (x - x₀)) (fun _ => x - x₀) -
          iteratedFDeriv ℝ (r + 1) h_u x₀ (fun _ => x - x₀) =
          (iteratedFDeriv ℝ (r + 2) f (x₀ + t • (x - x₀)) - iteratedFDeriv ℝ (r + 2) f x₀)
            (Fin.cons u (fun _ : Fin (r + 1) => x - x₀)) := by
        rw [hcomm_y, hcomm_0]
        simp [iteratedFDeriv_succ_apply_left]
      rw [hev_diff]
      have hD_le : ‖iteratedFDeriv ℝ (r + 2) f (x₀ + t • (x - x₀)) -
          iteratedFDeriv ℝ (r + 2) f x₀‖ ≤
          (d ^ ellSmooth β_b : ℝ) * L * ‖t • (x - x₀)‖ ^ alphaSmooth β_b := by
        have hsub := norm_iteratedFDeriv_sub_le_of_memHolderBall hU hf
          (hKU (hseg t (Ioc_subset_Icc_self ht))) (hKU hx₀)
        rw [add_sub_cancel_left] at hsub
        rw [← hℓ_eq]
        exact hsub
      have hnorm_t : ‖t • (x - x₀)‖ ^ alphaSmooth β_b ≤ ‖x - x₀‖ ^ alphaSmooth β_b := by
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ (alphaSmooth_pos (by linarith)).le
        rw [norm_smul, Real.norm_of_nonneg ht.1.le]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      have hprod : ∏ k : Fin (r + 2), ‖(Fin.cons u (fun _ : Fin (r + 1) => x - x₀) :
          Fin (r + 2) → EuclideanSpace ℝ (Fin d)) k‖ = ‖u‖ * ‖x - x₀‖ ^ (r + 1) := by
        rw [Fin.prod_univ_succ]
        simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc
        |(iteratedFDeriv ℝ (r + 2) f (x₀ + t • (x - x₀)) - iteratedFDeriv ℝ (r + 2) f x₀)
            (Fin.cons u (fun _ => x - x₀))|
            ≤ ‖iteratedFDeriv ℝ (r + 2) f (x₀ + t • (x - x₀)) -
                iteratedFDeriv ℝ (r + 2) f x₀‖ *
              (‖u‖ * ‖x - x₀‖ ^ (r + 1)) := by
          simpa [Real.norm_eq_abs, hprod] using
            (iteratedFDeriv ℝ (r + 2) f (x₀ + t • (x - x₀)) -
                iteratedFDeriv ℝ (r + 2) f x₀).le_opNorm
              (Fin.cons u (fun _ : Fin (r + 1) => x - x₀))
        _ ≤ ((d ^ ellSmooth β_b : ℝ) * L * ‖x - x₀‖ ^ alphaSmooth β_b) *
              (‖u‖ * ‖x - x₀‖ ^ (r + 1)) := by
          have hD_le' : ‖iteratedFDeriv ℝ (r + 2) f (x₀ + t • (x - x₀)) -
              iteratedFDeriv ℝ (r + 2) f x₀‖ ≤
              (d ^ ellSmooth β_b : ℝ) * L * ‖x - x₀‖ ^ alphaSmooth β_b :=
            hD_le.trans (by gcongr)
          gcongr
        _ = (d ^ ellSmooth β_b : ℝ) * L *
              (‖x - x₀‖ ^ (ellSmooth β_b - 1) * ‖x - x₀‖ ^ alphaSmooth β_b) * ‖u‖ := by
          rw [hr]; ring
        _ = (d ^ ellSmooth β_b : ℝ) * L * ‖x - x₀‖ ^ (β_b - 1) * ‖u‖ := by
          rw [rpow_ell_pred_add_alpha hβ (norm_nonneg _)]
    have hRHS : ∫ t in (0 : ℝ)..1,
        (1 - t) ^ r * ((d ^ ellSmooth β_b : ℝ) * L * ‖x - x₀‖ ^ (β_b - 1) * ‖u‖) =
        ((d ^ ellSmooth β_b : ℝ) * L * ‖x - x₀‖ ^ (β_b - 1) * ‖u‖) * ((r : ℝ) + 1)⁻¹ := by
      rw [intervalIntegral.integral_mul_const, integral_one_sub_pow_eq, one_div, mul_comm]
    refine (mul_le_mul_of_nonneg_left (hbound.trans_eq hRHS)
      (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
    rw [hr, Nat.factorial_succ]
    push_cast
    field_simp

/-- The pullback of `highOrderTaylorPoly f ℓ z` under a diagonal affine cell map belongs to
`polyDegLeSubmodule d ℓ` (`m.tex:1175`). -/
theorem cellTaylorPoly_mem_polyDegLeSubmodule {d ℓ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z b : EuclideanSpace ℝ (Fin d)) (a : Fin d → ℝ) :
    (fun u : EuclideanSpace ℝ (Fin d) =>
      Optimization.highOrderTaylorPoly f ℓ z (b + WithLp.toLp 2 (fun j => a j * u j))) ∈
        polyDegLeSubmodule d ℓ := by
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun u => b + WithLp.toLp 2 (fun j => a j * u j)
  have hterm : ∀ i ≤ ℓ,
      (fun u => Optimization.iteratedDirectionalDeriv f i z (φ u - z)) ∈
        polyDegLeSubmodule d ℓ := by
    intro i hi
    have hvec : ∀ u, (fun _ : Fin i => φ u - z) = fun _ : Fin i =>
        ∑ j : Fin d, (a j * u j + (b j - z j)) • EuclideanSpace.single j (1 : ℝ) := by
      intro u; ext k j
      simp [φ, PiLp.add_apply, PiLp.sub_apply, Finset.sum_apply, Pi.single_apply]
      ring
    have hexp : (fun u => Optimization.iteratedDirectionalDeriv f i z (φ u - z)) =
        ∑ r : Fin i → Fin d, fun u =>
          iteratedFDeriv ℝ i f z (fun k => EuclideanSpace.single (r k) (1 : ℝ)) *
            ∏ k : Fin i, (a (r k) * u (r k) + (b (r k) - z (r k))) := by
      ext u
      rw [Finset.sum_apply, Optimization.iteratedDirectionalDeriv_def, hvec u]
      change (iteratedFDeriv ℝ i f z).toMultilinearMap _ = _
      rw [(iteratedFDeriv ℝ i f z).toMultilinearMap.map_sum_finset, Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [(iteratedFDeriv ℝ i f z).toMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]
      rfl
    rw [hexp]
    refine Submodule.sum_mem _ fun r _ => ?_
    have hprod : ∀ m : ℕ, ∀ g : Fin m → Fin d,
        (fun u : EuclideanSpace ℝ (Fin d) =>
          ∏ k : Fin m, (a (g k) * u (g k) + (b (g k) - z (g k)))) ∈
          polyDegLeSubmodule d m := by
      intro m
      induction m with
      | zero =>
        intro g
        simpa using const_mem_polyDegLeSubmodule d 0 1
      | succ m ihm =>
        intro g
        have heq : (fun u : EuclideanSpace ℝ (Fin d) =>
            ∏ k : Fin (m + 1), (a (g k) * u (g k) + (b (g k) - z (g k)))) =
            fun u =>
              (∏ k : Fin m, (a (g k.castSucc) * u (g k.castSucc) +
                (b (g k.castSucc) - z (g k.castSucc)))) *
                (a (g (Fin.last m)) * u (g (Fin.last m)) +
                  (b (g (Fin.last m)) - z (g (Fin.last m)))) := by
          ext u; exact Fin.prod_univ_castSucc _
        rw [heq]
        exact mul_mem_polyDegLeSubmodule (ihm fun k => g k.castSucc)
          (affine_coord_mem_polyDegLeSubmodule (g (Fin.last m)) _ _)
    have hmon := polyDegLeSubmodule_mono hi (hprod i r)
    let gr : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun u => ∏ k : Fin i, (a (r k) * u (r k) + (b (r k) - z (r k)))
    have hmon' : gr ∈ polyDegLeSubmodule d ℓ := hmon
    change (fun u => iteratedFDeriv ℝ i f z
      (fun k => EuclideanSpace.single (r k) (1 : ℝ)) * gr u) ∈ polyDegLeSubmodule d ℓ
    rw [show (fun u => iteratedFDeriv ℝ i f z
        (fun k => EuclideanSpace.single (r k) (1 : ℝ)) * gr u) =
        (iteratedFDeriv ℝ i f z (fun k => EuclideanSpace.single (r k) (1 : ℝ))) • gr by
      ext u; simp [smul_eq_mul]]
    exact Submodule.smul_mem _ _ hmon'
  rw [show (fun u => Optimization.highOrderTaylorPoly f ℓ z (φ u)) =
      (fun _ => f z) + ∑ i ∈ Finset.Icc 1 ℓ,
        fun u => (1 / (i.factorial : ℝ)) *
          Optimization.iteratedDirectionalDeriv f i z (φ u - z) by
    ext u
    simp [Optimization.highOrderTaylorPoly_def, Finset.sum_apply]]
  refine Submodule.add_mem _ (const_mem_polyDegLeSubmodule d ℓ (f z)) ?_
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi_le : i ≤ ℓ := (Finset.mem_Icc.mp hi).2
  rw [show (fun u => (1 / (i.factorial : ℝ)) *
      Optimization.iteratedDirectionalDeriv f i z (φ u - z)) =
      (1 / (i.factorial : ℝ)) •
        (fun u => Optimization.iteratedDirectionalDeriv f i z (φ u - z)) by
    ext u; simp [smul_eq_mul]]
  exact Submodule.smul_mem _ _ (hterm i hi_le)

/-- Uniform Taylor remainder and normalized-coordinate Lipschitz bounds on any bounded-aspect cell
(`eq:appendix-taylor-remainder`, `m.tex:1169--1172`). -/
theorem cell_taylor_remainder_bounds {d : ℕ} {β_b L κ : ℝ} (hβ : 1 < β_b) (hL : 0 ≤ L)
    (hκ : 0 < κ) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hKU : unitCube d ⊆ U) :
    ∃ C > 0, ∀ (H : ℝ), 0 ≤ H → ∀ (b : EuclideanSpace ℝ (Fin d)) (a : Fin d → ℝ),
      (∀ j : Fin d, 0 ≤ a j ∧ a j ≤ κ * H) →
      (∀ u ∈ unitCube d, b + WithLp.toLp 2 (fun j => a j * u j) ∈ unitCube d) →
      ∀ f ∈ HolderBall β_b L U,
        let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
          fun u => b + WithLp.toLp 2 (fun j => a j * u j)
        let xQ := φ (WithLp.toLp 2 (fun _ => (1 / 2 : ℝ)))
        let TQ : EuclideanSpace ℝ (Fin d) → ℝ :=
          fun u => Optimization.highOrderTaylorPoly f (ellSmooth β_b) xQ (φ u)
        let rQ : EuclideanSpace ℝ (Fin d) → ℝ := fun u => f (φ u) - TQ u
        TQ ∈ polyDegLeSubmodule d (ellSmooth β_b) ∧
        (∀ u ∈ unitCube d, |rQ u| ≤ C * H ^ β_b) ∧
        (∀ u ∈ unitCube d, ∀ v ∈ unitCube d, |rQ u - rQ v| ≤ C * H ^ β_b * ‖u - v‖) := by
  let ℓ := ellSmooth β_b
  let C₁ : ℝ := (d ^ ℓ : ℝ) / (ℓ.factorial : ℝ)
  let C₂ : ℝ := (d ^ ℓ : ℝ) / ((ℓ - 1).factorial : ℝ)
  let R : ℝ := κ * Real.sqrt d + 1
  have hR_pos : 0 < R := by positivity
  let C : ℝ := max (C₁ * L * R ^ β_b) (C₂ * L * R ^ (β_b - 1) * κ) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun H hH b a ha_bound hcube f hf => ?_⟩
  have hfB : MemHolderBall β_b L U f := mem_holderBall_iff.mp hf
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun u => b + WithLp.toLp 2 (fun j => a j * u j)
  let uCenter : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ => (1 / 2 : ℝ))
  have huCenter : uCenter ∈ unitCube d := by
    rw [mem_unitCube_iff]
    intro j
    norm_num [uCenter]
  let xQ := φ uCenter
  have hxQ : xQ ∈ unitCube d := hcube uCenter huCenter
  let TQ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u => Optimization.highOrderTaylorPoly f ℓ xQ (φ u)
  let rQ : EuclideanSpace ℝ (Fin d) → ℝ := fun u => f (φ u) - TQ u
  have hφ_lip : ∀ u v : EuclideanSpace ℝ (Fin d), ‖φ u - φ v‖ ≤ κ * H * ‖u - v‖ := by
    intro u v
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    have hsq : ∑ j : Fin d, ‖(φ u - φ v) j‖ ^ 2 ≤
        (κ * H) ^ 2 * ∑ j : Fin d, ‖(u - v) j‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hj : (φ u - φ v) j = a j * (u j - v j) := by
        simp [φ, PiLp.sub_apply]
        ring
      rw [hj, Real.norm_eq_abs, abs_mul, mul_pow, Real.norm_eq_abs, sq_abs, sq_abs]
      have ha_sq : a j ^ 2 ≤ (κ * H) ^ 2 := by nlinarith [ha_bound j]
      have hdiff_nn : 0 ≤ (u j - v j) ^ 2 := sq_nonneg _
      calc
        a j ^ 2 * (u j - v j) ^ 2 ≤ (κ * H) ^ 2 * (u j - v j) ^ 2 :=
          mul_le_mul_of_nonneg_right ha_sq hdiff_nn
        _ = (κ * H) ^ 2 * |(u - v) j| ^ 2 := by
          rw [sq_abs, PiLp.sub_apply]
    calc
      Real.sqrt (∑ j : Fin d, ‖(φ u - φ v) j‖ ^ 2)
          ≤ Real.sqrt ((κ * H) ^ 2 * ∑ j : Fin d, ‖(u - v) j‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = κ * H * Real.sqrt (∑ j : Fin d, ‖(u - v) j‖ ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hκ.le hH)]
  have hφ_center : ∀ u ∈ unitCube d, ‖φ u - xQ‖ ≤ R * H := by
    intro u hu
    calc
      ‖φ u - xQ‖ ≤ κ * H * ‖u - uCenter‖ := hφ_lip u uCenter
      _ ≤ κ * H * Real.sqrt d := by
          gcongr
          exact norm_sub_le_sqrt_of_mem_unitCube hu huCenter
      _ = (κ * Real.sqrt d) * H := by ring
      _ ≤ R * H := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hH
  refine ⟨cellTaylorPoly_mem_polyDegLeSubmodule f xQ b a, fun u hu => ?_, fun u hu v hv => ?_⟩
  · have hval := abs_sub_highOrderTaylorPoly_le_of_memHolderBall hβ hU hKU hf hxQ (hcube u hu)
    have hpow : ‖φ u - xQ‖ ^ β_b ≤ (R * H) ^ β_b :=
      Real.rpow_le_rpow (norm_nonneg _) (hφ_center u hu) (by linarith)
    rw [Real.mul_rpow hR_pos.le hH] at hpow
    calc
      |rQ u| ≤ C₁ * L * ‖φ u - xQ‖ ^ β_b := hval
      _ ≤ C₁ * L * (R ^ β_b * H ^ β_b) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (C₁ * L * R ^ β_b) * H ^ β_b := by ring
      _ ≤ C * H ^ β_b := by
          gcongr
          exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  · by_cases hH0 : H = 0
    · subst hH0
      have ha0 : ∀ j : Fin d, a j = 0 := fun j =>
        le_antisymm (by linarith [ha_bound j]) (ha_bound j).1
      simp only [ha0, zero_mul, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg le_rfl _)) (norm_nonneg _)
    · have hH_pos : 0 < H := lt_of_le_of_ne hH (Ne.symm hH0)
      let g : EuclideanSpace ℝ (Fin d) → ℝ :=
        fun z => f z - Optimization.highOrderTaylorPoly f ℓ xQ z
      have hseg_img : ∀ z ∈ segment ℝ (φ u) (φ v),
          ∃ w ∈ unitCube d, φ w = z := by
        rintro z ⟨s, t, hs0, ht0, hst, rfl⟩
        refine ⟨s • u + t • v, convex_unitCube d hu hv hs0 ht0 hst, ?_⟩
        ext j
        have hsum : s + t = 1 := hst
        simp only [φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc
          b j + a j * (s * u j + t * v j)
              = (s + t) * b j + a j * (s * u j + t * v j) := by rw [hsum, one_mul]
          _ = s * (b j + a j * u j) + t * (b j + a j * v j) := by ring
      have hg_diff : ∀ z ∈ segment ℝ (φ u) (φ v), DifferentiableAt ℝ g z := by
        intro z hz_seg
        obtain ⟨w, hw, rfl⟩ := hseg_img z hz_seg
        have hz : φ w ∈ unitCube d := hcube w hw
        have hf_at : ContDiffAt ℝ (ℓ : ℕ) f (φ w) :=
          hfB.contDiffOn.contDiffAt (hU.mem_nhds (hKU hz))
        have ht_at : DifferentiableAt ℝ (Optimization.highOrderTaylorPoly f ℓ xQ) (φ w) :=
          (Optimization.hasFDerivAt_highOrderTaylorPoly
            (hfB.contDiffOn.contDiffAt (hU.mem_nhds (hKU hxQ))) (φ w)).differentiableAt
        exact (hf_at.differentiableAt (by exact_mod_cast Nat.ne_of_gt (one_le_ellSmooth hβ))).sub
          ht_at
      have hg_bound : ∀ z ∈ segment ℝ (φ u) (φ v),
          ‖fderiv ℝ g z‖ ≤ C₂ * L * R ^ (β_b - 1) * H ^ (β_b - 1) := by
        intro z hz_seg
        obtain ⟨w, hw, rfl⟩ := hseg_img z hz_seg
        have hz : φ w ∈ unitCube d := hcube w hw
        have hf_at : ContDiffAt ℝ (ℓ : ℕ) f (φ w) :=
          hfB.contDiffOn.contDiffAt (hU.mem_nhds (hKU hz))
        have hf_d : DifferentiableAt ℝ f (φ w) :=
          hf_at.differentiableAt (by exact_mod_cast Nat.ne_of_gt (one_le_ellSmooth hβ))
        have ht_d : DifferentiableAt ℝ (Optimization.highOrderTaylorPoly f ℓ xQ) (φ w) :=
          (Optimization.hasFDerivAt_highOrderTaylorPoly
            (hfB.contDiffOn.contDiffAt (hU.mem_nhds (hKU hxQ))) (φ w)).differentiableAt
        rw [show fderiv ℝ g (φ w) =
            fderiv ℝ f (φ w) - fderiv ℝ (Optimization.highOrderTaylorPoly f ℓ xQ) (φ w)
          from (hf_d.hasFDerivAt.sub ht_d.hasFDerivAt).fderiv]
        have hgr := norm_fderiv_sub_highOrderTaylorPoly_le_of_memHolderBall hβ hU hKU hf hxQ hz
        have hnz : ‖φ w - xQ‖ ≤ R * H := hφ_center w hw
        have hpow_nz : ‖φ w - xQ‖ ^ (β_b - 1) ≤ (R * H) ^ (β_b - 1) :=
          Real.rpow_le_rpow (norm_nonneg _) hnz (by linarith)
        rw [Real.mul_rpow hR_pos.le hH] at hpow_nz
        calc
          ‖fderiv ℝ f (φ w) - fderiv ℝ (Optimization.highOrderTaylorPoly f ℓ xQ) (φ w)‖
              ≤ C₂ * L * ‖φ w - xQ‖ ^ (β_b - 1) := hgr
          _ ≤ C₂ * L * (R ^ (β_b - 1) * H ^ (β_b - 1)) :=
              mul_le_mul_of_nonneg_left hpow_nz (by positivity)
          _ = C₂ * L * R ^ (β_b - 1) * H ^ (β_b - 1) := by ring
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
        (C := C₂ * L * R ^ (β_b - 1) * H ^ (β_b - 1)) hg_diff hg_bound
        (convex_segment (φ u) (φ v)) (right_mem_segment ℝ (φ u) (φ v))
        (left_mem_segment ℝ (φ u) (φ v))
      rw [Real.norm_eq_abs] at hmv
      have hH_pow : H ^ (β_b - 1) * H = H ^ β_b := by
        calc
          H ^ (β_b - 1) * H = H ^ (β_b - 1) * H ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = H ^ ((β_b - 1) + 1) := (Real.rpow_add hH_pos _ _).symm
          _ = H ^ β_b := by ring_nf
      calc
        |rQ u - rQ v| = |g (φ u) - g (φ v)| := rfl
        _ ≤ C₂ * L * R ^ (β_b - 1) * H ^ (β_b - 1) * ‖φ u - φ v‖ := hmv
        _ ≤ C₂ * L * R ^ (β_b - 1) * H ^ (β_b - 1) * (κ * H * ‖u - v‖) := by
            gcongr
            exact hφ_lip u v
        _ = (C₂ * L * R ^ (β_b - 1) * κ) * (H ^ (β_b - 1) * H) * ‖u - v‖ := by ring
        _ = (C₂ * L * R ^ (β_b - 1) * κ) * H ^ β_b * ‖u - v‖ := by rw [hH_pow]
        _ ≤ C * H ^ β_b * ‖u - v‖ := by
            gcongr
            exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)

end Papers.arxiv_2609_08783

