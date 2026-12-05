module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pezzella Mario, "Stable Positive Integral
   Deferred Correction Methods for Positive Dynamical Systems", arXiv:2606.29523,
   https://arxiv.org/abs/2606.29523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29523.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Quantitative `(1 + C * h)` Lipschitz Stability of SPIDeC Operators

This module establishes the explicit Euclidean-norm `(1 + O(h))` Lipschitz bounds used in the
convergence proof of Section 4 (`\label{lem:component-wise_lipschitz}`, `Preprint.tex:703,713`) of
`arXiv:2606.29523v1` under standard Lean axioms:

1. **Predictor stability (`exists_lipschitz_one_add_spidecPredictor`)**:
   `‖spidecPredictor f τ h x m - spidecPredictor f τ h y m‖ ≤ (1 + C * h) * ‖x - y‖`.
2. **Sweep stability (`exists_lipschitz_one_add_spidecSweepStep`)**:
   `‖spidecSweepStep f τ h x X m - spidecSweepStep f τ h y Y m‖ ≤`
   `(1 + K₁ * h) * ‖x - y‖ + K₂ * h * E`.
3. **Finite-sweep stage and step stability (`exists_lipschitz_one_add_spidecStage`,
   `exists_lipschitz_one_add_spidecStep`)**: inductive `(1 + C_k * h)` Lipschitz bounds whenever
   intermediate stages stay inside a compact set `K ⊆ strictPosOrthant N`.

## Main declarations

* `Papers.arxiv_2606_29523.exists_lipschitz_one_add_spidecPredictor`
* `Papers.arxiv_2606_29523.exists_lipschitz_one_add_spidecSweepStep`
* `Papers.arxiv_2606_29523.exists_lipschitz_one_add_spidecStage`
* `Papers.arxiv_2606_29523.exists_lipschitz_one_add_spidecStep`

## Source correspondence

* `Preprint.tex` (`arXiv:2606.29523v1`), Section 4:
  - `\label{lem:component-wise_lipschitz}`, `\label{eq:Psi_lem}` (`1 + O(h)` constants):
    `exists_lipschitz_one_add_spidecPredictor`, `exists_lipschitz_one_add_spidecSweepStep`,
    `exists_lipschitz_one_add_spidecStage`, `exists_lipschitz_one_add_spidecStep`.

## Formalization Notes

None in this module (the un-weighted iteration in `Preprint.tex:765-775` is bypassed directly via
`exists_lipschitz_one_add_spidecStep` in `Papers.arxiv_2606_29523.Convergence`).
-/

public section

namespace Papers.arxiv_2606_29523

open Finset Filter Set
open scoped NNReal Topology

private lemma abs_exp_sub_exp_le {a b B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) :
    |Real.exp a - Real.exp b| ≤ Real.exp B * |a - b| := by
  have ha' : a ∈ Set.Icc (-B) B := abs_le.mp ha
  have hb' : b ∈ Set.Icc (-B) B := abs_le.mp hb
  have hderiv : ∀ z ∈ Set.Icc (-B) B, ‖deriv Real.exp z‖ ≤ Real.exp B := fun z hz ↦ by
    rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)]
    exact Real.exp_le_exp.mpr hz.2
  simpa [Real.norm_eq_abs, abs_sub_comm] using
    (convex_Icc (-B) B).norm_image_sub_le_of_norm_deriv_le
      (fun _ _ ↦ Real.differentiableAt_exp) hderiv hb' ha'

private lemma exp_le_one_add_mul {z B : ℝ} (hz0 : 0 ≤ z) (hzB : z ≤ B) :
    Real.exp z ≤ 1 + Real.exp B * z := by
  have hB : 0 ≤ B := hz0.trans hzB
  have h := abs_exp_sub_exp_le (a := z) (b := 0) (B := B)
    (by rw [abs_of_nonneg hz0]; exact hzB) (by rw [abs_zero]; exact hB)
  rw [Real.exp_zero, sub_zero, abs_of_nonneg hz0] at h
  linarith [le_abs_self (Real.exp z - 1)]

private lemma norm_toLp_mul_le {N : ℕ} (c : Fin N → ℝ) (w : EuclideanSpace ℝ (Fin N))
    {K : ℝ} (hK : 0 ≤ K) (hc : ∀ i : Fin N, |c i| ≤ K) :
    ‖(WithLp.toLp 2 fun i ↦ c i * w i : EuclideanSpace ℝ (Fin N))‖ ≤ K * ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq hK,
    ← Real.sqrt_mul (sq_nonneg K), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  simp only [Real.norm_eq_abs, sq_abs]
  have h1 : |c i * w i| ≤ K * |w i| := by
    rw [abs_mul]
    exact mul_le_mul (hc i) le_rfl (abs_nonneg _) hK
  have h2 := mul_self_le_mul_self (abs_nonneg _) h1
  nlinarith [sq_abs (c i * w i), sq_abs (w i)]

private lemma norm_le_sqrt_card_mul_of_forall_abs_le {N : ℕ}
    {v : EuclideanSpace ℝ (Fin N)} {A : ℝ} (hA : 0 ≤ A)
    (hv : ∀ i : Fin N, |v i| ≤ A) :
    ‖v‖ ≤ Real.sqrt N * A := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hA, ← Real.sqrt_mul (Nat.cast_nonneg N)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin N, ‖v.ofLp i‖ ^ 2
      = ∑ i : Fin N, |v i| ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Real.norm_eq_abs]
    _ ≤ ∑ _i : Fin N, A ^ 2 := Finset.sum_le_sum fun i _ ↦
        sq_le_sq' (by linarith [abs_nonneg (v i), hv i]) (hv i)
    _ = (N : ℝ) * A ^ 2 := by simp

private lemma quadRowNorm_nonneg {M : ℕ} (τ : Fin (M + 1) → ℝ) : 0 ≤ quadRowNorm τ := by
  rw [quadRowNorm_def]
  exact (ButcherTableau.collocation τ).rowSumNorm_nonneg

private lemma exists_compact_coord_abs_bound {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsCompact K) :
    ∃ R ≥ 0, ∀ z ∈ K, ∀ i : Fin N, |z i| ≤ R := by
  have hbi : ∀ i : Fin N, ∃ R_i : ℝ, ∀ z ∈ K, |z i| ≤ R_i := fun i ↦ by
    have hi : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) ↦ z i) K :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).continuousOn
    simpa only [Real.norm_eq_abs] using hK.exists_bound_of_continuousOn hi
  choose R_i hR_i using hbi
  refine ⟨∑ i : Fin N, max (R_i i) 0, Finset.sum_nonneg fun _ _ ↦ le_max_right _ _,
    fun z hz i ↦ ?_⟩
  exact (hR_i i z hz).trans ((le_max_left (R_i i) 0).trans
    (Finset.single_le_sum (fun j _ ↦ le_max_right (R_i j) 0) (Finset.mem_univ i)))

private lemma exists_compact_growthRate_bounds {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K)
    (hK_sub : K ⊆ strictPosOrthant N) (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    ∃ R ≥ 0, ∃ Φ ≥ 0, ∃ L : ℝ≥0,
      (∀ z ∈ K, ∀ i : Fin N, |z i| ≤ R) ∧
      (∀ z ∈ K, ∀ i : Fin N, |growthRate f z i| ≤ Φ) ∧
      (∀ i : Fin N, LipschitzOnWith L (fun z ↦ growthRate f z i) K) := by
  obtain ⟨R, hR_nonneg, hR_bd⟩ := exists_compact_coord_abs_bound hK
  have hgr_cd : ∀ i : Fin N, ∀ x ∈ K, ContDiffAt ℝ 1 (fun z ↦ growthRate f z i) x := by
    intro i x hx
    have hfi : ContDiffAt ℝ 1 (fun z ↦ f z i) x :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff.contDiffAt.comp x
        (hf x hx)
    have hzi : ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin N) ↦ z i) x :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff.contDiffAt
    have hne : x i ≠ 0 := (mem_strictPosOrthant_iff.mp (hK_sub hx) i).ne'
    simpa only [growthRate_apply] using hfi.fun_div hzi hne
  have hΦ_i : ∀ i : Fin N, ∃ B_i : ℝ, ∀ z ∈ K, |growthRate f z i| ≤ B_i := fun i ↦ by
    have hcont : ContinuousOn (fun z ↦ growthRate f z i) K := fun x hx ↦
      (hgr_cd i x hx).continuousAt.continuousWithinAt
    simpa only [Real.norm_eq_abs] using hK.exists_bound_of_continuousOn hcont
  choose B_i hB_i using hΦ_i
  have hL_i : ∀ i : Fin N, ∃ L_i : ℝ≥0,
      LipschitzOnWith L_i (fun z ↦ growthRate f z i) K := fun i ↦ by
    have hloc : LocallyLipschitzOn K (fun z ↦ growthRate f z i) := fun x hx ↦ by
      rcases (hgr_cd i x hx).exists_lipschitzOnWith with ⟨L, t, ht, hKt⟩
      exact ⟨L, K ∩ t, inter_mem_nhdsWithin K ht, hKt.mono Set.inter_subset_right⟩
    exact hloc.exists_lipschitzOnWith_of_compact hK
  choose L_i hL_i using hL_i
  refine ⟨R, hR_nonneg, ∑ i : Fin N, max (B_i i) 0,
    Finset.sum_nonneg fun _ _ ↦ le_max_right _ _, Finset.univ.sup L_i, hR_bd,
    fun z hz i ↦ (hB_i i z hz).trans ((le_max_left (B_i i) 0).trans
      (Finset.single_le_sum (fun j _ ↦ le_max_right (B_i j) 0) (Finset.mem_univ i))),
    fun i ↦ (hL_i i).weaken (Finset.le_sup (Finset.mem_univ i))⟩

private lemma norm_spidecPredictor_sub_le_of_bounds {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin N))} {R Φ h₀ h : ℝ} {L : ℝ≥0}
    (hτ : IsSPIDeCNodes τ) (hR : 0 ≤ R) (hΦ : 0 ≤ Φ) (hh0 : 0 ≤ h) (hh1 : h ≤ h₀)
    (hR_bd : ∀ z ∈ K, ∀ i : Fin N, |z i| ≤ R)
    (hΦ_bd : ∀ z ∈ K, ∀ i : Fin N, |growthRate f z i| ≤ Φ)
    (hLip : ∀ i : Fin N, LipschitzOnWith L (fun z ↦ growthRate f z i) K)
    {x y : EuclideanSpace ℝ (Fin N)} (hx : x ∈ K) (hy : y ∈ K) (m : Fin (M + 1)) :
    ‖spidecPredictor f τ h x m - spidecPredictor f τ h y m‖ ≤
      (1 + (Real.exp (h₀ * Φ) * Φ + Real.sqrt N * R * Real.exp (h₀ * Φ) * (L : ℝ)) * h) *
        ‖x - y‖ := by
  have hh₀_nonneg : 0 ≤ h₀ := hh0.trans hh1
  have hτm : |τ m| ≤ 1 := abs_le.mpr ⟨by linarith [(hτ.mem_Icc m).1], (hτ.mem_Icc m).2⟩
  let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2
    fun i ↦ Real.exp (h * τ m * growthRate f x i) * (x - y) i
  let v : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2
    fun i ↦ y i * (Real.exp (h * τ m * growthRate f x i) -
      Real.exp (h * τ m * growthRate f y i))
  have hsplit : spidecPredictor f τ h x m - spidecPredictor f τ h y m = u + v := by
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, spidecPredictor_apply, u, v]
    ring
  have hexp_bd : ∀ z ∈ K, ∀ i : Fin N, |h * τ m * growthRate f z i| ≤ h₀ * Φ := fun z hz i ↦ by
    rw [abs_mul, abs_mul, abs_of_nonneg hh0]
    calc h * |τ m| * |growthRate f z i|
        ≤ h₀ * 1 * Φ := mul_le_mul (mul_le_mul hh1 hτm (abs_nonneg _) hh₀_nonneg)
          (hΦ_bd z hz i) (abs_nonneg _) (by positivity)
      _ = h₀ * Φ := by ring
  have hu_coeff : ∀ i : Fin N,
      |Real.exp (h * τ m * growthRate f x i)| ≤ 1 + Real.exp (h₀ * Φ) * Φ * h := fun i ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (h * τ m * growthRate f x i) ≤ Real.exp (h * Φ) := by
      refine Real.exp_le_exp.mpr ?_
      calc h * τ m * growthRate f x i
          ≤ |h * τ m * growthRate f x i| := le_abs_self _
        _ = h * |τ m| * |growthRate f x i| := by rw [abs_mul, abs_mul, abs_of_nonneg hh0]
        _ ≤ h * 1 * Φ := mul_le_mul (mul_le_mul_of_nonneg_left hτm hh0) (hΦ_bd x hx i)
            (abs_nonneg _) (by positivity)
        _ = h * Φ := by ring
    calc Real.exp (h * τ m * growthRate f x i)
        ≤ Real.exp (h * Φ) := hexp_le
      _ ≤ 1 + Real.exp (h₀ * Φ) * (h * Φ) :=
          exp_le_one_add_mul (mul_nonneg hh0 hΦ) (mul_le_mul_of_nonneg_right hh1 hΦ)
      _ = 1 + Real.exp (h₀ * Φ) * Φ * h := by ring
  have hu_norm : ‖u‖ ≤ (1 + Real.exp (h₀ * Φ) * Φ * h) * ‖x - y‖ :=
    norm_toLp_mul_le _ (x - y) (by positivity) hu_coeff
  have hv_comp : ∀ i : Fin N,
      |v i| ≤ R * Real.exp (h₀ * Φ) * (L : ℝ) * h * ‖x - y‖ := fun i ↦ by
    have hexp_sub := abs_exp_sub_exp_le (hexp_bd x hx i) (hexp_bd y hy i)
    have hdiff_arg :
        |h * τ m * growthRate f x i - h * τ m * growthRate f y i| ≤
          h * (L : ℝ) * ‖x - y‖ := by
      rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg hh0]
      have hLip_i := (hLip i).dist_le_mul x hx y hy
      rw [Real.dist_eq, dist_eq_norm] at hLip_i
      calc h * |τ m| * |growthRate f x i - growthRate f y i|
          ≤ h * 1 * ((L : ℝ) * ‖x - y‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hτm hh0) hLip_i (abs_nonneg _) (by positivity)
        _ = h * (L : ℝ) * ‖x - y‖ := by ring
    dsimp only [v]
    rw [abs_mul]
    calc |y i| * |Real.exp (h * τ m * growthRate f x i) -
            Real.exp (h * τ m * growthRate f y i)|
        ≤ R * (Real.exp (h₀ * Φ) * (h * (L : ℝ) * ‖x - y‖)) :=
          mul_le_mul (hR_bd y hy i) (hexp_sub.trans
            (mul_le_mul_of_nonneg_left hdiff_arg (Real.exp_pos _).le)) (abs_nonneg _) hR
      _ = R * Real.exp (h₀ * Φ) * (L : ℝ) * h * ‖x - y‖ := by ring
  have hv_norm : ‖v‖ ≤ Real.sqrt N * (R * Real.exp (h₀ * Φ) * (L : ℝ) * h * ‖x - y‖) :=
    norm_le_sqrt_card_mul_of_forall_abs_le (by positivity) hv_comp
  rw [hsplit]
  calc ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
    _ ≤ (1 + Real.exp (h₀ * Φ) * Φ * h) * ‖x - y‖ +
          Real.sqrt N * (R * Real.exp (h₀ * Φ) * (L : ℝ) * h * ‖x - y‖) :=
        add_le_add hu_norm hv_norm
    _ = (1 + (Real.exp (h₀ * Φ) * Φ + Real.sqrt N * R * Real.exp (h₀ * Φ) * (L : ℝ)) * h) *
          ‖x - y‖ := by ring

private lemma norm_spidecSweepStep_sub_le_of_bounds {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin N))} {R Φ h₀ h : ℝ} {L : ℝ≥0}
    (hR : 0 ≤ R) (hΦ : 0 ≤ Φ) (hh0 : 0 ≤ h) (hh1 : h ≤ h₀)
    (hR_bd : ∀ z ∈ K, ∀ i : Fin N, |z i| ≤ R)
    (hΦ_bd : ∀ z ∈ K, ∀ i : Fin N, |growthRate f z i| ≤ Φ)
    (hLip : ∀ i : Fin N, LipschitzOnWith L (fun z ↦ growthRate f z i) K)
    {x y : EuclideanSpace ℝ (Fin N)} (_ : x ∈ K) (hy : y ∈ K)
    {X Y : Fin (M + 1) → EuclideanSpace ℝ (Fin N)} (hXY_K : ∀ j, X j ∈ K ∧ Y j ∈ K)
    {E : ℝ} (hE : 0 ≤ E) (hXY_dist : ∀ j : Fin (M + 1), ‖X j - Y j‖ ≤ E) (m : Fin (M + 1)) :
    ‖spidecSweepStep f τ h x X m - spidecSweepStep f τ h y Y m‖ ≤
      (1 + (Real.exp (h₀ * quadRowNorm τ * Φ) * quadRowNorm τ * Φ) * h) * ‖x - y‖ +
        (Real.sqrt N * R * Real.exp (h₀ * quadRowNorm τ * Φ) * quadRowNorm τ * (L : ℝ)) *
          h * E := by
  have hh₀_nonneg : 0 ≤ h₀ := hh0.trans hh1
  have hCQ : 0 ≤ quadRowNorm τ := quadRowNorm_nonneg τ
  let ax : Fin N → ℝ := fun i ↦
    h * ∑ j : Fin (M + 1), quadMatrix τ m j * growthRate f (X j) i
  let ay : Fin N → ℝ := fun i ↦
    h * ∑ j : Fin (M + 1), quadMatrix τ m j * growthRate f (Y j) i
  let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i ↦ Real.exp (ax i) * (x - y) i
  let v : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 fun i ↦ y i * (Real.exp (ax i) - Real.exp (ay i))
  have hsplit : spidecSweepStep f τ h x X m - spidecSweepStep f τ h y Y m = u + v := by
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, spidecSweepStep_apply, u, v, ax, ay]
    ring
  have hsum_bd : ∀ {W : Fin (M + 1) → EuclideanSpace ℝ (Fin N)}, (∀ j, W j ∈ K) → ∀ i : Fin N,
      |h * ∑ j : Fin (M + 1), quadMatrix τ m j * growthRate f (W j) i| ≤
        h * quadRowNorm τ * Φ := fun {W} hW i ↦ by
    rw [abs_mul, abs_of_nonneg hh0]
    have hinner : |∑ j : Fin (M + 1), quadMatrix τ m j * growthRate f (W j) i| ≤
        quadRowNorm τ * Φ := by
      calc |∑ j : Fin (M + 1), quadMatrix τ m j * growthRate f (W j) i|
          ≤ ∑ j : Fin (M + 1), |quadMatrix τ m j * growthRate f (W j) i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin (M + 1), |quadMatrix τ m j| * |growthRate f (W j) i| := by simp_rw [abs_mul]
        _ ≤ ∑ j : Fin (M + 1), |quadMatrix τ m j| * Φ :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              (hΦ_bd (W j) (hW j) i) (abs_nonneg _)
        _ = (∑ j : Fin (M + 1), |quadMatrix τ m j|) * Φ := (Finset.sum_mul _ _ _).symm
        _ ≤ quadRowNorm τ * Φ :=
            mul_le_mul_of_nonneg_right (sum_abs_quadMatrix_le_quadRowNorm τ m) hΦ
    calc h * |∑ j : Fin (M + 1), quadMatrix τ m j * growthRate f (W j) i|
        ≤ h * (quadRowNorm τ * Φ) := mul_le_mul_of_nonneg_left hinner hh0
      _ = h * quadRowNorm τ * Φ := by ring
  have hax_bd : ∀ i : Fin N, |ax i| ≤ h₀ * quadRowNorm τ * Φ := fun i ↦
    (hsum_bd (fun j ↦ (hXY_K j).1) i).trans (by gcongr)
  have hay_bd : ∀ i : Fin N, |ay i| ≤ h₀ * quadRowNorm τ * Φ := fun i ↦
    (hsum_bd (fun j ↦ (hXY_K j).2) i).trans (by gcongr)
  have hu_coeff : ∀ i : Fin N,
      |Real.exp (ax i)| ≤ 1 + Real.exp (h₀ * quadRowNorm τ * Φ) * quadRowNorm τ * Φ * h :=
    fun i ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (ax i) ≤ Real.exp (h * quadRowNorm τ * Φ) :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans (hsum_bd (fun j ↦ (hXY_K j).1) i))
      calc Real.exp (ax i)
          ≤ Real.exp (h * quadRowNorm τ * Φ) := hexp_le
        _ ≤ 1 + Real.exp (h₀ * quadRowNorm τ * Φ) * (h * quadRowNorm τ * Φ) :=
            exp_le_one_add_mul (by positivity) (by gcongr)
        _ = 1 + Real.exp (h₀ * quadRowNorm τ * Φ) * quadRowNorm τ * Φ * h := by ring
  have hu_norm : ‖u‖ ≤
      (1 + (Real.exp (h₀ * quadRowNorm τ * Φ) * quadRowNorm τ * Φ) * h) * ‖x - y‖ := by
    simpa [u, mul_assoc] using norm_toLp_mul_le _ (x - y) (by positivity) hu_coeff
  have hv_comp : ∀ i : Fin N,
      |v i| ≤ R * Real.exp (h₀ * quadRowNorm τ * Φ) * quadRowNorm τ * (L : ℝ) * h * E :=
    fun i ↦ by
      have hexp_sub := abs_exp_sub_exp_le (hax_bd i) (hay_bd i)
      have harg_diff : |ax i - ay i| ≤ h * quadRowNorm τ * (L : ℝ) * E := by
        have hsub : ax i - ay i = h * ∑ j : Fin (M + 1),
            quadMatrix τ m j * (growthRate f (X j) i - growthRate f (Y j) i) := by
          dsimp [ax, ay]
          simp only [← mul_sub, ← Finset.sum_sub_distrib]
        rw [hsub, abs_mul, abs_of_nonneg hh0]
        have hinner : |∑ j : Fin (M + 1),
            quadMatrix τ m j * (growthRate f (X j) i - growthRate f (Y j) i)| ≤
            quadRowNorm τ * (L : ℝ) * E := by
          calc |∑ j : Fin (M + 1),
                  quadMatrix τ m j * (growthRate f (X j) i - growthRate f (Y j) i)|
              ≤ ∑ j : Fin (M + 1), |quadMatrix τ m j *
                  (growthRate f (X j) i - growthRate f (Y j) i)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin (M + 1), |quadMatrix τ m j| *
                  |growthRate f (X j) i - growthRate f (Y j) i| := by simp_rw [abs_mul]
            _ ≤ ∑ j : Fin (M + 1), |quadMatrix τ m j| * ((L : ℝ) * E) := by
                refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                have hLip_j := (hLip i).dist_le_mul (X j) (hXY_K j).1 (Y j) (hXY_K j).2
                rw [Real.dist_eq, dist_eq_norm] at hLip_j
                exact hLip_j.trans (mul_le_mul_of_nonneg_left (hXY_dist j) (NNReal.coe_nonneg L))
            _ = (∑ j : Fin (M + 1), |quadMatrix τ m j|) * ((L : ℝ) * E) :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ quadRowNorm τ * ((L : ℝ) * E) :=
                mul_le_mul_of_nonneg_right (sum_abs_quadMatrix_le_quadRowNorm τ m) (by positivity)
            _ = quadRowNorm τ * (L : ℝ) * E := by ring
        calc h * |∑ j : Fin (M + 1),
                quadMatrix τ m j * (growthRate f (X j) i - growthRate f (Y j) i)|
            ≤ h * (quadRowNorm τ * (L : ℝ) * E) := mul_le_mul_of_nonneg_left hinner hh0
          _ = h * quadRowNorm τ * (L : ℝ) * E := by ring
      dsimp only [v]
      rw [abs_mul]
      calc |y i| * |Real.exp (ax i) - Real.exp (ay i)|
          ≤ R * (Real.exp (h₀ * quadRowNorm τ * Φ) * (h * quadRowNorm τ * (L : ℝ) * E)) :=
            mul_le_mul (hR_bd y hy i) (hexp_sub.trans
              (mul_le_mul_of_nonneg_left harg_diff (Real.exp_pos _).le)) (abs_nonneg _) hR
        _ = R * Real.exp (h₀ * quadRowNorm τ * Φ) * quadRowNorm τ * (L : ℝ) * h * E := by ring
  have hv_norm : ‖v‖ ≤
      Real.sqrt N * (R * Real.exp (h₀ * quadRowNorm τ * Φ) * quadRowNorm τ * (L : ℝ) * h * E) :=
    norm_le_sqrt_card_mul_of_forall_abs_le (by positivity) hv_comp
  rw [hsplit]
  calc ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
    _ ≤ (1 + (Real.exp (h₀ * quadRowNorm τ * Φ) * quadRowNorm τ * Φ) * h) * ‖x - y‖ +
          Real.sqrt N *
            (R * Real.exp (h₀ * quadRowNorm τ * Φ) * quadRowNorm τ * (L : ℝ) * h * E) :=
        add_le_add hu_norm hv_norm
    _ = (1 + (Real.exp (h₀ * quadRowNorm τ * Φ) * quadRowNorm τ * Φ) * h) * ‖x - y‖ +
          (Real.sqrt N * R * Real.exp (h₀ * quadRowNorm τ * Φ) * quadRowNorm τ * (L : ℝ)) *
            h * E := by ring

private def stageLipRec (C₀ K₁ K₂ h₀ : ℝ) : ℕ → ℝ
  | 0 => C₀
  | k + 1 => K₁ + K₂ * (1 + stageLipRec C₀ K₁ K₂ h₀ k * h₀)

private lemma stageLipRec_nonneg {C₀ K₁ K₂ h₀ : ℝ} (hC₀ : 0 ≤ C₀) (hK₁ : 0 ≤ K₁)
    (hK₂ : 0 ≤ K₂) (hh₀ : 0 ≤ h₀) (k : ℕ) :
    0 ≤ stageLipRec C₀ K₁ K₂ h₀ k := by
  induction k with
  | zero => exact hC₀
  | succ k ih =>
    dsimp [stageLipRec]
    positivity

private lemma norm_spidecStage_sub_le_of_bounds {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin N))} {R Φ h₀ h : ℝ} {L : ℝ≥0}
    (hτ : IsSPIDeCNodes τ) (hR : 0 ≤ R) (hΦ : 0 ≤ Φ) (hh0 : 0 ≤ h) (hh1 : h ≤ h₀)
    (hR_bd : ∀ z ∈ K, ∀ i : Fin N, |z i| ≤ R)
    (hΦ_bd : ∀ z ∈ K, ∀ i : Fin N, |growthRate f z i| ≤ Φ)
    (hLip : ∀ i : Fin N, LipschitzOnWith L (fun z ↦ growthRate f z i) K)
    {x y : EuclideanSpace ℝ (Fin N)} (hx : x ∈ K) (hy : y ∈ K) (k : ℕ)
    (hstages : ∀ j < k, ∀ m : Fin (M + 1),
      spidecStage f τ h j x m ∈ K ∧ spidecStage f τ h j y m ∈ K) :
    let C₀ := Real.exp (h₀ * Φ) * Φ + Real.sqrt N * R * Real.exp (h₀ * Φ) * (L : ℝ)
    let K₁ := Real.exp (h₀ * quadRowNorm τ * Φ) * quadRowNorm τ * Φ
    let K₂ := Real.sqrt N * R * Real.exp (h₀ * quadRowNorm τ * Φ) * quadRowNorm τ * (L : ℝ)
    ∀ m : Fin (M + 1),
      ‖spidecStage f τ h k x m - spidecStage f τ h k y m‖ ≤
        (1 + stageLipRec C₀ K₁ K₂ h₀ k * h) * ‖x - y‖ := by
  intro C₀ K₁ K₂
  have hCQ : 0 ≤ quadRowNorm τ := quadRowNorm_nonneg τ
  have hC₀ : 0 ≤ C₀ := by positivity
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  have hh₀ : 0 ≤ h₀ := hh0.trans hh1
  induction k with
  | zero =>
    intro m
    simpa [spidecStage_zero, stageLipRec, C₀] using
      norm_spidecPredictor_sub_le_of_bounds hτ hR hΦ hh0 hh1 hR_bd hΦ_bd hLip hx hy m
  | succ k ih =>
    intro m
    have ih_k := ih (fun j hj ↦ hstages j (Nat.lt_succ_of_lt hj))
    let Ck := stageLipRec C₀ K₁ K₂ h₀ k
    have hCk : 0 ≤ Ck := stageLipRec_nonneg hC₀ hK₁ hK₂ hh₀ k
    let E := (1 + Ck * h) * ‖x - y‖
    have hE : 0 ≤ E := by positivity
    have hsweep := norm_spidecSweepStep_sub_le_of_bounds (τ := τ) hR hΦ hh0 hh1 hR_bd hΦ_bd hLip
      hx hy (hstages k (Nat.lt_succ_self k)) hE ih_k m
    rw [spidecStage_succ, spidecStage_succ]
    calc ‖spidecSweepStep f τ h x (spidecStage f τ h k x) m -
            spidecSweepStep f τ h y (spidecStage f τ h k y) m‖
        ≤ (1 + K₁ * h) * ‖x - y‖ + K₂ * h * ((1 + Ck * h) * ‖x - y‖) := hsweep
      _ ≤ (1 + K₁ * h) * ‖x - y‖ + K₂ * h * ((1 + Ck * h₀) * ‖x - y‖) := by gcongr
      _ = (1 + stageLipRec C₀ K₁ K₂ h₀ (k + 1) * h) * ‖x - y‖ := by
          dsimp [stageLipRec, Ck]
          ring

/-- Quantitative `(1 + C * h)` Lipschitz stability of `spidecPredictor` on any compact subset
`K ⊆ strictPosOrthant N` (`\label{lem:component-wise_lipschitz}`, `Preprint.tex:703`). -/
theorem exists_lipschitz_one_add_spidecPredictor {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hτ : IsSPIDeCNodes τ) (hK : IsCompact K)
    (hK_sub : K ⊆ strictPosOrthant N) (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) {h₀ : ℝ} :
    ∃ C ≥ 0, ∀ h ∈ Set.Icc 0 h₀, ∀ x ∈ K, ∀ y ∈ K, ∀ m : Fin (M + 1),
      ‖spidecPredictor f τ h x m - spidecPredictor f τ h y m‖ ≤ (1 + C * h) * ‖x - y‖ := by
  obtain ⟨R, hR, Φ, hΦ, L, hR_bd, hΦ_bd, hLip⟩ :=
    exists_compact_growthRate_bounds hK hK_sub hf
  refine ⟨Real.exp (h₀ * Φ) * Φ + Real.sqrt N * R * Real.exp (h₀ * Φ) * (L : ℝ),
    by positivity, fun h hh x hx y hy m ↦ ?_⟩
  exact norm_spidecPredictor_sub_le_of_bounds hτ hR hΦ hh.1 hh.2 hR_bd hΦ_bd hLip hx hy m

/-- Quantitative `(1 + K₁ h, K₂ h)` Lipschitz stability of `spidecSweepStep` on any compact subset
`K ⊆ strictPosOrthant N` (`\label{lem:component-wise_lipschitz}`, `Preprint.tex:713`). -/
theorem exists_lipschitz_one_add_spidecSweepStep {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (τ : Fin (M + 1) → ℝ)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K)
    (hK_sub : K ⊆ strictPosOrthant N) (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) {h₀ : ℝ} :
    ∃ K₁ ≥ 0, ∃ K₂ ≥ 0, ∀ h ∈ Set.Icc 0 h₀, ∀ x ∈ K, ∀ y ∈ K,
      ∀ X Y : Fin (M + 1) → EuclideanSpace ℝ (Fin N), (∀ j, X j ∈ K ∧ Y j ∈ K) →
        ∀ {E : ℝ}, 0 ≤ E → (∀ j, ‖X j - Y j‖ ≤ E) → ∀ m : Fin (M + 1),
          ‖spidecSweepStep f τ h x X m - spidecSweepStep f τ h y Y m‖ ≤
            (1 + K₁ * h) * ‖x - y‖ + K₂ * h * E := by
  obtain ⟨R, hR, Φ, hΦ, L, hR_bd, hΦ_bd, hLip⟩ :=
    exists_compact_growthRate_bounds hK hK_sub hf
  have hCQ : 0 ≤ quadRowNorm τ := quadRowNorm_nonneg τ
  refine ⟨Real.exp (h₀ * quadRowNorm τ * Φ) * quadRowNorm τ * Φ, by positivity,
    Real.sqrt N * R * Real.exp (h₀ * quadRowNorm τ * Φ) * quadRowNorm τ * (L : ℝ),
    by positivity, fun h hh x hx y hy X Y hXY_K E hE hXY_dist m ↦ ?_⟩
  exact norm_spidecSweepStep_sub_le_of_bounds (τ := τ) hR hΦ hh.1 hh.2 hR_bd hΦ_bd hLip hx hy
    hXY_K hE hXY_dist m

/-- Quantitative `(1 + C * h)` Lipschitz stability of `spidecStage` whenever all intermediate stages
remain in a compact set `K ⊆ strictPosOrthant N`. -/
theorem exists_lipschitz_one_add_spidecStage {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hτ : IsSPIDeCNodes τ) (hK : IsCompact K)
    (hK_sub : K ⊆ strictPosOrthant N) (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (k : ℕ) :
    ∃ C ≥ 0, ∀ h ∈ Set.Icc 0 h₀, ∀ x ∈ K, ∀ y ∈ K,
      (∀ j < k, ∀ m : Fin (M + 1), spidecStage f τ h j x m ∈ K ∧ spidecStage f τ h j y m ∈ K) →
      ∀ m : Fin (M + 1),
        ‖spidecStage f τ h k x m - spidecStage f τ h k y m‖ ≤ (1 + C * h) * ‖x - y‖ := by
  obtain ⟨R, hR, Φ, hΦ, L, hR_bd, hΦ_bd, hLip⟩ :=
    exists_compact_growthRate_bounds hK hK_sub hf
  have hCQ : 0 ≤ quadRowNorm τ := quadRowNorm_nonneg τ
  let C₀ := Real.exp (h₀ * Φ) * Φ + Real.sqrt N * R * Real.exp (h₀ * Φ) * (L : ℝ)
  let K₁ := Real.exp (h₀ * quadRowNorm τ * Φ) * quadRowNorm τ * Φ
  let K₂ := Real.sqrt N * R * Real.exp (h₀ * quadRowNorm τ * Φ) * quadRowNorm τ * (L : ℝ)
  refine ⟨stageLipRec C₀ K₁ K₂ h₀ k,
    stageLipRec_nonneg (by positivity) (by positivity) (by positivity) hh₀.le k,
    fun h hh x hx y hy hst m ↦ ?_⟩
  exact norm_spidecStage_sub_le_of_bounds hτ hR hΦ hh.1 hh.2 hR_bd hΦ_bd hLip hx hy k hst m

/-- Quantitative `(1 + C * h)` Lipschitz stability of the one-step SPIDeC map `spidecStep` when
all intermediate stages stay in `K`. -/
theorem exists_lipschitz_one_add_spidecStep {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hτ : IsSPIDeCNodes τ) (hK : IsCompact K)
    (hK_sub : K ⊆ strictPosOrthant N) (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (Nk : ℕ) :
    ∃ C ≥ 0, ∀ h ∈ Set.Icc 0 h₀, ∀ x ∈ K, ∀ y ∈ K,
      (∀ j < Nk, ∀ m : Fin (M + 1),
        spidecStage f τ h j x m ∈ K ∧ spidecStage f τ h j y m ∈ K) →
      ‖spidecStep f τ h Nk x - spidecStep f τ h Nk y‖ ≤ (1 + C * h) * ‖x - y‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_lipschitz_one_add_spidecStage hτ hK hK_sub hf hh₀ Nk
  refine ⟨C, hC, fun h hh x hx y hy hst ↦ ?_⟩
  simpa only [spidecStep_def] using hbound h hh x hx y hy hst (Fin.last M)

end Papers.arxiv_2606_29523
