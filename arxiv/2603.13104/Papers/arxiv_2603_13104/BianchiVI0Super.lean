module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ester Beatriz, Everaldo M. Bonotto,
   Phillipo Lappicy, "The Bianchi IX attractor in modified gravity", arXiv:2603.13104,
   https://arxiv.org/abs/2603.13104, DOI: https://doi.org/10.1063/5.0333743. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_13104/README.md.
-/

public import Papers.arxiv_2603_13104.BianchiVI0

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Supercritical Bianchi Type VI₀ Limit Sets (`v ∈ (1/2, 1)`)

Complete forward and backward limit-set classification in the supercritical regime `v ∈ (1/2, 1)`
for Bianchi Type `VI₀` vacuum models in Hořava gravity
(`main.tex`), proved under standard Lean axioms:

1. Backward LaSalle convergence of every trajectory in `BianchiVI0PosNeg1Five` to the
   non-Kasner interior equilibrium `p_{VI₀}` via the monotone ratio `(-N₂ N₃) / (1 - Σ₊²)`.
2. Forward convergence off the invariant slice `Σ₊ = -1/(2v)` to the stable Kasner set `S_{VI₀}`.
3. Exact identification of the ω-limit set on `(Σ₊ = -1/(2v)) \ {p_{VI₀}}` with the period-2
   heteroclinic cycle `period2CycleVI05 v`.
4. Full `ℤ₂ × D₃` equivariant classification across `BianchiVI0Slot1Five` and `BianchiVI0Five`.

## Main declarations

* `bianchiVI0PosNeg1_alphaLimitSet_supercritical`
* `bianchiVI0PosNeg1_omegaLimitSet_supercritical_off_slice`
* `bianchiVI0PosNeg1_omegaLimitSet_supercritical_on_slice`
* `bianchiVI0PosNeg1_limitSets_supercritical`
* `bianchiVI0Slot1_limitSets_supercritical`
* `bianchiVI0Five_limitSets_supercritical`

## Source correspondence

* `main.tex`: `\label{lem:genVIalpha}`, `\label{p_VI}`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2603_13104

/-! ### Supercritical Bianchi Type `VI₀` Limit Sets -/

section BianchiTypeVI0Super

private noncomputable def fVI (y : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  (-y 3 * y 4) / (1 - y 0 ^ 2)

private theorem hasDerivAt_n2_mul_n3 {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {t : ℝ}
    (ht : HasDerivAt γ (bianchi5VF v (γ t)) t) :
    HasDerivAt (fun τ ↦ γ τ 3 * γ τ 4)
      (-4 * (2 * v * sigmaSq5 (γ t) + γ t 0) * (γ t 3 * γ t 4)) t := by
  have hd := hasDerivAt_euclidean_iff.mp ht
  refine ((hd 3).mul (hd 4)).congr_deriv ?_
  simp only [bianchi5VF_apply, Matrix.cons_val]; ring

/-- Proposition `lem:genVIalpha` (ii) backward limit on `BianchiVI0PosNeg1Five`. -/
theorem bianchiVI0PosNeg1_alphaLimitSet_supercritical {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (h0 : γ 0 ∈ BianchiVI0PosNeg1Five) :
    Tendsto γ atBot (𝓝 (pVI05 v)) ∧ ODE.alphaLimitSet γ = {pVI05 v} := by
  have hv_pos : 0 < v := by linarith [hv.1]
  have hall := mem_bianchiVI0PosNeg1Five_of_isSolution5On convex_univ (mem_univ 0) hγ h0
  let δ : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ γ (-t)
  have hδ_deriv : ∀ t : ℝ, HasDerivAt δ (-bianchi5VF v (δ t)) t := fun t ↦ by
    have hd := (hγ (-t) (mem_univ _)).1; rw [hasDerivWithinAt_univ] at hd
    exact hasDerivAt_comp_neg hd
  let r₀ : ℝ := max |γ 0 0| (1 / (2 * v))
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (div_pos one_pos (by linarith)) (le_max_right _ _)
  have hr₀_lt : r₀ < 1 := by
    refine max_lt ?_ ((div_lt_one (by linarith)).mpr (by linarith [hv.1]))
    have hsq0 := bianchiVI0Slot1Five_sq_sum_lt_one
      (bianchiVI0PosNeg1Five_subset_bianchiVI0Slot1Five h0)
    have hy0_sq : γ 0 0 ^ 2 < 1 := by
      nlinarith [sq_nonneg (γ 0 1), sq_nonneg (γ 0 3), sq_nonneg (γ 0 4)]
    exact abs_lt.mpr ⟨by nlinarith [sq_nonneg (γ 0 0 + 1)], by nlinarith [sq_nonneg (γ 0 0 - 1)]⟩
  have hδ0_bd : ∀ t ≥ (0 : ℝ), |δ t 0| ≤ r₀ := fun t ht ↦ by
    have hform := two_mul_sigmaPlus_add_one_eq_mul_exp hγ h0.2.1 (-t)
    have hint_np : ∫ τ in (0 : ℝ)..(-t), 4 * v * (1 - sigmaSq5 (γ τ)) ≤ 0 := by
      rw [intervalIntegral.integral_symm]
      refine neg_nonpos.mpr (intervalIntegral.integral_nonneg (by linarith) fun τ _ ↦ ?_)
      have h1 := one_sub_sigmaSq5_of_n1_zero (hall τ (mem_univ _)).1 (hall τ (mem_univ _)).2.1
      exact mul_nonneg (by linarith) (h1 ▸ sq_nonneg _)
    let E := Real.exp (∫ τ in (0 : ℝ)..(-t), 4 * v * (1 - sigmaSq5 (γ τ)))
    have hE_pos : 0 < E := Real.exp_pos _
    have hE_le : E ≤ 1 := Real.exp_le_one_iff.mpr hint_np
    have hconv : δ t 0 = E * γ 0 0 + (1 - E) * (-1 / (2 * v)) := by
      have h1 : 2 * v * δ t 0 + 1 = (2 * v * γ 0 0 + 1) * E := hform
      field_simp [hv_pos.ne'] at h1 ⊢; linarith
    have h_inv_le : |-1 / (2 * v)| ≤ r₀ := by
      rw [neg_div, abs_neg, abs_of_pos (div_pos one_pos (by linarith))]
      exact le_max_right _ _
    have h0_le : |γ 0 0| ≤ r₀ := le_max_left _ _
    calc |δ t 0| = |E * γ 0 0 + (1 - E) * (-1 / (2 * v))| := by rw [hconv]
      _ ≤ |E * γ 0 0| + |(1 - E) * (-1 / (2 * v))| := abs_add_le _ _
      _ = E * |γ 0 0| + (1 - E) * |-1 / (2 * v)| := by
          rw [abs_mul, abs_mul, abs_of_pos hE_pos,
            abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - E)]
      _ ≤ E * r₀ + (1 - E) * r₀ := add_le_add (mul_le_mul_of_nonneg_left h0_le hE_pos.le)
          (mul_le_mul_of_nonneg_left h_inv_le (by linarith : (0 : ℝ) ≤ 1 - E))
      _ = r₀ := by ring
  have h1_sub_pos : ∀ s : ℝ, 0 < 1 - (δ s 0) ^ 2 := fun s ↦ by
    have h1 := one_sub_sigmaSq5_of_n1_zero (hall (-s) (mem_univ _)).1 (hall (-s) (mem_univ _)).2.1
    rw [sigmaSq5_def] at h1
    have hdiff : 0 < (δ s 3 - δ s 4) ^ 2 :=
      sq_pos_of_pos (by dsimp [δ]; linarith [(hall (-s) (mem_univ _)).2.2.1,
        (hall (-s) (mem_univ _)).2.2.2])
    dsimp [δ] at hdiff ⊢; nlinarith [sq_nonneg (γ (-s) 1)]
  have hfVI_deriv : ∀ s : ℝ, HasDerivAt (fun τ ↦ fVI (δ τ))
      (4 * (δ s 1) ^ 2 * (2 * v + δ s 0) / (1 - (δ s 0) ^ 2) * fVI (δ s)) s := fun s ↦ by
    have hg_at : HasDerivAt γ (bianchi5VF v (γ (-s))) (-s) := by
      have hd := (hγ (-s) (mem_univ _)).1; rwa [hasDerivWithinAt_univ] at hd
    have hn : HasDerivAt (fun τ ↦ -δ τ 3 * δ τ 4)
        (4 * (2 * v * sigmaSq5 (δ s) + δ s 0) * (-δ s 3 * δ s 4)) s := by
      have hc :=
        hasDerivAt_comp_neg (γ := fun τ ↦ -(γ τ 3 * γ τ 4)) (hasDerivAt_n2_mul_n3 hg_at).neg
      exact (hc.congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by dsimp [δ]; ring)).congr_deriv (by dsimp [δ]; ring)
    have hd_den : HasDerivAt (fun τ ↦ 1 - (δ τ 0) ^ 2)
        (4 * δ s 0 * (1 - sigmaSq5 (δ s)) * (2 * v * δ s 0 + 1)) s := by
      refine ((hasDerivAt_const s (1 : ℝ)).sub
        (((hasDerivAt_euclidean_iff.mp (hδ_deriv s)) 0).pow 2)).congr_deriv ?_
      simp only [PiLp.neg_apply]
      have hz := bianchi5VF_zero_of_n1_zero (v := v) (hall (-s) (mem_univ _)).1
        (hall (-s) (mem_univ _)).2.1
      dsimp [δ]; simp only [bianchi5VF_apply, Matrix.cons_val] at hz ⊢; rw [hz]; ring
    have hden_ne : 1 - (δ s 0) ^ 2 ≠ 0 := (h1_sub_pos s).ne'
    refine (hn.div hd_den hden_ne).congr_deriv ?_
    dsimp only [fVI]; rw [sigmaSq5_def]; field_simp [hden_ne]; ring
  have hfVI_pos : ∀ s : ℝ, 0 < fVI (δ s) := fun s ↦
    div_pos (by dsimp [δ]; nlinarith [(hall (-s) (mem_univ _)).2.2.1,
      (hall (-s) (mem_univ _)).2.2.2]) (h1_sub_pos s)
  have hfVI_mono : ∀ t ≥ (0 : ℝ), fVI (γ 0) ≤ fVI (δ t) := fun t ht ↦ by
    have hle := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici (B := -fVI (γ 0))
      (fun s _ ↦ (hfVI_deriv s).neg.continuousAt.continuousWithinAt)
      (fun s _ ↦ (hfVI_deriv s).neg.hasDerivWithinAt) (by simp [δ])
      (fun s hs _ ↦ neg_nonpos.mpr (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (sq_nonneg _)) (by linarith [(abs_le.mp (hδ0_bd s hs)).1, hv.1, hr₀_lt]))
        (h1_sub_pos s).le) (hfVI_pos s).le)) t ht
    dsimp at hle; linarith
  let m₀ : ℝ := fVI (γ 0) * (1 - r₀ ^ 2)
  have hm₀_pos : 0 < m₀ :=
    mul_pos (by simpa [δ] using hfVI_pos 0) (by nlinarith [hr₀_pos, hr₀_lt])
  let K_α : Set (EuclideanSpace ℝ (Fin 5)) := {y ∈ vi0Closure5 | |y 0| ≤ r₀ ∧ m₀ ≤ -y 3 * y 4}
  let c0 := PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ)
  have hK_α_comp : IsCompact K_α := isCompact_vi0Closure5.inter_right
    ((isClosed_le (continuous_abs.comp (c0 0)) continuous_const).inter
      (isClosed_le continuous_const (((c0 3).neg).mul (c0 4))))
  have hden_K : ∀ y ∈ K_α, 0 < 1 - y 0 ^ 2 := fun y hy ↦ by
    have hsq : y 0 ^ 2 ≤ r₀ ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hr₀_pos]; exact hy.2.1)
    nlinarith [hr₀_pos, hr₀_lt]
  have hfVI_cont : ContinuousOn fVI K_α :=
    (((c0 3).neg.mul (c0 4)).continuousOn).div
      (continuous_const.sub ((c0 0).pow 2)).continuousOn fun y hy ↦ (hden_K y hy).ne'
  let W_α : EuclideanSpace ℝ (Fin 5) → ℝ :=
    fun y ↦ 4 * y 1 ^ 2 * (2 * v + y 0) / (1 - y 0 ^ 2) * fVI y
  have hW_α_cont : ContinuousOn W_α K_α :=
    ((((continuousOn_const (c := (4 : ℝ))).mul ((c0 1).pow 2).continuousOn).mul
      ((continuousOn_const (c := 2 * v)).add (c0 0).continuousOn)).div
      (continuousOn_const.sub ((c0 0).pow 2).continuousOn) fun y hy ↦ (hden_K y hy).ne').mul
      hfVI_cont
  have hlim_δ : Tendsto δ atTop (𝓝 (pVI05 v)) := by
    refine ODE.tendsto_of_lasalle_completeSol hK_α_comp
      (fun t ht ↦ ⟨⟨mem_vi0Closure5_iff.mpr ⟨(hall (-t) (mem_univ _)).1,
          (hall (-t) (mem_univ _)).2.1, (hall (-t) (mem_univ _)).2.2.1.le,
          (hall (-t) (mem_univ _)).2.2.2.le⟩,
        hδ0_bd t ht, ?_⟩, (hδ_deriv t).hasDerivWithinAt⟩)
      (contDiff_bianchi5VF v).neg.continuous.continuousOn
      (V := fun y ↦ -fVI y) hfVI_cont.neg hW_α_cont
      (fun y hy ↦ mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (by linarith [(abs_le.mp hy.2.1).1, hv.1, hr₀_lt])) (hden_K y hy).le)
        (div_pos (hm₀_pos.trans_le hy.2.2) (hden_K y hy)).le)
      (vd := fun t ↦ -W_α (δ t)) (fun t _ ↦ (hfVI_deriv t).neg.hasDerivWithinAt)
      (fun _ _ ↦ le_rfl) fun z hz t ↦ ?_
    · have hbd_sq : (δ t 0) ^ 2 ≤ r₀ ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos hr₀_pos]; exact hδ0_bd t ht)
      have h1 : fVI (γ 0) * (1 - (δ t 0) ^ 2) ≤ -δ t 3 * δ t 4 :=
        (le_div_iff₀ (h1_sub_pos t)).mp (hfVI_mono t ht)
      have hf0_pos : 0 < fVI (γ 0) := by simpa [δ] using hfVI_pos 0
      dsimp [m₀]; nlinarith [h1_sub_pos t]
    · have hz_all := hz.mem
      have hz1 : ∀ s : ℝ, z s 1 = 0 := fun s ↦ by
        obtain ⟨hzK, hWz⟩ := hz_all s
        have h2v : 0 < 2 * v + z s 0 := by linarith [(abs_le.mp hzK.2.1).1, hv.1, hr₀_lt]
        have hf_pos := div_pos (hm₀_pos.trans_le hzK.2.2) (hden_K (z s) hzK)
        have hq := (mul_eq_zero.mp hWz).resolve_right hf_pos.ne'
        have hmul0 := (div_eq_zero_iff.mp hq).resolve_right (hden_K (z s) hzK).ne'
        exact sq_eq_zero_iff.mp (by nlinarith)
      have hz34 : ∀ s : ℝ, 0 < z s 3 ∧ z s 4 < 0 := fun s ↦ by
        obtain ⟨hK_s_mem, _, hm⟩ := (hz_all s).1
        obtain ⟨_, _, h3_nn, h4_np⟩ := mem_vi0Closure5_iff.mp hK_s_mem
        have hprod : 0 < -z s 3 * z s 4 := hm₀_pos.trans_le hm
        exact ⟨lt_of_le_of_ne h3_nn fun h ↦ by rw [← h] at hprod; norm_num at hprod,
          lt_of_le_of_ne h4_np fun h ↦ by rw [h] at hprod; norm_num at hprod⟩
      have hz_sum34 : z t 3 + z t 4 = 0 := by
        have heq := ((hasDerivAt_euclidean_iff.mp (hz.hasDerivAt t)) 1).unique
          (by simpa [hz1] using hasDerivAt_const t (0 : ℝ))
        have hzt2 := (mem_vi0Closure5_iff.mp (hz_all t).1.1).2.1
        simp only [PiLp.neg_apply, bianchi5VF_apply, Matrix.cons_val, shearForceMinus5_def,
          hz1 t, hzt2, mul_zero, zero_add, neg_eq_zero] at heq
        have hrt3 : 2 * Real.sqrt 3 * (z t 4 - z t 3) ≠ 0 := mul_ne_zero
          (mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num)))
          (by linarith [(hz34 t).1, (hz34 t).2])
        linarith [(mul_eq_zero.mp heq).resolve_left hrt3]
      have hz0_eq : z t 0 = -1 / (2 * v) := by
        let w : ℝ → EuclideanSpace ℝ (Fin 5) := fun s ↦ z (t - s)
        have hw_deriv : ∀ s : ℝ, HasDerivAt w (bianchi5VF v (w s)) s := fun s ↦
          hasDerivAt_euclidean_iff.mpr fun i ↦ by
            have hi := ((hasDerivAt_euclidean_iff.mp (hz.hasDerivAt (t - s))) i).comp s
              ((hasDerivAt_const s t).sub (hasDerivAt_id s))
            simpa [w, Function.comp_def, PiLp.neg_apply] using hi
        have hw_sol : IsSolution5On v w univ := fun s _ ↦
          ⟨(hw_deriv s).hasDerivWithinAt, (mem_vi0Closure5_iff.mp (hz_all (t - s)).1.1).1⟩
        have hform := two_mul_sigmaPlus_add_one_eq_mul_exp hw_sol
          (mem_vi0Closure5_iff.mp (hz_all (t - 0)).1.1).2.1
        have h_u0 : 2 * v * w 0 0 + 1 = 0 := by
          by_contra hne0
          let c := 4 * v * (1 - r₀ ^ 2)
          have hc_pos : 0 < c := mul_pos (by linarith) (by nlinarith [hr₀_pos, hr₀_lt])
          let S : ℝ := (2 * v * r₀ + 1) / (|2 * v * w 0 0 + 1| * c)
          have hS_nn : 0 ≤ S := div_nonneg (by nlinarith [hr₀_pos])
            (mul_pos (abs_pos.mpr hne0) hc_pos).le
          have hint_le : c * S ≤ ∫ τ in (0 : ℝ)..S, 4 * v * (1 - sigmaSq5 (w τ)) := by
            have hc_eq : c * S = ∫ _ in (0 : ℝ)..S, c := by
              rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
            rw [hc_eq]
            have hcont_int : ContinuousOn (fun τ ↦ 4 * v * (1 - sigmaSq5 (w τ))) (uIcc 0 S) :=
              (continuousOn_const.mul (continuousOn_const.sub
                (continuousOn_sigmaSq5_of_isODE5On hw_sol.isODE5On))).mono (subset_univ _)
            refine intervalIntegral.integral_mono_on hS_nn intervalIntegrable_const
              hcont_int.intervalIntegrable fun τ _ ↦ ?_
            have hsq : (w τ 0) ^ 2 ≤ r₀ ^ 2 :=
              sq_le_sq.mpr (by rw [abs_of_pos hr₀_pos]; exact (hz_all (t - τ)).1.2.1)
            have hsig : sigmaSq5 (w τ) = (w τ 0) ^ 2 := by
              rw [sigmaSq5_def, show w τ 1 = 0 from hz1 (t - τ)]; ring
            dsimp [c]; rw [hsig]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          have habs := congrArg abs (hform S)
          rw [abs_mul, abs_of_pos (Real.exp_pos _)] at habs
          have hexp : c * S + 1 ≤
              Real.exp (∫ τ in (0 : ℝ)..S, 4 * v * (1 - sigmaSq5 (w τ))) :=
            (Real.add_one_le_exp (c * S)).trans (Real.exp_le_exp.mpr hint_le)
          have hbdS : |2 * v * w S 0 + 1| ≤ 2 * v * r₀ + 1 := by
            have := (abs_le.mp (hz_all (t - S)).1.2.1).1
            have := (abs_le.mp (hz_all (t - S)).1.2.1).2
            exact abs_le.mpr ⟨by nlinarith [hr₀_pos], by nlinarith [hr₀_pos]⟩
          have hprod : |2 * v * w 0 0 + 1| * (c * S) = 2 * v * r₀ + 1 := by
            dsimp [S]; field_simp [(abs_pos.mpr hne0).ne', hc_pos.ne']
          nlinarith [abs_pos.mpr hne0]
        dsimp [w] at h_u0; rw [sub_zero] at h_u0; field_simp [hv_pos.ne']; linarith
      have hzV := mem_vi0Closure5_iff.mp (hz_all t).1.1
      have h1 := one_sub_sigmaSq5_of_n1_zero hzV.1 hzV.2.1
      rw [sigmaSq5_def, hz0_eq, hz1 t] at h1
      have hz4_eq : z t 4 = -z t 3 := by linarith
      have hz3_sq : (z t 3) ^ 2 = (Real.sqrt (4 * v ^ 2 - 1) / (4 * v)) ^ 2 := by
        rw [hz4_eq] at h1
        rw [div_pow, Real.sq_sqrt (by nlinarith [hv.1])]
        field_simp [hv_pos.ne'] at h1 ⊢; linarith
      have hz3_val : z t 3 = Real.sqrt (4 * v ^ 2 - 1) / (4 * v) := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz3_sq with hpos3 | hneg3
        · exact hpos3
        · linarith [(hz34 t).1,
            div_nonneg (Real.sqrt_nonneg (4 * v ^ 2 - 1)) (by linarith : (0 : ℝ) ≤ 4 * v)]
      exact euclidean_fin5_ext hz0_eq (hz1 t) hzV.2.1 hz3_val
        (by rw [hz4_eq, hz3_val]; simp only [pVI05_apply, Matrix.cons_val]; ring)
  have hlim_bot : Tendsto γ atBot (𝓝 (pVI05 v)) := by
    simpa [δ, Function.comp_def] using hlim_δ.comp tendsto_neg_atBot_atTop
  exact ⟨hlim_bot, ODE.alphaLimitSet_eq_singleton_of_tendsto hlim_bot⟩

/-- Proposition `lem:genVIalpha` (ii) forward limit off `Σ₊ = -1 / (2 v)` on
`BianchiVI0PosNeg1Five`. -/
theorem bianchiVI0PosNeg1_omegaLimitSet_supercritical_off_slice {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (h0 : γ 0 ∈ BianchiVI0PosNeg1Five) (hne : γ 0 0 ≠ -1 / (2 * v)) :
    ∃ p_ω ∈ kasnerStableSetVIVII5 v,
      Tendsto γ atTop (𝓝 p_ω) ∧ ODE.omegaLimitSet γ = {p_ω} := by
  have hv_pos : 0 < v := by linarith [hv.1]
  have hall := mem_bianchiVI0PosNeg1Five_of_isSolution5On convex_univ (mem_univ 0) hγ h0
  have hne_0 : 2 * v * γ 0 0 + 1 ≠ 0 := fun hc ↦ hne (by field_simp [hv_pos.ne']; linarith)
  let sgn : ℝ := if 0 < 2 * v * γ 0 0 + 1 then -1 else 1
  have hsgn_ne : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_pos : 0 < (-sgn) * (2 * v * γ 0 0 + 1) := by
    dsimp [sgn]; split_ifs with hp
    · linarith
    · have hlt := lt_of_le_of_ne (not_lt.mp hp) hne_0; linarith
  have h_prod_pos : ∀ t : ℝ, 0 < (-sgn) * (2 * v * γ t 0 + 1) := fun t ↦ by
    rw [two_mul_sigmaPlus_add_one_eq_mul_exp hγ h0.2.1 t, ← mul_assoc]
    exact mul_pos hsgn_pos (Real.exp_pos _)
  let c0 := PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ)
  let K_off : Set (EuclideanSpace ℝ (Fin 5)) :=
    {y ∈ vi0Closure5 | 0 ≤ (-sgn) * (2 * v * y 0 + 1)}
  have hK_off : IsCompact K_off := isCompact_vi0Closure5.inter_right
    (isClosed_le continuous_const (continuous_const.mul ((continuous_const.mul (c0 0)).add
      continuous_const)))
  have hγ_K : ∀ t ≥ (0 : ℝ), γ t ∈ K_off ∧ HasDerivWithinAt γ (bianchi5VF v (γ t)) (Ici 0) t :=
    fun t _ ↦ ⟨⟨mem_vi0Closure5_iff.mpr ⟨(hall t (mem_univ t)).1, (hall t (mem_univ t)).2.1,
      (hall t (mem_univ t)).2.2.1.le, (hall t (mem_univ t)).2.2.2.le⟩, (h_prod_pos t).le⟩,
      (hγ t (mem_univ t)).1.mono (subset_univ _)⟩
  let W : EuclideanSpace ℝ (Fin 5) → ℝ :=
    fun y ↦ 2 * (1 - sigmaSq5 y) * ((-sgn) * (2 * v * y 0 + 1))
  obtain ⟨hω_sub, c_ω, hc_lim, hω_V⟩ := ODE.omegaLimitSet_subset_zeroSet_of_isCompact
    hK_off hγ_K (contDiff_bianchi5VF v).continuous.continuousOn
    (V := fun y ↦ sgn * y 0) (continuous_const.mul (c0 0)).continuousOn (W := W)
    ((continuous_const.mul (continuous_const.sub (((c0 0).pow 2).add ((c0 1).pow 2)))).mul
      (continuous_const.mul ((continuous_const.mul (c0 0)).add continuous_const))).continuousOn
    (fun y hy ↦ by
      have hyV := mem_vi0Closure5_iff.mp hy.1
      exact mul_nonneg (mul_nonneg (by norm_num)
        ((one_sub_sigmaSq5_of_n1_zero hyV.1 hyV.2.1) ▸ sq_nonneg _)) hy.2)
    (vd := fun t ↦ sgn * bianchi5VF v (γ t) 0)
    (fun t _ ↦
      (((hasDerivWithinAt_euclidean_iff.mp (hγ t (mem_univ t)).1) 0).const_mul sgn).mono
        (subset_univ _) |>.congr_deriv rfl)
    (fun t _ ↦ by
      dsimp only [W]
      rw [bianchi5VF_zero_of_n1_zero (hall t (mem_univ t)).1 (hall t (mem_univ t)).2.1]
      linarith)
  have hV_dec : ∀ t ≥ (0 : ℝ), sgn * γ t 0 ≤ sgn * γ 0 0 :=
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (fun t _ ↦ ((hasDerivWithinAt_euclidean_iff.mp (hγ t (mem_univ t)).1) 0).const_mul sgn
        |>.continuousWithinAt.mono (subset_univ _))
      (fun t _ ↦
        (((hasDerivWithinAt_euclidean_iff.mp (hγ t (mem_univ t)).1) 0).const_mul sgn).mono
          (subset_univ _))
      le_rfl fun t (ht : 0 ≤ t) _ ↦ by
        rw [bianchi5VF_zero_of_n1_zero (hall t (mem_univ t)).1 (hall t (mem_univ t)).2.1]
        have := (hγ_K t ht).1.2
        have h1 := one_sub_sigmaSq5_of_n1_zero (hall t (mem_univ t)).1 (hall t (mem_univ t)).2.1
        nlinarith [sq_nonneg (γ t 3 - γ t 4)]
  have hω_fin : ODE.omegaLimitSet γ ⊆ {y ∈ kasnerCircle5 | y 0 = c_ω / sgn} := fun y hy ↦ by
    have hV_le : sgn * y 0 ≤ sgn * γ 0 0 := by
      rw [hω_V y hy]; exact le_of_tendsto hc_lim (eventually_atTop.mpr ⟨0, hV_dec⟩)
    have hy_nz : 2 * v * y 0 + 1 ≠ 0 := by
      intro hz; have : (-sgn) * (2 * v * y 0 + 1) = 0 := by rw [hz, mul_zero]
      nlinarith
    have hyV := mem_vi0Closure5_iff.mp (hω_sub hy).1.1
    have hdiff0 : (y 3 - y 4) ^ 2 = 0 := by
      have hWy : W y = 0 := (hω_sub hy).2
      dsimp [W] at hWy
      have h1 := one_sub_sigmaSq5_of_n1_zero hyV.1 hyV.2.1
      rcases mul_eq_zero.mp hWy with hleft | hright
      · linarith
      · exfalso; apply hy_nz; dsimp [sgn] at hright; split_ifs at hright <;> linarith
    have h34 : y 3 - y 4 = 0 := sq_eq_zero_iff.mp hdiff0
    have h1 := one_sub_sigmaSq5_of_n1_zero hyV.1 hyV.2.1
    exact ⟨⟨hyV.2.1, by linarith [hyV.2.2.1, hyV.2.2.2], by linarith [hyV.2.2.1, hyV.2.2.2],
      by rw [sigmaSq5_def] at h1; linarith⟩,
      eq_div_of_mul_eq hsgn_ne (by rw [mul_comm]; exact hω_V y hy)⟩
  obtain ⟨p_ω, hp_ω, hlim⟩ := ODE.exists_tendsto_atTop_of_omegaLimitSet_subset_finite
    hK_off (fun t ht ↦ (hγ_K t ht).2.continuousWithinAt)
    (fun t ht ↦ (hγ_K t ht).1) (finite_kasnerCircle5_coord0 (c_ω / sgn)) hω_fin
  exact ⟨p_ω, mem_kasnerStableSetVIVII5_of_tendsto_atTop
    (fun t ↦ by have hd := (hγ t (mem_univ t)).1; rwa [hasDerivWithinAt_univ] at hd)
    h0.2.2.1.ne' h0.2.2.2.ne hp_ω.1 hlim, hlim, ODE.omegaLimitSet_eq_singleton_of_tendsto hlim⟩

private theorem not_omegaLimitSet_subset_kasner_on_slice {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1)
    {K_s : Set (EuclideanSpace ℝ (Fin 5))} (hK_s : IsCompact K_s)
    {δ : ℝ → EuclideanSpace ℝ (Fin 5)} (hδ_sol : IsSolution5On v δ univ)
    (hδ_K : ∀ t ≥ (0 : ℝ), δ t ∈ K_s) (hn2 : δ 0 3 ≠ 0) (hn3 : δ 0 4 ≠ 0)
    (hsub_K : ODE.omegaLimitSet δ ⊆ {y ∈ kasnerCircle5 | y 0 = -1 / (2 * v)}) : False := by
  have hv_pos : 0 < v := by linarith [hv.1]
  obtain ⟨p, hp, hlim⟩ := ODE.exists_tendsto_atTop_of_omegaLimitSet_subset_finite
    hK_s (fun t _ ↦ (hδ_sol t (mem_univ t)).1.mono (subset_univ _) |>.continuousWithinAt)
    hδ_K (finite_kasnerCircle5_coord0 (-1 / (2 * v))) hsub_K
  have hst := mem_kasnerStableSetVIVII5_iff.mp (mem_kasnerStableSetVIVII5_of_tendsto_atTop
    (fun t ↦ by have hd := (hδ_sol t (mem_univ t)).1; rwa [hasDerivWithinAt_univ] at hd)
    hn2 hn3 hp.1 hlim)
  have hp1_sq : p 1 ^ 2 = (4 * v ^ 2 - 1) / (4 * v ^ 2) := by
    have := hp.1.2.2.2; rw [hp.2] at this; field_simp [hv_pos.ne'] at this ⊢; linarith
  have h_abs : Real.sqrt 3 * |p 1| ≤ 2 * v + p 0 := by
    rw [← abs_of_nonneg (Real.sqrt_nonneg 3), ← abs_mul]
    exact abs_le.mpr ⟨by linarith [hst.2.1], by linarith [hst.2.2]⟩
  have h_sq : (Real.sqrt 3 * |p 1|) ^ 2 ≤ (2 * v + p 0) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) h_abs 2
  rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs, hp1_sq, hp.2] at h_sq
  field_simp [hv_pos.ne'] at h_sq; ring_nf at h_sq
  have hneg : (4 * v ^ 2 - 1) * (v ^ 2 - 1) < 0 :=
    mul_neg_of_pos_of_neg (by nlinarith [hv.1]) (by nlinarith [hv.1, hv.2])
  linarith

/-- Proposition `lem:genVIalpha` (ii) forward limit on `Σ₊ = -1 / (2 v)` in
`BianchiVI0PosNeg1Five`. -/
theorem bianchiVI0PosNeg1_omegaLimitSet_supercritical_on_slice {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (h0 : γ 0 ∈ BianchiVI0PosNeg1Five) (hslice : γ 0 0 = -1 / (2 * v))
    (hne_p : γ 0 ≠ pVI05 v) :
    ODE.omegaLimitSet γ = period2CycleVI05 v := by
  have hv_pos : 0 < v := by linarith [hv.1]
  have hall := mem_bianchiVI0PosNeg1Five_of_isSolution5On convex_univ (mem_univ 0) hγ h0
  have hall_slice := sigmaPlus_eq_neg_inv_two_mul_of_isSolution5On hv_pos.ne' convex_univ
    (mem_univ 0) hγ h0.2.1 hslice
  let R : ℝ := Real.sqrt (4 * v ^ 2 - 1) / (2 * v)
  have hdisc : 0 < 4 * v ^ 2 - 1 := by nlinarith [hv.1]
  have hR_pos : 0 < R := div_pos (Real.sqrt_pos.mpr hdisc) (by linarith)
  have hR_sq : R ^ 2 = (4 * v ^ 2 - 1) / (4 * v ^ 2) := by
    dsimp [R]; rw [div_pow, Real.sq_sqrt hdisc.le]; ring
  have h_id : ∀ y : EuclideanSpace ℝ (Fin 5), constraint5 y = 0 → y 0 = -1 / (2 * v) →
      y 2 = 0 → 4 * (-y 3 * y 4) + y 1 ^ 2 + (y 3 + y 4) ^ 2 = R ^ 2 := by
    intro y hcon hy0 hy2
    have h1 := one_sub_sigmaSq5_of_n1_zero hcon hy2; rw [sigmaSq5_def, hy0] at h1
    have h2 : (y 3 - y 4) ^ 2 = 4 * (-y 3 * y 4) + (y 3 + y 4) ^ 2 := by ring
    rw [hR_sq]; field_simp [hv_pos.ne'] at h1 ⊢; linarith
  have hV0_lt : -γ 0 3 * γ 0 4 < R ^ 2 / 4 := by
    have hid0 := h_id (γ 0) h0.1 hslice h0.2.1
    by_contra hge; push Not at hge
    have hy1 : γ 0 1 = 0 := sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg (γ 0 1), sq_nonneg (γ 0 3 + γ 0 4)])
    have h34 : γ 0 3 + γ 0 4 = 0 := sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg (γ 0 1), sq_nonneg (γ 0 3 + γ 0 4)])
    have h3sq : (γ 0 3) ^ 2 = (Real.sqrt (4 * v ^ 2 - 1) / (4 * v)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hdisc.le]; rw [hR_sq] at hid0
      have h4 : γ 0 4 = -γ 0 3 := by linarith
      rw [hy1, h34, h4] at hid0; field_simp [hv_pos.ne'] at hid0 ⊢; linarith
    have hy3 : γ 0 3 = Real.sqrt (4 * v ^ 2 - 1) / (4 * v) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h3sq with hp | hn
      · exact hp
      · linarith [h0.2.2.1,
          div_nonneg (Real.sqrt_nonneg (4 * v ^ 2 - 1)) (by linarith : (0 : ℝ) ≤ 4 * v)]
    have hy4 : γ 0 4 = -Real.sqrt (4 * v ^ 2 - 1) / (4 * v) := by
      rw [neg_div, ← hy3]; linarith
    exact hne_p (euclidean_fin5_ext hslice hy1 h0.2.1 hy3 hy4)
  let c0 := PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ)
  let K_s : Set (EuclideanSpace ℝ (Fin 5)) := {y ∈ vi0Closure5 | y 0 = -1 / (2 * v)}
  have hK_s : IsCompact K_s :=
    isCompact_vi0Closure5.inter_right (isClosed_eq (c0 0) continuous_const)
  have hγ_s : ∀ t ≥ (0 : ℝ), γ t ∈ K_s ∧ HasDerivWithinAt γ (bianchi5VF v (γ t)) (Ici 0) t :=
    fun t _ ↦ ⟨⟨mem_vi0Closure5_iff.mpr ⟨(hall t (mem_univ t)).1, (hall t (mem_univ t)).2.1,
        (hall t (mem_univ t)).2.2.1.le, (hall t (mem_univ t)).2.2.2.le⟩,
      hall_slice t (mem_univ t)⟩, (hγ t (mem_univ t)).1.mono (subset_univ _)⟩
  let V : EuclideanSpace ℝ (Fin 5) → ℝ := fun y ↦ -y 3 * y 4
  let W : EuclideanSpace ℝ (Fin 5) → ℝ := fun y ↦ 8 * v * y 1 ^ 2 * (-y 3 * y 4)
  have hVd : ∀ t : ℝ, HasDerivAt (V ∘ γ) (-W (γ t)) t := fun t ↦ by
    have ht := (hγ t (mem_univ t)).1; rw [hasDerivWithinAt_univ] at ht
    refine ((hasDerivAt_n2_mul_n3 ht).neg.congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by dsimp [V]; ring)).congr_deriv ?_
    dsimp [W]; rw [sigmaSq5_def, hall_slice t (mem_univ t)]; field_simp [hv_pos.ne']; ring
  have hsub : ODE.omegaLimitSet γ ⊆ period2CycleVI05 v := by
    intro x₀ hx₀
    obtain ⟨z, hz0, hz_sol, hz_inv⟩ := ODE.exists_completeSol_mem_zeroSet_of_lasalle
      hK_s hγ_s (contDiff_bianchi5VF v).continuous.continuousOn
      (V := V) ((c0 3).neg.mul (c0 4)).continuousOn
      (W := W) (((continuous_const.mul ((c0 1).pow 2)).mul
        ((c0 3).neg.mul (c0 4))).continuousOn)
      (fun y hy ↦ by
        have hyV := mem_vi0Closure5_iff.mp hy.1
        exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
          (by nlinarith [hyV.2.2.1, hyV.2.2.2]))
      (vd := fun t ↦ -W (γ t)) (fun t _ ↦ (hVd t).hasDerivWithinAt) (fun _ _ ↦ le_rfl) hx₀
    have hV_dec : ∀ t ≥ (0 : ℝ), (V ∘ γ) t ≤ (V ∘ γ) 0 :=
      ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
        (fun t _ ↦ (hVd t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hVd t).hasDerivWithinAt) le_rfl fun t _ _ ↦
          neg_nonpos.mpr (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
            (by nlinarith [(hall t (mem_univ t)).2.2.1, (hall t (mem_univ t)).2.2.2]))
    have hVx0_lt : V x₀ < R ^ 2 / 4 := by
      obtain ⟨s, hs_top, hs_lim⟩ := ODE.mem_omegaLimitSet_iff_exists_seq.mp hx₀
      obtain ⟨k, hk⟩ := eventually_atTop.mp (hs_top.eventually (eventually_ge_atTop (0 : ℝ)))
      have hle : V x₀ ≤ V (γ 0) := le_of_tendsto
        ((((c0 3).neg.mul (c0 4)).continuousAt.tendsto).comp hs_lim)
        (eventually_atTop.mpr ⟨k, fun n hn ↦ hV_dec _ (hk n hn)⟩)
      dsimp [V] at hle ⊢; linarith
    have hzK := ODE.omegaLimitSet_subset_of_isCompact hK_s (t₀ := 0)
      (fun t ht ↦ (hγ_s t ht).1) hx₀
    have hzV := mem_vi0Closure5_iff.mp hzK.1
    refine ⟨hzV.1, hzK.2, hzV.2.1, hzV.2.2.1, hzV.2.2.2, ?_⟩
    by_contra hprod_ne
    have hV_pos : 0 < -x₀ 3 * x₀ 4 := by
      have : x₀ 3 * x₀ 4 < 0 := lt_of_le_of_ne
        (mul_nonpos_of_nonneg_of_nonpos hzV.2.2.1 hzV.2.2.2) hprod_ne
      linarith
    have hz_all := hz_sol.mem
    have hz0V := mem_vi0Closure5_iff.mp (hz_all 0).1.1
    have hz1 : ∀ s : ℝ, z s 1 = 0 := fun s ↦ by
      have hVs := (hz_inv s).2; have hWs := (hz_all s).2
      dsimp [W, V] at hWs hVs; rw [hVs] at hWs
      have h1 : 8 * v * z s 1 ^ 2 = 0 := (mul_eq_zero.mp hWs).resolve_right hV_pos.ne'
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left (by linarith))
    have hz_sum34 : z 0 3 + z 0 4 = 0 := by
      have heq := ((hasDerivAt_euclidean_iff.mp (hz_sol.hasDerivAt 0)) 1).unique
        (by simpa [hz1] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
      simp only [bianchi5VF_apply, Matrix.cons_val, shearForceMinus5_def, hz1 0,
        hz0V.2.1, mul_zero, zero_add] at heq
      have hdiff : z 0 4 - z 0 3 ≠ 0 := by
        have h3 : 0 < z 0 3 := lt_of_le_of_ne hz0V.2.2.1
          fun h ↦ by rw [hz0] at h; rw [← h] at hV_pos; norm_num at hV_pos
        have h4 : z 0 4 < 0 := lt_of_le_of_ne hz0V.2.2.2
          fun h ↦ by rw [hz0] at h; rw [h] at hV_pos; norm_num at hV_pos
        linarith
      have hrt3 : 2 * Real.sqrt 3 * (z 0 4 - z 0 3) ≠ 0 := mul_ne_zero
        (mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num))) hdiff
      linarith [(mul_eq_zero.mp heq).resolve_left hrt3]
    have hid := h_id (z 0) hz0V.1 (hz_all 0).1.2 hz0V.2.1
    rw [hz1 0, hz_sum34, hz0] at hid
    dsimp [V] at hVx0_lt; linarith
  let qPlus : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![-1 / (2 * v), R, 0, 0, 0]
  let qMinus : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![-1 / (2 * v), -R, 0, 0, 0]
  have hqPlus_mem : qPlus ∈ period2CycleVI05 v := by
    refine ⟨?_, rfl, rfl, le_rfl, le_rfl, zero_mul 0⟩
    rw [constraint5_def, sigmaSq5_def, omegaK5_def]
    simp only [qPlus, Matrix.cons_val, hR_sq]; field_simp [hv_pos.ne']; ring
  have hqMinus_mem : qMinus ∈ period2CycleVI05 v := by
    refine ⟨?_, rfl, rfl, le_rfl, le_rfl, zero_mul 0⟩
    rw [constraint5_def, sigmaSq5_def, omegaK5_def]
    simp only [qMinus, Matrix.cons_val, neg_sq, hR_sq]; field_simp [hv_pos.ne']; ring
  have h_arc1_cov : ∀ {δ : ℝ → EuclideanSpace ℝ (Fin 5)},
      IsSolution5On v δ univ → (∀ t ≥ (0 : ℝ), δ t ∈ K_s) →
      ODE.omegaLimitSet δ ⊆ period2CycleVI05 v →
      ∀ x₀ ∈ ODE.omegaLimitSet δ, 0 < x₀ 3 →
      {y ∈ period2CycleVI05 v | y 4 = 0} ⊆ ODE.omegaLimitSet δ := by
    intro δ hδ_sol hδ_K hδ_sub x₀ hx₀ hx₀3
    obtain ⟨z, hz0, hz_sol⟩ := ODE.exists_completeSol_mem_omegaLimitSet_of_isCompact
      hK_s (contDiff_bianchi5VF v).continuous.continuousOn
      (fun t ht ↦ ⟨hδ_K t ht, (hδ_sol t (mem_univ t)).1.mono (subset_univ _)⟩) hx₀
    have hz_in : ∀ t : ℝ, z t ∈ period2CycleVI05 v := fun t ↦ hδ_sub (hz_sol.mem t)
    have hz_sol5 : IsSolution5On v z univ := fun t _ ↦
      ⟨(hz_sol.hasDerivAt t).hasDerivWithinAt, (hz_in t).1⟩
    have hz3_pos : ∀ t : ℝ, 0 < z t 3 := fun t ↦ lt_of_le_of_ne (hz_in t).2.2.2.1
      (n2_ne_zero_of_isODE5On convex_univ (mem_univ 0) hz_sol5.isODE5On
        (by rw [hz0]; exact hx₀3.ne') t (mem_univ t)).symm
    have hz4_eq : ∀ t : ℝ, z t 4 = 0 := fun t ↦
      (mul_eq_zero.mp (hz_in t).2.2.2.2.2).resolve_left (hz3_pos t).ne'
    have hcz_mem : (cycle5 ∘ z) 0 ∈ BianchiII1Five := mem_bianchiII1Five_iff.mpr
      ⟨constraint5_cycle5 (z 0) ▸ (hz_in 0).1, by simp [cycle5_apply, (hz3_pos 0).ne'],
        by simp [cycle5_apply, hz4_eq 0], by simp [cycle5_apply, (hz_in 0).2.2.1]⟩
    obtain ⟨⟨p_ω, hp_ω, hl_ω, _⟩, ⟨p_α, hp_α, hl_α, _⟩⟩ :=
      tendsto_bianchiII1Five_atTop_and_atBot ⟨by linarith [hv.1], hv.2⟩
        (isSolution5On_comp_cycle5_iff.mpr hz_sol5) hcz_mem
    let e_ω := cycle5.symm p_ω
    let e_α := cycle5.symm p_α
    have hl_ω' : Tendsto z atTop (𝓝 e_ω) :=
      (tendsto_comp_equiv_iff cycle5 (f := id) (p := e_ω)).mp
        (by simpa [Function.comp_def, e_ω, cycle5.apply_symm_apply] using hl_ω)
    have hl_α' : Tendsto z atBot (𝓝 e_α) :=
      (tendsto_comp_equiv_iff cycle5 (f := id) (p := e_α)).mp
        (by simpa [Function.comp_def, e_α, cycle5.apply_symm_apply] using hl_α)
    have heω_mem : e_ω ∈ ODE.omegaLimitSet δ := (ODE.isClosed_omegaLimitSet δ).mem_of_tendsto
      hl_ω' (Eventually.of_forall hz_sol.mem)
    have heα_mem : e_α ∈ ODE.omegaLimitSet δ := (ODE.isClosed_omegaLimitSet δ).mem_of_tendsto
      hl_α' (Eventually.of_forall hz_sol.mem)
    have he_eq : ∀ e ∈ ODE.omegaLimitSet δ, e 3 = 0 → e 4 = 0 → e = qPlus ∨ e = qMinus := by
      intro e he h3 h4
      have heP := hδ_sub he; have hid := h_id e heP.1 heP.2.1 heP.2.2.1; rw [h3, h4] at hid
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : e 1 ^ 2 = R ^ 2) with h1 | h1
      · exact Or.inl (euclidean_fin5_ext heP.2.1 h1 heP.2.2.1 h3 h4)
      · exact Or.inr (euclidean_fin5_ext heP.2.1 h1 heP.2.2.1 h3 h4)
    have heωK : e_ω ∈ kasnerCircle5 := mem_kasnerCircle5_cycle5_symm_iff.mpr hp_ω.1
    have heαK : e_α ∈ kasnerCircle5 := mem_kasnerCircle5_cycle5_symm_iff.mpr hp_α.1
    have hne_e : e_ω ≠ e_α := fun heq ↦ by
      have hp_eq : p_ω = p_α := by
        simpa [e_ω, e_α, cycle5.apply_symm_apply] using congrArg cycle5 heq
      have h1 : p_ω 0 < v := by by_contra hle; push Not at hle; exact hp_ω.2 ⟨hp_ω.1, hle⟩
      rw [← hp_eq] at hp_α; linarith [hp_α.2]
    have hq_both : qPlus ∈ ODE.omegaLimitSet δ ∧ qMinus ∈ ODE.omegaLimitSet δ := by
      rcases he_eq e_ω heω_mem heωK.2.1 heωK.2.2.1 with hω_p | hω_m <;>
        rcases he_eq e_α heα_mem heαK.2.1 heαK.2.2.1 with hα_p | hα_m
      · exact absurd (hω_p.trans hα_p.symm) hne_e
      · exact ⟨hω_p ▸ heω_mem, hα_m ▸ heα_mem⟩
      · exact ⟨hα_p ▸ heα_mem, hω_m ▸ heω_mem⟩
      · exact absurd (hω_m.trans hα_m.symm) hne_e
    intro y ⟨hyP, hy4⟩
    have hid_y := h_id y hyP.1 hyP.2.1 hyP.2.2.1; rw [hy4] at hid_y
    have hy1_sq : y 1 ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (y 3)]
    have hy1_bd : -R ≤ y 1 ∧ y 1 ≤ R := ⟨by nlinarith [sq_nonneg (y 1 + R)],
      by nlinarith [sq_nonneg (y 1 - R)]⟩
    have h_eq_y : ∀ x : EuclideanSpace ℝ (Fin 5), x ∈ period2CycleVI05 v → x 4 = 0 →
        x 1 = y 1 → x = y := fun x hxP hx4 hx1 ↦ by
      have hid_x := h_id x hxP.1 hxP.2.1 hxP.2.2.1; rw [hx4, hx1] at hid_x
      have hx3 : x 3 = y 3 := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : x 3 ^ 2 = y 3 ^ 2) with h | h
        · exact h
        · linarith [hxP.2.2.2.1, hyP.2.2.2.1]
      exact euclidean_fin5_ext (hxP.2.1.trans hyP.2.1.symm) hx1
        (hxP.2.2.1.trans hyP.2.2.1.symm) hx3 (hx4.trans hy4.symm)
    rcases eq_or_lt_of_le hy1_bd.1 with h_eq_m | h_gt_m
    · exact (h_eq_y qMinus hqMinus_mem rfl (by simp [qMinus, h_eq_m])) ▸ hq_both.2
    rcases eq_or_lt_of_le hy1_bd.2 with h_eq_p | h_lt_p
    · exact (h_eq_y qPlus hqPlus_mem rfl (by simp [qPlus, h_eq_p])) ▸ hq_both.1
    have hcont1 : Continuous (fun t ↦ z t 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ) 1).comp hz_sol.continuous
    have he_sets : ({e_ω 1, e_α 1} : Set ℝ) = {R, -R} := by
      rcases he_eq e_ω heω_mem heωK.2.1 heωK.2.2.1 with hω_p | hω_m <;>
        rcases he_eq e_α heα_mem heαK.2.1 heαK.2.2.1 with hα_p | hα_m
      · exact absurd (hω_p.trans hα_p.symm) hne_e
      · simp [hω_p, hα_m, qPlus, qMinus]
      · simp [hω_m, hα_p, qPlus, qMinus, pair_comm]
      · exact absurd (hω_m.trans hα_m.symm) hne_e
    have h_ex_lt : ∃ T₁ : ℝ, z T₁ 1 < y 1 := by
      have hmR : -R ∈ ({e_ω 1, e_α 1} : Set ℝ) := by rw [he_sets]; exact Or.inr rfl
      rcases hmR with h1 | h2
      · obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
          (((tendsto_euclidean_iff.mp hl_ω') 1).eventually (Iio_mem_nhds (h1 ▸ h_gt_m)))
        exact ⟨T₁, hT₁ T₁ le_rfl⟩
      · obtain ⟨T₁, hT₁⟩ := eventually_atBot.mp
          (((tendsto_euclidean_iff.mp hl_α') 1).eventually (Iio_mem_nhds (h2 ▸ h_gt_m)))
        exact ⟨T₁, hT₁ T₁ le_rfl⟩
    have h_ex_gt : ∃ T₂ : ℝ, y 1 < z T₂ 1 := by
      have hpR : R ∈ ({e_ω 1, e_α 1} : Set ℝ) := by rw [he_sets]; exact Or.inl rfl
      rcases hpR with h1 | h2
      · obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
          (((tendsto_euclidean_iff.mp hl_ω') 1).eventually (Ioi_mem_nhds (h1 ▸ h_lt_p)))
        exact ⟨T₂, hT₂ T₂ le_rfl⟩
      · obtain ⟨T₂, hT₂⟩ := eventually_atBot.mp
          (((tendsto_euclidean_iff.mp hl_α') 1).eventually (Ioi_mem_nhds (h2 ▸ h_lt_p)))
        exact ⟨T₂, hT₂ T₂ le_rfl⟩
    obtain ⟨T₁, hT₁⟩ := h_ex_lt; obtain ⟨T₂, hT₂⟩ := h_ex_gt
    rcases le_total T₁ T₂ with h12 | h21
    · obtain ⟨t, _, ht⟩ := intermediate_value_Icc h12 hcont1.continuousOn ⟨hT₁.le, hT₂.le⟩
      exact (h_eq_y (z t) (hz_in t) (hz4_eq t) ht) ▸ hz_sol.mem t
    · obtain ⟨t, _, ht⟩ := intermediate_value_Icc' h21 hcont1.continuousOn ⟨hT₁.le, hT₂.le⟩
      exact (h_eq_y (z t) (hz_in t) (hz4_eq t) ht) ▸ hz_sol.mem t
  let σ : EuclideanSpace ℝ (Fin 5) ≃L[ℝ] EuclideanSpace ℝ (Fin 5) := negN5.trans swap23Five
  have hσ_apply : ∀ y : EuclideanSpace ℝ (Fin 5),
      σ y = WithLp.toLp 2 ![y 0, -y 1, -y 2, -y 4, -y 3] := fun _ ↦
    euclidean_fin5_ext rfl rfl rfl rfl rfl
  have hσ_qPlus : σ qPlus = qMinus := by
    rw [hσ_apply]; exact euclidean_fin5_ext rfl rfl (by simp [qPlus, qMinus])
      (by simp [qPlus, qMinus]) (by simp [qPlus, qMinus])
  have hσ_qMinus : σ qMinus = qPlus := by
    rw [hσ_apply]; exact euclidean_fin5_ext rfl (by simp [qPlus, qMinus])
      (by simp [qPlus, qMinus]) (by simp [qPlus, qMinus]) (by simp [qPlus, qMinus])
  have h_ex_n2_gen : ∀ {δ : ℝ → EuclideanSpace ℝ (Fin 5)},
      IsSolution5On v δ univ → (∀ t : ℝ, δ t ∈ BianchiVI0PosNeg1Five) →
      (∀ t ≥ (0 : ℝ), δ t ∈ K_s) → ODE.omegaLimitSet δ ⊆ period2CycleVI05 v →
      -δ 0 3 * δ 0 4 < R ^ 2 / 4 →
      ∃ x₀ ∈ ODE.omegaLimitSet δ, 0 < x₀ 3 := by
    intro δ hδ_sol hδ_vi0 hδ_K hδ_sub hV0_δ
    by_contra hall_n2; push Not at hall_n2
    have h3_zero : ∀ x ∈ ODE.omegaLimitSet δ, x 3 = 0 := fun x hx ↦
      le_antisymm (hall_n2 x hx) (hδ_sub hx).2.2.2.1
    have hex_n3 : ∃ x₄ ∈ ODE.omegaLimitSet δ, x₄ 4 < 0 := by
      by_contra hall_n3; push Not at hall_n3
      refine not_omegaLimitSet_subset_kasner_on_slice hv hK_s hδ_sol hδ_K
        (hδ_vi0 0).2.2.1.ne' (hδ_vi0 0).2.2.2.ne fun x hx ↦ ?_
      have hxP := hδ_sub hx
      have hx4 : x 4 = 0 := le_antisymm hxP.2.2.2.2.1 (hall_n3 x hx)
      have h1 := one_sub_sigmaSq5_of_n1_zero hxP.1 hxP.2.2.1
      rw [sigmaSq5_def, h3_zero x hx, hx4] at h1
      exact ⟨⟨hxP.2.2.1, h3_zero x hx, hx4, by linarith⟩, hxP.2.1⟩
    obtain ⟨x₄, hx₄, hx₄4⟩ := hex_n3
    have hσδ_sol : IsSolution5On v (σ ∘ δ) univ :=
      isSolution5On_comp_swap23Five_iff.mpr (isSolution5On_comp_negN5_iff.mpr hδ_sol)
    have hσδ_K : ∀ t ≥ (0 : ℝ), (σ ∘ δ) t ∈ K_s := fun t ht ↦ by
      have htK := hδ_K t ht; have htv := hδ_vi0 t
      refine ⟨mem_vi0Closure5_iff.mpr ⟨?_, by simp [Function.comp_apply, hσ_apply, htv.2.1],
          by simp [Function.comp_apply, hσ_apply, htv.2.2.2.le],
          by simp [Function.comp_apply, hσ_apply, htv.2.2.1.le]⟩,
        by simp [Function.comp_apply, hσ_apply, htK.2]⟩
      rw [Function.comp_apply, hσ_apply, constraint5_def, sigmaSq5_def, omegaK5_def]
      have h1 := htv.1; rw [constraint5_def, sigmaSq5_def, omegaK5_def] at h1
      simp only [Matrix.cons_val]; linarith
    have hσδ_sub : ODE.omegaLimitSet (σ ∘ δ) ⊆ period2CycleVI05 v := fun y hy ↦ by
      rw [omegaLimitSet_comp_equiv] at hy; obtain ⟨w, hw, rfl⟩ := hy; have hwP := hδ_sub hw
      refine ⟨?_, by simp [hσ_apply, hwP.2.1], by simp [hσ_apply, hwP.2.2.1],
        by simp [hσ_apply, hwP.2.2.2.2.1], by simp [hσ_apply, hwP.2.2.2.1],
        by simp only [hσ_apply, Matrix.cons_val]; linear_combination hwP.2.2.2.2.2⟩
      rw [hσ_apply, constraint5_def, sigmaSq5_def, omegaK5_def]
      have h1 := hwP.1; rw [constraint5_def, sigmaSq5_def, omegaK5_def] at h1
      simp only [Matrix.cons_val]; linarith
    have hσx₄_mem : σ x₄ ∈ ODE.omegaLimitSet (σ ∘ δ) := by
      rw [omegaLimitSet_comp_equiv]; exact ⟨x₄, hx₄, rfl⟩
    have h_arc_σ := h_arc1_cov hσδ_sol hσδ_K hσδ_sub (σ x₄) hσx₄_mem
      (by simp [hσ_apply, hx₄4])
    have hqP_ω : qPlus ∈ ODE.omegaLimitSet δ := by
      have hm := h_arc_σ ⟨hqMinus_mem, rfl⟩
      rw [omegaLimitSet_comp_equiv] at hm; obtain ⟨w, hw, hw_eq⟩ := hm
      exact (σ.injective (hw_eq.trans hσ_qPlus.symm)) ▸ hw
    have hqM_ω : qMinus ∈ ODE.omegaLimitSet δ := by
      have hm := h_arc_σ ⟨hqPlus_mem, rfl⟩
      rw [omegaLimitSet_comp_equiv] at hm; obtain ⟨w, hw, hw_eq⟩ := hm
      exact (σ.injective (hw_eq.trans hσ_qMinus.symm)) ▸ hw
    have hδ_cont : Continuous δ := continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivWithinAt_univ.mp (hδ_sol t (mem_univ t)).1).continuousAt
    have hδ1_cont : Continuous (fun t ↦ δ t 1) := (c0 1).comp hδ_cont
    have hVδ_dec : ∀ t ≥ (0 : ℝ), -δ t 3 * δ t 4 ≤ -δ 0 3 * δ 0 4 := by
      have hVdδ : ∀ t : ℝ, HasDerivAt (fun τ ↦ -δ τ 3 * δ τ 4)
          (-(8 * v * δ t 1 ^ 2 * (-δ t 3 * δ t 4))) t := fun t ↦ by
        have ht := (hδ_sol t (mem_univ t)).1; rw [hasDerivWithinAt_univ] at ht
        refine ((hasDerivAt_n2_mul_n3 ht).neg.congr_of_eventuallyEq
          (Eventually.of_forall fun τ ↦ by dsimp; ring)).congr_deriv ?_
        have hδ0 : δ t 0 = -1 / (2 * v) := sigmaPlus_eq_neg_inv_two_mul_of_isSolution5On
          hv_pos.ne' convex_univ (mem_univ 0) hδ_sol (hδ_vi0 0).2.1 (hδ_K 0 le_rfl).2
          t (mem_univ t)
        rw [sigmaSq5_def, hδ0]; field_simp [hv_pos.ne']; ring
      exact ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
        (fun t _ ↦ (hVdδ t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hVdδ t).hasDerivWithinAt) le_rfl fun t _ _ ↦
          neg_nonpos.mpr (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
            (by nlinarith [(hδ_vi0 t).2.2.1, (hδ_vi0 t).2.2.2]))
    let c_bd : ℝ := Real.sqrt (R ^ 2 - 4 * (-δ 0 3 * δ 0 4))
    have hc_bd_pos : 0 < c_bd := Real.sqrt_pos.mpr (by linarith)
    have h_cross : ∀ k : ℕ, ∃ t ≥ (k : ℝ), c_bd ≤ δ t 3 + δ t 4 := fun k ↦ by
      obtain ⟨sp, hsp_top, hsp_lim⟩ := ODE.mem_omegaLimitSet_iff_exists_seq.mp hqP_ω
      obtain ⟨sm, hsm_top, hsm_lim⟩ := ODE.mem_omegaLimitSet_iff_exists_seq.mp hqM_ω
      have hqM1 : qMinus 1 < -R / 2 := by simp [qMinus]; linarith
      obtain ⟨nm, hnm⟩ := eventually_atTop.mp
        ((hsm_top.eventually (eventually_ge_atTop (k : ℝ))).and
          (((tendsto_euclidean_iff.mp hsm_lim) 1).eventually (Iio_mem_nhds hqM1)))
      let t₁ := sm nm
      have ht₁_k : (k : ℝ) ≤ t₁ := (hnm nm le_rfl).1
      have ht₁_1 : δ t₁ 1 < -R / 2 := (hnm nm le_rfl).2
      have hqP1 : R / 2 < qPlus 1 := by simp [qPlus]; linarith
      obtain ⟨np, hnp⟩ := eventually_atTop.mp
        ((hsp_top.eventually (eventually_ge_atTop t₁)).and
          (((tendsto_euclidean_iff.mp hsp_lim) 1).eventually (Ioi_mem_nhds hqP1)))
      let t₂ := sp np
      have ht₁₂ : t₁ ≤ t₂ := (hnp np le_rfl).1
      have ht₂_1 : R / 2 < δ t₂ 1 := (hnp np le_rfl).2
      let S_k : Set ℝ := {t ∈ Icc t₁ t₂ | δ t 1 ≤ 0}
      have hS_comp : IsCompact S_k :=
        isCompact_Icc.inter_right (isClosed_le hδ1_cont continuous_const)
      have ht₁_S : t₁ ∈ S_k := ⟨left_mem_Icc.mpr ht₁₂, by linarith⟩
      let ts := sSup S_k
      have hts_S : ts ∈ S_k := hS_comp.sSup_mem ⟨t₁, ht₁_S⟩
      have hts_lt : ts < t₂ := lt_of_le_of_ne hts_S.1.2 fun heq ↦ by
        have := hts_S.2; rw [heq] at this; linarith
      have h_pos_after : ∀ t ∈ Ioc ts t₂, 0 < δ t 1 := fun t ht ↦ by
        by_contra hle; push Not at hle
        have : t ≤ ts := le_csSup hS_comp.bddAbove ⟨⟨hts_S.1.1.trans ht.1.le, ht.2⟩, hle⟩
        linarith [ht.1]
      have hts_zero : δ ts 1 = 0 := by
        refine le_antisymm hts_S.2 ?_
        have h_lim_r : Tendsto (fun t ↦ δ t 1) (𝓝[>] ts) (𝓝 (δ ts 1)) :=
          hδ1_cont.continuousWithinAt
        have hev : ∀ᶠ t in 𝓝[>] ts, 0 ≤ δ t 1 :=
          eventually_nhdsWithin_iff.mpr (Filter.Eventually.mono (Iio_mem_nhds hts_lt)
            fun t ht_lt ht_gt ↦ (h_pos_after t ⟨ht_gt, ht_lt.le⟩).le)
        exact ge_of_tendsto h_lim_r hev
      have hd1_ts : HasDerivAt (fun t ↦ δ t 1) (bianchi5VF v (δ ts) 1) ts := by
        have hd := (hδ_sol ts (mem_univ ts)).1; rw [hasDerivWithinAt_univ] at hd
        exact (hasDerivAt_euclidean_iff.mp hd) 1
      have hd1_nn : 0 ≤ bianchi5VF v (δ ts) 1 := by
        have hslope : Tendsto (slope (fun t ↦ δ t 1) ts) (𝓝[>] ts)
            (𝓝 (bianchi5VF v (δ ts) 1)) := by
          have h :=
            hasDerivWithinAt_iff_tendsto_slope.mp (hd1_ts.hasDerivWithinAt (s := Ioi ts))
          simpa [sdiff_singleton_eq_self (notMem_Ioi.mpr le_rfl)] using h
        have hev : ∀ᶠ t in 𝓝[>] ts, 0 ≤ slope (fun t ↦ δ t 1) ts t :=
          eventually_nhdsWithin_iff.mpr (Filter.Eventually.mono (Iio_mem_nhds hts_lt)
            fun t ht_lt ht_gt ↦ by
              have hgt : ts < t := mem_Ioi.mp ht_gt
              rw [slope_def_field, hts_zero, sub_zero]
              exact div_nonneg (h_pos_after t ⟨ht_gt, ht_lt.le⟩).le (by linarith))
        exact ge_of_tendsto hslope hev
      have hsum_nn : 0 ≤ δ ts 3 + δ ts 4 := by
        simp only [bianchi5VF_apply, Matrix.cons_val, shearForceMinus5_def, hts_zero,
          (hδ_vi0 ts).2.1, mul_zero, zero_add] at hd1_nn
        have hrt : 0 < 2 * Real.sqrt 3 * (δ ts 3 - δ ts 4) := mul_pos
          (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))
          (by linarith [(hδ_vi0 ts).2.2.1, (hδ_vi0 ts).2.2.2])
        have hprod : 0 ≤ 2 * Real.sqrt 3 * (δ ts 3 - δ ts 4) * (δ ts 3 + δ ts 4) := by
          have hrew : 2 * Real.sqrt 3 * (δ ts 4 - δ ts 3) * (0 - δ ts 3 - δ ts 4) =
              2 * Real.sqrt 3 * (δ ts 3 - δ ts 4) * (δ ts 3 + δ ts 4) := by ring
          linarith
        exact nonneg_of_mul_nonneg_right hprod hrt
      have hts_nn : 0 ≤ ts := (Nat.cast_nonneg k).trans (ht₁_k.trans hts_S.1.1)
      have hid_ts := h_id (δ ts) (hδ_vi0 ts).1 (hδ_K ts hts_nn).2 (hδ_vi0 ts).2.1
      rw [hts_zero] at hid_ts
      have hsq_ge : c_bd ^ 2 ≤ (δ ts 3 + δ ts 4) ^ 2 := by
        dsimp [c_bd]; rw [Real.sq_sqrt (by linarith)]; linarith [hVδ_dec ts hts_nn]
      refine ⟨ts, ht₁_k.trans hts_S.1.1, ?_⟩
      nlinarith [sq_nonneg ((δ ts 3 + δ ts 4) - c_bd)]
    choose t_seq ht_ge ht_sum using h_cross
    obtain ⟨w, hwK, φ, hφ_mono, hφ_lim⟩ := hK_s.tendsto_subseq fun k ↦ hδ_K (t_seq k)
      ((Nat.cast_nonneg k).trans (ht_ge k))
    have ht_top : Tendsto (t_seq ∘ φ) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ ht_ge (φ k))
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
    have hw_ω : w ∈ ODE.omegaLimitSet δ :=
      ODE.mem_omegaLimitSet_iff_exists_seq.mpr ⟨t_seq ∘ φ, ht_top, hφ_lim⟩
    have hw_sum : c_bd ≤ w 3 + w 4 := ge_of_tendsto
      (((c0 3).add (c0 4)).continuousAt.tendsto.comp hφ_lim)
      (Eventually.of_forall fun k ↦ ht_sum (φ k))
    have hwP := hδ_sub hw_ω
    linarith [h3_zero w hw_ω, hwP.2.2.2.2.1]
  obtain ⟨x₀, hx₀, hx₀3⟩ := h_ex_n2_gen hγ (fun t ↦ hall t (mem_univ t))
    (fun t ht ↦ (hγ_s t ht).1) hsub hV0_lt
  have h_arc1_sub : {y ∈ period2CycleVI05 v | y 4 = 0} ⊆ ODE.omegaLimitSet γ :=
    h_arc1_cov hγ (fun t ht ↦ (hγ_s t ht).1) hsub x₀ hx₀ hx₀3
  have hσ_sol : IsSolution5On v (σ ∘ γ) univ :=
    isSolution5On_comp_swap23Five_iff.mpr (isSolution5On_comp_negN5_iff.mpr hγ)
  have hσ_vi0 : ∀ t : ℝ, (σ ∘ γ) t ∈ BianchiVI0PosNeg1Five := fun t ↦ by
    have ht := hall t (mem_univ t)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Function.comp_apply, hσ_apply, constraint5_def, sigmaSq5_def, omegaK5_def]
      have h1 := ht.1; rw [constraint5_def, sigmaSq5_def, omegaK5_def] at h1
      simp only [Matrix.cons_val]; linarith
    · simp [Function.comp_apply, hσ_apply, ht.2.1]
    · simp [Function.comp_apply, hσ_apply, ht.2.2.2]
    · simp [Function.comp_apply, hσ_apply, ht.2.2.1]
  have hσ_K : ∀ t ≥ (0 : ℝ), (σ ∘ γ) t ∈ K_s := fun t _ ↦
    ⟨mem_vi0Closure5_iff.mpr ⟨(hσ_vi0 t).1, (hσ_vi0 t).2.1,
        (hσ_vi0 t).2.2.1.le, (hσ_vi0 t).2.2.2.le⟩,
      by simp [Function.comp_apply, hσ_apply, hall_slice t (mem_univ t)]⟩
  have hσ_sub : ODE.omegaLimitSet (σ ∘ γ) ⊆ period2CycleVI05 v := fun y hy ↦ by
    rw [omegaLimitSet_comp_equiv] at hy; obtain ⟨w, hw, rfl⟩ := hy; have hwP := hsub hw
    refine ⟨?_, by simp [hσ_apply, hwP.2.1], by simp [hσ_apply, hwP.2.2.1],
      by simp [hσ_apply, hwP.2.2.2.2.1], by simp [hσ_apply, hwP.2.2.2.1],
      by simp only [hσ_apply, Matrix.cons_val]; linear_combination hwP.2.2.2.2.2⟩
    rw [hσ_apply, constraint5_def, sigmaSq5_def, omegaK5_def]
    have h1 := hwP.1; rw [constraint5_def, sigmaSq5_def, omegaK5_def] at h1
    simp only [Matrix.cons_val]; linarith
  have hσ_V0 : -(σ ∘ γ) 0 3 * (σ ∘ γ) 0 4 < R ^ 2 / 4 := by
    simp only [Function.comp_apply, hσ_apply, Matrix.cons_val]; linarith
  obtain ⟨y₀, hy₀, hy₀3⟩ := h_ex_n2_gen hσ_sol hσ_vi0 hσ_K hσ_sub hσ_V0
  have h_arc2_σ : {y ∈ period2CycleVI05 v | y 4 = 0} ⊆ ODE.omegaLimitSet (σ ∘ γ) :=
    h_arc1_cov hσ_sol hσ_K hσ_sub y₀ hy₀ hy₀3
  refine Subset.antisymm hsub fun y hyP ↦ ?_
  rcases mul_eq_zero.mp hyP.2.2.2.2.2 with hy3 | hy4
  · have hσy_mem : σ y ∈ {z ∈ period2CycleVI05 v | z 4 = 0} := by
      refine ⟨⟨?_, by simp [hσ_apply, hyP.2.1], by simp [hσ_apply, hyP.2.2.1],
        by simp [hσ_apply, hyP.2.2.2.2.1], by simp [hσ_apply, hy3], by simp [hσ_apply, hy3]⟩,
        by simp [hσ_apply, hy3]⟩
      rw [hσ_apply, constraint5_def, sigmaSq5_def, omegaK5_def]
      have h1 := hyP.1; rw [constraint5_def, sigmaSq5_def, omegaK5_def] at h1
      simp only [Matrix.cons_val]; linarith
    have hσy_ω := h_arc2_σ hσy_mem
    rw [omegaLimitSet_comp_equiv] at hσy_ω; obtain ⟨w, hw, hw_eq⟩ := hσy_ω
    exact (σ.injective hw_eq) ▸ hw
  · exact h_arc1_sub ⟨hyP, hy4⟩

/-- Full Proposition `lem:genVIalpha` (ii) on `BianchiVI0PosNeg1Five`. -/
theorem bianchiVI0PosNeg1_limitSets_supercritical {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (h0 : γ 0 ∈ BianchiVI0PosNeg1Five) :
    (Tendsto γ atBot (𝓝 (pVI05 v)) ∧ ODE.alphaLimitSet γ = {pVI05 v}) ∧
      ((γ 0 = pVI05 v ∧ Tendsto γ atTop (𝓝 (pVI05 v)) ∧ ODE.omegaLimitSet γ = {pVI05 v}) ∨
       (γ 0 ≠ pVI05 v ∧ γ 0 0 = -1 / (2 * v) ∧ ODE.omegaLimitSet γ = period2CycleVI05 v) ∨
       (γ 0 0 ≠ -1 / (2 * v) ∧ ∃ p_ω ∈ kasnerStableSetVIVII5 v,
          Tendsto γ atTop (𝓝 p_ω) ∧ ODE.omegaLimitSet γ = {p_ω})) := by
  refine ⟨bianchiVI0PosNeg1_alphaLimitSet_supercritical hv hγ h0, ?_⟩
  by_cases hslice : γ 0 0 = -1 / (2 * v)
  · by_cases hp : γ 0 = pVI05 v
    · have hconst : γ = fun _ ↦ pVI05 v :=
        ODE.eq_of_isCompleteODESol_of_locallyLipschitzOn (Ω := univ)
          (((contDiff_bianchi5VF v).of_le le_top).contDiffOn.locallyLipschitzOn convex_univ)
          ⟨fun _ ↦ mem_univ _, fun t ↦ by
            have hd := (hγ t (mem_univ t)).1; rwa [hasDerivWithinAt_univ] at hd⟩
          ⟨fun _ ↦ mem_univ _, fun t ↦ (hasDerivAt_const t (pVI05 v)).congr_deriv
            (bianchi5VF_pVI05 (by linarith [hv.1])).symm⟩ (t₀ := 0) hp
      have hlim : Tendsto γ atTop (𝓝 (pVI05 v)) := hconst ▸ tendsto_const_nhds
      exact Or.inl ⟨hp, hlim, ODE.omegaLimitSet_eq_singleton_of_tendsto hlim⟩
    · exact Or.inr (Or.inl ⟨hp, hslice,
        bianchiVI0PosNeg1_omegaLimitSet_supercritical_on_slice hv hγ h0 hslice hp⟩)
  · exact Or.inr (Or.inr ⟨hslice,
      bianchiVI0PosNeg1_omegaLimitSet_supercritical_off_slice hv hγ h0 hslice⟩)

/-- Full Proposition `lem:genVIalpha` (ii) on `BianchiVI0Slot1Five`. -/
theorem bianchiVI0Slot1_limitSets_supercritical {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (h0 : γ 0 ∈ BianchiVI0Slot1Five) :
    (∃ p_α ∈ ({pVI05 v, negN5 (pVI05 v)} : Set _),
        Tendsto γ atBot (𝓝 p_α) ∧ ODE.alphaLimitSet γ = {p_α}) ∧
      ((∃ p_eq ∈ ({pVI05 v, negN5 (pVI05 v)} : Set _),
          γ 0 = p_eq ∧ Tendsto γ atTop (𝓝 p_eq) ∧ ODE.omegaLimitSet γ = {p_eq}) ∨
       (γ 0 ∉ ({pVI05 v, negN5 (pVI05 v)} : Set _) ∧ γ 0 0 = -1 / (2 * v) ∧
          (ODE.omegaLimitSet γ = period2CycleVI05 v ∨
           ODE.omegaLimitSet γ = negN5 '' period2CycleVI05 v) ∧
          ODE.omegaLimitSet γ ⊆ period2Cycle5 v) ∨
       (γ 0 0 ≠ -1 / (2 * v) ∧ ∃ p_ω ∈ kasnerStableSetVIVII5 v,
          Tendsto γ atTop (𝓝 p_ω) ∧ ODE.omegaLimitSet γ = {p_ω})) := by
  have h_sub_p2 : negN5 '' period2CycleVI05 v ⊆ period2Cycle5 v := by
    rintro _ ⟨y, hyP, rfl⟩
    exact ⟨constraint5_negN5 y ▸ hyP.1, hyP.2.1, by simp [hyP.2.2.1],
      by simp only [negN5_apply, Matrix.cons_val]; linear_combination hyP.2.2.2.2.2⟩
  rcases mem_bianchiVI0Slot1Five_iff_negN5.mp h0 with hpos | hneg
  · obtain ⟨hα, hω⟩ := bianchiVI0PosNeg1_limitSets_supercritical hv hγ hpos
    refine ⟨⟨pVI05 v, Or.inl rfl, hα⟩, ?_⟩
    rcases hω with ⟨hp, hlim, hset⟩ | ⟨hne_p, hsl, hset⟩ | ⟨hsl, hrest⟩
    · exact Or.inl ⟨pVI05 v, Or.inl rfl, hp, hlim, hset⟩
    · refine Or.inr
        (Or.inl ⟨?_, hsl, Or.inl hset, hset ▸ period2CycleVI05_subset_period2Cycle5 v⟩)
      rintro (h1 | h2)
      · exact hne_p h1
      · rw [mem_singleton_iff] at h2
        have h3 : γ 0 3 < 0 := by
          rw [h2]; simp only [negN5_apply, pVI05_apply, Matrix.cons_val]
          exact neg_lt_zero.mpr (div_pos (Real.sqrt_pos.mpr (by nlinarith [hv.1]))
            (by linarith [hv.1]))
        linarith [hpos.2.2.1]
    · exact Or.inr (Or.inr ⟨hsl, hrest⟩)
  · obtain ⟨⟨hl_α, _⟩, hω⟩ := bianchiVI0PosNeg1_limitSets_supercritical hv
      (isSolution5On_comp_negN5_iff.mpr hγ) hneg
    have hl_α' : Tendsto γ atBot (𝓝 (negN5 (pVI05 v))) :=
      (tendsto_comp_equiv_iff negN5 (f := id) (p := negN5 (pVI05 v))).mp
        (by simpa [Function.comp_def, negN5_negN5] using hl_α)
    refine ⟨⟨negN5 (pVI05 v), Or.inr (mem_singleton_iff.mpr rfl), hl_α',
      ODE.alphaLimitSet_eq_singleton_of_tendsto hl_α'⟩, ?_⟩
    rcases hω with ⟨hp, hlim, _⟩ | ⟨hne_p, hsl, hset⟩ | ⟨hsl, p_ω, hp_ω, hlim, _⟩
    · have hp' : γ 0 = negN5 (pVI05 v) := by simpa [negN5_negN5] using congrArg negN5 hp
      have hlim' : Tendsto γ atTop (𝓝 (negN5 (pVI05 v))) :=
        (tendsto_comp_equiv_iff negN5 (f := id) (p := negN5 (pVI05 v))).mp
          (by simpa [Function.comp_def, negN5_negN5] using hlim)
      exact Or.inl ⟨negN5 (pVI05 v), Or.inr (mem_singleton_iff.mpr rfl), hp', hlim',
        ODE.omegaLimitSet_eq_singleton_of_tendsto hlim'⟩
    · have hset' : ODE.omegaLimitSet γ = negN5 '' period2CycleVI05 v := by
        have := congrArg (fun S ↦ negN5 '' S) hset
        rw [omegaLimitSet_comp_equiv, ← image_comp] at this
        simpa [Function.comp_def, negN5_negN5] using this
      refine Or.inr (Or.inl ⟨?_, hsl, Or.inr hset', hset' ▸ h_sub_p2⟩)
      rintro (h1 | h2)
      · have h3 : 0 < γ 0 3 := by
          rw [h1]; simp only [pVI05_apply, Matrix.cons_val]
          exact div_pos (Real.sqrt_pos.mpr (by nlinarith [hv.1])) (by linarith [hv.1])
        have h3_neg : γ 0 3 < 0 := by
          have := hneg.2.2.1
          simp only [negN5_apply, Matrix.cons_val, neg_pos] at this; exact this
        linarith
      · rw [mem_singleton_iff] at h2
        exact hne_p (by simp [h2, negN5_negN5])
    · have hlim' : Tendsto γ atTop (𝓝 p_ω) :=
        (tendsto_comp_equiv_iff negN5 (f := id) (p := p_ω)).mp
          (by simpa [Function.comp_def, negN5_eq_self_of_mem_kasnerCircle5 hp_ω.1] using hlim)
      exact Or.inr (Or.inr
        ⟨hsl, p_ω, hp_ω, hlim', ODE.omegaLimitSet_eq_singleton_of_tendsto hlim'⟩)

/-- Full `D₃`-equivariant Proposition `lem:genVIalpha` (ii) on all of `BianchiVI0Five`. -/
theorem bianchiVI0Five_limitSets_supercritical {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (h0 : γ 0 ∈ BianchiVI0Five) :
    (∃ p_α ∈ ({pVI05 v, negN5 (pVI05 v), cycle5 (pVI05 v), cycle5 (negN5 (pVI05 v)),
          cycle5.symm (pVI05 v), cycle5.symm (negN5 (pVI05 v))} : Set _),
        Tendsto γ atBot (𝓝 p_α) ∧ ODE.alphaLimitSet γ = {p_α}) ∧
      ((∃ p_eq ∈ ({pVI05 v, negN5 (pVI05 v), cycle5 (pVI05 v), cycle5 (negN5 (pVI05 v)),
            cycle5.symm (pVI05 v), cycle5.symm (negN5 (pVI05 v))} : Set _),
          γ 0 = p_eq ∧ Tendsto γ atTop (𝓝 p_eq) ∧ ODE.omegaLimitSet γ = {p_eq}) ∨
       (ODE.omegaLimitSet γ ⊆
          period2Cycle5 v ∪ cycle5 ⁻¹' period2Cycle5 v ∪ cycle5.symm ⁻¹' period2Cycle5 v) ∨
       (∃ p_ω ∈ kasnerStableSetVIVII5 v ∪
            (kasnerCircle5 \ (kasnerArcInt3 v ∪ kasnerArcInt1 v)) ∪
            (kasnerCircle5 \ (kasnerArcInt1 v ∪ kasnerArcInt2 v)),
          Tendsto γ atTop (𝓝 p_ω) ∧ ODE.omegaLimitSet γ = {p_ω})) := by
  rcases mem_bianchiVI0Five_iff_cycle5.mp h0 with h1 | h2 | h3
  · obtain ⟨⟨p_α, hp_α, hl_α, hα⟩, hω⟩ := bianchiVI0Slot1_limitSets_supercritical hv hγ h1
    refine ⟨⟨p_α, ?_, hl_α, hα⟩, ?_⟩
    · rcases hp_α with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (mem_singleton_iff.mp h))
    rcases hω with ⟨p_eq, hp_eq, heq, hl, hset⟩ | ⟨_, _, _, hsub⟩ | ⟨_, p_ω, hp_ω, hl, hset⟩
    · refine Or.inl ⟨p_eq, ?_, heq, hl, hset⟩
      rcases hp_eq with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (mem_singleton_iff.mp h))
    · exact Or.inr (Or.inl (hsub.trans fun _ hx ↦ Or.inl (Or.inl hx)))
    · exact Or.inr (Or.inr ⟨p_ω, Or.inl (Or.inl hp_ω), hl, hset⟩)
  · obtain ⟨⟨q_α, hq_α, hl_α, _⟩, hω⟩ := bianchiVI0Slot1_limitSets_supercritical hv
      (isSolution5On_comp_cycle5_iff.mpr hγ) h2
    have hl_α' := (tendsto_comp_equiv_iff cycle5 (f := id) (p := cycle5.symm q_α)).mp
      (by simpa [Function.comp_def, cycle5.apply_symm_apply] using hl_α)
    refine ⟨⟨cycle5.symm q_α, ?_, hl_α', ODE.alphaLimitSet_eq_singleton_of_tendsto hl_α'⟩, ?_⟩
    · rcases hq_α with rfl | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · rw [mem_singleton_iff] at h; rw [h]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_singleton_iff.mpr rfl)))))
    rcases hω with ⟨q_eq, hq_eq, heq, hl, _⟩ | ⟨_, _, _, hsub⟩ | ⟨_, q_ω, hq_ω, hl, _⟩
    · have hl' := (tendsto_comp_equiv_iff cycle5 (f := id) (p := cycle5.symm q_eq)).mp
        (by simpa [Function.comp_def, cycle5.apply_symm_apply] using hl)
      refine Or.inl ⟨cycle5.symm q_eq, ?_,
        by simpa [cycle5.symm_apply_apply] using congrArg cycle5.symm heq,
        hl', ODE.omegaLimitSet_eq_singleton_of_tendsto hl'⟩
      rcases hq_eq with rfl | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · rw [mem_singleton_iff] at h; rw [h]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_singleton_iff.mpr rfl)))))
    · refine Or.inr (Or.inl fun y hy ↦ Or.inl (Or.inr ?_))
      have hcy : cycle5 y ∈ ODE.omegaLimitSet (cycle5 ∘ γ) := by
        rw [omegaLimitSet_comp_equiv]; exact ⟨y, hy, rfl⟩
      exact hsub hcy
    · have hl' := (tendsto_comp_equiv_iff cycle5 (f := id) (p := cycle5.symm q_ω)).mp
        (by simpa [Function.comp_def, cycle5.apply_symm_apply] using hl)
      exact Or.inr (Or.inr ⟨cycle5.symm q_ω, cycle5_symm_mem_kasnerStable_union hq_ω,
        hl', ODE.omegaLimitSet_eq_singleton_of_tendsto hl'⟩)
  · obtain ⟨⟨q_α, hq_α, hl_α, _⟩, hω⟩ := bianchiVI0Slot1_limitSets_supercritical hv
      (isSolution5On_comp_cycle5_symm_iff.mpr hγ) h3
    have hl_α' := (tendsto_comp_equiv_iff cycle5.symm (f := id) (p := cycle5 q_α)).mp
      (by simpa [Function.comp_def, cycle5.symm_apply_apply] using hl_α)
    refine ⟨⟨cycle5 q_α, ?_, hl_α', ODE.alphaLimitSet_eq_singleton_of_tendsto hl_α'⟩, ?_⟩
    · rcases hq_α with rfl | h
      · exact Or.inr (Or.inr (Or.inl rfl))
      · rw [mem_singleton_iff] at h; rw [h]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    rcases hω with ⟨q_eq, hq_eq, heq, hl, _⟩ | ⟨_, _, _, hsub⟩ | ⟨_, q_ω, hq_ω, hl, _⟩
    · have hl' := (tendsto_comp_equiv_iff cycle5.symm (f := id) (p := cycle5 q_eq)).mp
        (by simpa [Function.comp_def, cycle5.symm_apply_apply] using hl)
      refine Or.inl ⟨cycle5 q_eq, ?_,
        by simpa [cycle5.apply_symm_apply] using congrArg cycle5 heq,
        hl', ODE.omegaLimitSet_eq_singleton_of_tendsto hl'⟩
      rcases hq_eq with rfl | h
      · exact Or.inr (Or.inr (Or.inl rfl))
      · rw [mem_singleton_iff] at h; rw [h]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · refine Or.inr (Or.inl fun y hy ↦ Or.inr ?_)
      have hcy : cycle5.symm y ∈ ODE.omegaLimitSet (cycle5.symm ∘ γ) := by
        rw [omegaLimitSet_comp_equiv]; exact ⟨y, hy, rfl⟩
      exact hsub hcy
    · have hl' := (tendsto_comp_equiv_iff cycle5.symm (f := id) (p := cycle5 q_ω)).mp
        (by simpa [Function.comp_def, cycle5.symm_apply_apply] using hl)
      exact Or.inr (Or.inr ⟨cycle5 q_ω, cycle5_mem_kasnerStable_union hq_ω,
        hl', ODE.omegaLimitSet_eq_singleton_of_tendsto hl'⟩)

end BianchiTypeVI0Super

end Papers.arxiv_2603_13104
