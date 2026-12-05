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

public import Papers.arxiv_2603_13104.BianchiVII0Limit
public import Papers.arxiv_2603_13104.BianchiII

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2603_13104.BianchiVI0

/-!
# Supercritical Bianchi Type VII₀ on `BianchiVII0Pos1Five` in Hořava Gravity

Supercritical (`v ∈ (1 / 2, 1)`) forward and backward asymptotic limit-set classification on
`BianchiVII0Pos1Five` under standard Lean axioms (`main.tex`).
The full `ℤ₂ × D₃`-equivariant classification across all of `BianchiVII0Five` resides in
`Papers.arxiv_2603_13104.BianchiVII0Full`.

## Main declarations

* **Supercritical `BianchiVII0Pos1Five` asymptotics**:
  `bianchiVII0Pos1_omegaLimitSet_supercritical_on_slice`, `bianchiVII0Pos1_supercritical_forward`,
  `bianchiVII0Pos1_supercritical_backward`.

## Source correspondence

* `main.tex`: `\label{lem:genVIVIIalpha}`. Errata: none.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2603_13104

/-! ### 1. Supercritical Forward Asymptotics on `BianchiVII0Pos1Five` (`v ∈ (1 / 2, 1)`) -/

section SupercriticalForward

private theorem taubPoint1_mem_kasnerStableSetVIVII5 {v : ℝ} (hv : 1 / 2 ≤ v) :
    taubPoint1 ∈ kasnerStableSetVIVII5 v :=
  mem_kasnerStableSetVIVII5_iff.mpr
    ⟨taubPoint1_mem_kasnerCircle5, by simp; linarith, by simp; linarith⟩

private theorem not_omegaLimitSet_subset_kasner_on_slice_vii0 {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1)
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

/-- Forward `ω`-limit set on the invariant codimension-one slice `Σ₊ = -1 / (2v)` inside
`BianchiVII0Pos1Five` for `v ∈ (1 / 2, 1)` equals the period-2 heteroclinic cycle
`period2CycleVII05 v`. -/
theorem bianchiVII0Pos1_omegaLimitSet_supercritical_on_slice {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (h0 : γ 0 ∈ BianchiVII0Pos1Five) (hslice : γ 0 0 = -1 / (2 * v)) :
    ODE.omegaLimitSet γ = period2CycleVII05 v := by
  have hv_pos : 0 < v := by linarith [hv.1]
  have hall := mem_bianchiVII0Pos1Five_of_isSolution5On convex_univ (mem_univ 0) hγ h0
  have hall_slice := sigmaPlus_eq_neg_inv_two_mul_of_isSolution5On hv_pos.ne' convex_univ
    (mem_univ 0) hγ h0.2.1 hslice
  let R : ℝ := Real.sqrt (4 * v ^ 2 - 1) / (2 * v)
  have hdisc : 0 < 4 * v ^ 2 - 1 := by nlinarith [hv.1]
  have hR_pos : 0 < R := div_pos (Real.sqrt_pos.mpr hdisc) (by linarith)
  have hR_sq : R ^ 2 = (4 * v ^ 2 - 1) / (4 * v ^ 2) := by
    dsimp [R]; rw [div_pow, Real.sq_sqrt hdisc.le]; ring
  have h_id : ∀ y : EuclideanSpace ℝ (Fin 5), constraint5 y = 0 → y 0 = -1 / (2 * v) →
      y 2 = 0 → y 1 ^ 2 + (y 3 + y 4) ^ 2 = R ^ 2 + 4 * (y 3 * y 4) := by
    intro y hcon hy0 hy2
    have h1 := one_sub_sigmaSq5_of_n1_zero hcon hy2; rw [sigmaSq5_def, hy0] at h1
    have h2 : (y 3 + y 4) ^ 2 = (y 3 - y 4) ^ 2 + 4 * (y 3 * y 4) := by ring
    rw [hR_sq]; field_simp [hv_pos.ne'] at h1 ⊢; linarith
  let M₀ : ℝ := Real.sqrt (R ^ 2 + 4 * (γ 0 3 * γ 0 4))
  have hM₀_pos : 0 < M₀ :=
    Real.sqrt_pos.mpr (by linarith [sq_pos_of_pos hR_pos, mul_pos h0.2.2.1 h0.2.2.2])
  let K_s : Set (EuclideanSpace ℝ (Fin 5)) := {y ∈ vii0CompactBox M₀ | y 0 = -1 / (2 * v)}
  have hK_s : IsCompact K_s :=
    (isCompact_vii0CompactBox M₀).inter_right (isClosed_eq (continuous_coord5 0) continuous_const)
  have hprod_dec : ∀ {δ : ℝ → EuclideanSpace ℝ (Fin 5)}, IsSolution5On v δ univ →
      (∀ t : ℝ, δ t ∈ BianchiVII0Pos1Five) → (∀ t : ℝ, δ t 0 = -1 / (2 * v)) →
      ∀ t ≥ (0 : ℝ), δ t 3 * δ t 4 ≤ δ 0 3 * δ 0 4 := by
    intro δ hδ_sol hδ_vii0 hδ_slice
    have hVd : ∀ t : ℝ, HasDerivAt (fun τ ↦ δ τ 3 * δ τ 4)
        (-(8 * v * δ t 1 ^ 2 * (δ t 3 * δ t 4))) t := fun t ↦ by
      have ht := (hasDerivWithinAt_vii0_combinations (hδ_sol t (mem_univ t)).1
        (hδ_sol t (mem_univ t)).2 (hδ_vii0 t).2.1).2.2.2.2.hasDerivAt Filter.univ_mem
      refine ht.congr_deriv ?_
      rw [sigmaSq5_def, hδ_slice t]; field_simp [hv_pos.ne']; ring
    exact ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (fun t _ ↦ (hVd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hVd t).hasDerivWithinAt) le_rfl fun t _ _ ↦
        neg_nonpos.mpr (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
          (mul_pos (hδ_vii0 t).2.2.1 (hδ_vii0 t).2.2.2).le)
  have hγ_s : ∀ t ≥ (0 : ℝ), γ t ∈ K_s ∧ HasDerivWithinAt γ (bianchi5VF v (γ t)) (Ici 0) t :=
    fun t ht ↦ by
      have htV := hall t (mem_univ t)
      have hid := h_id (γ t) htV.1 (hall_slice t (mem_univ t)) htV.2.1
      have hple := hprod_dec hγ (fun s ↦ hall s (mem_univ s))
        (fun s ↦ hall_slice s (mem_univ s)) t ht
      have hsq : (γ t 3 + γ t 4) ^ 2 ≤ M₀ ^ 2 := by
        rw [Real.sq_sqrt (by linarith [sq_nonneg R, mul_pos h0.2.2.1 h0.2.2.2])]
        nlinarith [sq_nonneg (γ t 1)]
      have hsum_le : γ t 3 + γ t 4 ≤ M₀ := by nlinarith [hM₀_pos]
      exact ⟨⟨mem_vii0CompactBox_iff.mpr ⟨htV.1, htV.2.1, htV.2.2.1.le, htV.2.2.2.le, hsum_le⟩,
        hall_slice t (mem_univ t)⟩, (hγ t (mem_univ t)).1.mono (subset_univ _)⟩
  let V : EuclideanSpace ℝ (Fin 5) → ℝ := fun y ↦ y 3 * y 4
  let W : EuclideanSpace ℝ (Fin 5) → ℝ := fun y ↦ 8 * v * y 1 ^ 2 * (y 3 * y 4)
  have hVd : ∀ t : ℝ, HasDerivAt (V ∘ γ) (-W (γ t)) t := fun t ↦ by
    have ht := (hasDerivWithinAt_vii0_combinations (hγ t (mem_univ t)).1
      (hγ t (mem_univ t)).2 (hall t (mem_univ t)).2.1).2.2.2.2.hasDerivAt Filter.univ_mem
    refine ht.congr_deriv ?_
    dsimp [W]; rw [sigmaSq5_def, hall_slice t (mem_univ t)]; field_simp [hv_pos.ne']; ring
  have hsub : ODE.omegaLimitSet γ ⊆ period2CycleVII05 v := by
    intro x₀ hx₀
    obtain ⟨z, hz0, hz_sol, hz_inv⟩ := ODE.exists_completeSol_mem_zeroSet_of_lasalle
      hK_s hγ_s (contDiff_bianchi5VF v).continuous.continuousOn
      (V := V) ((continuous_coord5 3).mul (continuous_coord5 4)).continuousOn
      (W := W) (((continuous_const.mul ((continuous_coord5 1).pow 2)).mul
        ((continuous_coord5 3).mul (continuous_coord5 4))).continuousOn)
      (fun y hy ↦ by
        have hyB := mem_vii0CompactBox_iff.mp hy.1
        exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
          (mul_nonneg hyB.2.2.1 hyB.2.2.2.1))
      (vd := fun t ↦ -W (γ t)) (fun t _ ↦ (hVd t).hasDerivWithinAt) (fun _ _ ↦ le_rfl) hx₀
    have hzK := ODE.omegaLimitSet_subset_of_isCompact hK_s (t₀ := 0)
      (fun t ht ↦ (hγ_s t ht).1) hx₀
    have hzBox := mem_vii0CompactBox_iff.mp hzK.1
    refine mem_period2CycleVII05_iff.mpr
      ⟨hzBox.1, hzK.2, hzBox.2.1, hzBox.2.2.1, hzBox.2.2.2.1, ?_⟩
    by_contra hprod_ne
    have hV_pos : 0 < x₀ 3 * x₀ 4 :=
      lt_of_le_of_ne (mul_nonneg hzBox.2.2.1 hzBox.2.2.2.1) (Ne.symm hprod_ne)
    have hz1 : ∀ s : ℝ, z s 1 = 0 := fun s ↦ by
      have hVs := (hz_inv s).2; have hWs := (hz_sol.mem s).2
      dsimp [W, V] at hWs hVs; rw [hVs] at hWs
      have h1 : 8 * v * z s 1 ^ 2 = 0 := (mul_eq_zero.mp hWs).resolve_right hV_pos.ne'
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left (by linarith))
    have hz0K := (hz_sol.mem 0).1
    have hz0Box := mem_vii0CompactBox_iff.mp hz0K.1
    have hz_diff : z 0 3 = z 0 4 := by
      have heq := ((hasDerivAt_euclidean_iff.mp (hz_sol.hasDerivAt 0)) 1).unique
        (by simpa [hz1] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
      rw [bianchi5VF_one_of_n1_eq_zero hz0Box.2.1, hz1 0, mul_zero, zero_add] at heq
      have h34_pos : 0 < z 0 3 + z 0 4 := by
        have h3 : 0 < z 0 3 := lt_of_le_of_ne hz0Box.2.2.1 fun h ↦ by
          rw [← hz0] at hV_pos; rw [← h, zero_mul] at hV_pos; exact lt_irrefl _ hV_pos
        linarith [hz0Box.2.2.2.1]
      have hrt3 : 2 * Real.sqrt 3 ≠ 0 :=
        mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num))
      exact sub_eq_zero.mp
        ((mul_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right h34_pos.ne')).resolve_left hrt3)
    have hsq := vii0_constraint_eq hz0Box.1 hz0Box.2.1
    rw [hz1 0, hz_diff, sub_self, hz0K.2] at hsq
    have h4v : 1 / (4 * v ^ 2) < 1 := by rw [div_lt_one (by positivity)]; nlinarith [hv.1]
    have heq1 : (-1 / (2 * v)) ^ 2 = 1 / (4 * v ^ 2) := by ring
    linarith
  let qPlus : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![-1 / (2 * v), R, 0, 0, 0]
  let qMinus : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![-1 / (2 * v), -R, 0, 0, 0]
  have hqPlus_mem : qPlus ∈ period2CycleVII05 v := by
    refine mem_period2CycleVII05_iff.mpr ⟨?_, rfl, rfl, le_rfl, le_rfl, zero_mul 0⟩
    rw [constraint5_def, sigmaSq5_def, omegaK5_def]
    simp only [qPlus, Matrix.cons_val, hR_sq]; field_simp [hv_pos.ne']; ring
  have hqMinus_mem : qMinus ∈ period2CycleVII05 v := by
    refine mem_period2CycleVII05_iff.mpr ⟨?_, rfl, rfl, le_rfl, le_rfl, zero_mul 0⟩
    rw [constraint5_def, sigmaSq5_def, omegaK5_def]
    simp only [qMinus, Matrix.cons_val, neg_sq, hR_sq]; field_simp [hv_pos.ne']; ring
  have h_arc1_cov : ∀ {δ : ℝ → EuclideanSpace ℝ (Fin 5)},
      IsSolution5On v δ univ → (∀ t ≥ (0 : ℝ), δ t ∈ K_s) →
      ODE.omegaLimitSet δ ⊆ period2CycleVII05 v →
      ∀ x₀ ∈ ODE.omegaLimitSet δ, 0 < x₀ 3 →
      {y ∈ period2CycleVII05 v | y 4 = 0} ⊆ ODE.omegaLimitSet δ := by
    intro δ hδ_sol hδ_K hδ_sub x₀ hx₀ hx₀3
    obtain ⟨z, hz0, hz_sol⟩ := ODE.exists_completeSol_mem_omegaLimitSet_of_isCompact
      hK_s (contDiff_bianchi5VF v).continuous.continuousOn
      (fun t ht ↦ ⟨hδ_K t ht, (hδ_sol t (mem_univ t)).1.mono (subset_univ _)⟩) hx₀
    have hz_in : ∀ t : ℝ, z t ∈ period2CycleVII05 v := fun t ↦ hδ_sub (hz_sol.mem t)
    have hz_sol5 : IsSolution5On v z univ := fun t _ ↦
      ⟨(hz_sol.hasDerivAt t).hasDerivWithinAt, (mem_period2CycleVII05_iff.mp (hz_in t)).1⟩
    have hz3_pos : ∀ t : ℝ, 0 < z t 3 := fun t ↦
      lt_of_le_of_ne (mem_period2CycleVII05_iff.mp (hz_in t)).2.2.2.1
        (n2_ne_zero_of_isODE5On convex_univ (mem_univ 0) hz_sol5.isODE5On
          (by rw [hz0]; exact hx₀3.ne') t (mem_univ t)).symm
    have hz4_eq : ∀ t : ℝ, z t 4 = 0 := fun t ↦
      (mul_eq_zero.mp (mem_period2CycleVII05_iff.mp (hz_in t)).2.2.2.2.2).resolve_left
        (hz3_pos t).ne'
    have hz0P := mem_period2CycleVII05_iff.mp (hz_in 0)
    have hcz_mem : (cycle5 ∘ z) 0 ∈ BianchiII1Five := mem_bianchiII1Five_iff.mpr
      ⟨(constraint5_cycle5 (z 0)).trans hz0P.1, by simp [cycle5_apply, (hz3_pos 0).ne'],
        by simp [cycle5_apply, hz4_eq 0], by simp [cycle5_apply, hz0P.2.2.1]⟩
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
      have heP := mem_period2CycleVII05_iff.mp (hδ_sub he)
      have hid := h_id e heP.1 heP.2.1 heP.2.2.1; rw [h3, h4] at hid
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
    have hyP' := mem_period2CycleVII05_iff.mp hyP
    have hid_y := h_id y hyP'.1 hyP'.2.1 hyP'.2.2.1; rw [hy4] at hid_y
    have hy1_sq : y 1 ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (y 3)]
    have hy1_bd : -R ≤ y 1 ∧ y 1 ≤ R := ⟨by nlinarith [sq_nonneg (y 1 + R)],
      by nlinarith [sq_nonneg (y 1 - R)]⟩
    have h_eq_y : ∀ x : EuclideanSpace ℝ (Fin 5), x ∈ period2CycleVII05 v → x 4 = 0 →
        x 1 = y 1 → x = y := fun x hxP hx4 hx1 ↦ by
      have hxP' := mem_period2CycleVII05_iff.mp hxP
      have hid_x := h_id x hxP'.1 hxP'.2.1 hxP'.2.2.1; rw [hx4, hx1] at hid_x
      have hx3 : x 3 = y 3 := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : x 3 ^ 2 = y 3 ^ 2) with h | h
        · exact h
        · linarith [hxP'.2.2.2.1, hyP'.2.2.2.1]
      exact euclidean_fin5_ext (hxP'.2.1.trans hyP'.2.1.symm) hx1
        (hxP'.2.2.1.trans hyP'.2.2.1.symm) hx3 (hx4.trans hy4.symm)
    rcases eq_or_lt_of_le hy1_bd.1 with h_eq_m | h_gt_m
    · exact (h_eq_y qMinus hqMinus_mem rfl (by simp [qMinus, h_eq_m])) ▸ hq_both.2
    rcases eq_or_lt_of_le hy1_bd.2 with h_eq_p | h_lt_p
    · exact (h_eq_y qPlus hqPlus_mem rfl (by simp [qPlus, h_eq_p])) ▸ hq_both.1
    have hcont1 : Continuous (fun t ↦ z t 1) := (continuous_coord5 1).comp hz_sol.continuous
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
  have hswap_qPlus : swap23Five qPlus = qMinus :=
    euclidean_fin5_ext rfl (by simp [qPlus, qMinus]) rfl rfl rfl
  have hswap_qMinus : swap23Five qMinus = qPlus :=
    euclidean_fin5_ext rfl (by simp [qPlus, qMinus]) rfl rfl rfl
  have h_ex_n2_gen : ∀ {δ : ℝ → EuclideanSpace ℝ (Fin 5)},
      IsSolution5On v δ univ → (∀ t : ℝ, δ t ∈ BianchiVII0Pos1Five) →
      (∀ t ≥ (0 : ℝ), δ t ∈ K_s) → ODE.omegaLimitSet δ ⊆ period2CycleVII05 v →
      ∃ x₀ ∈ ODE.omegaLimitSet δ, 0 < x₀ 3 := by
    intro δ hδ_sol hδ_vii0 hδ_K hδ_sub
    by_contra hall_n2; push Not at hall_n2
    have h3_zero : ∀ x ∈ ODE.omegaLimitSet δ, x 3 = 0 := fun x hx ↦
      le_antisymm (hall_n2 x hx) (mem_period2CycleVII05_iff.mp (hδ_sub hx)).2.2.2.1
    have hex_n3 : ∃ x₄ ∈ ODE.omegaLimitSet δ, 0 < x₄ 4 := by
      by_contra hall_n3; push Not at hall_n3
      refine not_omegaLimitSet_subset_kasner_on_slice_vii0 hv hK_s hδ_sol hδ_K
        (hδ_vii0 0).2.2.1.ne' (hδ_vii0 0).2.2.2.ne' fun x hx ↦ ?_
      have hxP := mem_period2CycleVII05_iff.mp (hδ_sub hx)
      have hx4 : x 4 = 0 := le_antisymm (hall_n3 x hx) hxP.2.2.2.2.1
      have h1 := one_sub_sigmaSq5_of_n1_zero hxP.1 hxP.2.2.1
      rw [sigmaSq5_def, h3_zero x hx, hx4] at h1
      exact ⟨⟨hxP.2.2.1, h3_zero x hx, hx4, by linarith⟩, hxP.2.1⟩
    obtain ⟨x₄, hx₄, hx₄4⟩ := hex_n3
    have hσδ_sol : IsSolution5On v (swap23Five ∘ δ) univ :=
      isSolution5On_comp_swap23Five_iff.mpr hδ_sol
    have hσδ_K : ∀ t ≥ (0 : ℝ), (swap23Five ∘ δ) t ∈ K_s := fun t ht ↦ by
      have htK := hδ_K t ht; have htB := mem_vii0CompactBox_iff.mp htK.1
      refine ⟨mem_vii0CompactBox_iff.mpr ⟨by simp [htB.1], by simp [htB.2.1],
          by simp [htB.2.2.2.1], by simp [htB.2.2.1], by simp; linarith [htB.2.2.2.2]⟩,
        by simp [htK.2]⟩
    have hσδ_sub : ODE.omegaLimitSet (swap23Five ∘ δ) ⊆ period2CycleVII05 v := fun y hy ↦ by
      rw [omegaLimitSet_comp_equiv] at hy; obtain ⟨w, hw, rfl⟩ := hy
      exact mem_period2CycleVII05_swap23Five_iff.mpr (hδ_sub hw)
    have hσx₄_mem : swap23Five x₄ ∈ ODE.omegaLimitSet (swap23Five ∘ δ) := by
      rw [omegaLimitSet_comp_equiv]; exact ⟨x₄, hx₄, rfl⟩
    have h_arc_σ := h_arc1_cov hσδ_sol hσδ_K hσδ_sub (swap23Five x₄) hσx₄_mem (by simp [hx₄4])
    have hqP_ω : qPlus ∈ ODE.omegaLimitSet δ := by
      have hm := h_arc_σ ⟨hqMinus_mem, rfl⟩
      rw [omegaLimitSet_comp_equiv] at hm; obtain ⟨w, hw, hw_eq⟩ := hm
      exact (swap23Five.injective (hw_eq.trans hswap_qPlus.symm)) ▸ hw
    have hqM_ω : qMinus ∈ ODE.omegaLimitSet δ := by
      have hm := h_arc_σ ⟨hqPlus_mem, rfl⟩
      rw [omegaLimitSet_comp_equiv] at hm; obtain ⟨w, hw, hw_eq⟩ := hm
      exact (swap23Five.injective (hw_eq.trans hswap_qMinus.symm)) ▸ hw
    have hδ_cont : Continuous δ := continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivWithinAt_univ.mp (hδ_sol t (mem_univ t)).1).continuousAt
    have hδ1_cont : Continuous (fun t ↦ δ t 1) := (continuous_coord5 1).comp hδ_cont
    have h_cross : ∀ k : ℕ, ∃ t ≥ (k : ℝ), R ≤ δ t 3 := fun k ↦ by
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
      have hdiff_nn : 0 ≤ δ ts 3 - δ ts 4 := by
        rw [bianchi5VF_one_of_n1_eq_zero (hδ_vii0 ts).2.1, hts_zero, mul_zero, zero_add] at hd1_nn
        have hfac : 0 < 2 * Real.sqrt 3 * (δ ts 3 + δ ts 4) :=
          mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))
            (add_pos (hδ_vii0 ts).2.2.1 (hδ_vii0 ts).2.2.2)
        have hd1' : 0 ≤ 2 * Real.sqrt 3 * (δ ts 3 + δ ts 4) * (δ ts 3 - δ ts 4) := by linarith
        exact nonneg_of_mul_nonneg_right hd1' hfac
      have hts_nn : 0 ≤ ts := (Nat.cast_nonneg k).trans (ht₁_k.trans hts_S.1.1)
      have hts_eq := vii0_constraint_of_mem (hδ_vii0 ts)
      rw [(hδ_K ts hts_nn).2, hts_zero] at hts_eq
      have hdiff_sq : (δ ts 3 - δ ts 4) ^ 2 = R ^ 2 := by
        rw [hR_sq]; field_simp [hv_pos.ne'] at hts_eq ⊢; linarith
      have hdiff_eq : δ ts 3 - δ ts 4 = R := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdiff_sq with hp | hn
        · exact hp
        · linarith
      exact ⟨ts, ht₁_k.trans hts_S.1.1, by linarith [(hδ_vii0 ts).2.2.2]⟩
    choose t_seq ht_ge ht_n2 using h_cross
    obtain ⟨w, _, φ, hφ_mono, hφ_lim⟩ := hK_s.tendsto_subseq fun k ↦ hδ_K (t_seq k)
      ((Nat.cast_nonneg k).trans (ht_ge k))
    have ht_top : Tendsto (t_seq ∘ φ) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ ht_ge (φ k))
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
    have hw_ω : w ∈ ODE.omegaLimitSet δ :=
      ODE.mem_omegaLimitSet_iff_exists_seq.mpr ⟨t_seq ∘ φ, ht_top, hφ_lim⟩
    have hw_n2 : R ≤ w 3 := ge_of_tendsto
      (((continuous_coord5 3).continuousAt.tendsto).comp hφ_lim)
      (Eventually.of_forall fun k ↦ ht_n2 (φ k))
    linarith [h3_zero w hw_ω]
  obtain ⟨x₀, hx₀, hx₀3⟩ := h_ex_n2_gen hγ (fun t ↦ hall t (mem_univ t))
    (fun t ht ↦ (hγ_s t ht).1) hsub
  have h_arc1_sub : {y ∈ period2CycleVII05 v | y 4 = 0} ⊆ ODE.omegaLimitSet γ :=
    h_arc1_cov hγ (fun t ht ↦ (hγ_s t ht).1) hsub x₀ hx₀ hx₀3
  have hσ_sol : IsSolution5On v (swap23Five ∘ γ) univ :=
    isSolution5On_comp_swap23Five_iff.mpr hγ
  have hσ_vii0 : ∀ t : ℝ, (swap23Five ∘ γ) t ∈ BianchiVII0Pos1Five := fun t ↦ by
    have ht := hall t (mem_univ t)
    exact ⟨(constraint5_swap23Five (γ t)).trans ht.1, ht.2.1, ht.2.2.2, ht.2.2.1⟩
  have hσ_K : ∀ t ≥ (0 : ℝ), (swap23Five ∘ γ) t ∈ K_s := fun t ht ↦ by
    have htK := (hγ_s t ht).1; have htB := mem_vii0CompactBox_iff.mp htK.1
    exact ⟨mem_vii0CompactBox_iff.mpr ⟨by simp [htB.1], by simp [htB.2.1],
        by simp [htB.2.2.2.1], by simp [htB.2.2.1], by simp; linarith [htB.2.2.2.2]⟩,
      by simp [htK.2]⟩
  have hσ_sub : ODE.omegaLimitSet (swap23Five ∘ γ) ⊆ period2CycleVII05 v := fun y hy ↦ by
    rw [omegaLimitSet_comp_equiv] at hy; obtain ⟨w, hw, rfl⟩ := hy
    exact mem_period2CycleVII05_swap23Five_iff.mpr (hsub hw)
  obtain ⟨y₀, hy₀, hy₀3⟩ := h_ex_n2_gen hσ_sol hσ_vii0 hσ_K hσ_sub
  have h_arc2_σ : {y ∈ period2CycleVII05 v | y 4 = 0} ⊆ ODE.omegaLimitSet (swap23Five ∘ γ) :=
    h_arc1_cov hσ_sol hσ_K hσ_sub y₀ hy₀ hy₀3
  refine Subset.antisymm hsub fun y hyP ↦ ?_
  rcases mul_eq_zero.mp (mem_period2CycleVII05_iff.mp hyP).2.2.2.2.2 with hy3 | hy4
  · have hσy_mem : swap23Five y ∈ {z ∈ period2CycleVII05 v | z 4 = 0} :=
      ⟨mem_period2CycleVII05_swap23Five_iff.mpr hyP, by simp [hy3]⟩
    have hσy_ω := h_arc2_σ hσy_mem
    rw [omegaLimitSet_comp_equiv] at hσy_ω; obtain ⟨w, hw, hw_eq⟩ := hσy_ω
    exact (swap23Five.injective hw_eq) ▸ hw
  · exact h_arc1_sub ⟨hyP, hy4⟩

/-- Complete supercritical forward asymptotics on `BianchiVII0Pos1Five` (`v ∈ (1 / 2, 1)`). -/
theorem bianchiVII0Pos1_supercritical_forward {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (h0 : γ 0 ∈ BianchiVII0Pos1Five) :
    (γ 0 ∈ LRSPlus5 → Tendsto γ atTop (𝓝 kasnerQ1) ∧ ODE.omegaLimitSet γ = {kasnerQ1}) ∧
    (γ 0 ∈ LRSMinus5 → Tendsto γ atTop (𝓝 taubPoint1) ∧ ODE.omegaLimitSet γ = {taubPoint1}) ∧
    (γ 0 0 ≠ -1 / (2 * v) →
      ∃ q ∈ kasnerStableSetVIVII5 v, Tendsto γ atTop (𝓝 q) ∧ ODE.omegaLimitSet γ = {q}) ∧
    (γ 0 0 = -1 / (2 * v) → ODE.omegaLimitSet γ = period2CycleVII05 v) := by
  have hv_pos : 0 < v := by linarith [hv.1]
  have hall := mem_bianchiVII0Pos1Five_of_isSolution5On convex_univ (mem_univ 0) hγ h0
  refine ⟨fun hp ↦ ?_, fun hm ↦ ?_, fun hne ↦ ?_,
    fun hslice ↦ bianchiVII0Pos1_omegaLimitSet_supercritical_on_slice hv hγ h0 hslice⟩
  · have ha := lrsPlus5_asymptotics ⟨hv_pos, hv.2⟩ hγ.isODE5On hp
    exact ⟨ha.1, ha.2.1⟩
  · have ha := lrsMinus5_asymptotics_supercritical hv hγ.isODE5On hm
    exact ⟨ha.1, ha.2.1⟩
  · by_cases hm : γ 0 ∈ LRSMinus5
    · have ha := lrsMinus5_asymptotics_supercritical hv hγ.isODE5On hm
      exact ⟨taubPoint1, taubPoint1_mem_kasnerStableSetVIVII5 hv.1.le, ha.1, ha.2.1⟩
    · exact tendsto_kasnerStableSet_of_forward_bounded hv_pos hγ (fun t ↦ hall t (mem_univ t))
        (isBounded_forward_bianchiVII0Pos1_of_not_lrsMinus hv_pos hv.2 hγ
          (fun t ↦ hall t (mem_univ t)) hm) hne

end SupercriticalForward

/-! ### 2. Supercritical Backward Asymptotics on `BianchiVII0Pos1Five` (`v ∈ (1 / 2, 1)`) -/

section SupercriticalBackward

private theorem alphaLimitSet_eq_empty_of_sum_atBot {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (h : Tendsto (fun t ↦ γ t 3 + γ t 4) atBot atTop) : ODE.alphaLimitSet γ = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    obtain ⟨s, hs_bot, hs_lim⟩ := ODE.mem_alphaLimitSet_iff_exists_seq.mp hx
    exact not_tendsto_nhds_of_tendsto_atTop (h.comp hs_bot) (x 3 + x 4)
      (((continuous_coord5 3).add (continuous_coord5 4)).tendsto x |>.comp hs_lim)

private theorem bianchiVII0Pos1_supercritical_backward_nonLRS {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (h0 : γ 0 ∈ BianchiVII0Pos1Five) (hnot : γ 0 ∉ LRSPlus5 ∪ LRSMinus5) :
    Tendsto (fun t ↦ γ t 0) atBot (𝓝 (-1 / (2 * v))) ∧
    Tendsto (fun t ↦ γ t 3 + γ t 4) atBot atTop ∧
    ODE.alphaLimitSet γ = ∅ ∧
    Tendsto (fun t ↦ Real.sqrt (1 - (γ t 0) ^ 2)) atBot
      (𝓝 (Real.sqrt (1 - 1 / (4 * v ^ 2)))) ∧
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧
      (∀ t : ℝ, γ t 1 = Real.sqrt (1 - (γ t 0) ^ 2) * Real.cos (ψ t) ∧
        γ t 3 - γ t 4 = Real.sqrt (1 - (γ t 0) ^ 2) * Real.sin (ψ t)) ∧
      (∃ T : ℝ, StrictAntiOn ψ (Iic T)) ∧ Tendsto ψ atBot atTop := by
  have hv_pos : 0 < v := by linarith [hv.1]
  have hall : ∀ t : ℝ, γ t ∈ BianchiVII0Pos1Five :=
    fun t ↦ mem_bianchiVII0Pos1Five_of_isSolution5On convex_univ (mem_univ 0) hγ h0 t (mem_univ t)
  have hnot_all : ∀ t : ℝ, γ t ∉ LRSPlus5 ∪ LRSMinus5 := fun t ↦ by
    rintro (hp | hm)
    · exact hnot (Or.inl (mem_lrsPlus5_of_isODE5On convex_univ (mem_univ t) hγ.isODE5On hp
        0 (mem_univ 0)))
    · exact hnot (Or.inr (mem_lrsMinus5_of_isODE5On convex_univ (mem_univ t) hγ.isODE5On hm
        0 (mem_univ 0)))
  have habs (t : ℝ) : |γ t 0| < 1 :=
    (not_mem_lrs_iff_abs_lt_one_of_vii0Pos1 (hall t)).mp (hnot_all t)
  have hden_pos (t : ℝ) : 0 < 1 - (γ t 0) ^ 2 := by have := abs_lt.mp (habs t); nlinarith
  let δ : ℝ → EuclideanSpace ℝ (Fin 5) := fun s ↦ γ (-s)
  have hδ_mem (s : ℝ) : δ s ∈ BianchiVII0Pos1Five := hall (-s)
  have hδ_deriv (s : ℝ) : HasDerivAt δ (-bianchi5VF v (δ s)) s := by
    have hd := (hγ (-s) (mem_univ _)).1; rw [hasDerivWithinAt_univ] at hd
    exact hasDerivAt_comp_neg hd
  let r₀ : ℝ := max |γ 0 0| (1 / (2 * v))
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (div_pos one_pos (by linarith)) (le_max_right _ _)
  have hr₀_lt : r₀ < 1 := max_lt (habs 0) ((div_lt_one (by linarith)).mpr (by linarith [hv.1]))
  have hδ0_bd : ∀ s ≥ (0 : ℝ), |δ s 0| ≤ r₀ := fun s _ ↦ by
    have hform := two_mul_sigmaPlus_add_one_eq_mul_exp hγ h0.2.1 (-s)
    have hint_np : ∫ τ in (0 : ℝ)..(-s), 4 * v * (1 - sigmaSq5 (γ τ)) ≤ 0 := by
      rw [intervalIntegral.integral_symm]
      refine neg_nonpos.mpr (intervalIntegral.integral_nonneg (by linarith) fun τ _ ↦ ?_)
      have h1 := one_sub_sigmaSq5_of_n1_zero (hall τ).1 (hall τ).2.1
      exact mul_nonneg (by linarith) (h1 ▸ sq_nonneg _)
    let E := Real.exp (∫ τ in (0 : ℝ)..(-s), 4 * v * (1 - sigmaSq5 (γ τ)))
    have hE_pos : 0 < E := Real.exp_pos _
    have hE_le : E ≤ 1 := Real.exp_le_one_iff.mpr hint_np
    have hconv : δ s 0 = E * γ 0 0 + (1 - E) * (-1 / (2 * v)) := by
      have h1 : 2 * v * δ s 0 + 1 = (2 * v * γ 0 0 + 1) * E := hform
      field_simp [hv_pos.ne'] at h1 ⊢; linarith
    have h_inv_le : |-1 / (2 * v)| ≤ r₀ := by
      rw [neg_div, abs_neg, abs_of_pos (div_pos one_pos (by linarith))]
      exact le_max_right _ _
    have h0_le : |γ 0 0| ≤ r₀ := le_max_left _ _
    calc |δ s 0| = |E * γ 0 0 + (1 - E) * (-1 / (2 * v))| := by rw [hconv]
      _ ≤ |E * γ 0 0| + |(1 - E) * (-1 / (2 * v))| := abs_add_le _ _
      _ = E * |γ 0 0| + (1 - E) * |-1 / (2 * v)| := by
          rw [abs_mul, abs_mul, abs_of_pos hE_pos,
            abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - E)]
      _ ≤ E * r₀ + (1 - E) * r₀ := add_le_add (mul_le_mul_of_nonneg_left h0_le hE_pos.le)
          (mul_le_mul_of_nonneg_left h_inv_le (by linarith : (0 : ℝ) ≤ 1 - E))
      _ = r₀ := by ring
  have hsign_2v : ∀ s : ℝ, (0 ≤ 2 * v * γ 0 0 + 1 → 0 ≤ 2 * v * δ s 0 + 1) ∧
      (2 * v * γ 0 0 + 1 < 0 → 2 * v * δ s 0 + 1 < 0) := fun s ↦ by
    have hform := two_mul_sigmaPlus_add_one_eq_mul_exp hγ h0.2.1 (-s)
    exact ⟨fun h ↦ hform ▸ mul_nonneg h (Real.exp_pos _).le,
      fun h ↦ hform ▸ mul_neg_of_neg_of_pos h (Real.exp_pos _)⟩
  have hδ0_lim_ex : ∃ L₀ : ℝ, |L₀| ≤ r₀ ∧ Tendsto (fun s ↦ δ s 0) atTop (𝓝 L₀) := by
    have hδ0_deriv : ∀ s : ℝ, HasDerivAt (fun τ ↦ δ τ 0)
        (-2 * (1 - sigmaSq5 (δ s)) * (2 * v * δ s 0 + 1)) s := fun s ↦ by
      have hd0 := ((hasDerivAt_euclidean_iff.mp (hδ_deriv s)) 0)
      refine hd0.congr_deriv ?_
      simp only [PiLp.neg_apply]
      rw [bianchi5VF_zero_of_n1_eq_zero (hδ_mem s).1 (hδ_mem s).2.1]; ring
    have hc_δ0 : Continuous (fun s ↦ δ s 0) :=
      continuous_iff_continuousAt.mpr fun s ↦ (hδ0_deriv s).continuousAt
    by_cases hp : 0 ≤ 2 * v * γ 0 0 + 1
    · have hanti : Antitone (fun s ↦ δ s 0) := fun a b hab ↦
        antitoneOn_of_hasDerivWithinAt_nonpos convex_univ hc_δ0.continuousOn
          (fun s _ ↦ (hδ0_deriv s).hasDerivWithinAt)
          (fun s _ ↦ by
            have h1 := one_sub_sigmaSq5_of_n1_zero (hδ_mem s).1 (hδ_mem s).2.1
            exact mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (h1 ▸ sq_nonneg _))
              ((hsign_2v s).1 hp))
          (mem_univ a) (mem_univ b) hab
      have hbd : BddBelow (range fun s ↦ δ s 0) :=
        ⟨-1, by rintro _ ⟨s, rfl⟩; exact (abs_lt.mp (habs (-s))).1.le⟩
      let L₀ := ⨅ s : ℝ, δ s 0
      have hlim := tendsto_atTop_ciInf hanti hbd
      exact ⟨L₀, abs_le.mpr ⟨ge_of_tendsto hlim
          (eventually_atTop.mpr ⟨0, fun s hs ↦ (abs_le.mp (hδ0_bd s hs)).1⟩),
        le_of_tendsto hlim
          (eventually_atTop.mpr ⟨0, fun s hs ↦ (abs_le.mp (hδ0_bd s hs)).2⟩)⟩, hlim⟩
    · have hmono : Monotone (fun s ↦ δ s 0) := fun a b hab ↦
        monotoneOn_of_hasDerivWithinAt_nonneg convex_univ hc_δ0.continuousOn
          (fun s _ ↦ (hδ0_deriv s).hasDerivWithinAt)
          (fun s _ ↦ by
            have h1 := one_sub_sigmaSq5_of_n1_zero (hδ_mem s).1 (hδ_mem s).2.1
            exact mul_nonneg_of_nonpos_of_nonpos
              (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (h1 ▸ sq_nonneg _))
              ((hsign_2v s).2 (not_le.mp hp)).le)
          (mem_univ a) (mem_univ b) hab
      have hbd : BddAbove (range fun s ↦ δ s 0) :=
        ⟨1, by rintro _ ⟨s, rfl⟩; exact (abs_lt.mp (habs (-s))).2.le⟩
      let L₀ := ⨆ s : ℝ, δ s 0
      have hlim := tendsto_atTop_ciSup hmono hbd
      exact ⟨L₀, abs_le.mpr ⟨ge_of_tendsto hlim
          (eventually_atTop.mpr ⟨0, fun s hs ↦ (abs_le.mp (hδ0_bd s hs)).1⟩),
        le_of_tendsto hlim
          (eventually_atTop.mpr ⟨0, fun s hs ↦ (abs_le.mp (hδ0_bd s hs)).2⟩)⟩, hlim⟩
  obtain ⟨L₀, hL₀_abs, hδ0_lim⟩ := hδ0_lim_ex
  have hγ0_lim_L₀ : Tendsto (fun t ↦ γ t 0) atBot (𝓝 L₀) := by
    simpa [δ, Function.comp_def] using hδ0_lim.comp tendsto_neg_atBot_atTop
  have hL₀_eq : L₀ = -1 / (2 * v) := by
    by_contra hne_L₀
    have hL_ne : 2 * v * L₀ + 1 ≠ 0 := fun h ↦ hne_L₀ (by field_simp [hv_pos.ne']; linarith)
    obtain ⟨M₀, -, hev⟩ := eventually_prod_le_of_tendsto_sigmaPlus hv_pos hv.2 hγ hall
      (hL₀_abs.trans_lt hr₀_lt) hL_ne
      (fun _ _ h ↦ eventually_atBot.mpr <| by
        obtain ⟨T, hT⟩ := eventually_atBot.mp h
        exact ⟨T - 1, fun t ht τ hτ ↦ hT τ (by linarith [hτ.2])⟩)
      hγ0_lim_L₀
    obtain ⟨T₁, hT₁⟩ := eventually_atBot.mp hev
    have hc_gamma : Continuous γ :=
      continuousOn_univ.mp fun t ht ↦ (hγ t ht).1.continuousWithinAt
    have hbdd_bot : Bornology.IsBounded (γ '' Iic 0) := isBounded_Iic_of_tail hc_gamma T₁
      (isBounded_of_prod_bdd (fun t _ ↦ hall t) hT₁)
    obtain ⟨M₁, _, hbox⟩ := exists_mem_vii0CompactBox_of_isBounded (fun t _ ↦ hall t) hbdd_bot
    obtain ⟨q, hq_kas, hq_lim_δ⟩ := tendsto_kasnerCircle5_of_bounded_ray hv_pos (sgn := -1)
      (by norm_num) hγ hall (fun s hs ↦ by simpa using hbox (-s) (neg_nonpos.mpr hs))
      fun c _ hV_lim ↦ by
        have hV_lim' : Tendsto (fun s ↦ -(-1 : ℝ) * (2 * v * γ (-1 * s) 0 + 1) ^ 2) atTop
            (𝓝 ((2 * v * L₀ + 1) ^ 2)) := by
          have h0' : Tendsto (fun s ↦ γ (-1 * s) 0) atTop (𝓝 L₀) := by simpa [δ] using hδ0_lim
          simpa using (((h0'.const_mul (2 * v)).add_const 1).pow 2).const_mul (-(-1 : ℝ))
        rw [tendsto_nhds_unique hV_lim hV_lim']; simpa using sq_pos_of_ne_zero hL_ne
    have hq_lim : Tendsto γ atBot (𝓝 q) := by
      simpa [Function.comp_def] using hq_lim_δ.comp tendsto_neg_atBot_atTop
    have hsig_q : sigmaSq5 q = 1 := by rw [sigmaSq5_def]; exact hq_kas.2.2.2
    have hcoord_lim (i : Fin 5) := (continuous_coord5 i).tendsto q |>.comp hq_lim
    have hsig_lim : Tendsto (fun t ↦ sigmaSq5 (γ t)) atBot (𝓝 1) := by
      simpa [Function.comp_def, hsig_q] using continuous_sigmaSq5.tendsto q |>.comp hq_lim
    have hr3 := rate_nonneg_atBot_of_tendsto_zero (fun t ↦ (hall t).2.2.1)
      (by simpa [Function.comp_def, hq_kas.2.1] using hcoord_lim 3)
      (fun t ↦ (((hasDerivWithinAt_euclidean_iff.mp (hγ t (mem_univ t)).1) 3).hasDerivAt
        Filter.univ_mem).congr_deriv (by simp [bianchi5VF_apply, Matrix.cons_val]))
      (((hsig_lim.const_mul (2 * v)).add (hcoord_lim 0)).add
        ((hcoord_lim 1).const_mul (Real.sqrt 3)) |>.const_mul (-2))
    have hr4 := rate_nonneg_atBot_of_tendsto_zero (fun t ↦ (hall t).2.2.2)
      (by simpa [Function.comp_def, hq_kas.2.2.1] using hcoord_lim 4)
      (fun t ↦ (((hasDerivWithinAt_euclidean_iff.mp (hγ t (mem_univ t)).1) 4).hasDerivAt
        Filter.univ_mem).congr_deriv (by simp [bianchi5VF_apply, Matrix.cons_val]))
      (((hsig_lim.const_mul (2 * v)).add (hcoord_lim 0)).sub
        ((hcoord_lim 1).const_mul (Real.sqrt 3)) |>.const_mul (-2))
    have hq0_sq := hq_kas.2.2.2
    nlinarith [hv.1, sq_nonneg (q 1), sq_nonneg (q 0 + 1)]
  have hγ0_lim : Tendsto (fun t ↦ γ t 0) atBot (𝓝 (-1 / (2 * v))) := hL₀_eq ▸ hγ0_lim_L₀
  have hf_deriv (s : ℝ) : HasDerivAt (fun τ ↦ fVII0Ratio (δ τ))
      (4 * (δ s 1) ^ 2 * (2 * v + δ s 0) / (1 - (δ s 0) ^ 2) * fVII0Ratio (δ s)) s := by
    have hd_f := (hasDerivWithinAt_fVII0Ratio (hγ (-s) (mem_univ _)).1
      (hγ (-s) (mem_univ _)).2 (hall (-s)).2.1 (hden_pos (-s)).ne').hasDerivAt Filter.univ_mem
    refine (hd_f.scomp s (hasDerivAt_neg s)).congr_deriv ?_; dsimp [δ]; ring
  have hf_pos (s : ℝ) : 0 < fVII0Ratio (δ s) := by
    rw [fVII0Ratio_def]; exact div_pos (mul_pos (hall (-s)).2.2.1 (hall (-s)).2.2.2) (hden_pos (-s))
  have hf_mono : Monotone (fun s ↦ fVII0Ratio (δ s)) := fun a b hab ↦
    monotoneOn_of_hasDerivWithinAt_nonneg convex_univ
      (continuous_iff_continuousAt.mpr fun s ↦ (hf_deriv s).continuousAt).continuousOn
      (fun s _ ↦ (hf_deriv s).hasDerivWithinAt)
      (fun s _ ↦ by
        have h2v : 0 < 2 * v + δ s 0 := by have := (abs_lt.mp (habs (-s))).1; linarith [hv.1]
        exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
          h2v.le) (hden_pos (-s)).le) (hf_pos s).le)
      (mem_univ a) (mem_univ b) hab
  have hf_top : Tendsto (fun s ↦ fVII0Ratio (δ s)) atTop atTop := by
    by_contra hnot_top
    rw [tendsto_atTop_atTop] at hnot_top; push Not at hnot_top
    obtain ⟨P, hP⟩ := hnot_top
    have hf_le : ∀ s ≥ (0 : ℝ), fVII0Ratio (δ s) ≤ P := fun s _ ↦ by
      obtain ⟨s', hs', hgt⟩ := hP (max 0 s)
      exact (hf_mono (hs'.trans' (le_max_right 0 s))).trans hgt.le
    have hP0 : 0 ≤ P := (hf_pos 0).le.trans (hf_le 0 le_rfl)
    have hprod_le : ∀ s ≥ (0 : ℝ), δ s 3 * δ s 4 ≤ P := fun s hs ↦ by
      have h1 : δ s 3 * δ s 4 / (1 - (δ s 0) ^ 2) ≤ P := by
        rw [← fVII0Ratio_def]; exact hf_le s hs
      have h1' := (div_le_iff₀ (hden_pos (-s))).mp h1
      have h2 : 1 - (δ s 0) ^ 2 ≤ 1 := by linarith [sq_nonneg (δ s 0)]
      nlinarith [hf_pos s, hP0]
    have hbdd_P : Bornology.IsBounded (δ '' Ici 0) :=
      isBounded_of_prod_bdd (fun s _ ↦ hall (-s)) hprod_le
    obtain ⟨M, _, hbox⟩ := exists_mem_vii0CompactBox_of_isBounded (fun s _ ↦ hall (-s)) hbdd_P
    let m₀ : ℝ := fVII0Ratio (γ 0) * (1 - r₀ ^ 2)
    have hf0_pos : 0 < fVII0Ratio (γ 0) := by simpa [δ] using hf_pos 0
    have hm₀_pos : 0 < m₀ := mul_pos hf0_pos (by nlinarith [hr₀_pos, hr₀_lt])
    let K_α : Set (EuclideanSpace ℝ (Fin 5)) :=
      {y ∈ vii0CompactBox M | |y 0| ≤ r₀ ∧ m₀ ≤ y 3 * y 4}
    have hK_α : IsCompact K_α := (isCompact_vii0CompactBox M).inter_right
      ((isClosed_le (continuous_abs.comp (continuous_coord5 0)) continuous_const).inter
        (isClosed_le continuous_const ((continuous_coord5 3).mul (continuous_coord5 4))))
    have hden_K : ∀ y ∈ K_α, 0 < 1 - y 0 ^ 2 := fun y hy ↦ by
      have hsq : y 0 ^ 2 ≤ r₀ ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hr₀_pos]; exact hy.2.1)
      nlinarith [hr₀_pos, hr₀_lt]
    have hδ_K : ∀ s ≥ (0 : ℝ), δ s ∈ K_α ∧
        HasDerivWithinAt δ (-bianchi5VF v (δ s)) (Ici 0) s := fun s hs ↦ by
      refine ⟨⟨hbox s hs, hδ0_bd s hs, ?_⟩, (hδ_deriv s).hasDerivWithinAt⟩
      have hbd_sq : (δ s 0) ^ 2 ≤ r₀ ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos hr₀_pos]; exact hδ0_bd s hs)
      have h1 : fVII0Ratio (γ 0) ≤ δ s 3 * δ s 4 / (1 - (δ s 0) ^ 2) := by
        rw [← fVII0Ratio_def]; simpa [δ] using hf_mono hs
      have h1' := (le_div_iff₀ (hden_pos (-s))).mp h1
      dsimp [m₀]; nlinarith [hden_pos (-s)]
    have hf_cont : ContinuousOn fVII0Ratio K_α := by
      rw [show fVII0Ratio = fun y ↦ y 3 * y 4 / (1 - y 0 ^ 2) from funext fVII0Ratio_def]
      exact (((continuous_coord5 3).mul (continuous_coord5 4)).continuousOn).div
        (continuous_const.sub ((continuous_coord5 0).pow 2)).continuousOn
        fun y hy ↦ (hden_K y hy).ne'
    let W_α : EuclideanSpace ℝ (Fin 5) → ℝ :=
      fun y ↦ 4 * y 1 ^ 2 * (2 * v + y 0) / (1 - y 0 ^ 2) * fVII0Ratio y
    have hW_cont : ContinuousOn W_α K_α :=
      ((((continuousOn_const (c := (4 : ℝ))).mul ((continuous_coord5 1).pow 2).continuousOn).mul
        ((continuousOn_const (c := 2 * v)).add (continuous_coord5 0).continuousOn)).div
        (continuous_const.sub ((continuous_coord5 0).pow 2)).continuousOn
        fun y hy ↦ (hden_K y hy).ne').mul hf_cont
    have hW_nn : ∀ y ∈ K_α, 0 ≤ W_α y := fun y hy ↦ by
      have hf_y : 0 ≤ fVII0Ratio y := by
        rw [fVII0Ratio_def]; exact (div_pos (hm₀_pos.trans_le hy.2.2) (hden_K y hy)).le
      exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (by linarith [(abs_le.mp hy.2.1).1, hv.1, hr₀_lt])) (hden_K y hy).le) hf_y
    have hcomp_cl : IsCompact (closure (δ '' Ici 0)) := hK_α.of_isClosed_subset isClosed_closure
      (closure_minimal (image_subset_iff.mpr fun s hs ↦ (hδ_K s hs).1) hK_α.isClosed)
    obtain ⟨x₀, hx₀⟩ := ODE.nonempty_omegaLimitSet_of_isCompact_closure hcomp_cl
    obtain ⟨z, _, hz_sol, _⟩ := ODE.exists_completeSol_mem_zeroSet_of_lasalle hK_α hδ_K
      (contDiff_bianchi5VF v).neg.continuous.continuousOn hf_cont.neg hW_cont hW_nn
      (vd := fun s ↦ -W_α (δ s)) (fun s _ ↦ (hf_deriv s).neg.hasDerivWithinAt)
      (fun _ _ ↦ le_rfl) hx₀
    have hz1 : ∀ s : ℝ, z s 1 = 0 := fun s ↦ by
      obtain ⟨hzK, hWz⟩ := hz_sol.mem s
      have h2v : 0 < 2 * v + z s 0 := by linarith [(abs_le.mp hzK.2.1).1, hv.1, hr₀_lt]
      have hf_pos_z : 0 < fVII0Ratio (z s) := by
        rw [fVII0Ratio_def]; exact div_pos (hm₀_pos.trans_le hzK.2.2) (hden_K (z s) hzK)
      have hq := (mul_eq_zero.mp hWz).resolve_right hf_pos_z.ne'
      have hmul0 := (div_eq_zero_iff.mp hq).resolve_right (hden_K (z s) hzK).ne'
      exact sq_eq_zero_iff.mp (by nlinarith)
    have hz0K := (hz_sol.mem 0).1
    have hz0Box := mem_vii0CompactBox_iff.mp hz0K.1
    have hz_diff : z 0 3 = z 0 4 := by
      have heq := ((hasDerivAt_euclidean_iff.mp (hz_sol.hasDerivAt 0)) 1).unique
        (by simpa [hz1] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
      simp only [PiLp.neg_apply, bianchi5VF_one_of_n1_eq_zero hz0Box.2.1, hz1 0, mul_zero,
        zero_add, neg_eq_zero] at heq
      have h34_pos : 0 < z 0 3 + z 0 4 := by
        have hprod : 0 < z 0 3 * z 0 4 := hm₀_pos.trans_le hz0K.2.2
        have h3 : 0 < z 0 3 := lt_of_le_of_ne hz0Box.2.2.1
          fun h ↦ by rw [← h, zero_mul] at hprod; exact lt_irrefl _ hprod
        linarith [hz0Box.2.2.2.1]
      have hrt3 : 2 * Real.sqrt 3 ≠ 0 :=
        mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num))
      exact sub_eq_zero.mp
        ((mul_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right h34_pos.ne')).resolve_left hrt3)
    have hsq := vii0_constraint_eq hz0Box.1 hz0Box.2.1
    rw [hz1 0, hz_diff, sub_self] at hsq
    have hlt1 : z 0 0 ^ 2 < 1 := by
      have hsq_le : z 0 0 ^ 2 ≤ r₀ ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos hr₀_pos]; exact hz0K.2.1)
      nlinarith [hr₀_pos, hr₀_lt]
    linarith
  have hsum_top : Tendsto (fun t ↦ γ t 3 + γ t 4) atBot atTop := by
    have hprod_top : Tendsto (fun s ↦ δ s 3 * δ s 4) atTop atTop := by
      have h1mr : 0 < 1 - r₀ ^ 2 := by nlinarith [hr₀_pos, hr₀_lt]
      refine tendsto_atTop_mono' atTop ?_ (hf_top.atTop_mul_const h1mr)
      refine eventually_atTop.mpr ⟨0, fun s hs ↦ ?_⟩
      have hbd_sq : (δ s 0) ^ 2 ≤ r₀ ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos hr₀_pos]; exact hδ0_bd s hs)
      have heq : δ s 3 * δ s 4 = fVII0Ratio (δ s) * (1 - (δ s 0) ^ 2) := by
        rw [fVII0Ratio_def, div_mul_cancel₀ _ (hden_pos (-s)).ne']
      dsimp only
      rw [heq]; exact mul_le_mul_of_nonneg_left (by linarith) (hf_pos s).le
    rw [tendsto_atTop_atTop] at hprod_top; rw [tendsto_atBot_atTop]
    intro B
    obtain ⟨S, hS⟩ := hprod_top ((max B 0) ^ 2 / 4)
    refine ⟨-S, fun t ht ↦ ?_⟩
    have hP := hS (-t) (by linarith)
    have hsq : (max B 0) ^ 2 ≤ (γ t 3 + γ t 4) ^ 2 := by
      dsimp [δ] at hP; rw [neg_neg] at hP; nlinarith [sq_nonneg (γ t 3 - γ t 4)]
    have hsum_pos : 0 < γ t 3 + γ t 4 := add_pos (hall t).2.2.1 (hall t).2.2.2
    have hm_le : max B 0 ≤ γ t 3 + γ t 4 := by nlinarith [le_max_right B 0]
    exact (le_max_left B 0).trans hm_le
  have hα_empty : ODE.alphaLimitSet γ = ∅ := alphaLimitSet_eq_empty_of_sum_atBot hsum_top
  have hR_lim : Tendsto (fun t ↦ Real.sqrt (1 - (γ t 0) ^ 2)) atBot
      (𝓝 (Real.sqrt (1 - 1 / (4 * v ^ 2)))) := by
    have h1 : Tendsto (fun t ↦ 1 - (γ t 0) ^ 2) atBot (𝓝 (1 - 1 / (4 * v ^ 2))) := by
      simpa [show 1 - (-1 / (2 * v)) ^ 2 = 1 - 1 / (4 * v ^ 2) by ring] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (hγ0_lim.pow 2)
    exact (Real.continuous_sqrt.tendsto _).comp h1
  let R : ℝ → ℝ := fun t ↦ Real.sqrt (1 - (γ t 0) ^ 2)
  let u : ℝ → ℝ := fun t ↦ γ t 1 / R t
  let w : ℝ → ℝ := fun t ↦ (γ t 3 - γ t 4) / R t
  let ω : ℝ → ℝ := fun t ↦
    -2 * Real.sqrt 3 * (γ t 3 + γ t 4) -
      2 * (2 * v + γ t 0) * γ t 1 * (γ t 3 - γ t 4) / (1 - (γ t 0) ^ 2)
  have hR_pos (t : ℝ) : 0 < R t := Real.sqrt_pos.mpr (hden_pos t)
  have hR_sq (t : ℝ) : (R t) ^ 2 = 1 - (γ t 0) ^ 2 := Real.sq_sqrt (hden_pos t).le
  have huw_sq (t : ℝ) : (u t) ^ 2 + (w t) ^ 2 = 1 := by
    have heq := vii0_constraint_of_mem (hall t)
    dsimp [u, w]; field_simp [(hR_pos t).ne']; rw [hR_sq t]; linarith
  have hc_gamma : Continuous γ :=
    continuousOn_univ.mp fun t ht ↦ (hγ t ht).1.continuousWithinAt
  have hc_coord (i : Fin 5) : Continuous (fun t ↦ γ t i) := (continuous_coord5 i).comp hc_gamma
  have hc_ω : Continuous ω :=
    (continuous_const.mul ((hc_coord 3).add (hc_coord 4))).sub
      ((((continuous_const.mul ((continuous_const.add (hc_coord 0)))).mul (hc_coord 1)).mul
        ((hc_coord 3).sub (hc_coord 4))).div (continuous_const.sub ((hc_coord 0).pow 2))
        fun t ↦ (hden_pos t).ne')
  let z₀ : ℂ := ⟨u 0, w 0⟩
  have hz₀_norm : ‖z₀‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [z₀]; rw [← sq, ← sq, huw_sq 0, Real.sqrt_one]
  have hz₀_ne : z₀ ≠ 0 := by intro h; simp [h] at hz₀_norm
  let ψ : ℝ → ℝ := fun t ↦ Complex.arg z₀ + ∫ τ in (0 : ℝ)..t, ω τ
  have hψ_deriv (t : ℝ) : HasDerivAt ψ (ω t) t := by
    have hint := intervalIntegral.integral_hasDerivAt_right (hc_ω.intervalIntegrable 0 t)
      hc_ω.stronglyMeasurable.stronglyMeasurableAtFilter hc_ω.continuousAt
    exact (hasDerivAt_const t (Complex.arg z₀)).add hint |>.congr_deriv (zero_add _)
  have hψ_cont : Continuous ψ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hψ_deriv t).continuousAt
  have hd_R (t : ℝ) : HasDerivAt R
      (-2 * γ t 0 * (1 - sigmaSq5 (γ t)) * (2 * v * γ t 0 + 1) / R t) t := by
    have hd0 := ((hasDerivWithinAt_vii0_combinations (hγ t (mem_univ t)).1
      (hγ t (mem_univ t)).2 (hall t).2.1).1).hasDerivAt Filter.univ_mem
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hd0.pow 2)).sqrt (hden_pos t).ne'
    refine h1.congr_deriv ?_
    dsimp only [R, Pi.sub_apply, Pi.pow_apply]
    field_simp [(hR_pos t).ne']; ring
  have hd_u (t : ℝ) : HasDerivAt u (-ω t * w t) t := by
    have hcomb := hasDerivWithinAt_vii0_combinations (hγ t (mem_univ t)).1
      (hγ t (mem_univ t)).2 (hall t).2.1
    have hd1 := hcomb.2.1.hasDerivAt Filter.univ_mem
    refine (hd1.div (hd_R t) (hR_pos t).ne').congr_deriv ?_
    have h1s : γ t 1 ^ 2 = 1 - γ t 0 ^ 2 - (γ t 3 - γ t 4) ^ 2 := by
      linarith [vii0_constraint_of_mem (hall t)]
    dsimp [ω, w]; rw [sigmaSq5_def]
    field_simp [(hR_pos t).ne', (hden_pos t).ne']
    rw [hR_sq t, h1s]; ring
  have hd_w (t : ℝ) : HasDerivAt w (ω t * u t) t := by
    have hcomb := hasDerivWithinAt_vii0_combinations (hγ t (mem_univ t)).1
      (hγ t (mem_univ t)).2 (hall t).2.1
    have hd_sub := hcomb.2.2.1.hasDerivAt Filter.univ_mem
    refine (hd_sub.div (hd_R t) (hR_pos t).ne').congr_deriv ?_
    dsimp [ω, u]; rw [sigmaSq5_def]
    field_simp [(hR_pos t).ne', (hden_pos t).ne']
    rw [hR_sq t]; ring
  let E : ℝ → ℝ := fun t ↦ (u t - Real.cos (ψ t)) ^ 2 + (w t - Real.sin (ψ t)) ^ 2
  have hE_deriv (t : ℝ) : HasDerivAt E 0 t := by
    have hc_deriv : HasDerivAt (fun τ ↦ Real.cos (ψ τ)) (-Real.sin (ψ t) * ω t) t :=
      (Real.hasDerivAt_cos (ψ t)).comp t (hψ_deriv t)
    have hs_deriv : HasDerivAt (fun τ ↦ Real.sin (ψ τ)) (Real.cos (ψ t) * ω t) t :=
      (Real.hasDerivAt_sin (ψ t)).comp t (hψ_deriv t)
    refine (((((hd_u t).sub hc_deriv).pow 2).add (((hd_w t).sub hs_deriv).pow 2)).congr_deriv
      ?_)
    dsimp only [Pi.sub_apply]; ring
  have hE_zero : ∀ t : ℝ, E t = 0 := fun t ↦ by
    have hconst : E t = E 0 := is_const_of_deriv_eq_zero
      (fun s ↦ (hE_deriv s).differentiableAt) (fun s ↦ (hE_deriv s).deriv) t 0
    have hψ0 : ψ 0 = Complex.arg z₀ := by simp [ψ]
    have hcos0 : Real.cos (ψ 0) = u 0 := by
      rw [hψ0, Complex.cos_arg hz₀_ne, hz₀_norm, div_one]
    have hsin0 : Real.sin (ψ 0) = w 0 := by
      rw [hψ0, Complex.sin_arg z₀, hz₀_norm, div_one]
    rw [hconst]; simp [E, hcos0, hsin0]
  have hcoords (t : ℝ) : γ t 1 = R t * Real.cos (ψ t) ∧ γ t 3 - γ t 4 = R t * Real.sin (ψ t) := by
    have hEt := hE_zero t
    have hu_eq : u t = Real.cos (ψ t) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w t - Real.sin (ψ t))]))
    have hw_eq : w t = Real.sin (ψ t) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u t - Real.cos (ψ t))]))
    exact ⟨((div_eq_iff (hR_pos t).ne').mp hu_eq).trans (mul_comm _ _),
      ((div_eq_iff (hR_pos t).ne').mp hw_eq).trans (mul_comm _ _)⟩
  have hrt3_ge1 : 1 ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  obtain ⟨T, hT⟩ := eventually_atBot.mp (hsum_top.eventually (eventually_ge_atTop (2 : ℝ)))
  have hω_le : ∀ t ≤ T, ω t ≤ -1 := fun t ht ↦ by
    have hsum_ge2 : 2 ≤ γ t 3 + γ t 4 := hT t ht
    have h2uw : |2 * (u t * w t)| ≤ 1 := by
      have hsq : 0 ≤ (u t - w t) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (u t + w t) ^ 2 := sq_nonneg _
      rw [abs_le]; constructor <;> nlinarith [huw_sq t]
    have h2v_bd : |2 * v + γ t 0| ≤ 3 := by
      have := abs_lt.mp (habs t); rw [abs_le]; constructor <;> linarith [hv.1, hv.2]
    have hmul_bd : |2 * (2 * v + γ t 0) * γ t 1 * (γ t 3 - γ t 4) / (1 - (γ t 0) ^ 2)| ≤ 3 := by
      have heq_prod : 2 * (2 * v + γ t 0) * γ t 1 * (γ t 3 - γ t 4) / (1 - (γ t 0) ^ 2) =
          (2 * v + γ t 0) * (2 * (u t * w t)) := by
        dsimp [u, w]; field_simp [(hR_pos t).ne', (hden_pos t).ne']; rw [hR_sq t]
      rw [heq_prod, abs_mul]
      exact (mul_le_mul h2v_bd h2uw (abs_nonneg _) (by norm_num)).trans_eq (mul_one 3)
    have hlead : 4 ≤ 2 * Real.sqrt 3 * (γ t 3 + γ t 4) := by nlinarith
    dsimp [ω]; linarith [(abs_le.mp hmul_bd).1]
  have hlin_anti : AntitoneOn (fun t ↦ ψ t + t) (Iic T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic T)
      (hψ_cont.add continuous_id).continuousOn
      (fun t _ ↦ ((hψ_deriv t).add (hasDerivAt_id t)).hasDerivWithinAt.mono interior_subset)
      fun t ht ↦ by linarith [hω_le t (interior_subset ht)]
  have hstrict_anti : StrictAntiOn ψ (Iic T) := fun a ha b hb hab ↦ by
    have hle := hlin_anti ha hb hab.le; dsimp at hle; linarith
  have hψ_top : Tendsto ψ atBot atTop := by
    have hlin_top : Tendsto (fun t ↦ (ψ T + T) + (-t)) atBot atTop :=
      tendsto_const_nhds.add_atTop tendsto_neg_atBot_atTop
    refine tendsto_atTop_mono' atBot ?_ hlin_top
    refine eventually_atBot.mpr ⟨T, fun t ht ↦ ?_⟩
    have hle := hlin_anti ht (le_rfl : T ∈ Iic T) ht
    dsimp at hle; linarith
  exact ⟨hγ0_lim, hsum_top, hα_empty, hR_lim, ψ, hψ_cont, hcoords, ⟨T, hstrict_anti⟩, hψ_top⟩

/-- Complete supercritical backward asymptotics on `BianchiVII0Pos1Five` (`v ∈ (1 / 2, 1)`). -/
theorem bianchiVII0Pos1_supercritical_backward {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (h0 : γ 0 ∈ BianchiVII0Pos1Five) :
    (γ 0 ∈ LRSPlus5 ∪ LRSMinus5 →
      (∀ t : ℝ, γ t 3 = γ t 4) ∧ Tendsto (fun t ↦ γ t 3) atBot atTop ∧
        ODE.alphaLimitSet γ = ∅) ∧
    (γ 0 ∉ LRSPlus5 ∪ LRSMinus5 →
      Tendsto (fun t ↦ γ t 0) atBot (𝓝 (-1 / (2 * v))) ∧
      Tendsto (fun t ↦ γ t 3 + γ t 4) atBot atTop ∧
      ODE.alphaLimitSet γ = ∅ ∧
      Tendsto (fun t ↦ Real.sqrt (1 - (γ t 0) ^ 2)) atBot
        (𝓝 (Real.sqrt (1 - 1 / (4 * v ^ 2)))) ∧
      ∃ ψ : ℝ → ℝ, Continuous ψ ∧
        (∀ t : ℝ, γ t 1 = Real.sqrt (1 - (γ t 0) ^ 2) * Real.cos (ψ t) ∧
          γ t 3 - γ t 4 = Real.sqrt (1 - (γ t 0) ^ 2) * Real.sin (ψ t)) ∧
        (∃ T : ℝ, StrictAntiOn ψ (Iic T)) ∧ Tendsto ψ atBot atTop) := by
  have hv_pos : 0 < v := by linarith [hv.1]
  have hall := mem_bianchiVII0Pos1Five_of_isSolution5On convex_univ (mem_univ 0) hγ h0
  refine ⟨fun hLRS ↦ ?_, fun hnot ↦ bianchiVII0Pos1_supercritical_backward_nonLRS hv hγ h0 hnot⟩
  rcases hLRS with hp | hm
  · have hform := lrsPlus5_coords_and_exp_of_isODE5On convex_univ (mem_univ 0) hγ.isODE5On hp
    have ha := lrsPlus5_asymptotics ⟨hv_pos, hv.2⟩ hγ.isODE5On hp
    have hlim3 : Tendsto (fun t ↦ γ t 3) atBot atTop :=
      ha.2.2.1.congr fun t ↦ abs_of_pos (hall t (mem_univ t)).2.2.1
    exact ⟨fun t ↦ (hform t (mem_univ t)).2.2.2.1, hlim3, ha.2.2.2⟩
  · have hform := lrsMinus5_coords_and_exp_of_isODE5On convex_univ (mem_univ 0) hγ.isODE5On hm
    have ha := lrsMinus5_asymptotics_supercritical hv hγ.isODE5On hm
    have hlim3 : Tendsto (fun t ↦ γ t 3) atBot atTop :=
      ha.2.2.1.congr fun t ↦ abs_of_pos (hall t (mem_univ t)).2.2.1
    exact ⟨fun t ↦ (hform t (mem_univ t)).2.2.2.1, hlim3, ha.2.2.2⟩

end SupercriticalBackward

end Papers.arxiv_2603_13104
