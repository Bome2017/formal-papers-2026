module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Yurtoğlu, Dilara Yapışkan, Ebenezer
   Bonyah, Beyza Billur İskender Eroğlu, Derya Avcı, Delfim F. M. Torres, "Dynamic Analysis and
   Optimal Prevention Strategies for Monkeypox Spread Modeled via the Mittag--Leffler Kernel",
   arXiv:2602.13208 (v1), https://arxiv.org/abs/2602.13208, DOI:
   https://doi.org/10.3390/fractalfract10010044. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13208.PontryaginOptimality
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Joint Non-Vacuity Witness and Critical-Gain Singularity for Volterra Pontryagin Optimality

Constructs an explicit `section7Rates` witness and the critical-gain adjoint singularity
counterexample for Theorem 8 (`\label{Theorem8}`, lines 1525–1702) of Yurtoğlu et al.
(`arXiv:2602.13208v1`):

1. `Papers.«arxiv-2602.13208».pontryagin_nonvacuity_witness`: joint non-vacuity witness on
   `section7Rates` at $\alpha = 1/2$, $t_f = 1$, $w = (1, 1, 1)$ at the positive disease-free
   equilibrium $x_0 = (\sqrt{\theta_h / \mu_h}, 0, 0, 0, 0, \sqrt{\theta_r / \mu_r}, 0, 0)$,
   quantifying `hopt` over **all** `MeasureTheory.AEStronglyMeasurable` admissible controls in
   `admissibleControls 1`.
2. `Papers.«arxiv-2602.13208».no_abIntegralRight_costate_of_critical_gain`: compiling
   counterexample showing that when the critical gain condition $\frac{1 - \alpha}{B}
   \|D_x f(u^*(t), x^*(t))\| < 1$ fails (specifically $\frac{1-\alpha}{B} \lambda_+ = 1$ and
   $\frac{1-\alpha}{B} \|D_x f\| \ge 1$), **no** right-sided AB Volterra co-state trajectory
   $\lambda$ can exist on $[0, 1]$.

The positive-infection active-saturated-control witness `pontryagin_nonvacuity_witness_active` is
constructed in `PontryaginActiveWitness.lean`.

## Main declarations

- `Papers.«arxiv-2602.13208».pontryagin_nonvacuity_witness`:
  joint non-vacuity witness on `section7Rates` quantifying `hopt` over measurable controls.
- `Papers.«arxiv-2602.13208».no_abIntegralRight_costate_of_critical_gain`:
  critical-gain counterexample proving nonexistence of the right-sided Volterra co-state when
  $\frac{1-\alpha}{B} \|D_x f\| \ge 1$ and $\frac{1-\alpha}{B} \lambda_+ = 1$.

## Source correspondence

* `Monkeypox-Spread-Control-preprint.tex`, Section 6
  (`\label{Theorem8}`, `\label{bbie3}`, lines 1525–1702) and Section 7 parameters (lines
  1790–1794).
-/

public section

namespace Papers.arxiv_2602_13208

open Filter MeasureTheory Set
open scoped Topology

private lemma fin8_forall_nv {P : Fin 8 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ i : Fin 8, P i := by
  intro i; fin_cases i; exacts [h0, h1, h2, h3, h4, h5, h6, h7]

private lemma fin3_forall_nv {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ k : Fin 3, P k := by
  intro k; fin_cases k; exacts [h0, h1, h2]

private lemma rpow_half_of_sq_nv {q : ℝ} (hq : 0 ≤ q) : (q ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = q := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq]; norm_num

private lemma abIntegral_infected_zero_of_bound {p : MonkeypoxRates} {α B tf : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 8)} {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (htf : 0 ≤ tf)
    (hx_sol : IsControlledABVolterraSolution p α B tf u x₀ x)
    (hx₀_inf : eh x₀ = 0 ∧ ih x₀ = 0 ∧ qh x₀ = 0 ∧ er x₀ = 0 ∧ ir x₀ = 0)
    (hB_big : ∃ C : ℝ, 0 ≤ C ∧
      5 * ((1 - α) / B + tf ^ α / (B * Real.Gamma α)) * C < 1 ∧
      ∀ s ∈ Set.Icc 0 tf,
        |eh (controlledDrift p α (u s) (x s))| ≤ C * (|eh (x s)| + |ih (x s)| + |ir (x s)|) ∧
        |ih (controlledDrift p α (u s) (x s))| ≤ C * (|eh (x s)| + |ih (x s)|) ∧
        |qh (controlledDrift p α (u s) (x s))| ≤ C * (|eh (x s)| + |ih (x s)| + |qh (x s)|) ∧
        |er (controlledDrift p α (u s) (x s))| ≤ C * (|er (x s)| + |ir (x s)|) ∧
        |ir (controlledDrift p α (u s) (x s))| ≤ C * (|er (x s)| + |ir (x s)|)) :
    ∀ t ∈ Set.Icc 0 tf, eh (x t) = 0 ∧ ih (x t) = 0 := by
  have hx_cont : ContinuousOn x (Set.Icc 0 tf) := (isControlledABVolterraSolution_iff.mp hx_sol).1
  obtain ⟨C, hC_nn, hq_lt1, hdrift_bd⟩ := hB_big
  let φ : ℝ → ℝ := fun t ↦ |eh (x t)| + |ih (x t)| + |qh (x t)| + |er (x t)| + |ir (x t)|
  have hφ_cont : ContinuousOn φ (Set.Icc 0 tf) := by
    have c1 := (ehCLM.continuous.comp_continuousOn hx_cont).abs
    have c2 := (ihCLM.continuous.comp_continuousOn hx_cont).abs
    have c3 := (qhCLM.continuous.comp_continuousOn hx_cont).abs
    have c4 := (erCLM.continuous.comp_continuousOn hx_cont).abs
    have c5 := (irCLM.continuous.comp_continuousOn hx_cont).abs
    exact ((((c1.add c2).add c3).add c4).add c5).congr fun t _ ↦ by
      simp [φ, ehCLM_apply, ihCLM_apply, qhCLM_apply, erCLM_apply, irCLM_apply]
  obtain ⟨t_m, ht_m, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr htf⟩ hφ_cont
  let M : ℝ := φ t_m
  have hM_nn : 0 ≤ M := by dsimp [M, φ]; positivity
  have hφ_le_M : ∀ s ∈ Set.Icc 0 tf, φ s ≤ M := fun s hs ↦ isMaxOn_iff.mp ht_max s hs
  let κ : ℝ := (1 - α) / B + tf ^ α / (B * Real.Gamma α)
  have h_ab_comp : ∀ (L : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ) (h0 : L x₀ = 0)
      (hbd : ∀ s ∈ Set.Icc 0 tf, ‖L (controlledDrift p α (u s) (x s))‖ ≤ C * M)
      (t : ℝ) (ht : t ∈ Set.Icc 0 tf), |L (x t)| ≤ κ * (C * M) := by
    intro L h0 hbd t ht
    have hxt := congrArg L ((isControlledABVolterraSolution_iff.mp hx_sol).2 t ht)
    rw [map_add, h0, zero_add, MeasureTheory.abIntegral_def, map_add, map_smul, map_smul] at hxt
    have hΓ : 0 < B * Real.Gamma α := mul_pos hB (Real.Gamma_pos_of_pos hα0)
    have h1α : 0 ≤ (1 - α) / B := div_nonneg (sub_nonneg.mpr hα1.le) hB.le
    have hCM : 0 ≤ C * M := mul_nonneg hC_nn hM_nn
    have hpow_le : t ^ α ≤ tf ^ α := Real.rpow_le_rpow ht.1 ht.2 hα0.le
    by_cases hint : IntegrableOn (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) •
        controlledDrift p α (u s) (x s)) (Set.Ioo 0 t)
    · have hcomm : L (MeasureTheory.riemannLiouvilleIntegral α 0
          (fun s ↦ controlledDrift p α (u s) (x s)) t) =
          MeasureTheory.riemannLiouvilleIntegral α 0
            (fun s ↦ L (controlledDrift p α (u s) (x s))) t := by
        rw [MeasureTheory.riemannLiouvilleIntegral_def,
          MeasureTheory.riemannLiouvilleIntegral_def, ← L.integral_comp_comm hint]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        rw [map_smul]
      rw [hcomm] at hxt
      have hcomm2 : MeasureTheory.abIntegral α B 0
            (fun s ↦ L (controlledDrift p α (u s) (x s))) t =
          ((1 - α) / B) • L (controlledDrift p α (u t) (x t)) +
            (α / B) • MeasureTheory.riemannLiouvilleIntegral α 0
              (fun s ↦ L (controlledDrift p α (u s) (x s))) t := by
        rw [MeasureTheory.abIntegral_def]
      rw [← hcomm2] at hxt
      have hnorm : |L (x t)| ≤ ((1 - α) / B + (t - 0) ^ α / (B * Real.Gamma α)) * (C * M) := by
        have hb := MeasureTheory.norm_abIntegral_le (B := B) hα0 hα1.le hB ht.1
          (f := fun s ↦ L (controlledDrift p α (u s) (x s))) (M := C * M)
          fun s hs ↦ hbd s ⟨hs.1, hs.2.trans ht.2⟩
        rw [← hxt, Real.norm_eq_abs] at hb
        exact hb
      have hκ_le : (1 - α) / B + (t - 0) ^ α / (B * Real.Gamma α) ≤ κ := by
        rw [sub_zero]; exact add_le_add le_rfl (div_le_div_of_nonneg_right hpow_le hΓ.le)
      exact hnorm.trans (mul_le_mul_of_nonneg_right hκ_le hCM)
    · have hrl0 : MeasureTheory.riemannLiouvilleIntegral α 0
          (fun s ↦ controlledDrift p α (u s) (x s)) t = 0 := by
        rw [MeasureTheory.riemannLiouvilleIntegral_def]
        exact MeasureTheory.integral_undef hint
      rw [hrl0, map_zero, smul_zero, add_zero, smul_eq_mul] at hxt
      have hnorm : |L (x t)| ≤ ((1 - α) / B) * (C * M) := by
        rw [hxt, abs_mul, abs_of_nonneg h1α]
        exact mul_le_mul_of_nonneg_left
          ((Real.norm_eq_abs _).symm ▸ hbd t ht) h1α
      have hκ_le : (1 - α) / B ≤ κ :=
        le_add_of_nonneg_right (div_nonneg (Real.rpow_nonneg (ht.1.trans ht.2) α) hΓ.le)
      exact hnorm.trans (mul_le_mul_of_nonneg_right hκ_le hCM)
  have hbd_eh : ∀ s ∈ Set.Icc 0 tf, ‖ehCLM (controlledDrift p α (u s) (x s))‖ ≤ C * M :=
    fun s hs ↦ by
      rw [ehCLM_apply, Real.norm_eq_abs]
      refine (hdrift_bd s hs).1.trans (mul_le_mul_of_nonneg_left ?_ hC_nn)
      have := hφ_le_M s hs; dsimp [φ] at this
      linarith [abs_nonneg (qh (x s)), abs_nonneg (er (x s))]
  have hbd_ih : ∀ s ∈ Set.Icc 0 tf, ‖ihCLM (controlledDrift p α (u s) (x s))‖ ≤ C * M :=
    fun s hs ↦ by
      rw [ihCLM_apply, Real.norm_eq_abs]
      refine (hdrift_bd s hs).2.1.trans (mul_le_mul_of_nonneg_left ?_ hC_nn)
      have := hφ_le_M s hs; dsimp [φ] at this
      linarith [abs_nonneg (qh (x s)), abs_nonneg (er (x s)), abs_nonneg (ir (x s))]
  have hbd_qh : ∀ s ∈ Set.Icc 0 tf, ‖qhCLM (controlledDrift p α (u s) (x s))‖ ≤ C * M :=
    fun s hs ↦ by
      rw [qhCLM_apply, Real.norm_eq_abs]
      refine (hdrift_bd s hs).2.2.1.trans (mul_le_mul_of_nonneg_left ?_ hC_nn)
      have := hφ_le_M s hs; dsimp [φ] at this
      linarith [abs_nonneg (er (x s)), abs_nonneg (ir (x s))]
  have hbd_er : ∀ s ∈ Set.Icc 0 tf, ‖erCLM (controlledDrift p α (u s) (x s))‖ ≤ C * M :=
    fun s hs ↦ by
      rw [erCLM_apply, Real.norm_eq_abs]
      refine (hdrift_bd s hs).2.2.2.1.trans (mul_le_mul_of_nonneg_left ?_ hC_nn)
      have := hφ_le_M s hs; dsimp [φ] at this
      linarith [abs_nonneg (eh (x s)), abs_nonneg (ih (x s)), abs_nonneg (qh (x s))]
  have hbd_ir : ∀ s ∈ Set.Icc 0 tf, ‖irCLM (controlledDrift p α (u s) (x s))‖ ≤ C * M :=
    fun s hs ↦ by
      rw [irCLM_apply, Real.norm_eq_abs]
      refine (hdrift_bd s hs).2.2.2.2.trans (mul_le_mul_of_nonneg_left ?_ hC_nn)
      have := hφ_le_M s hs; dsimp [φ] at this
      linarith [abs_nonneg (eh (x s)), abs_nonneg (ih (x s)), abs_nonneg (qh (x s))]
  have hM_le : M ≤ 5 * κ * C * M := by
    have h1 := h_ab_comp ehCLM (by simp [hx₀_inf.1]) hbd_eh t_m ht_m
    have h2 := h_ab_comp ihCLM (by simp [hx₀_inf.2.1]) hbd_ih t_m ht_m
    have h3 := h_ab_comp qhCLM (by simp [hx₀_inf.2.2.1]) hbd_qh t_m ht_m
    have h4 := h_ab_comp erCLM (by simp [hx₀_inf.2.2.2.1]) hbd_er t_m ht_m
    have h5 := h_ab_comp irCLM (by simp [hx₀_inf.2.2.2.2]) hbd_ir t_m ht_m
    simp only [ehCLM_apply, ihCLM_apply, qhCLM_apply, erCLM_apply, irCLM_apply] at h1 h2 h3 h4 h5
    dsimp [M, φ]; linarith
  have hM0 : M = 0 := by nlinarith [hq_lt1, hM_nn]
  intro t ht
  have hφ0 : φ t ≤ 0 := (hφ_le_M t ht).trans hM0.le
  dsimp [φ] at hφ0
  refine ⟨abs_eq_zero.mp ?_, abs_eq_zero.mp ?_⟩ <;>
    linarith [abs_nonneg (eh (x t)), abs_nonneg (ih (x t)), abs_nonneg (qh (x t)),
      abs_nonneg (er (x t)), abs_nonneg (ir (x t))]

private lemma abs_le_ball_comp {xStar x : EuclideanSpace ℝ (Fin 8)} {r : ℝ} (i : Fin 8)
    (h : ‖x - xStar‖ ≤ r) : |x i - xStar i| ≤ r := by
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using (PiLp.norm_apply_le (x - xStar) i).trans h

private lemma section7Rates_inf_bound_helper {α sh₀ sr₀ C_inf : ℝ} {p : MonkeypoxRates}
    {x : EuclideanSpace ℝ (Fin 8)} {u : Fin 3 → ℝ}
    (hp : p.IsPositive) (hNh_ge : 1 / 2 ≤ totalHuman x) (hNr_ge : 1 / 30 ≤ totalRodent x)
    (hsh_bd : |sh x| ≤ sh₀ + 1) (hsr_bd : |sr x| ≤ sr₀ + 1)
    (hu1_bd : |u 1| ≤ 1) (hu2_bd : |u 2| ≤ 1)
    (hC_eq : C_inf = 4 * (p.β1 ^ α * (sh₀ + 1) / (1 / 2) + p.β2 ^ α * (sh₀ + 1) / (1 / 2) +
      p.α1 ^ α + p.α2 ^ α + p.μh ^ α + p.δh ^ α + p.γ ^ α + p.φ ^ α + p.τ ^ α +
      p.β3 ^ α * (sr₀ + 1) / (1 / 30) + p.μr ^ α + p.α3 ^ α + p.δr ^ α + 4) +
      (2 * (p.α1 ^ α + p.α2 ^ α + p.μh ^ α) + 1)) :
    |eh (controlledDrift p α u x)| ≤ C_inf * (|eh x| + |ih x| + |ir x|) ∧
    |ih (controlledDrift p α u x)| ≤ C_inf * (|eh x| + |ih x|) ∧
    |qh (controlledDrift p α u x)| ≤ C_inf * (|eh x| + |ih x| + |qh x|) ∧
    |er (controlledDrift p α u x)| ≤ C_inf * (|er x| + |ir x|) ∧
    |ir (controlledDrift p α u x)| ≤ C_inf * (|er x| + |ir x|) := by
  have hb1 := (hp.β1_rpow_pos α).le; have hb2 := (hp.β2_rpow_pos α).le
  have hb3 := (hp.β3_rpow_pos α).le; have ha1 := (hp.α1_rpow_pos α).le
  have ha2 := (hp.α2_rpow_pos α).le; have ha3 := (hp.α3_rpow_pos α).le
  have hμh := (hp.μh_rpow_pos α).le; have hδh := (hp.δh_rpow_pos α).le
  have hγ := (hp.γ_rpow_pos α).le; have hφ := (hp.φ_rpow_pos α).le
  have hτ := (hp.τ_rpow_pos α).le; have hμr := (hp.μr_rpow_pos α).le
  have hδr := (hp.δr_rpow_pos α).le
  have hsh_nn : 0 ≤ sh₀ + 1 := (abs_nonneg (sh x)).trans hsh_bd
  have hsr_nn : 0 ≤ sr₀ + 1 := (abs_nonneg (sr x)).trans hsr_bd
  let c_h1 := p.β1 ^ α * (sh₀ + 1) / (1 / 2)
  let c_h2 := p.β2 ^ α * (sh₀ + 1) / (1 / 2)
  let c_r := p.β3 ^ α * (sr₀ + 1) / (1 / 30)
  have hc_h1 : 0 ≤ c_h1 := by dsimp [c_h1]; positivity
  have hc_h2 : 0 ≤ c_h2 := by dsimp [c_h2]; positivity
  have hc_r : 0 ≤ c_r := by dsimp [c_r]; positivity
  have h_inf_h : |(p.β1 ^ α * ir x + p.β2 ^ α * ih x) * sh x / totalHuman x| ≤
      (c_h1 + c_h2) * (|eh x| + |ih x| + |ir x|) := by
    rw [abs_div, abs_of_pos (by linarith : 0 < totalHuman x), abs_mul]
    have hnum : |p.β1 ^ α * ir x + p.β2 ^ α * ih x| * |sh x| ≤
        (p.β1 ^ α * |ir x| + p.β2 ^ α * |ih x|) * (sh₀ + 1) := by
      refine mul_le_mul ((abs_add_le _ _).trans ?_) hsh_bd (abs_nonneg _) (by positivity)
      rw [abs_mul, abs_mul, abs_of_nonneg hb1, abs_of_nonneg hb2]
    have hdiv : |p.β1 ^ α * ir x + p.β2 ^ α * ih x| * |sh x| / totalHuman x ≤
        ((p.β1 ^ α * |ir x| + p.β2 ^ α * |ih x|) * (sh₀ + 1)) / (1 / 2) :=
      (div_le_div_of_nonneg_right hnum (by linarith)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hNh_ge)
    have hlin : ((p.β1 ^ α * |ir x| + p.β2 ^ α * |ih x|) * (sh₀ + 1)) / (1 / 2) =
        c_h1 * |ir x| + c_h2 * |ih x| := by dsimp [c_h1, c_h2]; ring
    rw [hlin] at hdiv
    have hmir : c_h1 * |ir x| ≤ c_h1 * (|eh x| + |ih x| + |ir x|) :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (eh x), abs_nonneg (ih x)]) hc_h1
    have hmih : c_h2 * |ih x| ≤ c_h2 * (|eh x| + |ih x| + |ir x|) :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (eh x), abs_nonneg (ir x)]) hc_h2
    linarith
  have h_inf_r : |p.β3 ^ α * sr x * ir x / totalRodent x| ≤ c_r * (|er x| + |ir x|) := by
    rw [abs_div, abs_of_pos (by linarith : 0 < totalRodent x), abs_mul, abs_mul,
      abs_of_nonneg hb3]
    have hnum : p.β3 ^ α * |sr x| * |ir x| ≤ p.β3 ^ α * (sr₀ + 1) * |ir x| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsr_bd hb3) (abs_nonneg _)
    have hdiv : p.β3 ^ α * |sr x| * |ir x| / totalRodent x ≤
        (p.β3 ^ α * (sr₀ + 1) * |ir x|) / (1 / 30) :=
      (div_le_div_of_nonneg_right hnum (by linarith)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hNr_ge)
    have hlin : (p.β3 ^ α * (sr₀ + 1) * |ir x|) / (1 / 30) = c_r * |ir x| := by
      dsimp [c_r]; ring
    rw [hlin] at hdiv
    have hmir : c_r * |ir x| ≤ c_r * (|er x| + |ir x|) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg (er x))) hc_r
    exact hdiv.trans hmir
  have hu1 : |u 1 * ih x| ≤ 1 * |ih x| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu1_bd (abs_nonneg _)
  have hu2 : |u 2 * ih x| ≤ 1 * |ih x| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu2_bd (abs_nonneg _)
  have hC_rw : C_inf = 4 * (c_h1 + c_h2 +
      (p.α1 ^ α + p.α2 ^ α + p.μh ^ α + p.δh ^ α + p.γ ^ α + p.φ ^ α + p.τ ^ α) +
      c_r + (p.μr ^ α + p.α3 ^ α + p.δr ^ α) + 4) +
      (2 * (p.α1 ^ α + p.α2 ^ α + p.μh ^ α) + 1) := by
    rw [hC_eq]; dsimp [c_h1, c_h2, c_r]; ring
  have h_le_C_eh : c_h1 + c_h2 + (p.α1 ^ α + p.α2 ^ α + p.μh ^ α) ≤ C_inf := by
    rw [hC_rw]; linarith
  have h_le_C_ih : p.α1 ^ α + (p.μh ^ α + p.δh ^ α + p.γ ^ α) + 2 ≤ C_inf := by
    rw [hC_rw]; linarith
  have h_le_C_qh : p.α2 ^ α + (p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α) + 1 ≤ C_inf := by
    rw [hC_rw]; linarith
  have h_le_C_er : c_r + (p.μr ^ α + p.α3 ^ α) ≤ C_inf := by
    rw [hC_rw]; linarith
  have h_le_C_ir : p.α3 ^ α + (p.μr ^ α + p.δr ^ α) ≤ C_inf := by
    rw [hC_rw]; linarith
  have ha12μ : 0 ≤ p.α1 ^ α + p.α2 ^ α + p.μh ^ α := by positivity
  have hμδγ : 0 ≤ p.μh ^ α + p.δh ^ α + p.γ ^ α := by positivity
  have hφτμδ : 0 ≤ p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α := by positivity
  have hμrα3 : 0 ≤ p.μr ^ α + p.α3 ^ α := by positivity
  have hμrδr : 0 ≤ p.μr ^ α + p.δr ^ α := by positivity
  have hC_nn : 0 ≤ C_inf := (add_nonneg hc_h1 hc_h2 |>.trans (by linarith)).trans h_le_C_eh
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [eh_controlledDrift]
    have h2 : |(p.α1 ^ α + p.α2 ^ α + p.μh ^ α) * eh x| ≤
        (p.α1 ^ α + p.α2 ^ α + p.μh ^ α) * (|eh x| + |ih x| + |ir x|) := by
      rw [abs_mul, abs_of_nonneg ha12μ]
      exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (ih x), abs_nonneg (ir x)]) ha12μ
    calc _ ≤ |(p.β1 ^ α * ir x + p.β2 ^ α * ih x) * sh x / totalHuman x| +
          |(p.α1 ^ α + p.α2 ^ α + p.μh ^ α) * eh x| := abs_sub _ _
      _ ≤ (c_h1 + c_h2) * (|eh x| + |ih x| + |ir x|) +
          (p.α1 ^ α + p.α2 ^ α + p.μh ^ α) * (|eh x| + |ih x| + |ir x|) := add_le_add h_inf_h h2
      _ = (c_h1 + c_h2 + (p.α1 ^ α + p.α2 ^ α + p.μh ^ α)) *
          (|eh x| + |ih x| + |ir x|) := by ring
      _ ≤ C_inf * (|eh x| + |ih x| + |ir x|) :=
          mul_le_mul_of_nonneg_right h_le_C_eh (by positivity)
  · rw [ih_controlledDrift]
    have h1 : |p.α1 ^ α * eh x - (p.μh ^ α + p.δh ^ α + p.γ ^ α) * ih x| ≤
        p.α1 ^ α * |eh x| + (p.μh ^ α + p.δh ^ α + p.γ ^ α) * |ih x| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ha1, abs_of_nonneg hμδγ]
    have h2 : p.α1 ^ α * |eh x| ≤ C_inf * |eh x| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h3 : (p.μh ^ α + p.δh ^ α + p.γ ^ α + 2) * |ih x| ≤ C_inf * |ih x| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    calc _ ≤ (|p.α1 ^ α * eh x - (p.μh ^ α + p.δh ^ α + p.γ ^ α) * ih x| + |u 1 * ih x|) +
          |u 2 * ih x| := (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ ((p.α1 ^ α * |eh x| + (p.μh ^ α + p.δh ^ α + p.γ ^ α) * |ih x|) + 1 * |ih x|) +
          1 * |ih x| := add_le_add (add_le_add h1 hu1) hu2
      _ = p.α1 ^ α * |eh x| + (p.μh ^ α + p.δh ^ α + p.γ ^ α + 2) * |ih x| := by ring
      _ ≤ C_inf * |eh x| + C_inf * |ih x| := add_le_add h2 h3
      _ = C_inf * (|eh x| + |ih x|) := by ring
  · rw [qh_controlledDrift]
    have h1 : |p.α2 ^ α * eh x - (p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α) * qh x| ≤
        p.α2 ^ α * |eh x| + (p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α) * |qh x| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ha2, abs_of_nonneg hφτμδ]
    have h2 : p.α2 ^ α * |eh x| ≤ C_inf * |eh x| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h3 : 1 * |ih x| ≤ C_inf * |ih x| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h4 : (p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α) * |qh x| ≤ C_inf * |qh x| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    calc _ ≤ |p.α2 ^ α * eh x - (p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α) * qh x| +
          |u 2 * ih x| := abs_add_le _ _
      _ ≤ (p.α2 ^ α * |eh x| + (p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α) * |qh x|) +
          1 * |ih x| := add_le_add h1 hu2
      _ = p.α2 ^ α * |eh x| + 1 * |ih x| +
          (p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α) * |qh x| := by ring
      _ ≤ C_inf * |eh x| + C_inf * |ih x| + C_inf * |qh x| := add_le_add (add_le_add h2 h3) h4
      _ = C_inf * (|eh x| + |ih x| + |qh x|) := by ring
  · rw [er_controlledDrift]
    have h2 : |(p.μr ^ α + p.α3 ^ α) * er x| ≤ (p.μr ^ α + p.α3 ^ α) * (|er x| + |ir x|) := by
      rw [abs_mul, abs_of_nonneg hμrα3]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg (ir x))) hμrα3
    calc _ ≤ |p.β3 ^ α * sr x * ir x / totalRodent x| + |(p.μr ^ α + p.α3 ^ α) * er x| :=
          abs_sub _ _
      _ ≤ c_r * (|er x| + |ir x|) + (p.μr ^ α + p.α3 ^ α) * (|er x| + |ir x|) :=
          add_le_add h_inf_r h2
      _ = (c_r + (p.μr ^ α + p.α3 ^ α)) * (|er x| + |ir x|) := by ring
      _ ≤ C_inf * (|er x| + |ir x|) := mul_le_mul_of_nonneg_right h_le_C_er (by positivity)
  · rw [ir_controlledDrift]
    have h2 : p.α3 ^ α * |er x| ≤ C_inf * |er x| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h3 : (p.μr ^ α + p.δr ^ α) * |ir x| ≤ C_inf * |ir x| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    calc _ ≤ |p.α3 ^ α * er x| + |(p.μr ^ α + p.δr ^ α) * ir x| := abs_sub _ _
      _ = p.α3 ^ α * |er x| + (p.μr ^ α + p.δr ^ α) * |ir x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha3, abs_of_nonneg hμrδr]
      _ ≤ C_inf * |er x| + C_inf * |ir x| := add_le_add h2 h3
      _ = C_inf * (|er x| + |ir x|) := by ring

private lemma bound_of_scaled_bilecki {K C L Mr M : ℝ}
    (hK : 0 < K) (hK_C : K ≤ C) (hL : 0 ≤ L) (hMr : 1 ≤ Mr) (hM : 0 ≤ M)
    (hle : M ≤ (1 / (20 * (K + 1) * (C + L + Mr + 1))) * (Mr + L * M)) :
    M ≤ 1 / (2 * K) := by
  have hC : 0 ≤ C := hK.le.trans hK_C
  have hden : 0 < 20 * (K + 1) * (C + L + Mr + 1) := by positivity
  have hmul : M * (20 * (K + 1) * (C + L + Mr + 1)) ≤ Mr + L * M := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hden] at hle
    exact hle
  have h1 : 20 * (K + 1) * Mr * M + L * M ≤ M * (20 * (K + 1) * (C + L + Mr + 1)) := by
    have hdiff : M * (20 * (K + 1) * (C + L + Mr + 1)) - (20 * (K + 1) * Mr * M + L * M) =
        (20 * (K + 1) * (C + 1) + (20 * K + 19) * L) * M := by ring
    have hnn : 0 ≤ (20 * (K + 1) * (C + 1) + (20 * K + 19) * L) * M := by positivity
    linarith
  have h2 : (20 * (K + 1) * M) * Mr ≤ 1 * Mr := by linarith
  have h3 : 20 * (K + 1) * M ≤ 1 := le_of_mul_le_mul_right h2 (by positivity)
  have h2K : M * (2 * K) ≤ 1 := by
    have hnn : 0 ≤ (18 * K + 20) * M := by positivity
    linarith
  exact (le_div_iff₀ (by positivity)).mpr h2K

/-- **Joint non-vacuity witness for Theorem 8** on `section7Rates` at $\alpha = 1/2$, $t_f = 1$,
$w = (1, 1, 1)$, and the positive disease-free equilibrium $x_0 = (\sqrt{\theta_h/\mu_h}, 0, 0,
0, 0, \sqrt{\theta_r/\mu_r}, 0, 0)$, verifying all hypotheses of
`pontryagin_optimality_system_abVolterra` simultaneously (including local optimality over all
`AEStronglyMeasurable` admissible controls in `admissibleControls 1`) with strictly positive
populations, $u^* \equiv 0$, and strictly nonzero co-state $\lambda(0) \ne 0, \lambda(1) \ne 0$. -/
theorem pontryagin_nonvacuity_witness :
    ∃ (B : ℝ) (w : Fin 3 → ℝ) (x₀ : EuclideanSpace ℝ (Fin 8))
      (xStar : ℝ → EuclideanSpace ℝ (Fin 8)) (uStar : ℝ → Fin 3 → ℝ),
      0 < B ∧ (∀ k : Fin 3, 0 < w k) ∧ uStar ∈ admissibleControls 1 ∧
      ContinuousOn uStar (Set.Icc 0 1) ∧ ContinuousOn xStar (Set.Icc 0 1) ∧
      IsControlledABVolterraSolution section7Rates (1 / 2) B 1 uStar x₀ xStar ∧
      (∀ t ∈ Set.Icc 0 1, 0 < totalHuman (xStar t) ∧ 0 < totalRodent (xStar t)) ∧
      (∀ t ∈ Set.Icc 0 1,
        ((1 - (1 / 2 : ℝ)) / B) *
          ‖fderiv ℝ (controlledDrift section7Rates (1 / 2) (uStar t)) (xStar t)‖ < 1) ∧
      (∀ u ∈ admissibleControls 1,
        MeasureTheory.AEStronglyMeasurable u (volume.restrict (Set.Icc 0 1)) →
        ∀ x : ℝ → EuclideanSpace ℝ (Fin 8),
        IsControlledABVolterraSolution section7Rates (1 / 2) B 1 u x₀ x →
        (∀ t ∈ Set.Icc 0 1, ‖x t - xStar t‖ ≤ (1 / 10 : ℝ)) →
        objectiveFunctional 1 w xStar uStar ≤ objectiveFunctional 1 w x u) ∧
      ∃ lam : ℝ → EuclideanSpace ℝ (Fin 8),
        ContinuousOn lam (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, lam t = MeasureTheory.abIntegralRight (1 / 2) B 1
          (fun s ↦ costateRHS section7Rates (1 / 2) (xStar s) (uStar s) (lam s)) t) ∧
        lam 0 ≠ 0 ∧ lam 1 ≠ 0 := by
  let p := section7Rates
  let α : ℝ := 1 / 2
  let w : Fin 3 → ℝ := ![1, 1, 1]
  let sh₀ : ℝ := p.θh ^ α / p.μh ^ α
  let sr₀ : ℝ := p.θr ^ α / p.μr ^ α
  let x₀ : EuclideanSpace ℝ (Fin 8) := mkCompartments sh₀ 0 0 0 0 sr₀ 0 0
  let xStar : ℝ → EuclideanSpace ℝ (Fin 8) := fun _ ↦ x₀
  let uStar : ℝ → Fin 3 → ℝ := 0
  have hsh₀_pos : 0 < sh₀ :=
    div_pos (section7Rates_isPositive.θh_rpow_pos α) (section7Rates_isPositive.μh_rpow_pos α)
  have hsr₀_pos : 0 < sr₀ :=
    div_pos (section7Rates_isPositive.θr_rpow_pos α) (section7Rates_isPositive.μr_rpow_pos α)
  have hNh₀ : totalHuman x₀ = sh₀ := by simp only [x₀, totalHuman_mkCompartments]; ring
  have hNr₀ : totalRodent x₀ = sr₀ := by simp only [x₀, totalRodent_mkCompartments]; ring
  have hsh₀_ge1 : 1 ≤ sh₀ := by
    have hpow : (1 : ℝ) ≤ (29 / 1000 : ℝ) ^ (1 / 2 : ℝ) / (2 / 100 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [one_le_div (Real.rpow_pos_of_pos (by norm_num) _)]
      exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    simpa [sh₀, p, α, section7Rates_θh, section7Rates_μh] using hpow
  have hsr₀_gt : (1 / 3 : ℝ) < sr₀ := by
    have hsq : ((1 / 3 : ℝ) ^ (2 : ℕ)) < ((2 / 10 : ℝ) / (3 / 2 : ℝ)) := by norm_num
    have hrp : (((1 / 3 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ)) <
        ((2 / 10 : ℝ) / (3 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_lt_rpow (by positivity) hsq (by norm_num)
    have h13 : (((1 / 3 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ)) = 1 / 3 := by norm_num
    rw [h13, Real.div_rpow (by norm_num) (by norm_num)] at hrp
    simpa [sr₀, p, α, section7Rates_θr, section7Rates_μr] using hrp
  have hdrift0 : controlledDrift p α 0 x₀ = 0 := by
    apply compartments_ext
    · simp only [sh_controlledDrift, x₀, sh_mkCompartments, ih_mkCompartments, qh_mkCompartments,
        ir_mkCompartments, totalHuman_mkCompartments, Pi.zero_apply, sh_zero, mul_zero, add_zero,
        zero_mul, sub_zero, zero_div]
      rw [show p.μh ^ α * sh₀ = p.θh ^ α from
        mul_div_cancel₀ _ (section7Rates_isPositive.μh_rpow_pos α).ne', sub_self]
    · simp [x₀]
    · simp [x₀]
    · simp [x₀]
    · simp [x₀]
    · simp only [sr_controlledDrift, x₀, sr_mkCompartments, ir_mkCompartments,
        totalRodent_mkCompartments, sr_zero, mul_zero, zero_div, sub_zero]
      rw [show p.μr ^ α * sr₀ = p.θr ^ α from
        mul_div_cancel₀ _ (section7Rates_isPositive.μr_rpow_pos α).ne', sub_self]
    · simp [x₀]
    · simp [x₀]
  have hb1 := (section7Rates_isPositive.β1_rpow_pos α).le
  have hb2 := (section7Rates_isPositive.β2_rpow_pos α).le
  have hb3 := (section7Rates_isPositive.β3_rpow_pos α).le
  have ha1 := (section7Rates_isPositive.α1_rpow_pos α).le
  have ha2 := (section7Rates_isPositive.α2_rpow_pos α).le
  have ha3 := (section7Rates_isPositive.α3_rpow_pos α).le
  have hμh := (section7Rates_isPositive.μh_rpow_pos α).le
  have hμr := (section7Rates_isPositive.μr_rpow_pos α).le
  have hδh := (section7Rates_isPositive.δh_rpow_pos α).le
  have hδr := (section7Rates_isPositive.δr_rpow_pos α).le
  have hγ := (section7Rates_isPositive.γ_rpow_pos α).le
  have hφ := (section7Rates_isPositive.φ_rpow_pos α).le
  have hτ := (section7Rates_isPositive.τ_rpow_pos α).le
  let L_J : ℝ := ‖fderiv ℝ (controlledDrift p α 0) x₀‖
  let K_eh : ℝ := 2 * (p.α1 ^ α + p.α2 ^ α + p.μh ^ α) + 1
  let C_rest : ℝ := 4 * (p.β1 ^ α * (sh₀ + 1) / (1 / 2) + p.β2 ^ α * (sh₀ + 1) / (1 / 2) +
    p.α1 ^ α + p.α2 ^ α + p.μh ^ α + p.δh ^ α + p.γ ^ α + p.φ ^ α + p.τ ^ α +
    p.β3 ^ α * (sr₀ + 1) / (1 / 30) + p.μr ^ α + p.α3 ^ α + p.δr ^ α + 4)
  let C_inf : ℝ := C_rest + K_eh
  have hKeh_pos : 0 < K_eh := by dsimp [K_eh]; positivity
  have hC_rest_nn : 0 ≤ C_rest := by dsimp [C_rest]; positivity
  have hC_inf_pos : 0 < C_inf := add_pos_of_nonneg_of_pos hC_rest_nn hKeh_pos
  have hK_le_C : K_eh ≤ C_inf := le_add_of_nonneg_left hC_rest_nn
  let M_rhs : ℝ := L_J + 1 + ‖mkCompartments (0 : ℝ) 1 1 0 0 0 0 0‖ + 1
  have hLJ_nn : 0 ≤ L_J := norm_nonneg _
  have hMr_ge1 : 1 ≤ M_rhs := by
    have h0 : 0 ≤ ‖mkCompartments (0 : ℝ) 1 1 0 0 0 0 0‖ := norm_nonneg _
    dsimp [M_rhs]; linarith
  let B : ℝ := 20 * (K_eh + 1) * (C_inf + L_J + M_rhs + 1) * (1 + 1 / Real.Gamma α)
  have hΓ_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < α)
  have hB_pos : 0 < B := by positivity
  have hκ_C_lt : 5 * ((1 - α) / B + (1 : ℝ) ^ α / (B * Real.Gamma α)) * C_inf < 1 := by
    have hnum : (1 - α) + (1 : ℝ) ^ α / Real.Gamma α ≤ 1 + 1 / Real.Gamma α := by
      simp only [Real.one_rpow]; linarith [show (1 - α : ℝ) = 1 / 2 by norm_num]
    have hκ : (1 - α) / B + (1 : ℝ) ^ α / (B * Real.Gamma α) ≤
        (1 + 1 / Real.Gamma α) / B := by
      have hsub : (1 - α) / B + (1 : ℝ) ^ α / (B * Real.Gamma α) =
          ((1 - α) + (1 : ℝ) ^ α / Real.Gamma α) / B := by field_simp [hB_pos.ne', hΓ_pos.ne']
      rw [hsub]
      exact div_le_div_of_nonneg_right hnum hB_pos.le
    have hfrac : (1 + 1 / Real.Gamma α) / B =
        1 / (20 * (K_eh + 1) * (C_inf + L_J + M_rhs + 1)) := by
      have hpos : 0 < 1 + 1 / Real.Gamma α := by positivity
      dsimp [B]; field_simp [hpos.ne']
    have h5C : 5 * C_inf < 20 * (K_eh + 1) * (C_inf + L_J + M_rhs + 1) := by
      have h20K : 20 ≤ 20 * (K_eh + 1) := by linarith
      have h20 : 20 * (C_inf + L_J + M_rhs + 1) ≤
          20 * (K_eh + 1) * (C_inf + L_J + M_rhs + 1) :=
        mul_le_mul_of_nonneg_right h20K (by positivity)
      linarith
    calc 5 * ((1 - α) / B + (1 : ℝ) ^ α / (B * Real.Gamma α)) * C_inf
        ≤ 5 * ((1 + 1 / Real.Gamma α) / B) * C_inf :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ (by norm_num)) hC_inf_pos.le
      _ = (5 * C_inf) / (20 * (K_eh + 1) * (C_inf + L_J + M_rhs + 1)) := by rw [hfrac]; ring
      _ < 1 := (div_lt_one (by positivity)).mpr h5C
  have hw_pos : ∀ k : Fin 3, 0 < w k := fun k ↦ by fin_cases k <;> simp [w]
  have hu_adm : uStar ∈ admissibleControls 1 := zero_mem_admissibleControls 1
  have hu_cont0 : ContinuousOn uStar (Set.Icc 0 1) := continuousOn_const
  have hx_cont : ContinuousOn xStar (Set.Icc 0 1) := continuousOn_const
  have hx_sol : IsControlledABVolterraSolution p α B 1 uStar x₀ xStar := by
    rw [isControlledABVolterraSolution_iff]
    refine ⟨hx_cont, fun t _ ↦ ?_⟩
    change x₀ = x₀ + MeasureTheory.abIntegral α B 0 (fun _ ↦ controlledDrift p α 0 x₀) t
    rw [hdrift0, show (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 8))) = 0 from rfl,
      MeasureTheory.abIntegral_zero, add_zero]
  have hNh_pos : ∀ t ∈ Set.Icc 0 1, 0 < totalHuman (xStar t) := fun _ _ ↦ by
    dsimp [xStar]; rw [hNh₀]; exact hsh₀_pos
  have hNr_pos : ∀ t ∈ Set.Icc 0 1, 0 < totalRodent (xStar t) := fun _ _ ↦ by
    dsimp [xStar]; rw [hNr₀]; exact hsr₀_pos
  have hsmall : ∀ t ∈ Set.Icc 0 1,
      ((1 - α) / B) * ‖fderiv ℝ (controlledDrift p α (uStar t)) (xStar t)‖ < 1 := fun _ _ ↦ by
    change ((1 - α) / B) * L_J < 1
    have h1 : (1 - α) * L_J ≤ (C_inf + L_J + M_rhs + 1) := by
      have h1α : 1 - α = 1 / 2 := by norm_num
      rw [h1α]; linarith [hC_inf_pos]
    have hB_gt : C_inf + L_J + M_rhs + 1 < B := by
      have h1G : 1 ≤ 1 + 1 / Real.Gamma α := le_add_of_nonneg_right (by positivity)
      have hK1 : 2 ≤ 20 * (K_eh + 1) := by linarith
      have hprod : 2 ≤ 20 * (K_eh + 1) * (1 + 1 / Real.Gamma α) := by
        calc (2 : ℝ) = 2 * 1 := (mul_one 2).symm
          _ ≤ 20 * (K_eh + 1) * (1 + 1 / Real.Gamma α) :=
              mul_le_mul hK1 h1G zero_le_one (by linarith)
      have hS_pos : 0 < C_inf + L_J + M_rhs + 1 := by positivity
      calc C_inf + L_J + M_rhs + 1 < 2 * (C_inf + L_J + M_rhs + 1) := by linarith
        _ ≤ (20 * (K_eh + 1) * (1 + 1 / Real.Gamma α)) * (C_inf + L_J + M_rhs + 1) :=
            mul_le_mul_of_nonneg_right hprod hS_pos.le
        _ = B := by dsimp [B]; ring
    rw [div_mul_eq_mul_div, div_lt_one hB_pos]; linarith
  have hopt : ∀ u ∈ admissibleControls 1,
      MeasureTheory.AEStronglyMeasurable u (volume.restrict (Set.Icc 0 1)) →
      ∀ x : ℝ → EuclideanSpace ℝ (Fin 8),
      IsControlledABVolterraSolution p α B 1 u x₀ x →
      (∀ t ∈ Set.Icc 0 1, ‖x t - xStar t‖ ≤ (1 / 10 : ℝ)) →
      objectiveFunctional 1 w xStar uStar ≤ objectiveFunctional 1 w x u := by
    intro u hu _ x hx_u hball
    rw [mem_admissibleControls_iff] at hu
    have hcoord : ∀ s ∈ Set.Icc 0 1,
        |sh (x s) - sh₀| ≤ 1 / 10 ∧ |sr (x s) - sr₀| ≤ 1 / 10 ∧
        |eh (x s)| ≤ 1 / 10 ∧ |ih (x s)| ≤ 1 / 10 ∧ |qh (x s)| ≤ 1 / 10 ∧
        |rh (x s)| ≤ 1 / 10 ∧ |er (x s)| ≤ 1 / 10 ∧ |ir (x s)| ≤ 1 / 10 := fun s hs ↦ by
      have hb : ‖x s - x₀‖ ≤ 1 / 10 := hball s hs
      have h0 := abs_le_ball_comp 0 hb; have h1 := abs_le_ball_comp 1 hb
      have h2 := abs_le_ball_comp 2 hb; have h3 := abs_le_ball_comp 3 hb
      have h4 := abs_le_ball_comp 4 hb; have h5 := abs_le_ball_comp 5 hb
      have h6 := abs_le_ball_comp 6 hb; have h7 := abs_le_ball_comp 7 hb
      rw [← sh_apply, ← sh_apply, sh_mkCompartments] at h0
      rw [← eh_apply, ← eh_apply, eh_mkCompartments, sub_zero] at h1
      rw [← ih_apply, ← ih_apply, ih_mkCompartments, sub_zero] at h2
      rw [← qh_apply, ← qh_apply, qh_mkCompartments, sub_zero] at h3
      rw [← rh_apply, ← rh_apply, rh_mkCompartments, sub_zero] at h4
      rw [← sr_apply, ← sr_apply, sr_mkCompartments] at h5
      rw [← er_apply, ← er_apply, er_mkCompartments, sub_zero] at h6
      rw [← ir_apply, ← ir_apply, ir_mkCompartments, sub_zero] at h7
      exact ⟨h0, h5, h1, h2, h3, h4, h6, h7⟩
    have hNh_x : ∀ s ∈ Set.Icc 0 1, (1 / 2 : ℝ) ≤ totalHuman (x s) := fun s hs ↦ by
      rcases hcoord s hs with ⟨h0, _, h1, h2, h3, h4, _, _⟩
      rw [totalHuman_apply]
      linarith [(abs_le.mp h0).1, (abs_le.mp h1).1, (abs_le.mp h2).1, (abs_le.mp h3).1,
        (abs_le.mp h4).1]
    have hNr_x : ∀ s ∈ Set.Icc 0 1, (1 / 30 : ℝ) ≤ totalRodent (x s) := fun s hs ↦ by
      rcases hcoord s hs with ⟨_, h5, _, _, _, _, h6, h7⟩
      rw [totalRodent_apply]
      linarith [(abs_le.mp h5).1, (abs_le.mp h6).1, (abs_le.mp h7).1]
    have hinf0 : ∀ t ∈ Set.Icc 0 1, eh (x t) = 0 ∧ ih (x t) = 0 := by
      refine abIntegral_infected_zero_of_bound (p := p) (α := α) (B := B) (tf := 1)
        (by norm_num) (by norm_num) hB_pos zero_le_one hx_u (by simp [x₀])
        ⟨C_inf, hC_inf_pos.le, hκ_C_lt, fun s hs ↦ ?_⟩
      rcases hcoord s hs with ⟨h0, h5, _, _, _, _, _, _⟩
      have hsh_bd : |sh (x s)| ≤ sh₀ + 1 := by
        have h' := abs_sub_abs_le_abs_sub (sh (x s)) sh₀
        rw [abs_of_pos hsh₀_pos] at h'; linarith
      have hsr_bd : |sr (x s)| ≤ sr₀ + 1 := by
        have h' := abs_sub_abs_le_abs_sub (sr (x s)) sr₀
        rw [abs_of_pos hsr₀_pos] at h'; linarith
      have hu1_bd : |u s 1| ≤ 1 := abs_le.mpr ⟨by linarith [(hu s hs 1).1],
        by linarith [(hu s hs 1).2]⟩
      have hu2_bd : |u s 2| ≤ 1 := abs_le.mpr ⟨by linarith [(hu s hs 2).1],
        by linarith [(hu s hs 2).2]⟩
      exact section7Rates_inf_bound_helper section7Rates_isPositive (hNh_x s hs) (hNr_x s hs)
        hsh_bd hsr_bd hu1_bd hu2_bd rfl
    rw [objectiveFunctional_apply, objectiveFunctional_apply]
    have h_star_zero : (∫ t in (0 : ℝ)..1, controlLagrangian w (xStar t) (uStar t)) = 0 := by
      have hz : ∀ t : ℝ, controlLagrangian w (xStar t) (uStar t) = 0 := fun t ↦ by
        simp [controlLagrangian_apply, xStar, x₀, uStar]
      rw [intervalIntegral.integral_congr fun t _ ↦ hz t, intervalIntegral.integral_zero]
    rw [h_star_zero]
    refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
    have h0 := hinf0 t ht
    exact controlLagrangian_nonneg (fun k ↦ (hw_pos k).le) h0.1.ge h0.2.ge
  obtain ⟨lam, hlam_cont, hlam_eq, _, ⟨_, hlam1_ne⟩, _, _⟩ :=
    pontryagin_optimality_system_abVolterra (by norm_num) (by norm_num) hB_pos zero_lt_one
      (by norm_num) hw_pos hu_adm hu_cont0 hx_cont hx_sol
      (fun t ht ↦ (hNh_pos t ht).ne') (fun t ht ↦ (hNr_pos t ht).ne') hsmall hopt
  have hlam0_ne : lam 0 ≠ 0 := by
    have hc₀ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        costateRHS p α (xStar s) (uStar s) (lam s) =
          mkCompartments 0 1 1 0 0 0 0 0 +
            ContinuousLinearMap.adjoint (fderiv ℝ (controlledDrift p α 0) x₀) (lam s) :=
      fun _ _ ↦ by
      apply ext_inner_right (𝕜 := ℝ); intro dx
      dsimp only [xStar, uStar]
      rw [Pi.zero_apply, inner_add_left, inner_costateRHS_eq p α 0 (lam _) dx
        (hNh₀.symm ▸ hsh₀_pos.ne') (hNr₀.symm ▸ hsr₀_pos.ne'),
        ContinuousLinearMap.adjoint_inner_left]
      congr 1; rw [inner_euclidean8_eq]; simp; ring
    have hlam_norm_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖lam s‖ ≤ 1 / (2 * K_eh) := by
      have hlamC : ContinuousOn (fun s ↦ ‖lam s‖) (Set.Icc 0 1) :=
        continuous_norm.comp_continuousOn hlam_cont
      obtain ⟨t_m, ht_m, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
        hlamC
      let M : ℝ := ‖lam t_m‖
      have hM_nn : 0 ≤ M := norm_nonneg _
      have hM_rhs : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖costateRHS p α (xStar s) (uStar s) (lam s)‖ ≤ M_rhs + L_J * M := fun s hs ↦ by
        rw [hc₀ s hs]
        refine (norm_add_le _ _).trans ?_
        have h1 : ‖mkCompartments (0 : ℝ) 1 1 0 0 0 0 0‖ ≤ M_rhs := by
          dsimp [M_rhs]; linarith
        have h2 : ‖ContinuousLinearMap.adjoint (fderiv ℝ (controlledDrift p α 0) x₀) (lam s)‖ ≤
            L_J * M := by
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          rw [LinearIsometryEquiv.norm_map]
          exact mul_le_mul_of_nonneg_left (isMaxOn_iff.mp ht_max s hs) (norm_nonneg _)
        linarith
      have hnorm_tm := MeasureTheory.norm_abIntegralRight_le (B := B) (by norm_num : (0 : ℝ) < α)
        (by norm_num : α ≤ 1) hB_pos ht_m.2
        (f := fun s ↦ costateRHS p α (xStar s) (uStar s) (lam s))
        (M := M_rhs + L_J * M) fun s hs ↦ hM_rhs s ⟨ht_m.1.trans hs.1, hs.2⟩
      rw [← hlam_eq t_m ht_m] at hnorm_tm
      have hκ_le : (1 - α) / B + (1 - t_m) ^ α / (B * Real.Gamma α) ≤
          (1 + 1 / Real.Gamma α) / B := by
        have hpow : (1 - t_m) ^ α ≤ 1 := Real.rpow_le_one (by linarith [ht_m.2])
          (by linarith [ht_m.1]) (by norm_num)
        have hΓ : 0 < B * Real.Gamma α := mul_pos hB_pos hΓ_pos
        calc (1 - α) / B + (1 - t_m) ^ α / (B * Real.Gamma α)
            ≤ (1 - α) / B + 1 / (B * Real.Gamma α) :=
              add_le_add le_rfl (div_le_div_of_nonneg_right hpow hΓ.le)
          _ ≤ 1 / B + 1 / (B * Real.Gamma α) := by gcongr; norm_num [α]
          _ = (1 + 1 / Real.Gamma α) / B := by field_simp [hB_pos.ne', hΓ_pos.ne']
      have hfrac : (1 + 1 / Real.Gamma α) / B =
          1 / (20 * (K_eh + 1) * (C_inf + L_J + M_rhs + 1)) := by
        have hpos : 0 < 1 + 1 / Real.Gamma α := by positivity
        dsimp [B]; field_simp [hpos.ne']
      have hM_le : M ≤ ((1 + 1 / Real.Gamma α) / B) * (M_rhs + L_J * M) :=
        hnorm_tm.trans (mul_le_mul_of_nonneg_right hκ_le (by positivity))
      rw [hfrac] at hM_le
      have hM_le_bd : M ≤ 1 / (2 * K_eh) :=
        bound_of_scaled_bilecki hKeh_pos hK_le_C hLJ_nn hMr_ge1 hM_nn hM_le
      intro s hs
      exact (isMaxOn_iff.mp ht_max s hs).trans hM_le_bd
    have heh_rhs_ge : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (1 / 2 : ℝ) ≤ eh (costateRHS p α (xStar s) (uStar s) (lam s)) := fun s hs ↦ by
      rw [costateRHS_def, eh_mkCompartments]
      simp only [xStar, x₀, ir_mkCompartments, ih_mkCompartments, zero_mul, mul_zero,
        add_zero, zero_div]
      have h1 : |eh (lam s)| ≤ 1 / (2 * K_eh) := by
        simpa only [Real.norm_eq_abs, eh_apply] using
          (PiLp.norm_apply_le (lam s) 1).trans (hlam_norm_bd s hs)
      have h2 : |ih (lam s)| ≤ 1 / (2 * K_eh) := by
        simpa only [Real.norm_eq_abs, ih_apply] using
          (PiLp.norm_apply_le (lam s) 2).trans (hlam_norm_bd s hs)
      have h3 : |qh (lam s)| ≤ 1 / (2 * K_eh) := by
        simpa only [Real.norm_eq_abs, qh_apply] using
          (PiLp.norm_apply_le (lam s) 3).trans (hlam_norm_bd s hs)
      have hsum : (p.α1 ^ α + p.α2 ^ α + p.μh ^ α) * |eh (lam s)| +
          p.α1 ^ α * |ih (lam s)| + p.α2 ^ α * |qh (lam s)| ≤ 1 / 2 := by
        calc _ ≤ (p.α1 ^ α + p.α2 ^ α + p.μh ^ α) * (1 / (2 * K_eh)) +
              p.α1 ^ α * (1 / (2 * K_eh)) + p.α2 ^ α * (1 / (2 * K_eh)) := by gcongr
          _ = (2 * p.α1 ^ α + 2 * p.α2 ^ α + p.μh ^ α) / (2 * K_eh) := by ring
          _ ≤ K_eh / (2 * K_eh) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              dsimp [K_eh]; linarith
          _ = 1 / 2 := by field_simp [hKeh_pos.ne']
      have hb_eh : eh (lam s) * (p.α1 ^ α + p.α2 ^ α + p.μh ^ α) ≤
          (p.α1 ^ α + p.α2 ^ α + p.μh ^ α) * |eh (lam s)| := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      have hb_ih : -(ih (lam s) * p.α1 ^ α) ≤ p.α1 ^ α * |ih (lam s)| := by
        rw [mul_comm, ← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) ha1
      have hb_qh : -(qh (lam s) * p.α2 ^ α) ≤ p.α2 ^ α * |qh (lam s)| := by
        rw [mul_comm, ← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) ha2
      linarith
    have hcost_cont : ContinuousOn (fun s ↦ costateRHS p α (xStar s) (uStar s) (lam s))
        (Set.Icc (0 : ℝ) 1) := by
      have hc1 : ContinuousOn (fun s ↦ mkCompartments (0 : ℝ) 1 1 0 0 0 0 0 +
          ContinuousLinearMap.adjoint (fderiv ℝ (controlledDrift p α 0) x₀) (lam s))
          (Set.Icc (0 : ℝ) 1) :=
        continuousOn_const.add ((ContinuousLinearMap.adjoint (fderiv ℝ
          (controlledDrift p α 0) x₀)).continuous.comp_continuousOn hlam_cont)
      exact hc1.congr fun s hs ↦ hc₀ s hs
    have hlam_eh0 : 0 < eh (lam 0) := by
      rw [hlam_eq 0 (left_mem_Icc.mpr zero_le_one), MeasureTheory.abIntegralRight_def,
        eh_add, eh_smul, eh_smul]
      have heh_rl : eh (MeasureTheory.riemannLiouvilleIntegralRight α 1
          (fun s ↦ costateRHS p α (xStar s) (uStar s) (lam s)) 0) =
          ∫ s in Set.Ioo (0 : ℝ) 1,
            ((s - 0) ^ (α - 1) / Real.Gamma α) *
              eh (costateRHS p α (xStar s) (uStar s) (lam s)) := by
        rw [MeasureTheory.riemannLiouvilleIntegralRight_def, ← ehCLM_apply]
        have hcomp_cont : ContinuousOn
            (fun u ↦ costateRHS p α (xStar (0 + 1 - u)) (uStar (0 + 1 - u)) (lam (0 + 1 - u)))
            (Set.Icc 0 1) :=
          hcost_cont.comp (continuousOn_const.sub continuousOn_id) fun u hu ↦
            ⟨by linarith [hu.2], by linarith [hu.1]⟩
        have hint_rl : MeasureTheory.RiemannLiouvilleIntegrableRight α 1
            (fun s ↦ costateRHS p α (xStar s) (uStar s) (lam s)) 0 := by
          rw [MeasureTheory.riemannLiouvilleIntegrableRight_iff_left_comp_sub α 0 1 _ 0,
            show (0 : ℝ) + 1 - 0 = 1 by ring]
          exact MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (by norm_num) hcomp_cont
        have hint : IntegrableOn (fun s ↦ ((s - 0) ^ (α - 1) / Real.Gamma α) •
            costateRHS p α (xStar s) (uStar s) (lam s)) (Set.Ioo 0 1) :=
          (MeasureTheory.riemannLiouvilleIntegrableRight_iff).mp hint_rl
        rw [← ehCLM.integral_comp_comm hint]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        rw [map_smul, ehCLM_apply, smul_eq_mul]
      rw [heh_rl]
      have h1 : 0 < ((1 - α) / B) * eh (costateRHS p α (xStar 0) (uStar 0) (lam 0)) :=
        mul_pos (div_pos (by norm_num [α]) hB_pos)
          (lt_of_lt_of_le (by norm_num) (heh_rhs_ge 0 (left_mem_Icc.mpr zero_le_one)))
      have h2 : 0 ≤ (α / B) * ∫ s in Set.Ioo (0 : ℝ) 1,
          ((s - 0) ^ (α - 1) / Real.Gamma α) *
            eh (costateRHS p α (xStar s) (uStar s) (lam s)) := by
        refine mul_nonneg (div_nonneg (by norm_num [α]) hB_pos.le)
          (setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_)
        have hker : 0 ≤ (s - 0) ^ (α - 1) / Real.Gamma α :=
          div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.1.le) _) hΓ_pos.le
        exact mul_nonneg hker (le_trans (by norm_num) (heh_rhs_ge s ⟨hs.1.le, hs.2.le⟩))
      exact add_pos_of_pos_of_nonneg h1 h2
    intro h0; rw [h0, eh_zero] at hlam_eh0; exact hlam_eh0.false
  exact ⟨B, w, x₀, xStar, uStar, hB_pos, hw_pos, hu_adm, hu_cont0, hx_cont, hx_sol,
    fun t ht ↦ ⟨hNh_pos t ht, hNr_pos t ht⟩, hsmall, hopt, lam, hlam_cont, hlam_eq,
    hlam0_ne, hlam1_ne⟩

/-! ### Part 2: Critical-Gain Singularity Counterexample -/

/-- Concrete positive rate parameters exhibiting the critical-gain Volterra co-state singularity at
$\alpha = 1/2$, $B = 1/2$, and $x_0 = (1, 0, 0, 0, 0, 1, 0, 0)$. -/
noncomputable def singularityRates : MonkeypoxRates :=
  { θh := 1, θr := 1, β1 := 1, β2 := 256, β3 := 1,
    α1 := 1, α2 := 1, α3 := 1, φ := 1, τ := 1, γ := 1,
    μh := 1, μr := 1, δh := 1, δr := 1 }

private lemma singularityRates_isPositive : singularityRates.IsPositive := by
  rw [MonkeypoxRates.isPositive_iff]; dsimp [singularityRates]; norm_num

/-- **Critical-gain co-state nonexistence counterexample**: when the algebraic-loop gain
condition $\frac{1 - \alpha}{B} \|D_x f(u^*(t), x^*(t))\| < 1$ in
`pontryagin_optimality_system_abVolterra` fails—specifically at positive parameters
`singularityRates`, $\alpha = 1/2$, $B = 1/2$, $t_f = 1$, $u \equiv 0$, and the disease-free
equilibrium $x_0 = (1, 0, 0, 0, 0, 1, 0, 0)$ where $D_x f(0, x_0)$ has positive eigenvalue
$\lambda_+ = 1$ satisfying $\frac{1 - \alpha}{B} \lambda_+ = 1$ (and hence $\frac{1 - \alpha}{B}
\|D_x f(0, x_0)\| \ge 1$)—**no** right-sided Atangana–Baleanu Volterra co-state trajectory
$\lambda : [0, 1] \to \mathbb{R}^8$ exists. -/
theorem no_abIntegralRight_costate_of_critical_gain :
    let p := singularityRates
    let α : ℝ := 1 / 2
    let B : ℝ := 1 / 2
    let x₀ : EuclideanSpace ℝ (Fin 8) := mkCompartments 1 0 0 0 0 1 0 0
    let M := fderiv ℝ (controlledDrift p α 0) x₀
    p.IsPositive ∧ 0 < α ∧ α < 1 ∧ 0 < B ∧
      0 < totalHuman x₀ ∧ 0 < totalRodent x₀ ∧
      controlledDrift p α 0 x₀ = 0 ∧
      (∃ v : EuclideanSpace ℝ (Fin 8), v ≠ 0 ∧ 0 < eh v + ih v ∧
        M v = (1 : ℝ) • v ∧ ((1 - α) / B) * (1 : ℝ) = 1) ∧
      1 ≤ ((1 - α) / B) * ‖M‖ ∧
      ¬ ∃ lam : ℝ → EuclideanSpace ℝ (Fin 8), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        lam t = MeasureTheory.abIntegralRight α B 1
          (fun s ↦ costateRHS p α x₀ 0 (lam s)) t := by
  intro p α B x₀ M
  have hp : p.IsPositive := singularityRates_isPositive
  have hpθh : p.θh = 1 := rfl
  have hpθr : p.θr = 1 := rfl
  have hpβ1 : p.β1 = 1 := rfl
  have hpβ2 : p.β2 = 256 := rfl
  have hpβ3 : p.β3 = 1 := rfl
  have hpα1 : p.α1 = 1 := rfl
  have hpα2 : p.α2 = 1 := rfl
  have hpα3 : p.α3 = 1 := rfl
  have hpφ : p.φ = 1 := rfl
  have hpτ : p.τ = 1 := rfl
  have hpγ : p.γ = 1 := rfl
  have hpμh : p.μh = 1 := rfl
  have hpμr : p.μr = 1 := rfl
  have hpδh : p.δh = 1 := rfl
  have hpδr : p.δr = 1 := rfl
  have h1 : (1 : ℝ) ^ (1 / 2 : ℝ) = 1 := Real.one_rpow _
  have h256 : (256 : ℝ) ^ (1 / 2 : ℝ) = 16 := by
    rw [show (256 : ℝ) = (16 : ℝ) ^ (2 : ℕ) by norm_num]; exact rpow_half_of_sq_nv (by norm_num)
  have hNh : totalHuman x₀ = 1 := by simp only [x₀, totalHuman_mkCompartments]; ring
  have hNr : totalRodent x₀ = 1 := by simp only [x₀, totalRodent_mkCompartments]; ring
  have hdrift0 : controlledDrift p α 0 x₀ = 0 := by
    apply compartments_ext <;>
      simp [α, hpθh, hpθr, hpβ1, hpβ2, hpβ3, hpα1, hpα2, hpα3, hpφ, hpτ, hpγ, hpμh, hpμr,
        hpδh, hpδr, x₀]
  let v : EuclideanSpace ℝ (Fin 8) := mkCompartments (-38 / 5) 4 1 (4 / 5) (9 / 10) 0 0 0
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have := congrArg ih h0; simp [v] at this
  have hv_eh_ih : 0 < eh v + ih v := by simp [v]; norm_num
  have hcost_inner : ∀ L : EuclideanSpace ℝ (Fin 8),
      inner ℝ (costateRHS p α x₀ 0 L) v = 5 + inner ℝ L v := fun L ↦ by
    rw [inner_euclidean8_eq, inner_euclidean8_eq, costateRHS_def]
    simp only [x₀, α, hpβ1, hpβ2, hpβ3, hpα1, hpα2, hpα3, hpφ, hpτ, hpγ, hpμh,
      hpμr, hpδh, hpδr, h1, h256, v, Pi.zero_apply, totalHuman_mkCompartments,
      totalRodent_mkCompartments, sh_mkCompartments, eh_mkCompartments, ih_mkCompartments,
      qh_mkCompartments, rh_mkCompartments, sr_mkCompartments, er_mkCompartments,
      ir_mkCompartments]
    ring
  have hinner_Mv : ∀ L : EuclideanSpace ℝ (Fin 8), inner ℝ L (M v) = inner ℝ L v := fun L ↦ by
    have hic := inner_costateRHS_eq p α 0 L v (by rw [hNh]; norm_num) (by rw [hNr]; norm_num)
    have h1' : inner ℝ (costateRHS p α x₀ 0 L) v = 5 + inner ℝ L v := hcost_inner L
    have h2' : ih v + eh v = 5 := by simp [v]; norm_num
    change inner ℝ (costateRHS p α x₀ 0 L) v = ih v + eh v + inner ℝ L (M v) at hic
    linarith
  have hMv : M v = (1 : ℝ) • v := by
    rw [one_smul]
    apply ext_inner_left (𝕜 := ℝ); intro L; exact hinner_Mv L
  have hgain : ((1 - α) / B) * (1 : ℝ) = 1 := by norm_num [α, B]
  have hnorm_ge : 1 ≤ ((1 - α) / B) * ‖M‖ := by
    have hnorm_v : ‖v‖ ^ 2 ≤ ‖M‖ * ‖v‖ ^ 2 := by
      have h1' : ‖v‖ ^ 2 = inner ℝ v (M v) := by
        rw [hMv, one_smul, real_inner_self_eq_norm_sq]
      have h2' : inner ℝ v (M v) ≤ ‖v‖ * ‖M v‖ := real_inner_le_norm v (M v)
      have h3' : ‖M v‖ ≤ ‖M‖ * ‖v‖ := ContinuousLinearMap.le_opNorm M v
      nlinarith [norm_nonneg v]
    have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    have hM1 : 1 ≤ ‖M‖ := le_of_mul_le_mul_right (by simpa using hnorm_v) hv_sq
    simpa only [show ((1 - α) / B) = 1 by norm_num [α, B], one_mul] using hM1
  refine ⟨hp, by norm_num, by norm_num, by norm_num, by rw [hNh]; norm_num, by rw [hNr]; norm_num,
    hdrift0, ⟨v, hv_ne, hv_eh_ih, hMv, hgain⟩, hnorm_ge, ?_⟩
  rintro ⟨lam, hlam⟩
  have h1_eq := hlam 1 (right_mem_Icc.mpr zero_le_one)
  rw [MeasureTheory.abIntegralRight_same, show ((1 - α) / B) = 1 by norm_num [α, B], one_smul]
    at h1_eq
  have hinner := congrArg (fun z ↦ inner ℝ z v) h1_eq
  rw [hcost_inner (lam 1)] at hinner
  linarith

end Papers.arxiv_2602_13208
