module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grégoire Nadin, David Nahmani, Nicolas
   Vauchelet, "Optimal Dirac controls for time-periodic bistable ODEs, application to population
   replacement", arXiv:2601.08630, https://arxiv.org/abs/2601.08630. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08630.AsymptoticTheorem
public import Papers.arxiv_2601_08630.PeriodicSolutions
public import Papers.arxiv_2601_08630.PoincareODE
public import Papers.arxiv_2601_08630.WolbachiaPerturbation

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Small-`η` Optimal Release Convergence and Numerical Application Criteria

Formalizes Section 4.4 (`proposition_etatendverszero`, `application_wolbachia.tex:330-397`),
the numerical threshold criterion `p(2T) > p(T) → lim p = 1` (`application_wolbachia.tex:426-435`),
the unique global minimum `t = T / 2` and positive second derivative of the seasonal cosine
carrying capacity `K(t) = K₀ + A cos(2π t / T)` (`application_wolbachia.tex:417-419`), and concrete
non-vacuity instantiations for `defaultWolbachiaParams` and `equalDeathWolbachiaParams` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_08630.proposition_etatendverszero_subseq`,
  `proposition_etatendverszero_rate`, `proposition_etatendverszero`.
* `Papers.arxiv_2601_08630.tendsto_one_of_unique_periodic_of_two_period_gt`.
* `Papers.arxiv_2601_08630.cosineCarryingCapacity_isMinOn_half_period`,
  `cosineCarryingCapacity_second_deriv_half_period`.
* `Papers.arxiv_2601_08630.defaultWolbachia_cosine_hypotheses`,
  `equalDeathWolbachia_cosine_optimal_releaseTime`.

## Source correspondence

* `application_wolbachia.tex`: Proposition `etatendverszero`
  (`application_wolbachia.tex:330-397`), seasonal cosine carrying capacity
  (`application_wolbachia.tex:417-419`), and numerical threshold sufficiency argument
  (`application_wolbachia.tex:426-435`).

## Formalization Notes

None (regularity hypotheses are formulated with sharp `(H7)` / `(H1')` from `WolbachiaModel`).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Interval NNReal

namespace Papers.arxiv_2601_08630

/-! ### Minimizer derivatives, Taylor lower bound, and finiteness of isolated minimizers -/

private lemma isMinOn_K_Ici_of_Icc {K : ℝ → ℝ} {T τ : ℝ} (hK : HasC2CarryingCapacity K T)
    (hmin : IsMinOn K (Icc (0 : ℝ) T) τ) : IsMinOn K (Ici (0 : ℝ)) τ := by
  obtain ⟨hKc, _⟩ := hasC2CarryingCapacity_iff.mp hK
  obtain ⟨hT, _, hper, _⟩ := hasCarryingCapacityHyp_iff.mp hKc
  intro t ht
  let k : ℕ := Nat.floor (t / T)
  have hr0 : 0 ≤ t - (k : ℝ) * T := by
    linarith [(le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le))]
  have hrT : t - (k : ℝ) * T < T := by
    linarith [(div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))]
  have hshift : ∀ n : ℕ, ∀ s ∈ Ici (0 : ℝ), K (s + (n : ℝ) * T) = K s := fun n ↦ by
    induction n with
    | zero => intro _ _; simp
    | succ n ih =>
        intro s hs
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
          hper _ (add_nonneg hs (mul_nonneg n.cast_nonneg hT.le)), ih s hs]
  have heq := hshift k (t - (k : ℝ) * T) hr0
  rw [sub_add_cancel] at heq
  change K τ ≤ K t
  rw [heq]
  exact hmin ⟨hr0, hrT.le⟩

private lemma derivWithin_K_eq_zero_of_isMinOn {K : ℝ → ℝ} {T τ : ℝ}
    (hK : HasC2CarryingCapacity K T) (hτ : τ ∈ Icc (0 : ℝ) T)
    (hmin : IsMinOn K (Icc (0 : ℝ) T) τ) :
    derivWithin K (Ici (0 : ℝ)) τ = 0 := by
  have hKc : HasCarryingCapacityHyp K T := (hasC2CarryingCapacity_iff.mp hK).1
  have hKcd : ContDiffOn ℝ 2 K (Ici (0 : ℝ)) := (hasC2CarryingCapacity_iff.mp hK).2
  obtain ⟨hT, _, hper, _⟩ := hasCarryingCapacityHyp_iff.mp hKc
  have hmin_Ici := isMinOn_K_Ici_of_Icc hK hmin
  have hzero_at_pos : ∀ s > (0 : ℝ), IsMinOn K (Ici (0 : ℝ)) s →
      derivWithin K (Ici (0 : ℝ)) s = 0 := fun s hs hmins ↦ by
    have hloc : IsLocalMin K s := by
      rw [IsLocalMin]
      filter_upwards [Ici_mem_nhds hs] with y hy
      exact hmins hy
    have hd_at : HasDerivAt K (derivWithin K (Ici (0 : ℝ)) s) s :=
      ((hKcd.differentiableOn (by norm_num) s hs.le).hasDerivWithinAt).hasDerivAt
        (Ici_mem_nhds hs)
    exact hd_at.deriv ▸ hloc.deriv_eq_zero
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
  · have hKT : K T = K 0 := by simpa only [zero_add] using hper 0 le_rfl
    have hmin_T : IsMinOn K (Ici (0 : ℝ)) T := fun y hy ↦ by
      change K T ≤ K y; rw [hKT]; exact hmin_Ici hy
    have hdt := hzero_at_pos T hT hmin_T
    rw [← hK.derivWithin_periodic 0 le_rfl, zero_add]
    exact hdt
  · exact hzero_at_pos τ hτ_pos hmin_Ici

private lemma taylor_second_lower_on_Ici {K : ℝ → ℝ} {T τ s c : ℝ}
    (hK : HasC2CarryingCapacity K T) (hτ : τ ∈ Ici (0 : ℝ)) (hs : s ∈ Ici (0 : ℝ))
    (hd0 : derivWithin K (Ici (0 : ℝ)) τ = 0)
    (hdd_ge : ∀ x ∈ uIcc τ s,
      c ≤ derivWithin (derivWithin K (Ici (0 : ℝ))) (Ici (0 : ℝ)) x) :
    K τ + (c / 2) * (s - τ) ^ 2 ≤ K s ∧
      ((∀ x ∈ uIcc τ s,
        c < derivWithin (derivWithin K (Ici (0 : ℝ))) (Ici (0 : ℝ)) x) →
        s ≠ τ → K τ + (c / 2) * (s - τ) ^ 2 < K s) := by
  have hKcd : ContDiffOn ℝ 2 K (Ici (0 : ℝ)) := (hasC2CarryingCapacity_iff.mp hK).2
  let K' := derivWithin K (Ici (0 : ℝ))
  let K'' := derivWithin K' (Ici (0 : ℝ))
  have hd0' : K' τ = 0 := hd0
  have hK'_cd : ContDiffOn ℝ 1 K' (Ici (0 : ℝ)) :=
    hKcd.derivWithin (uniqueDiffOn_Ici (0 : ℝ)) (by norm_num)
  let h : ℝ → ℝ := fun x ↦ K x - K τ - (c / 2) * (x - τ) ^ 2
  have hh_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt h (K' x - c * (x - τ)) (Ici (0 : ℝ)) x :=
    fun x hx ↦ by
      have hdK := ((hKcd.differentiableOn (by norm_num)) x hx).hasDerivWithinAt
      have hdq : HasDerivWithinAt (fun y : ℝ ↦ (c / 2) * (y - τ) ^ 2)
          (c * (x - τ)) (Ici (0 : ℝ)) x := by
        have h1 : HasDerivAt (fun y : ℝ ↦ y - τ) 1 x := (hasDerivAt_id x).sub_const τ
        have hsq := ((hasDerivAt_pow 2 (x - τ)).comp x h1).const_mul (c / 2)
        exact (hsq.hasDerivWithinAt (s := Ici (0 : ℝ))).congr_deriv
          (by simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring)
      exact (hdK.sub_const (K τ)).sub hdq
  have hh_cont : ContinuousOn h (Ici (0 : ℝ)) := fun x hx ↦ (hh_deriv x hx).continuousWithinAt
  have hK'_diff : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt K' (K'' x) x := fun x hx ↦
    (((hK'_cd.differentiableOn (by norm_num)) x hx.le).hasDerivWithinAt).hasDerivAt
      (Ici_mem_nhds hx)
  rcases lt_trichotomy τ s with hlt | rfl | hgt
  · have hsub : Icc τ s ⊆ Ici (0 : ℝ) := fun _ hx ↦ hτ.trans hx.1
    obtain ⟨ξ, hξ, hξ_sl⟩ := exists_hasDerivAt_eq_slope h (fun x ↦ K' x - c * (x - τ)) hlt
      (hh_cont.mono hsub) fun x hx ↦
        (hh_deriv x (hsub (Ioo_subset_Icc_self hx))).hasDerivAt
          (Ici_mem_nhds (hτ.trans_lt hx.1))
    have hsub2 : Icc τ ξ ⊆ Ici (0 : ℝ) := fun _ hx ↦ hτ.trans hx.1
    obtain ⟨η, hη, hη_sl⟩ := exists_hasDerivAt_eq_slope K' K'' hξ.1
      (hK'_cd.continuousOn.mono hsub2) fun x hx ↦ hK'_diff x (hτ.trans_lt hx.1)
    have hη_in : η ∈ uIcc τ s := by
      rw [uIcc_of_le hlt.le]; exact ⟨hη.1.le, hη.2.le.trans hξ.2.le⟩
    have hK'ξ : K' ξ = (ξ - τ) * K'' η := by
      have h1 := (eq_div_iff (sub_pos.mpr hξ.1).ne').mp hη_sl
      rw [hd0', sub_zero] at h1
      linarith
    have h_diff_eq : h s = (s - τ) * (ξ - τ) * (K'' η - c) := by
      have h1 := (eq_div_iff (sub_pos.mpr hlt).ne').mp hξ_sl
      have hτ_val : h τ = 0 := by simp [h]
      rw [hτ_val, sub_zero] at h1
      calc h s = (K' ξ - c * (ξ - τ)) * (s - τ) := h1.symm
        _ = (s - τ) * (ξ - τ) * (K'' η - c) := by rw [hK'ξ]; ring
    have hprod_pos : 0 < (s - τ) * (ξ - τ) := mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hξ.1)
    have h1 : 0 ≤ h s := by
      rw [h_diff_eq]; exact mul_nonneg hprod_pos.le (sub_nonneg.mpr (hdd_ge η hη_in))
    refine ⟨by dsimp only [h] at h1; linarith, fun hstrict _ ↦ ?_⟩
    have h2 : 0 < h s := by
      rw [h_diff_eq]; exact mul_pos hprod_pos (sub_pos.mpr (hstrict η hη_in))
    dsimp only [h] at h2; linarith
  · simp
  · have hsub : Icc s τ ⊆ Ici (0 : ℝ) := fun _ hx ↦ hs.trans hx.1
    obtain ⟨ξ, hξ, hξ_sl⟩ := exists_hasDerivAt_eq_slope h (fun x ↦ K' x - c * (x - τ)) hgt
      (hh_cont.mono hsub) fun x hx ↦
        (hh_deriv x (hsub (Ioo_subset_Icc_self hx))).hasDerivAt
          (Ici_mem_nhds (hs.trans_lt hx.1))
    have hsub2 : Icc ξ τ ⊆ Ici (0 : ℝ) := fun _ hx ↦ (hs.trans hξ.1.le).trans hx.1
    obtain ⟨η, hη, hη_sl⟩ := exists_hasDerivAt_eq_slope K' K'' hξ.2
      (hK'_cd.continuousOn.mono hsub2) fun x hx ↦
        hK'_diff x ((hs.trans hξ.1.le).trans_lt hx.1)
    have hη_in : η ∈ uIcc τ s := by
      rw [uIcc_of_ge hgt.le]; exact ⟨hξ.1.le.trans hη.1.le, hη.2.le⟩
    have hK'ξ : K' ξ = (ξ - τ) * K'' η := by
      have h1 := (eq_div_iff (sub_pos.mpr hξ.2).ne').mp hη_sl
      rw [hd0', zero_sub] at h1
      linarith
    have h_diff_eq : h s = (τ - s) * (τ - ξ) * (K'' η - c) := by
      have h1 := (eq_div_iff (sub_pos.mpr hgt).ne').mp hξ_sl
      have hτ_val : h τ = 0 := by simp [h]
      rw [hτ_val, zero_sub] at h1
      have h2 : h s = -(K' ξ - c * (ξ - τ)) * (τ - s) := by linarith
      rw [h2, hK'ξ]; ring
    have hprod_pos : 0 < (τ - s) * (τ - ξ) := mul_pos (sub_pos.mpr hgt) (sub_pos.mpr hξ.2)
    have h1 : 0 ≤ h s := by
      rw [h_diff_eq]; exact mul_nonneg hprod_pos.le (sub_nonneg.mpr (hdd_ge η hη_in))
    refine ⟨by dsimp only [h] at h1; linarith, fun hstrict _ ↦ ?_⟩
    have h2 : 0 < h s := by
      rw [h_diff_eq]; exact mul_pos hprod_pos (sub_pos.mpr (hstrict η hη_in))
    dsimp only [h] at h2; linarith

private lemma finite_minimizers_of_second_deriv_pos {K : ℝ → ℝ} {T : ℝ}
    (hK : HasC2CarryingCapacity K T)
    (hpos : ∀ τ ∈ Icc (0 : ℝ) T, IsMinOn K (Icc (0 : ℝ) T) τ →
      0 < derivWithin (derivWithin K (Ici (0 : ℝ))) (Ici (0 : ℝ)) τ) :
    {τ ∈ Icc (0 : ℝ) T | IsMinOn K (Icc (0 : ℝ) T) τ}.Finite := by
  have hKc : HasCarryingCapacityHyp K T := (hasC2CarryingCapacity_iff.mp hK).1
  have hKcd : ContDiffOn ℝ 2 K (Ici (0 : ℝ)) := (hasC2CarryingCapacity_iff.mp hK).2
  obtain ⟨hT, _, _, _⟩ := hasCarryingCapacityHyp_iff.mp hKc
  let K'' := derivWithin (derivWithin K (Ici (0 : ℝ))) (Ici (0 : ℝ))
  have hK'_cd : ContDiffOn ℝ 1 (derivWithin K (Ici (0 : ℝ))) (Ici (0 : ℝ)) :=
    hKcd.derivWithin (uniqueDiffOn_Ici (0 : ℝ)) (by norm_num)
  have hK''_cd : ContDiffOn ℝ 0 K'' (Ici (0 : ℝ)) :=
    hK'_cd.derivWithin (uniqueDiffOn_Ici (0 : ℝ)) (by norm_num)
  have hK''_cont : ContinuousOn K'' (Icc (0 : ℝ) T) :=
    hK''_cd.continuousOn.mono Icc_subset_Ici_self
  let M_set : Set ℝ := {τ ∈ Icc (0 : ℝ) T | IsMinOn K (Icc (0 : ℝ) T) τ}
  have hM_closed : IsClosed M_set := by
    have hmin_eq : ∃ τ₀ ∈ Icc (0 : ℝ) T, IsMinOn K (Icc (0 : ℝ) T) τ₀ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le)
        (hKcd.continuousOn.mono Icc_subset_Ici_self)
    obtain ⟨τ₀, hτ₀, hmin₀⟩ := hmin_eq
    have heq : M_set = Icc (0 : ℝ) T ∩ K ⁻¹' Iic (K τ₀) := by
      ext x
      refine ⟨fun hx ↦ ⟨hx.1, hx.2 hτ₀⟩,
        fun hx ↦ ⟨hx.1, fun y hy ↦ (hx.2 : K x ≤ K τ₀).trans (hmin₀ hy)⟩⟩
    rw [heq]
    exact (hKcd.continuousOn.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hM_compact : IsCompact M_set := isCompact_Icc.of_isClosed_subset hM_closed fun _ h ↦ h.1
  have hloc : ∀ τ : M_set, ∃ r > (0 : ℝ), ∀ x ∈ M_set, x ∈ Metric.ball (τ : ℝ) r → x = τ := by
    rintro ⟨τ, hτ_mem, hτ_min⟩
    have hK''τ : 0 < K'' τ := hpos τ hτ_mem hτ_min
    have hev := Metric.continuousOn_iff.mp hK''_cont τ hτ_mem (K'' τ / 2) (half_pos hK''τ)
    obtain ⟨r, hr_pos, hr⟩ := hev
    refine ⟨r, hr_pos, fun x hx_M hx_ball ↦ ?_⟩
    by_contra hne
    have hseg : ∀ y ∈ uIcc τ x, 0 < K'' y := fun y hy ↦ by
      have hy_Icc : y ∈ Icc (0 : ℝ) T :=
        uIcc_subset_Icc hτ_mem hx_M.1 hy
      have hy_ball : dist y τ < r := by
        rw [Metric.mem_ball, Real.dist_eq] at hx_ball
        rw [Real.dist_eq]
        rcases le_or_gt τ x with hle | hgt
        · rw [uIcc_of_le hle] at hy
          rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]
          rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hx_ball
          linarith [hy.2]
        · rw [uIcc_of_ge hgt.le] at hy
          rw [abs_of_nonpos (sub_nonpos.mpr hy.2), neg_sub]
          rw [abs_of_nonpos (sub_nonpos.mpr hgt.le), neg_sub] at hx_ball
          linarith [hy.1]
      have hd := hr y hy_Icc hy_ball
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    have hd0 := derivWithin_K_eq_zero_of_isMinOn hK hτ_mem hτ_min
    have hlt := (taylor_second_lower_on_Ici hK hτ_mem.1 hx_M.1.1 hd0
      fun y hy ↦ (hseg y hy).le).2 hseg hne
    simp only [zero_div, zero_mul, add_zero] at hlt
    exact hlt.not_ge (hx_M.2 hτ_mem)
  choose r hr_pos hr_uniq using hloc
  obtain ⟨t, ht_sub⟩ := hM_compact.elim_finite_subcover
    (fun τ : M_set ↦ Metric.ball (τ : ℝ) (r τ))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩)
  have hsub_fin : M_set ⊆ (t.image Subtype.val : Set ℝ) := by
    intro x hx
    obtain ⟨τ, hτ_t, hx_ball⟩ := Set.mem_iUnion₂.mp (ht_sub hx)
    have heq := hr_uniq τ x hx hx_ball
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨τ, hτ_t, heq.symm⟩
  exact (t.image Subtype.val).finite_toSet.subset hsub_fin

/-! ### `Proposition etatendverszero` (`application_wolbachia.tex:330-397`) -/

/-- **Proposition `etatendverszero` (i)** (`application_wolbachia.tex:334`):
for equal-death base parameters `base` and `K` satisfying `(H7)`, any sequence of minimizers
`t_n ∈ [0, T]` of `K(·) G(p^T_{η_n}(·))` as `η_n → 0⁺` converges along a subsequence to a
minimizer `τ^* ∈ [0, T]` of `K`. -/
theorem proposition_etatendverszero_subseq (base : WolbachiaParams) {K : ℝ → ℝ} {T : ℝ}
    (hbase : base.d1 = base.d2) (hK : HasC2CarryingCapacity K T)
    {η_n t_n : ℕ → ℝ} (hη_pos : ∀ n, 0 < η_n n) (hη_lt : ∀ n, η_n n < base.d2)
    (hη_ci : ∀ n, 1 - base.sh < ((base.d2 - η_n n) * base.b2) / (base.d2 * base.b1))
    (hη_tend : Tendsto η_n atTop (𝓝 0))
    (ht_mem : ∀ n, t_n n ∈ Icc (0 : ℝ) T)
    (ht_min : ∀ n,
      IsMinOn (fun t ↦ K t * controlAntideriv (wolbachiaG base)
        (maximalPeriodicSol (wolbachiaF (perturbedWolbachiaParams base
          (hη_pos n) (hη_lt n) (hη_ci n)) K) T t)) (Icc (0 : ℝ) T) (t_n n)) :
    ∃ τStar ∈ Icc (0 : ℝ) T, IsMinOn K (Icc (0 : ℝ) T) τStar ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (t_n ∘ φ) atTop (𝓝 τStar) := by
  obtain ⟨τStar, hτ_mem, φ, hφ_mono, ht_tend⟩ := isCompact_Icc.tendsto_subseq ht_mem
  refine ⟨τStar, hτ_mem, fun t ht ↦ ?_, φ, hφ_mono, ht_tend⟩
  obtain ⟨hKc, _⟩ := hasC2CarryingCapacity_iff.mp hK
  obtain ⟨η₀, hη₀_pos, C₄, _, hη₀⟩ := lemma_ecart_solper_thetabar base hbase hK
  set θbar := wolbachiaThetaBar base
  have hθ := wolbachiaThetaBar_mem_Ioo base
  have hg := hasControlWeightHyp_wolbachiaG base
  have hG_pos : 0 < controlAntideriv (wolbachiaG base) θbar := hg.controlAntideriv_pos hθ
  have hp_unif : Tendsto (fun k ↦
      maximalPeriodicSol (wolbachiaF (perturbedWolbachiaParams base
        (hη_pos (φ k)) (hη_lt (φ k)) (hη_ci (φ k))) K) T (t_n (φ k))) atTop (𝓝 θbar) := by
    have h_dist : ∀ᶠ k in atTop,
        |maximalPeriodicSol (wolbachiaF (perturbedWolbachiaParams base
          (hη_pos (φ k)) (hη_lt (φ k)) (hη_ci (φ k))) K) T (t_n (φ k)) - θbar| ≤
          C₄ * η_n (φ k) := by
      have hev := (hη_tend.comp hφ_mono.tendsto_atTop).eventually (Iio_mem_nhds hη₀_pos)
      filter_upwards [hev] with k hk
      obtain ⟨_, _, _, _, _, _, _, hmax_eq, hbd⟩ := hη₀ (η_n (φ k)) ⟨hη_pos (φ k), hk⟩
      rw [hmax_eq (t_n (φ k)) (ht_mem (φ k)).1]
      exact hbd (t_n (φ k)) (ht_mem (φ k)).1
    have hC4_tend : Tendsto (fun k ↦ C₄ * η_n (φ k)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using (tendsto_const_nhds (x := C₄)).mul
        (hη_tend.comp hφ_mono.tendsto_atTop)
    have h0 := squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) h_dist hC4_tend
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using h0)
  have hp_at_t : Tendsto (fun k ↦
      maximalPeriodicSol (wolbachiaF (perturbedWolbachiaParams base
        (hη_pos (φ k)) (hη_lt (φ k)) (hη_ci (φ k))) K) T t) atTop (𝓝 θbar) := by
    have h_dist : ∀ᶠ k in atTop,
        |maximalPeriodicSol (wolbachiaF (perturbedWolbachiaParams base
          (hη_pos (φ k)) (hη_lt (φ k)) (hη_ci (φ k))) K) T t - θbar| ≤ C₄ * η_n (φ k) := by
      have hev := (hη_tend.comp hφ_mono.tendsto_atTop).eventually (Iio_mem_nhds hη₀_pos)
      filter_upwards [hev] with k hk
      obtain ⟨_, _, _, _, _, _, _, hmax_eq, hbd⟩ := hη₀ (η_n (φ k)) ⟨hη_pos (φ k), hk⟩
      rw [hmax_eq t ht.1]
      exact hbd t ht.1
    have hC4_tend : Tendsto (fun k ↦ C₄ * η_n (φ k)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using (tendsto_const_nhds (x := C₄)).mul
        (hη_tend.comp hφ_mono.tendsto_atTop)
    have h0 := squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) h_dist hC4_tend
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using h0)
  have hG_comp : Tendsto (fun k ↦ controlAntideriv (wolbachiaG base)
      (maximalPeriodicSol (wolbachiaF (perturbedWolbachiaParams base
        (hη_pos (φ k)) (hη_lt (φ k)) (hη_ci (φ k))) K) T (t_n (φ k)))) atTop
      (𝓝 (controlAntideriv (wolbachiaG base) θbar)) := by
    refine (hg.continuousOn_controlAntideriv θbar (Ioo_subset_Ico_self hθ)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_unif ?_)
    filter_upwards [hp_unif.eventually (Ioo_mem_nhds hθ.1 hθ.2)] with _ hk
    exact Ioo_subset_Ico_self hk
  have hG_t : Tendsto (fun k ↦ controlAntideriv (wolbachiaG base)
      (maximalPeriodicSol (wolbachiaF (perturbedWolbachiaParams base
        (hη_pos (φ k)) (hη_lt (φ k)) (hη_ci (φ k))) K) T t)) atTop
      (𝓝 (controlAntideriv (wolbachiaG base) θbar)) := by
    refine (hg.continuousOn_controlAntideriv θbar (Ioo_subset_Ico_self hθ)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_at_t ?_)
    filter_upwards [hp_at_t.eventually (Ioo_mem_nhds hθ.1 hθ.2)] with _ hk
    exact Ioo_subset_Ico_self hk
  have hK_cont := (hasCarryingCapacityHyp_iff.mp hKc).2.1
  have hK_tend : Tendsto (fun k ↦ K (t_n (φ k))) atTop (𝓝 (K τStar)) :=
    (hK_cont τStar hτ_mem.1).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_tend
        (Eventually.of_forall fun k ↦ (ht_mem (φ k)).1))
  have h_le := le_of_tendsto_of_tendsto' (hK_tend.mul hG_comp) (tendsto_const_nhds.mul hG_t)
    fun k ↦ ht_min (φ k) ht
  exact le_of_mul_le_mul_right h_le hG_pos

/-- **Proposition `etatendverszero` (ii)** (`application_wolbachia.tex:335`):
if `K'' > 0` at every minimizer of `K` on `[0, T]`, then any convergent extracted subsequence
`t_n(φ k) → τ^*` satisfies the convergence rate `|t_n(φ k) - τ^*| ≤ C * √(η_n(φ k))` for all
sufficiently large `k`. -/
theorem proposition_etatendverszero_rate (base : WolbachiaParams) {K : ℝ → ℝ} {T : ℝ}
    (hbase : base.d1 = base.d2) (hK : HasC2CarryingCapacity K T)
    (hK_pos2 : ∀ τ ∈ Icc (0 : ℝ) T, IsMinOn K (Icc (0 : ℝ) T) τ →
      0 < derivWithin (derivWithin K (Ici (0 : ℝ))) (Ici (0 : ℝ)) τ)
    {η_n t_n : ℕ → ℝ} (hη_pos : ∀ n, 0 < η_n n) (hη_lt : ∀ n, η_n n < base.d2)
    (hη_ci : ∀ n, 1 - base.sh < ((base.d2 - η_n n) * base.b2) / (base.d2 * base.b1))
    (hη_tend : Tendsto η_n atTop (𝓝 0))
    (ht_mem : ∀ n, t_n n ∈ Icc (0 : ℝ) T)
    (ht_min : ∀ n,
      IsMinOn (fun t ↦ K t * controlAntideriv (wolbachiaG base)
        (maximalPeriodicSol (wolbachiaF (perturbedWolbachiaParams base
          (hη_pos n) (hη_lt n) (hη_ci n)) K) T t)) (Icc (0 : ℝ) T) (t_n n))
    {τStar : ℝ} {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) (ht_tend : Tendsto (t_n ∘ φ) atTop (𝓝 τStar)) :
    τStar ∈ Icc (0 : ℝ) T ∧ IsMinOn K (Icc (0 : ℝ) T) τStar ∧
    ∃ ν > 0, ∀ᶠ k in atTop, |t_n (φ k) - τStar| ≤ ν * Real.sqrt (η_n (φ k)) := by
  have hKc : HasCarryingCapacityHyp K T := (hasC2CarryingCapacity_iff.mp hK).1
  have hKcd : ContDiffOn ℝ 2 K (Ici (0 : ℝ)) := (hasC2CarryingCapacity_iff.mp hK).2
  obtain ⟨hT, _, _, _⟩ := hasCarryingCapacityHyp_iff.mp hKc
  have hτ_mem : τStar ∈ Icc (0 : ℝ) T :=
    ⟨ge_of_tendsto ht_tend (Eventually.of_forall fun k ↦ (ht_mem (φ k)).1),
     le_of_tendsto ht_tend (Eventually.of_forall fun k ↦ (ht_mem (φ k)).2)⟩
  have hτ_min : IsMinOn K (Icc (0 : ℝ) T) τStar := by
    have hK_cont := (hasCarryingCapacityHyp_iff.mp hKc).2.1
    obtain ⟨τ₁, hτ₁, hmin₁, φ₁, hφ₁_mono, ht₁_tend⟩ := proposition_etatendverszero_subseq base hbase
      hK (fun k ↦ hη_pos (φ k)) (fun k ↦ hη_lt (φ k)) (fun k ↦ hη_ci (φ k))
      (hη_tend.comp hφ_mono.tendsto_atTop) (fun k ↦ ht_mem (φ k)) (fun k ↦ ht_min (φ k))
    have heq : τStar = τ₁ := tendsto_nhds_unique (ht_tend.comp hφ₁_mono.tendsto_atTop) ht₁_tend
    rwa [heq]
  refine ⟨hτ_mem, hτ_min, ?_⟩
  let M_set : Set ℝ := {τ ∈ Icc (0 : ℝ) T | IsMinOn K (Icc (0 : ℝ) T) τ}
  have hM_fin : M_set.Finite := finite_minimizers_of_second_deriv_pos hK hK_pos2
  let M_fin : Finset ℝ := hM_fin.toFinset
  have hM_ne : M_fin.Nonempty := ⟨τStar, hM_fin.mem_toFinset.mpr ⟨hτ_mem, hτ_min⟩⟩
  let K'' := derivWithin (derivWithin K (Ici (0 : ℝ))) (Ici (0 : ℝ))
  have hK'_cd : ContDiffOn ℝ 1 (derivWithin K (Ici (0 : ℝ))) (Ici (0 : ℝ)) :=
    hKcd.derivWithin (uniqueDiffOn_Ici (0 : ℝ)) (by norm_num)
  have hK''_cd : ContDiffOn ℝ 0 K'' (Ici (0 : ℝ)) :=
    hK'_cd.derivWithin (uniqueDiffOn_Ici (0 : ℝ)) (by norm_num)
  have hK''_cont : ContinuousOn K'' (Ici (0 : ℝ)) := hK''_cd.continuousOn
  have hζ_ex : ∀ τ : M_fin, ∃ ζ > (0 : ℝ), ∀ x ∈ Ici (0 : ℝ), |x - (τ : ℝ)| ≤ ζ →
      K'' (τ : ℝ) / 2 ≤ K'' x := fun ⟨τ, hτM⟩ ↦ by
    have hτ' : τ ∈ Icc (0 : ℝ) T ∧ IsMinOn K (Icc (0 : ℝ) T) τ :=
      hM_fin.mem_toFinset.mp hτM
    have hK''τ : 0 < K'' τ := hK_pos2 τ hτ'.1 hτ'.2
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hK''_cont τ hτ'.1.1 (K'' τ / 2)
      (half_pos hK''τ)
    refine ⟨δ / 2, half_pos hδ_pos, fun x hx hdist ↦ ?_⟩
    have hlt : dist x τ < δ := by rw [Real.dist_eq]; linarith
    have hd := hδ x hx hlt
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  choose ζ_fn hζ_pos hζ_bd using hζ_ex
  have hAtt_ne : M_fin.attach.Nonempty := hM_ne.attach
  let ζ : ℝ := M_fin.attach.inf' hAtt_ne ζ_fn
  have hζ_gt0 : 0 < ζ := (Finset.lt_inf'_iff hAtt_ne).mpr fun τ _ ↦ hζ_pos τ
  let K''_val : ℝ → ℝ := fun τ ↦ K'' τ / 2
  set K''_ζ : ℝ := M_fin.inf' hM_ne K''_val
  have hK''_ζ_pos : 0 < K''_ζ := by
    rw [Finset.lt_inf'_iff]
    intro τ hτM
    have hτ' := hM_fin.mem_toFinset.mp hτM
    exact half_pos (hK_pos2 τ hτ'.1 hτ'.2)
  have hK''_near : ∀ τ ∈ M_fin, ∀ x ∈ Ici (0 : ℝ), |x - τ| ≤ ζ → K''_ζ ≤ K'' x := by
    intro τ hτM x hx hdist
    have h1 : K''_ζ ≤ K'' τ / 2 := Finset.inf'_le K''_val hτM
    have h2 : ζ ≤ ζ_fn ⟨τ, hτM⟩ :=
      Finset.inf'_le (f := ζ_fn) (Finset.mem_attach _ ⟨τ, hτM⟩)
    exact h1.trans (hζ_bd ⟨τ, hτM⟩ x hx (hdist.trans h2))
  set Kmin : ℝ := K τStar
  have hKmin_pos : 0 < Kmin := hKc.pos_of_nonneg hτ_mem.1
  have hKmin_eq : ∀ τ ∈ M_fin, K τ = Kmin := fun τ hτM ↦
    le_antisymm ((hM_fin.mem_toFinset.mp hτM).2 hτ_mem) (hτ_min (hM_fin.mem_toFinset.mp hτM).1)
  obtain ⟨η₀, hη₀_pos, C₄, hC₄_pos, hη₀⟩ := lemma_ecart_solper_thetabar base hbase hK
  set θbar := wolbachiaThetaBar base
  have hθ := wolbachiaThetaBar_mem_Ioo base
  have hg := hasControlWeightHyp_wolbachiaG base
  let G := controlAntideriv (wolbachiaG base)
  have hG_pos : 0 < G θbar := hg.controlAntideriv_pos hθ
  have hgθ_pos : 0 < wolbachiaG base θbar := hg.pos_of_mem_Ico (Ioo_subset_Ico_self hθ)
  set C₅ : ℝ := 2 * Kmin * C₄ / (wolbachiaG base θbar * G θbar * K''_ζ) + 1
  have hC₅_pos : 0 < C₅ := by positivity
  set ν : ℝ := Real.sqrt (2 * C₅)
  have hν_pos : 0 < ν := Real.sqrt_pos.mpr (by positivity)
  have hG_deriv : HasDerivAt G (wolbachiaG base θbar)⁻¹ θbar :=
    hg.hasDerivAt_controlAntideriv hθ
  have hG_diff_lim : Tendsto
      (fun η : ℝ ↦ C₅ * K''_ζ * G (θbar - C₄ * η) -
        Kmin * ((G (θbar + C₄ * η) - G (θbar - C₄ * η)) / η))
      (𝓝[>] (0 : ℝ)) (𝓝 (C₅ * K''_ζ * G θbar - 2 * Kmin * C₄ / wolbachiaG base θbar)) := by
    have hsub_nhds : Tendsto (fun η : ℝ ↦ θbar - C₄ * η) (𝓝[>] (0 : ℝ)) (𝓝 θbar) := by
      have h1 : Tendsto (fun η : ℝ ↦ θbar - C₄ * η) (𝓝 (0 : ℝ)) (𝓝 (θbar - C₄ * 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)
      rw [mul_zero, sub_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hadd_nhds : Tendsto (fun η : ℝ ↦ θbar + C₄ * η) (𝓝[>] (0 : ℝ)) (𝓝 θbar) := by
      have h1 : Tendsto (fun η : ℝ ↦ θbar + C₄ * η) (𝓝 (0 : ℝ)) (𝓝 (θbar + C₄ * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)
      rw [mul_zero, add_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hcont_sub : Tendsto (fun η : ℝ ↦ G (θbar - C₄ * η)) (𝓝[>] (0 : ℝ)) (𝓝 (G θbar)) :=
      hG_deriv.continuousAt.tendsto.comp hsub_nhds
    have hslope_pos : Tendsto (fun η : ℝ ↦ (G (θbar + C₄ * η) - G θbar) / η)
        (𝓝[>] (0 : ℝ)) (𝓝 (C₄ / wolbachiaG base θbar)) := by
      have hmap : Tendsto (fun η : ℝ ↦ θbar + C₄ * η) (𝓝[>] (0 : ℝ)) (𝓝[≠] θbar) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hadd_nhds ?_
        filter_upwards [self_mem_nhdsWithin] with η hη h
        change θbar + C₄ * η = θbar at h
        linarith [mul_pos hC₄_pos hη]
      have hcomp := ((hasDerivAt_iff_tendsto_slope.mp hG_deriv).comp hmap).const_mul C₄
      rw [show C₄ * (wolbachiaG base θbar)⁻¹ = C₄ / wolbachiaG base θbar by ring] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with η hη
      dsimp only [Function.comp_apply]
      rw [slope_def_field, add_sub_cancel_left]
      field_simp [hC₄_pos.ne', hη.ne']
    have hslope_neg : Tendsto (fun η : ℝ ↦ (G θbar - G (θbar - C₄ * η)) / η)
        (𝓝[>] (0 : ℝ)) (𝓝 (C₄ / wolbachiaG base θbar)) := by
      have hmap : Tendsto (fun η : ℝ ↦ θbar - C₄ * η) (𝓝[>] (0 : ℝ)) (𝓝[≠] θbar) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub_nhds ?_
        filter_upwards [self_mem_nhdsWithin] with η hη h
        change θbar - C₄ * η = θbar at h
        linarith [mul_pos hC₄_pos hη]
      have hcomp := ((hasDerivAt_iff_tendsto_slope.mp hG_deriv).comp hmap).const_mul C₄
      rw [show C₄ * (wolbachiaG base θbar)⁻¹ = C₄ / wolbachiaG base θbar by ring] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with η hη
      dsimp only [Function.comp_apply]
      rw [slope_def_field]
      have hne : η ≠ 0 := hη.ne'
      field_simp [hC₄_pos.ne', hne]
      ring
    have hcomb : Tendsto (fun η : ℝ ↦ (G (θbar + C₄ * η) - G (θbar - C₄ * η)) / η)
        (𝓝[>] (0 : ℝ)) (𝓝 (2 * C₄ / wolbachiaG base θbar)) := by
      have heq : (fun η : ℝ ↦ (G (θbar + C₄ * η) - G (θbar - C₄ * η)) / η) =
          fun η ↦ (G (θbar + C₄ * η) - G θbar) / η + (G θbar - G (θbar - C₄ * η)) / η := by
        ext η; ring
      rw [heq]
      convert hslope_pos.add hslope_neg using 2
      ring
    have h1 := ((tendsto_const_nhds (x := C₅ * K''_ζ)).mul hcont_sub).sub
      ((tendsto_const_nhds (x := Kmin)).mul hcomb)
    rwa [show C₅ * K''_ζ * G θbar - Kmin * (2 * C₄ / wolbachiaG base θbar) =
      C₅ * K''_ζ * G θbar - 2 * Kmin * C₄ / wolbachiaG base θbar by ring] at h1
  have hlim_pos : 0 < C₅ * K''_ζ * G θbar - 2 * Kmin * C₄ / wolbachiaG base θbar := by
    have h1 : 2 * Kmin * C₄ / (wolbachiaG base θbar * G θbar * K''_ζ) < C₅ := lt_add_one _
    have h2 := mul_lt_mul_of_pos_right h1 (mul_pos hK''_ζ_pos hG_pos)
    have hid : 2 * Kmin * C₄ / (wolbachiaG base θbar * G θbar * K''_ζ) * (K''_ζ * G θbar) =
        2 * Kmin * C₄ / wolbachiaG base θbar := by
      field_simp [hgθ_pos.ne', hG_pos.ne', hK''_ζ_pos.ne']
    rw [hid] at h2
    linarith
  have hev_step : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      Kmin * G (θbar + C₄ * η) < (Kmin + C₅ * η * K''_ζ) * G (θbar - C₄ * η) := by
    filter_upwards [hG_diff_lim.eventually (Ioi_mem_nhds hlim_pos),
      self_mem_nhdsWithin] with η hpos_q hη_pos
    have hmul := mul_pos hη_pos hpos_q
    have hid : η * (C₅ * K''_ζ * G (θbar - C₄ * η) -
        Kmin * ((G (θbar + C₄ * η) - G (θbar - C₄ * η)) / η)) =
        (Kmin + C₅ * η * K''_ζ) * G (θbar - C₄ * η) - Kmin * G (θbar + C₄ * η) := by
      field_simp [hη_pos.ne']; ring
    linarith
  let F_far : Set ℝ := {t ∈ Icc (0 : ℝ) T | ∀ τ ∈ M_fin, ζ ≤ |t - τ|}
  have hF_closed : IsClosed F_far := by
    have heq : F_far = Icc (0 : ℝ) T ∩ ⋂ τ ∈ M_fin, {t : ℝ | ζ ≤ |t - τ|} := by
      ext t; simp [F_far]
    rw [heq]
    refine isClosed_Icc.inter (isClosed_biInter fun τ _ ↦ ?_)
    exact isClosed_Ici.preimage ((continuous_id.sub continuous_const).abs)
  have hF_compact : IsCompact F_far := isCompact_Icc.of_isClosed_subset hF_closed fun _ h ↦ h.1
  have hfar_lb : ∃ gap > (0 : ℝ), ∀ t ∈ F_far, Kmin + gap ≤ K t := by
    by_cases hne_F : F_far.Nonempty
    · obtain ⟨t_f, ht_f, hmin_f⟩ := hF_compact.exists_isMinOn hne_F
        ((hasCarryingCapacityHyp_iff.mp hKc).2.1.mono (fun _ h ↦ h.1.1))
      have hgt_Kmin : Kmin < K t_f := by
        refine lt_of_le_of_ne (hτ_min ht_f.1) fun heq ↦ ?_
        have ht_in_M : t_f ∈ M_fin := hM_fin.mem_toFinset.mpr
          ⟨ht_f.1, fun y hy ↦ by rw [← heq]; exact hτ_min hy⟩
        have hle := ht_f.2 t_f ht_in_M
        rw [sub_self, abs_zero] at hle
        linarith
      refine ⟨K t_f - Kmin, sub_pos.mpr hgt_Kmin, fun t ht ↦ ?_⟩
      have hle : K t_f ≤ K t := hmin_f ht
      linarith
    · exact ⟨1, one_pos, fun t ht ↦ absurd ⟨t, ht⟩ hne_F⟩
  obtain ⟨gap, hgap_pos, hgap_bd⟩ := hfar_lb
  have hη_bound : ∃ η₁ > 0, η₁ ≤ η₀ ∧ η₁ ≤ θbar / (2 * C₄) ∧ η₁ ≤ (1 - θbar) / (2 * C₄) ∧
      ν * Real.sqrt η₁ ≤ ζ ∧ C₅ * η₁ * K''_ζ < gap ∧
      ∀ η ∈ Ioo (0 : ℝ) η₁,
        Kmin * G (θbar + C₄ * η) < (Kmin + C₅ * η * K''_ζ) * G (θbar - C₄ * η) := by
    obtain ⟨δ_ev, hδ_ev_pos, hδ_ev⟩ := Metric.mem_nhdsWithin_iff.mp hev_step
    set η₁ := min (min (min η₀ (δ_ev / 2)) (min (θbar / (2 * C₄)) ((1 - θbar) / (2 * C₄))))
      (min ((ζ / ν) ^ 2) (gap / (2 * C₅ * K''_ζ)))
    refine ⟨η₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine lt_min (lt_min (lt_min hη₀_pos (half_pos hδ_ev_pos))
        (lt_min (div_pos hθ.1 (by positivity)) (div_pos (sub_pos.mpr hθ.2) (by positivity))))
        (lt_min (pow_pos (div_pos hζ_gt0 hν_pos) 2) (div_pos hgap_pos (by positivity)))
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    · have hsq : η₁ ≤ (ζ / ν) ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hrt : Real.sqrt η₁ ≤ ζ / ν := by
        calc Real.sqrt η₁ ≤ Real.sqrt ((ζ / ν) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = ζ / ν := Real.sqrt_sq (div_pos hζ_gt0 hν_pos).le
      rw [mul_comm]
      exact (le_div_iff₀ hν_pos).mp hrt
    · have h1 : η₁ ≤ gap / (2 * C₅ * K''_ζ) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 := (le_div_iff₀ (by positivity : 0 < 2 * C₅ * K''_ζ)).mp h1
      linarith
    · intro η hη
      have hlt_δ : η < δ_ev := (hη.2.trans_le ((min_le_left _ _).trans
        ((min_le_left _ _).trans (min_le_right _ _)))).trans (half_lt_self hδ_ev_pos)
      exact hδ_ev ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη.1]; exact hlt_δ,
        hη.1⟩
  obtain ⟨η₁, hη₁_pos, hη₁_0, hη₁_lo, hη₁_hi, hη₁_ζ, hη₁_gap, hη₁_ineq⟩ := hη_bound
  have hev_k : ∀ᶠ k in atTop, ∃ τ ∈ M_fin, |t_n (φ k) - τ| ≤ ν * Real.sqrt (η_n (φ k)) := by
    have hev_η := (hη_tend.comp hφ_mono.tendsto_atTop).eventually (Iio_mem_nhds hη₁_pos)
    filter_upwards [hev_η] with k hk_η
    set η := η_n (φ k)
    have hη_in : η ∈ Ioo (0 : ℝ) η₁ := ⟨hη_pos (φ k), hk_η⟩
    have hη_in0 : η ∈ Ioo (0 : ℝ) η₀ := ⟨hη_in.1, hk_η.trans_le hη₁_0⟩
    obtain ⟨_, _, _, _, _, _, _, hmax_eq, hbd⟩ := hη₀ η hη_in0
    by_contra hnot
    push Not at hnot
    set t := t_n (φ k)
    have ht_Icc : t ∈ Icc (0 : ℝ) T := ht_mem (φ k)
    have hK_ub : Kmin + C₅ * η * K''_ζ ≤ K t := by
      by_cases hnear : ∃ τ ∈ M_fin, |t - τ| ≤ ζ
      · obtain ⟨τ, hτM, hτ_close⟩ := hnear
        have hτ_in := hM_fin.mem_toFinset.mp hτM
        have hd0 := derivWithin_K_eq_zero_of_isMinOn hK hτ_in.1 hτ_in.2
        have hseg : ∀ x ∈ uIcc τ t, K''_ζ ≤ K'' x := fun x hx ↦ by
          have hx_Icc : x ∈ Icc (0 : ℝ) T := uIcc_subset_Icc hτ_in.1 ht_Icc hx
          have hx_close : |x - τ| ≤ ζ := by
            rcases le_or_gt τ t with hle | hgt
            · rw [uIcc_of_le hle] at hx
              rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
              rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hτ_close
              linarith [hx.2]
            · rw [uIcc_of_ge hgt.le] at hx
              rw [abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
              rw [abs_of_nonpos (sub_nonpos.mpr hgt.le), neg_sub] at hτ_close
              linarith [hx.1]
          exact hK''_near τ hτM x hx_Icc.1 hx_close
        have htay := (taylor_second_lower_on_Ici hK hτ_in.1.1 ht_Icc.1 hd0 hseg).1
        have h_far := hnot τ hτM
        have hsq_far : ν ^ 2 * η ≤ (t - τ) ^ 2 := by
          have h1 : (ν * Real.sqrt η) ^ 2 ≤ |t - τ| ^ 2 :=
            pow_le_pow_left₀ (by positivity) h_far.le 2
          rw [mul_pow, Real.sq_sqrt hη_in.1.le, sq_abs] at h1
          exact h1
        have hν_sq : ν ^ 2 = 2 * C₅ := Real.sq_sqrt (by positivity)
        have h2 : K τ + C₅ * η * K''_ζ ≤ K τ + (K''_ζ / 2) * (t - τ) ^ 2 := by
          have h3 : (K''_ζ / 2) * (ν ^ 2 * η) ≤ (K''_ζ / 2) * (t - τ) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_far (by positivity)
          rw [hν_sq] at h3
          linarith
        rw [hKmin_eq τ hτM] at htay h2
        linarith
      · push Not at hnear
        have ht_far : t ∈ F_far := ⟨ht_Icc, fun τ hτM ↦ (hnear τ hτM).le⟩
        have hK_far := hgap_bd t ht_far
        have hη_gap_lt : C₅ * η * K''_ζ < gap := by
          change η < η₁ at hk_η
          calc C₅ * η * K''_ζ ≤ C₅ * η₁ * K''_ζ := by gcongr
            _ < gap := hη₁_gap
        linarith
    have hθ_lo_Ico : θbar - C₄ * η ∈ Ico (0 : ℝ) 1 := by
      change η < η₁ at hk_η
      have h1 : C₄ * η ≤ θbar / 2 := by
        have := (le_div_iff₀ (by positivity : 0 < 2 * C₄)).mp (hk_η.le.trans hη₁_lo)
        linarith
      have h2 : 0 < θbar - C₄ * η := by linarith [hθ.1]
      exact ⟨h2.le, by linarith [hθ.2, mul_pos hC₄_pos hη_in.1]⟩
    have hθ_hi_Ico : θbar + C₄ * η ∈ Ico (0 : ℝ) 1 := by
      change η < η₁ at hk_η
      have h1 : C₄ * η ≤ (1 - θbar) / 2 := by
        have := (le_div_iff₀ (by positivity : 0 < 2 * C₄)).mp (hk_η.le.trans hη₁_hi)
        linarith
      have h2 : θbar + C₄ * η < 1 := by linarith [hθ.2]
      exact ⟨by linarith [hθ.1, mul_pos hC₄_pos hη_in.1], h2⟩
    set pT_k := maximalPeriodicSol (wolbachiaF (perturbedWolbachiaParams base
      (hη_pos (φ k)) (hη_lt (φ k)) (hη_ci (φ k))) K) T
    have hpT_lo : ∀ s ∈ Ici (0 : ℝ), θbar - C₄ * η ≤ pT_k s := fun s hs ↦ by
      have h1 := hbd s hs
      rw [← hmax_eq s hs] at h1
      linarith [(abs_le.mp h1).1]
    have hpT_hi : ∀ s ∈ Ici (0 : ℝ), pT_k s ≤ θbar + C₄ * η := fun s hs ↦ by
      have h1 := hbd s hs
      rw [← hmax_eq s hs] at h1
      linarith [(abs_le.mp h1).2]
    have hpT_Ico : ∀ s ∈ Ici (0 : ℝ), pT_k s ∈ Ico (0 : ℝ) 1 := fun s hs ↦
      ⟨hθ_lo_Ico.1.trans (hpT_lo s hs), (hpT_hi s hs).trans_lt hθ_hi_Ico.2⟩
    have hGt_ge : G (θbar - C₄ * η) ≤ G (pT_k t) :=
      hg.strictMonoOn_controlAntideriv.monotoneOn hθ_lo_Ico (hpT_Ico t ht_Icc.1) (hpT_lo t ht_Icc.1)
    have hGτ_le : G (pT_k τStar) ≤ G (θbar + C₄ * η) :=
      hg.strictMonoOn_controlAntideriv.monotoneOn (hpT_Ico τStar hτ_mem.1) hθ_hi_Ico
        (hpT_hi τStar hτ_mem.1)
    have hGt_pos : 0 < G (θbar - C₄ * η) := by
      change η < η₁ at hk_η
      have h0 : 0 < θbar - C₄ * η := by
        have h1 : C₄ * η ≤ θbar / 2 := by
          have := (le_div_iff₀ (by positivity : 0 < 2 * C₄)).mp (hk_η.le.trans hη₁_lo)
          linarith
        linarith [hθ.1]
      exact hg.controlAntideriv_pos ⟨h0, hθ_lo_Ico.2⟩
    have hobj_lt : K τStar * G (pT_k τStar) < K t * G (pT_k t) := by
      calc K τStar * G (pT_k τStar) ≤ Kmin * G (θbar + C₄ * η) :=
            mul_le_mul_of_nonneg_left hGτ_le hKmin_pos.le
        _ < (Kmin + C₅ * η * K''_ζ) * G (θbar - C₄ * η) := hη₁_ineq η hη_in
        _ ≤ K t * G (θbar - C₄ * η) := mul_le_mul_of_nonneg_right hK_ub hGt_pos.le
        _ ≤ K t * G (pT_k t) := mul_le_mul_of_nonneg_left hGt_ge (hKc.pos_of_nonneg ht_Icc.1).le
    have hobj_le := ht_min (φ k) hτ_mem
    exact hobj_lt.not_ge hobj_le
  have hsep : ∃ d_sep > (0 : ℝ), ∀ τ ∈ M_fin, τ ≠ τStar → d_sep ≤ |τ - τStar| := by
    let M_other := M_fin.erase τStar
    by_cases hne_o : M_other.Nonempty
    · obtain ⟨τ_m, hτ_m, hmin_d⟩ := M_other.exists_min_image (fun τ ↦ |τ - τStar|) hne_o
      have hne : τ_m ≠ τStar := (Finset.mem_erase.mp hτ_m).1
      refine ⟨|τ_m - τStar|, abs_pos.mpr (sub_ne_zero.mpr hne), fun τ hτ hne' ↦ ?_⟩
      exact hmin_d τ (Finset.mem_erase.mpr ⟨hne', hτ⟩)
    · refine ⟨1, one_pos, fun τ hτ hne ↦ absurd ⟨τ, Finset.mem_erase.mpr ⟨hne, hτ⟩⟩ hne_o⟩
  obtain ⟨d_sep, hd_sep_pos, hd_sep⟩ := hsep
  have hev_t_close : ∀ᶠ k in atTop, dist (t_n (φ k)) τStar < d_sep / 2 :=
    eventually_atTop.mpr ((Metric.tendsto_atTop.mp ht_tend) (d_sep / 2) (half_pos hd_sep_pos))
  have hev_rt_small : ∀ᶠ k in atTop, ν * Real.sqrt (η_n (φ k)) < d_sep / 2 := by
    have hrt_tend : Tendsto (fun k ↦ ν * Real.sqrt (η_n (φ k))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ Real.sqrt (η_n (φ k))) atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp (hη_tend.comp hφ_mono.tendsto_atTop)
      rw [Real.sqrt_zero] at h1
      simpa only [mul_zero] using (tendsto_const_nhds (x := ν)).mul h1
    exact hrt_tend.eventually (gt_mem_nhds (half_pos hd_sep_pos))
  refine ⟨ν, hν_pos, ?_⟩
  filter_upwards [hev_k, hev_t_close, hev_rt_small] with k ⟨τ, hτM, hdist_k⟩ hk_t hk_rt
  have hτ_eq : τ = τStar := by
    by_contra hne
    have h1 := hd_sep τ hτM hne
    rw [Real.dist_eq] at hk_t
    have htri : |τ - τStar| ≤ |t_n (φ k) - τ| + |t_n (φ k) - τStar| := by
      have hid : τ - τStar = -(t_n (φ k) - τ) + (t_n (φ k) - τStar) := by ring
      rw [hid]; exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith
  rwa [hτ_eq] at hdist_k

/-- Combined statement of **Proposition `etatendverszero` (i)–(ii)**
(`application_wolbachia.tex:330-397`). -/
theorem proposition_etatendverszero (base : WolbachiaParams) {K : ℝ → ℝ} {T : ℝ}
    (hbase : base.d1 = base.d2) (hK : HasC2CarryingCapacity K T)
    {η_n t_n : ℕ → ℝ} (hη_pos : ∀ n, 0 < η_n n) (hη_lt : ∀ n, η_n n < base.d2)
    (hη_ci : ∀ n, 1 - base.sh < ((base.d2 - η_n n) * base.b2) / (base.d2 * base.b1))
    (hη_tend : Tendsto η_n atTop (𝓝 0))
    (ht_mem : ∀ n, t_n n ∈ Icc (0 : ℝ) T)
    (ht_min : ∀ n,
      IsMinOn (fun t ↦ K t * controlAntideriv (wolbachiaG base)
        (maximalPeriodicSol (wolbachiaF (perturbedWolbachiaParams base
          (hη_pos n) (hη_lt n) (hη_ci n)) K) T t)) (Icc (0 : ℝ) T) (t_n n)) :
    ∃ τStar ∈ Icc (0 : ℝ) T, IsMinOn K (Icc (0 : ℝ) T) τStar ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (t_n ∘ φ) atTop (𝓝 τStar) ∧
        ((∀ τ ∈ Icc (0 : ℝ) T, IsMinOn K (Icc (0 : ℝ) T) τ →
          0 < derivWithin (derivWithin K (Ici (0 : ℝ))) (Ici (0 : ℝ)) τ) →
        ∃ ν > 0, ∀ᶠ k in atTop, |t_n (φ k) - τStar| ≤ ν * Real.sqrt (η_n (φ k))) := by
  obtain ⟨τStar, hτ_mem, hτ_min, φ, hφ_mono, ht_tend⟩ := proposition_etatendverszero_subseq base
    hbase hK hη_pos hη_lt hη_ci hη_tend ht_mem ht_min
  refine ⟨τStar, hτ_mem, hτ_min, φ, hφ_mono, ht_tend, fun hK_pos2 ↦ ?_⟩
  exact (proposition_etatendverszero_rate base hbase hK hK_pos2 hη_pos hη_lt hη_ci hη_tend
    ht_mem ht_min hφ_mono ht_tend).2.2

/-! ### Numerical sufficiency condition `p(2T) > p(T) → lim p = 1` -/

/-- Numerical population-replacement criterion (`application_wolbachia.tex:426-435`):
if `\eqref{ODE}` has a periodic solution `pT` agreeing with every `T`-periodic solution in
`(0, 1)` (hence in `(0, 1)` by existence), the control `u` vanishes a.e. on `(T, +∞)`, and a
Carathéodory control solution `p` satisfies `p(T) < p(2T)`, then `pT(T) < p(T)` and
`lim_{t → +∞} p(t) = 1`. -/
theorem tendsto_one_of_unique_periodic_of_two_period_gt {f : ℝ → ℝ → ℝ} {g K u : ℝ → ℝ}
    {T p₀ : ℝ} {p pT : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T)
    (hu_int : ∀ b ≥ (0 : ℝ), IntegrableOn u (Icc 0 b))
    (hu_zero : ∀ᵐ t ∂volume.restrict (Ioi T), u t = 0)
    (hpT_per : IsPeriodicOdefSol f T pT)
    (hpT_uniq : ∀ q : ℝ → ℝ, IsPeriodicOdefSol f T q →
      (∀ t ∈ Ici (0 : ℝ), q t ∈ Ioo (0 : ℝ) 1) → ∀ t ∈ Ici (0 : ℝ), q t = pT t)
    (hp : IsCaratheodoryControlSol f g K u p₀ p) (hgt : p T < p (2 * T)) :
    pT T < p T ∧ Tendsto p atTop (𝓝 1) := by
  have hT := (isTimePeriodic_iff.mp (hasBistableODEHyps_iff.mp hf).2.1).1
  have hp_after := controlSol_isOdefSol_after hf hg hK hu_int hT.le hu_zero hp
  obtain ⟨hp_sol, hp_init⟩ := isOdefSolFrom_iff.mp hp_after
  have hp_Icc : p T ∈ Icc (0 : ℝ) 1 := (isOdefSol_iff.mp hp_sol).1 T le_rfl
  have hp_flow : p (2 * T) = shiftedPoincareMap f T T (p T) := by
    have h2T : T ≤ 2 * T := by linarith
    have heq := isOdefSolFrom_eq_odefFlow hf hT.le hp_after (2 * T) h2T
    rw [heq, shiftedPoincareMap_def, show T + T = 2 * T by ring]
  have hdisp_pos : 0 < shiftedPoincareDisp f T T (p T) := by
    rw [shiftedPoincareDisp_def, ← hp_flow]
    linarith
  have hmax_eq : maximalPeriodicSol f T T = pT T := by
    obtain ⟨hm_per, hm_Ioo, _⟩ := maximalPeriodicSol_spec hf
    exact hpT_uniq _ hm_per hm_Ioo T hT.le
  have hmin_eq : minimalPeriodicSol f T T = pT T := by
    obtain ⟨hm_per, hm_Ioo, _⟩ := minimalPeriodicSol_spec hf
    exact hpT_uniq _ hm_per hm_Ioo T hT.le
  have hpT_gt : pT T < p T := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hfix := hpT_per.shiftedPoincareMap_fixed hf hT.le
      rw [← heq] at hfix
      rw [shiftedPoincareDisp_def, hfix, sub_self] at hdisp_pos
      linarith
    · rcases eq_or_lt_of_le hp_Icc.1 with hp0 | hp_pos
      · have h0 : shiftedPoincareMap f T T 0 = 0 := by
          rw [shiftedPoincareMap_def]
          exact odefFlow_zero hf hT.le (T + T) (mem_Ici.mpr (by linarith))
        rw [shiftedPoincareDisp_def, ← hp0, h0, sub_self] at hdisp_pos
        linarith
      · have hneg := shiftedPoincareDisp_neg_of_lt_minimal hf hT.le
          ⟨hp_pos, by rwa [hmin_eq]⟩
        linarith
  refine ⟨hpT_gt, tendsto_one_of_gt_maximalPeriodicSol hf hT.le hp_sol (by rwa [hmax_eq])⟩

/-! ### Seasonal cosine capacity minimizer and non-vacuity instantiations -/

/-- `T / 2` is the unique global minimizer of `cosineCarryingCapacity K0 A T` on `[0, T]` when
`0 < A < K0` and `0 < T`. -/
theorem cosineCarryingCapacity_isMinOn_half_period {K0 A T : ℝ}
    (hT : 0 < T) (hA : 0 < A) :
    T / 2 ∈ Icc (0 : ℝ) T ∧
    IsMinOn (cosineCarryingCapacity K0 A T) (Icc (0 : ℝ) T) (T / 2) ∧
    ∀ t ∈ Icc (0 : ℝ) T,
      cosineCarryingCapacity K0 A T t = cosineCarryingCapacity K0 A T (T / 2) → t = T / 2 := by
  have hhalf_val : cosineCarryingCapacity K0 A T (T / 2) = K0 - A := by
    rw [cosineCarryingCapacity_apply,
      show 2 * Real.pi * (T / 2) / T = Real.pi by field_simp [hT.ne'],
      Real.cos_pi]
    ring
  refine ⟨⟨by linarith, by linarith⟩, fun t _ ↦ ?_, fun t ht heq ↦ ?_⟩
  · change cosineCarryingCapacity K0 A T (T / 2) ≤ cosineCarryingCapacity K0 A T t
    rw [hhalf_val]
    exact cosineCarryingCapacity_ge hA t
  · rw [hhalf_val, cosineCarryingCapacity_apply] at heq
    have hcos_eq : Real.cos (2 * Real.pi * t / T) = -1 := by
      have : A * Real.cos (2 * Real.pi * t / T) = A * (-1) := by linarith
      exact mul_left_cancel₀ hA.ne' this
    have hsin_sq : Real.sin (2 * Real.pi * t / T) ^ 2 + Real.cos (2 * Real.pi * t / T) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq _
    rw [hcos_eq] at hsin_sq
    have hsin_eq : Real.sin (2 * Real.pi * t / T) = 0 := by nlinarith
    rw [Real.sin_eq_zero_iff] at hsin_eq
    obtain ⟨k, hk⟩ := hsin_eq
    have hlo : 0 ≤ (k : ℝ) := by
      have h1 : 0 ≤ 2 * Real.pi * t / T := div_nonneg (mul_nonneg (by positivity) ht.1) hT.le
      rw [← hk] at h1
      exact nonneg_of_mul_nonneg_left h1 Real.pi_pos
    have hhi : (k : ℝ) ≤ 2 := by
      have h1 : 2 * Real.pi * t / T ≤ 2 * Real.pi := by
        rw [div_le_iff₀ hT]; nlinarith [ht.2, Real.pi_pos]
      rw [← hk] at h1
      have hle : (k : ℝ) * Real.pi ≤ 2 * Real.pi := by linarith
      linarith [(mul_le_mul_iff_left₀ Real.pi_pos).mp hle]
    have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast hlo
    have hk2 : k ≤ 2 := by exact_mod_cast hhi
    interval_cases k
    · simp only [Int.cast_zero, zero_mul] at hk
      rw [← hk, Real.cos_zero] at hcos_eq
      norm_num at hcos_eq
    · simp only [Int.cast_one, one_mul] at hk
      have h2 := (div_eq_iff hT.ne').mp hk.symm
      have h3 : 2 * t = T := mul_left_cancel₀ Real.pi_pos.ne' (by linarith)
      linarith
    · simp only [Int.cast_ofNat] at hk
      rw [← hk, Real.cos_two_pi] at hcos_eq
      norm_num at hcos_eq

/-- Strict positivity of the second derivative of `cosineCarryingCapacity K0 A T` at `T / 2`. -/
theorem cosineCarryingCapacity_second_deriv_half_period {K0 A T : ℝ}
    (hT : 0 < T) (hA : 0 < A) :
    0 < derivWithin (derivWithin (cosineCarryingCapacity K0 A T) (Ici (0 : ℝ))) (Ici (0 : ℝ))
      (T / 2) := by
  let K := cosineCarryingCapacity K0 A T
  let w : ℝ := 2 * Real.pi / T
  have hw_pos : 0 < w := div_pos (by positivity) hT
  have hd1 : ∀ t : ℝ, deriv K t = -(A * w) * Real.sin (w * t) := fun t ↦ by
    have h1 := ((Real.hasDerivAt_cos (w * t)).comp t
      ((hasDerivAt_id t).const_mul w)).const_mul A |>.const_add K0
    have h1d : deriv (fun s ↦ K0 + A * Real.cos (w * s)) t =
        A * (-Real.sin (w * t) * (w * 1)) := h1.deriv
    have hK_eq : K = fun s ↦ K0 + A * Real.cos (w * s) := by
      ext s; simp only [K, cosineCarryingCapacity_apply, w]; ring_nf
    rw [hK_eq, h1d]
    ring
  have hd2 : ∀ t : ℝ, deriv (deriv K) t = -(A * w ^ 2) * Real.cos (w * t) := fun t ↦ by
    have h1 := ((Real.hasDerivAt_sin (w * t)).comp t
      ((hasDerivAt_id t).const_mul w)).const_mul (-(A * w))
    have h1d : deriv (fun s ↦ -(A * w) * Real.sin (w * s)) t =
        -(A * w) * (Real.cos (w * t) * (w * 1)) := h1.deriv
    have heq : deriv K = fun s ↦ -(A * w) * Real.sin (w * s) := funext hd1
    rw [heq, h1d]
    ring
  have hK_diff1 : Differentiable ℝ K := fun t ↦ by
    have h1 := ((Real.hasDerivAt_cos (w * t)).comp t
      ((hasDerivAt_id t).const_mul w)).const_mul A |>.const_add K0
    have hK_eq : K = fun s ↦ K0 + A * Real.cos (w * s) := by
      ext s; simp only [K, cosineCarryingCapacity_apply, w]; ring_nf
    rw [hK_eq]; exact h1.differentiableAt
  have hK'_eq : EqOn (derivWithin K (Ici (0 : ℝ))) (deriv K) (Ici (0 : ℝ)) := fun t ht ↦
    (hK_diff1 t).hasDerivAt.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici (0 : ℝ)) t ht)
  have hK'_diff : Differentiable ℝ (deriv K) := fun t ↦ by
    have h1 := ((Real.hasDerivAt_sin (w * t)).comp t
      ((hasDerivAt_id t).const_mul w)).const_mul (-(A * w))
    have heq : deriv K = fun s ↦ -(A * w) * Real.sin (w * s) := funext hd1
    rw [heq]; exact h1.differentiableAt
  have hhalf_mem : T / 2 ∈ Ici (0 : ℝ) := mem_Ici.mpr (by linarith)
  have hderiv2_eq : derivWithin (derivWithin K (Ici (0 : ℝ))) (Ici (0 : ℝ)) (T / 2) =
      deriv (deriv K) (T / 2) := by
    rw [derivWithin_congr hK'_eq (hK'_eq hhalf_mem)]
    exact (hK'_diff (T / 2)).hasDerivAt.hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Ici (0 : ℝ)) (T / 2) hhalf_mem)
  rw [hderiv2_eq, hd2, show w * (T / 2) = Real.pi by simp only [w]; field_simp [hT.ne'],
    Real.cos_pi]
  nlinarith [sq_pos_of_pos hw_pos]

/-- Concrete verification of all model hypotheses for the benchmark parameters of Figures 1–3
(`defaultWolbachiaParams` and `cosineCarryingCapacity 0.06 0.02 12`). -/
theorem defaultWolbachia_cosine_hypotheses :
    let K := cosineCarryingCapacity 0.06 0.02 12
    HasC2CarryingCapacity K 12 ∧
    HasJointC2Regularity (wolbachiaF defaultWolbachiaParams K) ∧
    HasBistableODEHyps (wolbachiaF defaultWolbachiaParams K) 12 ∧
    HasBistableMean (meanNonlinearity (wolbachiaF defaultWolbachiaParams K) 12) ∧
    HasControlWeightHyp (wolbachiaG defaultWolbachiaParams) ∧
    (6 : ℝ) ∈ Icc (0 : ℝ) 12 ∧
    IsMinOn K (Icc (0 : ℝ) 12) 6 ∧
    (∀ t ∈ Icc (0 : ℝ) 12, K t = K 6 → t = 6) ∧
    0 < derivWithin (derivWithin K (Ici (0 : ℝ))) (Ici (0 : ℝ)) 6 := by
  have hC2 := cosineCarryingCapacity_hasC2CarryingCapacity (K0 := 0.06) (A := 0.02) (T := 12)
    (by norm_num) (by norm_num) (by norm_num)
  have hmin := cosineCarryingCapacity_isMinOn_half_period (K0 := 0.06) (A := 0.02) (T := 12)
    (by norm_num) (by norm_num)
  have hdd := cosineCarryingCapacity_second_deriv_half_period (K0 := 0.06) (A := 0.02) (T := 12)
    (by norm_num) (by norm_num)
  have hhalf : (12 : ℝ) / 2 = 6 := by norm_num
  rw [hhalf] at hmin hdd
  exact ⟨hC2, cosineCarryingCapacity_hasJointC2Regularity defaultWolbachiaParams
      (by norm_num) (by norm_num),
    hasBistableODEHyps_wolbachiaF defaultWolbachiaParams hC2,
    hasBistableMean_wolbachiaF defaultWolbachiaParams hC2,
    hasControlWeightHyp_wolbachiaG defaultWolbachiaParams,
    hmin.1, hmin.2.1, hmin.2.2, hdd⟩

/-- End-to-end instantiation of `theorem_OCP_asymptotic` and
`tendsto_optimalReleaseTime_of_unique_minimizer` on the equal-death *Wolbachia* cosine model
(`equalDeathWolbachiaParams`, `K(t) = 0.06 + 0.02 cos(2π t / 12)`): normalized optimal release
times converge unconditionally to the unique half-period minimum `t = 6`. -/
theorem equalDeathWolbachia_cosine_optimal_releaseTime :
    let params := equalDeathWolbachiaParams
    let K := cosineCarryingCapacity 0.06 0.02 12
    let f := wolbachiaF params K
    let g := wolbachiaG params
    Tendsto (optimalEffort f g K) atTop (𝓝 (optimalAsymptoticEffort f g K 12)) ∧
    ∀ {S_n t₀_n : ℕ → ℝ}, Tendsto S_n atTop atTop →
      (∀ᶠ n in atTop, t₀_n n ∈ Icc (1 / S_n n) (1 / S_n n + 12)) →
      (∀ᶠ n in atTop,
        controlSol f g K (singlePulseControl (optimalEffort f g K (S_n n)) (t₀_n n) (1 / S_n n)) 0
          (t₀_n n) = maximalPeriodicSol f 12 (t₀_n n)) →
      Tendsto t₀_n atTop (𝓝 6) := by
  intro params K f g
  have hC2 := cosineCarryingCapacity_hasC2CarryingCapacity (K0 := 0.06) (A := 0.02) (T := 12)
    (by norm_num) (by norm_num) (by norm_num)
  have hf := hasBistableODEHyps_wolbachiaF params hC2
  have hg := hasControlWeightHyp_wolbachiaG params
  have hK := (hasC2CarryingCapacity_iff.mp hC2).1
  obtain ⟨hmem6, hmin6, huniq6⟩ := cosineCarryingCapacity_isMinOn_half_period
    (K0 := 0.06) (A := 0.02) (T := 12) (by norm_num) (by norm_num)
  have hhalf : (12 : ℝ) / 2 = 6 := by norm_num
  rw [hhalf] at hmem6 hmin6 huniq6
  have heq_prop := proposition_death_rates_equal params equalDeathWolbachiaParams_d1_eq_d2 hC2
  have hmin_obj : IsMinOn (eqObjective f g K 12) (Icc (0 : ℝ) 12) 6 :=
    (heq_prop.2.2.2.2 6 hmem6).mpr hmin6
  have huniq_obj : ∀ t ∈ Icc (0 : ℝ) 12,
      eqObjective f g K 12 t = eqObjective f g K 12 6 → t = 6 := by
    intro t ht heq
    have hM_eq := heq_prop.2.2.2.1
    have hG_pos : 0 < controlAntideriv g (wolbachiaThetaBar params) :=
      hg.controlAntideriv_pos (wolbachiaThetaBar_mem_Ioo params)
    have heq' : eqObjective (wolbachiaF params K) (wolbachiaG params) K 12 t =
        eqObjective (wolbachiaF params K) (wolbachiaG params) K 12 6 := heq
    rw [eqObjective_apply, eqObjective_apply, hM_eq t ht.1, hM_eq 6 hmem6.1] at heq'
    exact huniq6 t ht (mul_right_cancel₀ hG_pos.ne' heq')
  refine ⟨tendsto_optimalEffort hf hg hK, fun hS ht₀_m ht₀_e ↦ ?_⟩
  exact (tendsto_optimalReleaseTime_of_unique_minimizer hf hg hK hmem6 hmin_obj huniq_obj
    hS ht₀_m ht₀_e).2

end Papers.arxiv_2601_08630
