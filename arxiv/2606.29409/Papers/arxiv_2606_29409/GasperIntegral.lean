module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilmar Gahramanov, Tuğba Hırlı, R. Semih
   Kanber, Hjalmar Rosengren, "New Beta Integral from Supersymmetric Gauge Theory on Projective
   Space", arXiv:2606.29409 (v1), https://arxiv.org/abs/2606.29409. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29409.GasperAnnulus
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Complex.Annulus.Basic
import TauCeti.Analysis.Contour.Cycle.Residue
import TauCeti.Analysis.Contour.Residue.SimplePole

/-!
# General-Contour Gasper Integral Identity

Extends the specialized Gasper contour integral identity `\eqref{gci}` from circular contours
(`gasperIntegral_circle`) to arbitrary pole-separating contour cycles `C : TauCeti.Contour.Cycle`
via residue calculus on an annulus, two-variable analytic continuation in `(a 1, a 2)`, and a
continuous perturbation argument removing generic pole-distinctness assumptions.

## Main declarations

* `Papers.arxiv_2606_29409.separatesPoles_ne_zpow`: `SeparatesPoles` prevents
  `outBase i * inBase j = q ^ k` for all nonpositive integers `k ≤ 0`.
* `Papers.arxiv_2606_29409.separatesPoles_qPochhammerInf_ne_zero`: `SeparatesPoles` implies
  `qPochhammerInf (outBase i * inBase j) q ≠ 0` when `0 < ‖q‖ < 1`.
* `Papers.arxiv_2606_29409.separatesPoles_eventually`: openness of `SeparatesPoles` under
  continuous parameter perturbations when `0 < ‖q‖ < 1` and exterior bases are nonzero.
* `Papers.arxiv_2606_29409.gasperIntegral`: general-contour evaluation of `\eqref{gci}` under
  `0 < ‖q‖ < 1`, balancing `∏ i, a i * b i = q`, and `SeparatesPoles q ![a 1, a 2] ![b 1, b 2] C`.
-/

public section

namespace Papers.arxiv_2606_29409

open Complex Filter MeasureTheory Metric Set TauCeti TauCeti.Contour
open scoped Real Topology

/-! ### Pole-separation geometry and openness -/

private lemma windingNumber_eq_one_of_closedBall_subset_compl {C : Cycle}
    (hwind0 : Cycle.windingNumber 0 C = 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsub : closedBall (0 : ℂ) ρ ⊆ (Cycle.trace C)ᶜ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) ρ) :
    Cycle.windingNumber z C = 1 := by
  have hcomp := (convex_closedBall (0 : ℂ) ρ).isPreconnected.subset_connectedComponentIn
    (mem_closedBall_self hρ) hsub hz
  rw [Cycle.windingNumber_eq_of_mem_connectedComponentIn hcomp, hwind0]

private lemma windingNumber_eq_zero_of_le_norm {C : Cycle} {R_C : ℝ} (hRC : 0 < R_C)
    (hsub : Cycle.trace C ⊆ ball (0 : ℂ) R_C) {z : ℂ} (hz : R_C ≤ ‖z‖) :
    z ∉ Cycle.trace C ∧ Cycle.windingNumber z C = 0 := by
  have hz_not_mem : z ∉ Cycle.trace C := fun hmem ↦ by
    have hlt : ‖z‖ < R_C := by simpa [mem_ball, dist_zero_right] using hsub hmem
    linarith
  refine ⟨hz_not_mem, ?_⟩
  have hz_pos : 0 < ‖z‖ := hRC.trans_le hz
  let ray : ℝ → ℂ := fun t ↦ (t : ℂ) * z
  let S : Set ℂ := ray '' Ici (1 : ℝ)
  have hS_pre : IsPreconnected S :=
    isPreconnected_Ici.image ray (continuous_ofReal.mul continuous_const).continuousOn
  have hS_sub : S ⊆ (Cycle.trace C)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hmem
    have hlt : ‖ray t‖ < R_C := by simpa [mem_ball, dist_zero_right] using hsub hmem
    have ht_nn : (0 : ℝ) ≤ t := zero_le_one.trans ht
    have hge : R_C ≤ ‖ray t‖ := by
      dsimp [ray]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nn]
      calc R_C = 1 * R_C := (one_mul R_C).symm
        _ ≤ t * ‖z‖ := mul_le_mul ht hz hRC.le ht_nn
    linarith
  have hzS : z ∈ S := ⟨1, le_rfl, by simp [ray]⟩
  have hS_comp := hS_pre.subset_connectedComponentIn hzS hS_sub
  have hS_unbdd : ¬Bornology.IsBounded S := by
    intro hbdd
    obtain ⟨M, hM⟩ := (isBounded_iff_subset_ball (0 : ℂ)).mp hbdd
    let t : ℝ := max 1 (M / ‖z‖ + 1)
    have ht1 : (1 : ℝ) ≤ t := le_max_left _ _
    have ht_lt : t * ‖z‖ < M := by
      have hmem := hM ⟨t, ht1, rfl⟩
      rw [mem_ball, dist_zero_right] at hmem
      dsimp [ray] at hmem
      rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans ht1)] at hmem
    have ht_ge : M + ‖z‖ ≤ t * ‖z‖ := by
      calc M + ‖z‖ = (M / ‖z‖ + 1) * ‖z‖ := by field_simp [hz_pos.ne']
        _ ≤ t * ‖z‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) hz_pos.le
    linarith
  exact Cycle.windingNumber_eq_zero_of_unbounded_component fun hbdd ↦ hS_unbdd (hbdd.subset hS_comp)

private lemma exists_contour_annulus_bounds {C : Cycle} (hz0 : (0 : ℂ) ∉ Cycle.trace C) :
    ∃ ρ R_C : ℝ, 0 < ρ ∧ 0 < R_C ∧ closedBall (0 : ℂ) ρ ⊆ (Cycle.trace C)ᶜ ∧
      Cycle.trace C ⊆ ball (0 : ℂ) R_C := by
  have hopen : IsOpen (Cycle.trace C)ᶜ := (Cycle.isCompact_trace C).isClosed.isOpen_compl
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hopen 0 hz0
  obtain ⟨R₀, hR₀⟩ := (isBounded_iff_subset_ball (0 : ℂ)).mp (Cycle.isCompact_trace C).isBounded
  exact ⟨δ / 2, max R₀ 1, half_pos hδ, by positivity,
    (closedBall_subset_ball (half_lt_self hδ)).trans hδ_sub,
    hR₀.trans (ball_subset_ball (le_max_left _ _))⟩

/-- Under `SeparatesPoles`, `outBase i * inBase j` cannot equal `q ^ k` for any nonpositive
integer `k ≤ 0` (whenever `q ≠ 0`). -/
theorem separatesPoles_ne_zpow {m n : ℕ} {q : ℂ} {outBase : Fin m → ℂ}
    {inBase : Fin n → ℂ} {C : TauCeti.Contour.Cycle}
    (hq0 : q ≠ 0) (hsep : SeparatesPoles q outBase inBase C)
    (i : Fin m) (j : Fin n) {k : ℤ} (hk : k ≤ 0) :
    outBase i * inBase j ≠ q ^ k := by
  intro heq
  let p : ℕ := (-k).toNat
  have hp : -(p : ℤ) = k := by omega
  have ho0 : outBase i ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at heq
    exact zpow_ne_zero k hq0 heq.symm
  have hqp : inBase j * q ^ p = (outBase i * q ^ (0 : ℕ))⁻¹ := by
    rw [← hp, zpow_neg, zpow_natCast] at heq
    rw [pow_zero, mul_one]
    have hqpn : q ^ p ≠ 0 := pow_ne_zero p hq0
    calc inBase j * q ^ p = (outBase i)⁻¹ * (outBase i * inBase j) * q ^ p := by field_simp [ho0]
      _ = (outBase i)⁻¹ * (q ^ p)⁻¹ * q ^ p := by rw [heq]
      _ = (outBase i)⁻¹ := by field_simp [hqpn]
  have h1 := hsep.in_windingNumber j p
  have h0 := hsep.out_windingNumber i 0
  rw [hqp, h0] at h1
  exact zero_ne_one h1

/-- Under `SeparatesPoles` and `0 < ‖q‖ < 1`, `(outBase i * inBase j; q)_∞ ≠ 0`. -/
theorem separatesPoles_qPochhammerInf_ne_zero {m n : ℕ} {q : ℂ} {outBase : Fin m → ℂ}
    {inBase : Fin n → ℂ} {C : TauCeti.Contour.Cycle}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hsep : SeparatesPoles q outBase inBase C)
    (i : Fin m) (j : Fin n) :
    qPochhammerInf (outBase i * inBase j) q ≠ 0 := by
  refine qPochhammerInf_ne_zero hq1 fun p hp ↦ ?_
  have heq : outBase i * inBase j = q ^ (-(p : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    exact eq_inv_of_mul_eq_one_left hp
  exact separatesPoles_ne_zpow hq0 hsep i j (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg p)) heq

private lemma eventually_not_mem_and_windingNumber_eq {α : Type*} [TopologicalSpace α] {t₀ : α}
    {C : Cycle} {f : α → ℂ} (hf : ContinuousAt f t₀) (hmem : f t₀ ∉ Cycle.trace C)
    {w : ℂ} (hwind : Cycle.windingNumber (f t₀) C = w) :
    ∀ᶠ t in 𝓝 t₀, f t ∉ Cycle.trace C ∧ Cycle.windingNumber (f t) C = w := by
  have hopen : IsOpen (Cycle.trace C)ᶜ := (Cycle.isCompact_trace C).isClosed.isOpen_compl
  have hloc := (Cycle.isLocallyConstant_windingNumber C).eventually_eq ⟨f t₀, hmem⟩
  have hloc' : ∀ᶠ z in 𝓝 (f t₀), Cycle.windingNumber z C = w := by
    rw [← nhdsWithin_eq_nhds.mpr (hopen.mem_nhds hmem)]
    refine ((eventually_nhds_subtype_iff (Cycle.trace C)ᶜ ⟨f t₀, hmem⟩
      (fun z ↦ Cycle.windingNumber z C = Cycle.windingNumber (f t₀) C)).mp hloc).mono fun z hz ↦ ?_
    rw [hz, hwind]
  exact hf.eventually ((hopen.eventually_mem hmem).and hloc')

/-- Openness of `SeparatesPoles` under continuous perturbations of the parameter tuples when
`0 < ‖q‖ < 1` and all initial exterior parameters `outBase i` are nonzero. -/
theorem separatesPoles_eventually {m n : ℕ} {q : ℂ} {outBase : Fin m → ℂ}
    {inBase : Fin n → ℂ} {C : TauCeti.Contour.Cycle} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hsep : SeparatesPoles q outBase inBase C)
    (hout0 : ∀ i, outBase i ≠ 0)
    {α : Type*} [TopologicalSpace α] {t₀ : α}
    {outF : α → Fin m → ℂ} {inF : α → Fin n → ℂ}
    (houtF : ContinuousAt outF t₀) (hinF : ContinuousAt inF t₀)
    (hout_eq : outF t₀ = outBase) (hin_eq : inF t₀ = inBase) :
    ∀ᶠ t in 𝓝 t₀, SeparatesPoles q (outF t) (inF t) C := by
  obtain ⟨ρ, R_C, hρ, hRC, hρC, hCRC⟩ := exists_contour_annulus_bounds hsep.zero_not_mem
  have hqnorm1 : ‖‖q‖‖ < 1 := by simpa using hq1
  have hin_ev : ∀ j : Fin n, ∀ᶠ t in 𝓝 t₀, ∀ k : ℕ,
      inF t j * q ^ k ∉ Cycle.trace C ∧ Cycle.windingNumber (inF t j * q ^ k) C = 1 := by
    intro j
    have hcont_j : ContinuousAt (fun t ↦ inF t j) t₀ := (continuousAt_pi.mp hinF) j
    have h0 : Tendsto (fun t ↦ inF t j) (𝓝 t₀) (𝓝 (inBase j)) := by
      rw [← hin_eq]; exact hcont_j.tendsto
    have hpow : Tendsto (fun k : ℕ ↦ (‖inBase j‖ + 1) * ‖q‖ ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ‖inBase j‖ + 1)).mul
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqnorm1)
    obtain ⟨K₁, hK₁⟩ := (hpow.eventually (Iic_mem_nhds hρ)).exists_forall_of_atTop
    have hball_t : ∀ᶠ t in 𝓝 t₀, ‖inF t j - inBase j‖ < 1 := by
      filter_upwards [h0.eventually (ball_mem_nhds (inBase j) one_pos)] with t ht
      rwa [dist_eq_norm] at ht
    have hfin : ∀ᶠ t in 𝓝 t₀, ∀ k ∈ Finset.range K₁,
        inF t j * q ^ k ∉ Cycle.trace C ∧ Cycle.windingNumber (inF t j * q ^ k) C = 1 := by
      rw [Finset.eventually_all]
      refine fun k _ ↦
        eventually_not_mem_and_windingNumber_eq (hcont_j.mul continuousAt_const) ?_ ?_
      · simpa [hin_eq] using hsep.in_not_mem j k
      · simpa [hin_eq] using hsep.in_windingNumber j k
    refine (hball_t.and hfin).mono fun t ⟨ht_ball, ht_fin⟩ k ↦ ?_
    by_cases hk : k < K₁
    · exact ht_fin k (Finset.mem_range.mpr hk)
    · have hnorm_in : ‖inF t j‖ ≤ ‖inBase j‖ + 1 := by
        linarith [norm_le_insert' (inF t j) (inBase j)]
      have hmem_ball : inF t j * q ^ k ∈ closedBall (0 : ℂ) ρ := by
        rw [mem_closedBall, dist_zero_right, norm_mul, norm_pow]
        exact (mul_le_mul_of_nonneg_right hnorm_in (pow_nonneg (norm_nonneg q) k)).trans
          (hK₁ k (not_lt.mp hk))
      exact ⟨fun hmem ↦ hρC hmem_ball hmem,
        windingNumber_eq_one_of_closedBall_subset_compl hsep.windingNumber_zero hρ.le hρC hmem_ball⟩
  have hout_ev : ∀ i : Fin m, ∀ᶠ t in 𝓝 t₀, ∀ k : ℕ,
      (outF t i * q ^ k)⁻¹ ∉ Cycle.trace C ∧ Cycle.windingNumber (outF t i * q ^ k)⁻¹ C = 0 := by
    intro i
    have hcont_i : ContinuousAt (fun t ↦ outF t i) t₀ := (continuousAt_pi.mp houtF) i
    have h0 : Tendsto (fun t ↦ outF t i) (𝓝 t₀) (𝓝 (outBase i)) := by
      rw [← hout_eq]; exact hcont_i.tendsto
    have hpow : Tendsto (fun k : ℕ ↦ (‖outBase i‖ + 1) * ‖q‖ ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ‖outBase i‖ + 1)).mul
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqnorm1)
    obtain ⟨K₂, hK₂⟩ := (hpow.eventually (Iic_mem_nhds (inv_pos.mpr hRC))).exists_forall_of_atTop
    have hne_t : ∀ᶠ t in 𝓝 t₀, outF t i ≠ 0 := h0.eventually_ne (hout0 i)
    have hball_t : ∀ᶠ t in 𝓝 t₀, ‖outF t i - outBase i‖ < 1 := by
      filter_upwards [h0.eventually (ball_mem_nhds (outBase i) one_pos)] with t ht
      rwa [dist_eq_norm] at ht
    have hfin : ∀ᶠ t in 𝓝 t₀, ∀ k ∈ Finset.range K₂,
        (outF t i * q ^ k)⁻¹ ∉ Cycle.trace C ∧
          Cycle.windingNumber (outF t i * q ^ k)⁻¹ C = 0 := by
      rw [Finset.eventually_all]
      refine fun k _ ↦ eventually_not_mem_and_windingNumber_eq
        ((hcont_i.mul continuousAt_const).inv₀ (by
          change outF t₀ i * q ^ k ≠ 0
          rw [hout_eq]
          exact mul_ne_zero (hout0 i) (pow_ne_zero k hq0))) ?_ ?_
      · simpa [hout_eq] using hsep.out_not_mem i k
      · simpa [hout_eq] using hsep.out_windingNumber i k
    refine (hne_t.and (hball_t.and hfin)).mono fun t ⟨ht_ne, ht_ball, ht_fin⟩ k ↦ ?_
    by_cases hk : k < K₂
    · exact ht_fin k (Finset.mem_range.mpr hk)
    · have hnorm_out : ‖outF t i‖ ≤ ‖outBase i‖ + 1 := by
        linarith [norm_le_insert' (outF t i) (outBase i)]
      have hprod_pos : 0 < ‖outF t i * q ^ k‖ :=
        norm_pos_iff.mpr (mul_ne_zero ht_ne (pow_ne_zero k hq0))
      have hprod_le : ‖outF t i * q ^ k‖ ≤ R_C⁻¹ := by
        rw [norm_mul, norm_pow]
        exact (mul_le_mul_of_nonneg_right hnorm_out (pow_nonneg (norm_nonneg q) k)).trans
          (hK₂ k (not_lt.mp hk))
      have hinv_ge : R_C ≤ ‖(outF t i * q ^ k)⁻¹‖ := by
        rw [norm_inv]; exact (le_inv_comm₀ hprod_pos hRC).mp hprod_le
      exact windingNumber_eq_zero_of_le_norm hRC hCRC hinv_ge
  exact ((eventually_all.mpr hout_ev).and (eventually_all.mpr hin_ev)).mono fun t ⟨ho, hi⟩ ↦ by
    rw [separatesPoles_def]; exact ⟨hsep.zero_not_mem, hsep.windingNumber_zero, ho, hi⟩

/-! ### Annulus residue calculus for `gasperIntegrand` -/

private lemma continuousAt_qPochhammer_left {f : ℂ → ℂ} {z q : ℂ} (hf : ContinuousAt f z)
    (k : ℕ) : ContinuousAt (fun w ↦ qPochhammer (f w) q k) z := by
  induction k with
  | zero => simp only [qPochhammer_zero]; exact continuousAt_const
  | succ k ih =>
      simp only [qPochhammer_succ]
      exact ih.mul (continuousAt_const.sub (hf.mul_const _))

private lemma differentiable_qPochhammer_left (bj q : ℂ) (k : ℕ) :
    Differentiable ℂ (fun u ↦ qPochhammer (u * bj) q k) := by
  induction k with
  | zero => simp only [qPochhammer_zero]; exact differentiable_const 1
  | succ k ih =>
      simp only [qPochhammer_succ]
      exact ih.mul ((differentiable_const 1).sub ((differentiable_id.mul_const bj).mul_const _))

private noncomputable def gasperTerm (q : ℂ) (a b : Fin 3 → ℂ) (z : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I * z)⁻¹ * gasperIntegrand q a b z

private lemma gasperTerm_def (q : ℂ) (a b : Fin 3 → ℂ) (z : ℂ) :
    gasperTerm q a b z = (2 * Real.pi * Complex.I * z)⁻¹ *
      ((qPochhammerInf (z * q * (b 0)⁻¹) q * qPochhammerInf (q * z⁻¹ * (a 0)⁻¹) q *
          qTheta q (z * q * (a 0)⁻¹ * (b 1)⁻¹ * (b 2)⁻¹)) /
        (qPochhammerInf (z * a 1) q * qPochhammerInf (z * a 2) q *
          qPochhammerInf (b 1 * z⁻¹) q * qPochhammerInf (b 2 * z⁻¹) q)) := by
  rw [gasperTerm, gasperIntegrand_def]

private lemma two_pi_I_ne_zero : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

private lemma analyticAt_gasperTerm_parts {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a b : Fin 3 → ℂ} (ha0 : a 0 ≠ 0) (hb1 : b 1 ≠ 0) (hb2 : b 2 ≠ 0) {z : ℂ} (hz0 : z ≠ 0) :
    AnalyticAt ℂ (fun w ↦ (2 * Real.pi * Complex.I * w)⁻¹) z ∧
      AnalyticAt ℂ (fun w ↦
        qPochhammerInf (w * q * (b 0)⁻¹) q * qPochhammerInf (q * w⁻¹ * (a 0)⁻¹) q *
          qTheta q (w * q * (a 0)⁻¹ * (b 1)⁻¹ * (b 2)⁻¹)) z ∧
      AnalyticAt ℂ (fun w ↦
        qPochhammerInf (w * a 1) q * qPochhammerInf (w * a 2) q *
          qPochhammerInf (b 1 * w⁻¹) q * qPochhammerInf (b 2 * w⁻¹) q) z := by
  have hz_mem : ({0}ᶜ : Set ℂ) ∈ 𝓝 z := isOpen_compl_singleton.mem_nhds hz0
  have hPoch : ∀ {f : ℂ → ℂ}, AnalyticAt ℂ f z →
      AnalyticAt ℂ (fun w ↦ qPochhammerInf (f w) q) z := fun hf ↦
    ((differentiable_qPochhammerInf_left hq1).analyticAt _).comp hf
  have hid : AnalyticAt ℂ id z := analyticAt_id
  have hinv : AnalyticAt ℂ (fun w : ℂ ↦ w⁻¹) z := (differentiableOn_inv (𝕜 := ℂ)).analyticAt hz_mem
  have hpre : AnalyticAt ℂ (fun w ↦ (2 * Real.pi * Complex.I * w)⁻¹) z :=
    (differentiableOn_inv.comp (differentiableOn_const _ |>.mul differentiableOn_id)
      fun _ hw ↦ mul_ne_zero two_pi_I_ne_zero hw).analyticAt hz_mem
  have harg_ne : z * q * (a 0)⁻¹ * (b 1)⁻¹ * (b 2)⁻¹ ≠ 0 := by
    simp [mul_eq_zero, hz0, hq0, ha0, hb1, hb2]
  have hth_arg : AnalyticAt ℂ (fun w ↦ w * q * (a 0)⁻¹ * (b 1)⁻¹ * (b 2)⁻¹) z :=
    (((hid.mul (analyticAt_const (v := q))).mul (analyticAt_const (v := (a 0)⁻¹))).mul
      (analyticAt_const (v := (b 1)⁻¹))).mul (analyticAt_const (v := (b 2)⁻¹))
  have hnum : AnalyticAt ℂ (fun w ↦
      qPochhammerInf (w * q * (b 0)⁻¹) q * qPochhammerInf (q * w⁻¹ * (a 0)⁻¹) q *
        qTheta q (w * q * (a 0)⁻¹ * (b 1)⁻¹ * (b 2)⁻¹)) z :=
    ((hPoch ((hid.mul (analyticAt_const (v := q))).mul (analyticAt_const (v := (b 0)⁻¹)))).mul
      (hPoch (((analyticAt_const (v := q)).mul hinv).mul (analyticAt_const (v := (a 0)⁻¹))))).mul
      (AnalyticAt.comp (g := qTheta q) (f := fun w ↦ w * q * (a 0)⁻¹ * (b 1)⁻¹ * (b 2)⁻¹)
        ((differentiableOn_qTheta hq1).analyticAt (isOpen_compl_singleton.mem_nhds harg_ne))
        hth_arg)
  have hden : AnalyticAt ℂ (fun w ↦
      qPochhammerInf (w * a 1) q * qPochhammerInf (w * a 2) q *
        qPochhammerInf (b 1 * w⁻¹) q * qPochhammerInf (b 2 * w⁻¹) q) z :=
    (((hPoch (hid.mul (analyticAt_const (v := a 1)))).mul
      (hPoch (hid.mul (analyticAt_const (v := a 2))))).mul
      (hPoch ((analyticAt_const (v := b 1)).mul hinv))).mul
      (hPoch ((analyticAt_const (v := b 2)).mul hinv))
  exact ⟨hpre, hnum, hden⟩

private lemma meromorphicAt_gasperTerm {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {a b : Fin 3 → ℂ}
    (ha0 : a 0 ≠ 0) (hb1 : b 1 ≠ 0) (hb2 : b 2 ≠ 0) {z : ℂ} (hz0 : z ≠ 0) :
    MeromorphicAt (gasperTerm q a b) z := by
  obtain ⟨hpre, hnum, hden⟩ := analyticAt_gasperTerm_parts hq0 hq1 ha0 hb1 hb2 hz0
  have heq : gasperTerm q a b = fun w ↦ (2 * Real.pi * Complex.I * w)⁻¹ *
      ((qPochhammerInf (w * q * (b 0)⁻¹) q * qPochhammerInf (q * w⁻¹ * (a 0)⁻¹) q *
          qTheta q (w * q * (a 0)⁻¹ * (b 1)⁻¹ * (b 2)⁻¹)) /
        (qPochhammerInf (w * a 1) q * qPochhammerInf (w * a 2) q *
          qPochhammerInf (b 1 * w⁻¹) q * qPochhammerInf (b 2 * w⁻¹) q)) := by
    ext w; exact gasperTerm_def q a b w
  rw [heq]
  exact hpre.meromorphicAt.mul (hnum.meromorphicAt.div hden.meromorphicAt)

private lemma differentiableAt_gasperTerm {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {a b : Fin 3 → ℂ}
    (ha0 : a 0 ≠ 0) (hb1 : b 1 ≠ 0) (hb2 : b 2 ≠ 0) {z : ℂ} (hz0 : z ≠ 0)
    (ha1 : qPochhammerInf (z * a 1) q ≠ 0) (ha2 : qPochhammerInf (z * a 2) q ≠ 0)
    (hb1z : qPochhammerInf (b 1 * z⁻¹) q ≠ 0) (hb2z : qPochhammerInf (b 2 * z⁻¹) q ≠ 0) :
    DifferentiableAt ℂ (gasperTerm q a b) z := by
  obtain ⟨hpre, hnum, hden⟩ := analyticAt_gasperTerm_parts hq0 hq1 ha0 hb1 hb2 hz0
  have heq : gasperTerm q a b = fun w ↦ (2 * Real.pi * Complex.I * w)⁻¹ *
      ((qPochhammerInf (w * q * (b 0)⁻¹) q * qPochhammerInf (q * w⁻¹ * (a 0)⁻¹) q *
          qTheta q (w * q * (a 0)⁻¹ * (b 1)⁻¹ * (b 2)⁻¹)) /
        (qPochhammerInf (w * a 1) q * qPochhammerInf (w * a 2) q *
          qPochhammerInf (b 1 * w⁻¹) q * qPochhammerInf (b 2 * w⁻¹) q)) := by
    ext w; exact gasperTerm_def q a b w
  rw [heq]
  exact hpre.differentiableAt.mul
    (hnum.differentiableAt.div hden.differentiableAt (by simp [mul_eq_zero, ha1, ha2, hb1z, hb2z]))

private lemma qPochhammer_zpow_neg_ne_zero {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (k : ℕ) :
    qPochhammer (q ^ (-(k : ℤ))) q k ≠ 0 := by
  rw [qPochhammer_ne_zero_iff]
  intro m hm heq
  have hpow : q ^ (k - m) = 1 := by
    have hmul : q ^ (-(k : ℤ)) * q ^ m = q ^ ((m : ℤ) - (k : ℤ)) := by
      rw [← zpow_natCast q m, ← zpow_add₀ hq0]; ring_nf
    rw [heq] at hmul
    have hk : ((m : ℤ) - (k : ℤ)) = -((k - m : ℕ) : ℤ) := by omega
    have hsub : q ^ (-(k - m : ℕ) : ℤ) = 1 := by rw [← hk]; exact hmul.symm
    rwa [zpow_neg, zpow_natCast, inv_eq_one] at hsub
  have hnorm := congrArg norm hpow
  rw [norm_pow, norm_one] at hnorm
  have hlt : ‖q‖ ^ (k - m) < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  linarith

private lemma qPochhammerInf_zpow_ne_zero_of_ne_zpow {q x : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hx : ∀ m : ℤ, x ≠ q ^ m) (n : ℤ) :
    qPochhammerInf (x * q ^ n) q ≠ 0 := by
  refine qPochhammerInf_ne_zero hq1 fun m hm ↦ hx (-(n + m)) ?_
  rw [zpow_neg]
  refine eq_inv_of_mul_eq_one_left ?_
  calc x * q ^ (n + m) = x * q ^ n * q ^ m := by rw [zpow_add₀ hq0, zpow_natCast, mul_assoc]
    _ = 1 := hm

private lemma residue_gasperTerm_at_pole {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {a b : Fin 3 → ℂ}
    (ha0 : ∀ i, a i ≠ 0) (hb0 : ∀ i, b i ≠ 0) (hb12 : ∀ m : ℤ, b 1 * (b 2)⁻¹ ≠ q ^ m)
    (j : Fin 2) (k : ℕ)
    (ha1_ne : qPochhammerInf (![b 1, b 2] j * q ^ k * a 1) q ≠ 0)
    (ha2_ne : qPochhammerInf (![b 1, b 2] j * q ^ k * a 2) q ≠ 0) :
    2 * Real.pi * Complex.I * residue (gasperTerm q a b) (![b 1, b 2] j * q ^ k) =
      (qPochhammerInf (![b 1, b 2] j * q ^ k * q * (b 0)⁻¹) q *
          qPochhammerInf (q * (![b 1, b 2] j * q ^ k)⁻¹ * (a 0)⁻¹) q *
          qTheta q (![b 1, b 2] j * q ^ k * q * (a 0)⁻¹ * (b 1)⁻¹ * (b 2)⁻¹)) /
        (qPochhammerInf (![b 1, b 2] j * q ^ k * a 1) q *
          qPochhammerInf (![b 1, b 2] j * q ^ k * a 2) q *
          qPochhammer (q ^ (-(k : ℤ))) q k * qPochhammerInf q q *
          qPochhammerInf (![b 2, b 1] j * (![b 1, b 2] j)⁻¹ * q ^ (-(k : ℤ))) q) := by
  let bj : ℂ := ![b 1, b 2] j
  let bOth : ℂ := ![b 2, b 1] j
  let z₀ : ℂ := bj * q ^ k
  have hbj0 : bj ≠ 0 := by fin_cases j <;> exact hb0 _
  have hz₀0 : z₀ ≠ 0 := mul_ne_zero hbj0 (pow_ne_zero k hq0)
  have hb_ne_zpow : ∀ m : ℤ, bOth * bj⁻¹ ≠ q ^ m := fun m hm ↦ by
    fin_cases j
    · refine hb12 (-m) ?_
      rw [zpow_neg]
      calc b 1 * (b 2)⁻¹ = (b 2 * (b 1)⁻¹)⁻¹ := by field_simp [hb0 1, hb0 2]
        _ = (q ^ m)⁻¹ := congrArg Inv.inv hm
    · exact hb12 m hm
  let N : ℂ → ℂ := fun z ↦
    qPochhammerInf (z * q * (b 0)⁻¹) q * qPochhammerInf (q * z⁻¹ * (a 0)⁻¹) q *
      qTheta q (z * q * (a 0)⁻¹ * (b 1)⁻¹ * (b 2)⁻¹)
  let D : ℂ → ℂ := fun z ↦
    qPochhammerInf (z * a 1) q * qPochhammerInf (z * a 2) q *
      qPochhammer (bj * z⁻¹) q k * qPochhammerInf (bj * z⁻¹ * q ^ (k + 1)) q *
      qPochhammerInf (bOth * z⁻¹) q
  have hbjz₀ : bj * z₀⁻¹ = q ^ (-(k : ℤ)) := by
    dsimp [z₀]; rw [zpow_neg, zpow_natCast]; field_simp [hbj0, pow_ne_zero k hq0]
  have hbjz₀_q : bj * z₀⁻¹ * q ^ (k + 1) = q := by
    dsimp [z₀]; rw [pow_succ']; field_simp [hbj0, pow_ne_zero k hq0]
  have hbOthz₀ : bOth * z₀⁻¹ = bOth * bj⁻¹ * q ^ (-(k : ℤ)) := by
    dsimp [z₀]; rw [zpow_neg, zpow_natCast]; field_simp [hbj0, pow_ne_zero k hq0]
  have hD_ne : D z₀ ≠ 0 := by
    dsimp [D]
    rw [hbjz₀_q, hbjz₀, hbOthz₀]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha1_ne ha2_ne)
      (qPochhammer_zpow_neg_ne_zero hq0 hq1 k)) (qPochhammerInf_ne_zero_of_norm_lt_one hq1 hq1))
      (qPochhammerInf_zpow_ne_zero_of_ne_zpow hq0 hq1 hb_ne_zpow (-(k : ℤ)))
  have hN_cont : ContinuousAt N z₀ :=
    (analyticAt_gasperTerm_parts hq0 hq1 (ha0 0) (hb0 1) (hb0 2) hz₀0).2.1.continuousAt
  have hD_cont : ContinuousAt D z₀ := by
    have hPoch : ∀ {f : ℂ → ℂ}, ContinuousAt f z₀ →
        ContinuousAt (fun z ↦ qPochhammerInf (f z) q) z₀ := fun hf ↦
      (continuous_qPochhammerInf_left hq1).continuousAt.comp hf
    have hinv : ContinuousAt (fun z : ℂ ↦ z⁻¹) z₀ := continuousAt_inv₀ hz₀0
    exact ((((hPoch (continuousAt_id.mul_const _)).mul
      (hPoch (continuousAt_id.mul_const _))).mul
      (continuousAt_qPochhammer_left (hinv.const_mul _) k)).mul
      (hPoch ((hinv.const_mul _).mul_const _))).mul (hPoch (hinv.const_mul _))
  have hlim : Tendsto (fun z ↦ (z - z₀) * gasperTerm q a b z) (𝓝[≠] z₀)
      (𝓝 ((2 * Real.pi * Complex.I)⁻¹ * (N z₀ / D z₀))) := by
    refine ((tendsto_const_nhds.mul (hN_cont.tendsto.div hD_cont.tendsto hD_ne)).mono_left
      nhdsWithin_le_nhds).congr' ?_
    have hz_ne0 : ∀ᶠ z in 𝓝[≠] z₀, z ≠ 0 :=
      (isOpen_compl_singleton.eventually_mem hz₀0).filter_mono nhdsWithin_le_nhds
    have hD_ev : ∀ᶠ z in 𝓝[≠] z₀, D z ≠ 0 :=
      (hD_cont.eventually_ne hD_ne).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hz_ne0, hD_ev] with z hzne hz0 hDz
    have hfac : qPochhammerInf (bj * z⁻¹) q =
        ((z - z₀) * z⁻¹) * (qPochhammer (bj * z⁻¹) q k *
          qPochhammerInf (bj * z⁻¹ * q ^ (k + 1)) q) := by
      rw [qPochhammerInf_eq_qPochhammer_mul hq1 (bj * z⁻¹) k,
        qPochhammerInf_eq_mul_shift hq1 (bj * z⁻¹ * q ^ k)]
      have h1 : 1 - bj * z⁻¹ * q ^ k = (z - z₀) * z⁻¹ := by dsimp [z₀]; field_simp [hz0]
      have h2 : bj * z⁻¹ * q ^ k * q = bj * z⁻¹ * q ^ (k + 1) := by rw [pow_succ]; ring
      rw [h1, h2]; ring
    have hden_eq : qPochhammerInf (z * a 1) q * qPochhammerInf (z * a 2) q *
          qPochhammerInf (b 1 * z⁻¹) q * qPochhammerInf (b 2 * z⁻¹) q =
        ((z - z₀) * z⁻¹) * D z := by
      fin_cases j <;> (dsimp [bj, bOth, D] at hfac ⊢; rw [hfac]; ring)
    rw [gasperTerm_def]
    change (2 * Real.pi * Complex.I)⁻¹ * (N z / D z) =
      (z - z₀) * ((2 * Real.pi * Complex.I * z)⁻¹ *
        (N z / (qPochhammerInf (z * a 1) q * qPochhammerInf (z * a 2) q *
          qPochhammerInf (b 1 * z⁻¹) q * qPochhammerInf (b 2 * z⁻¹) q)))
    rw [hden_eq]
    field_simp [two_pi_I_ne_zero, hz0, hDz, sub_ne_zero.mpr hzne]
  have hres := TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (meromorphicAt_gasperTerm hq0 hq1 (ha0 0) (hb0 1) (hb0 2) hz₀0) hlim
  rw [hres, ← mul_assoc, mul_inv_cancel₀ two_pi_I_ne_zero, one_mul]
  dsimp [N, D, bj, bOth, z₀]
  rw [hbjz₀_q, hbjz₀, hbOthz₀]

private lemma cycle_sub_circle_residue_eq {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a b : Fin 3 → ℂ} (ha0 : ∀ i, a i ≠ 0) (hb0 : ∀ i, b i ≠ 0)
    (hb12 : ∀ m : ℤ, b 1 * (b 2)⁻¹ ≠ q ^ m)
    {C : Cycle} (hsep : SeparatesPoles q ![a 1, a 2] ![b 1, b 2] C)
    {r ρ R_C : ℝ} (hr0 : 0 < r) (hrρ : r < ρ) (hρC : closedBall (0 : ℂ) ρ ⊆ (Cycle.trace C)ᶜ)
    (hRC0 : 0 < R_C) (hCRC : Cycle.trace C ⊆ ball (0 : ℂ) R_C)
    (hr_avoid : ∀ j : Fin 2, ∀ k : ℕ, ‖![b 1, b 2] j * q ^ k‖ ≠ r)
    {K_in : ℕ} (hKin : ∀ j : Fin 2, ∀ k ≥ K_in, ‖![b 1, b 2] j * q ^ k‖ < r / 2) :
    contourIntegral C (gasperIntegrand q a b) -
        contourIntegral (circleCycle 0 r) (gasperIntegrand q a b) =
      ∑ p ∈ (Finset.univ ×ˢ Finset.range K_in).filter
          (fun p : Fin 2 × ℕ ↦ r < ‖![b 1, b 2] p.1 * q ^ p.2‖),
        2 * Real.pi * Complex.I *
          residue (gasperTerm q a b) (![b 1, b 2] p.1 * q ^ p.2) := by
  let R_big : ℝ := max R_C (ρ + 1) + 1
  have hR_big_gt_C : R_C < R_big := by dsimp [R_big]; linarith [le_max_left R_C (ρ + 1)]
  have hR_big_gt_ρ : ρ < R_big := by dsimp [R_big]; linarith [le_max_right R_C (ρ + 1)]
  let U : Set ℂ := ball (0 : ℂ) R_big \ closedBall 0 (r / 2)
  have hU_open : IsOpen U := isOpen_ball.sdiff isClosed_closedBall
  have hex_M : ∀ i : Fin 2, ∃ M : ℕ, ∀ m ≥ M, R_big ≤ ‖(![a 1, a 2] i * q ^ m)⁻¹‖ := fun i ↦ by
    have hai0 : ![a 1, a 2] i ≠ 0 := by fin_cases i <;> exact ha0 _
    have ht : Tendsto (fun m : ℕ ↦ ‖![a 1, a 2] i‖⁻¹ * (‖q‖⁻¹) ^ m) atTop atTop :=
      Tendsto.const_mul_atTop (inv_pos.mpr (norm_pos_iff.mpr hai0))
        (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ (norm_pos_iff.mpr hq0)).mpr hq1))
    obtain ⟨M, hM⟩ := (ht.eventually_ge_atTop R_big).exists_forall_of_atTop
    refine ⟨M, fun m hm ↦ ?_⟩
    rw [norm_inv, norm_mul, norm_pow, mul_inv, ← inv_pow]; exact hM m hm
  choose M_fn hM_fn using hex_M
  let M_out : ℕ := max (M_fn 0) (M_fn 1)
  have hM_out : ∀ i : Fin 2, ∀ m ≥ M_out, R_big ≤ ‖(![a 1, a 2] i * q ^ m)⁻¹‖ := fun i m hm ↦ by
    fin_cases i
    · exact hM_fn 0 m ((le_max_left _ _).trans hm)
    · exact hM_fn 1 m ((le_max_right _ _).trans hm)
  let inPole : Fin 2 × ℕ → ℂ := fun p ↦ ![b 1, b 2] p.1 * q ^ p.2
  let outPole : Fin 2 × ℕ → ℂ := fun p ↦ (![a 1, a 2] p.1 * q ^ p.2)⁻¹
  let S_in : Finset ℂ := (Finset.univ ×ˢ Finset.range K_in).image inPole
  let S_out : Finset ℂ := (Finset.univ ×ˢ Finset.range M_out).image outPole
  let S : Finset ℂ := S_in ∪ S_out
  let D : Cycle := C - circleCycle 0 r
  have hD_eq : D = C + -circleCycle 0 r := sub_eq_add_neg C _
  have hC_in : Cycle.IsIn C U := by
    rw [Cycle.isIn_iff]
    exact fun z hz ↦ ⟨ball_subset_ball hR_big_gt_C.le (hCRC hz),
      fun hcb ↦ hρC (closedBall_subset_closedBall (by linarith) hcb) hz⟩
  have hcirc_in : Cycle.IsIn (circleCycle 0 r) U := by
    rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos hr0]
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨by rw [mem_ball, dist_zero_right, hz]; exact hrρ.trans hR_big_gt_ρ,
      by rw [mem_closedBall, dist_zero_right, hz, not_le]; linarith⟩
  have hD_in : Cycle.IsIn D U := hD_eq ▸ Cycle.IsIn.add hC_in (Cycle.isIn_neg_iff.mpr hcirc_in)
  have hD_null : Cycle.IsNullHomologous D U := by
    rw [Cycle.isNullHomologous_iff]
    intro z hz
    rw [map_sub]
    by_cases hcb : z ∈ closedBall (0 : ℂ) (r / 2)
    · have hz_r : dist z 0 < r := by rw [mem_closedBall] at hcb; linarith
      rw [windingNumber_eq_one_of_closedBall_subset_compl hsep.windingNumber_zero (by linarith) hρC
        (closedBall_subset_closedBall (by linarith) hcb),
        Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hz_r, sub_self]
    · have hz_out : R_big ≤ ‖z‖ := by
        by_contra hlt; rw [not_le] at hlt
        exact hz ⟨by simpa [mem_ball, dist_zero_right] using hlt, hcb⟩
      have hC0 := (windingNumber_eq_zero_of_le_norm hRC0 hCRC (hR_big_gt_C.le.trans hz_out)).2
      have hcirc0 := Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hr0.le
        (by rw [dist_zero_right]; linarith)
      rw [hC0, hcirc0, sub_zero]
  have hout_outside_ρ : ∀ (i : Fin 2) (m : ℕ), outPole (i, m) ∉ closedBall (0 : ℂ) ρ := by
    intro i m hmem
    have h1 := windingNumber_eq_one_of_closedBall_subset_compl
      hsep.windingNumber_zero (by linarith) hρC hmem
    have h0 := hsep.out_windingNumber i m
    change Cycle.windingNumber (outPole (i, m)) C = 0 at h0
    rw [h0] at h1
    exact zero_ne_one h1
  have hS_off : ∀ s ∈ S, s ∉ Cycle.trace D := by
    intro s hs hmem
    have hsub : Cycle.trace D ⊆ Cycle.trace C ∪ Cycle.trace (circleCycle 0 r) :=
      hD_eq ▸ (Cycle.trace_add_subset C (-circleCycle 0 r)).trans (by rw [Cycle.trace_neg])
    rcases Finset.mem_union.mp hs with hs_in | hs_out
    · obtain ⟨⟨j, k⟩, _, rfl⟩ := Finset.mem_image.mp hs_in
      rcases hsub hmem with hC | hcirc
      · exact hsep.in_not_mem j k hC
      · rw [Cycle.trace_circleCycle, abs_of_pos hr0, mem_sphere_zero_iff_norm] at hcirc
        exact hr_avoid j k hcirc
    · obtain ⟨⟨i, m⟩, _, rfl⟩ := Finset.mem_image.mp hs_out
      rcases hsub hmem with hC | hcirc
      · exact hsep.out_not_mem i m hC
      · rw [Cycle.trace_circleCycle, abs_of_pos hr0, mem_sphere_zero_iff_norm] at hcirc
        exact hout_outside_ρ i m (by rw [mem_closedBall, dist_zero_right, hcirc]; exact hrρ.le)
  have hf_diff : DifferentiableOn ℂ (gasperTerm q a b) (U \ (↑S : Set ℂ)) := by
    intro z ⟨hzU, hzS⟩
    have hz0 : z ≠ 0 := fun h0 ↦ hzU.2 (by simpa [h0, mem_closedBall] using (half_pos hr0).le)
    have hnorm_gt : r / 2 < ‖z‖ := by
      have hnot := hzU.2; rwa [mem_closedBall, dist_zero_right, not_le] at hnot
    have hnorm_lt : ‖z‖ < R_big := by simpa [mem_ball, dist_zero_right] using hzU.1
    have hout_ne : ∀ i : Fin 2, qPochhammerInf (z * ![a 1, a 2] i) q ≠ 0 := fun i ↦
      qPochhammerInf_ne_zero hq1 fun m hm ↦ by
        have hz_eq : z = outPole (i, m) :=
          eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hm)
        by_cases hm_lt : m < M_out
        · exact hzS (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(i, m), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hm_lt⟩,
              hz_eq.symm⟩)))
        · have hle : R_big ≤ ‖z‖ := by rw [hz_eq]; exact hM_out i m (not_lt.mp hm_lt)
          linarith
    have hin_ne : ∀ j : Fin 2, qPochhammerInf (![b 1, b 2] j * z⁻¹) q ≠ 0 := fun j ↦
      qPochhammerInf_ne_zero hq1 fun k hk ↦ by
        have hz_eq : z = inPole (j, k) := by
          dsimp [inPole]
          calc z = ![b 1, b 2] j * z⁻¹ * q ^ k * z := by rw [hk, one_mul]
            _ = ![b 1, b 2] j * q ^ k := by field_simp [hz0]
        by_cases hk_lt : k < K_in
        · exact hzS (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨(j, k), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hk_lt⟩,
              hz_eq.symm⟩)))
        · have hlt : ‖z‖ < r / 2 := by rw [hz_eq]; exact hKin j k (not_lt.mp hk_lt)
          linarith
    exact (differentiableAt_gasperTerm hq0 hq1 (ha0 0) (hb0 1) (hb0 2) hz0
      (hout_ne 0) (hout_ne 1) (hin_ne 0) (hin_ne 1)).differentiableWithinAt
  have hf_mero : ∀ s ∈ S, s ∈ U → MeromorphicAt (gasperTerm q a b) s := fun s _ hsU ↦
    meromorphicAt_gasperTerm hq0 hq1 (ha0 0) (hb0 1) (hb0 2)
      (fun h0 ↦ hsU.2 (by simpa [h0, mem_closedBall] using (half_pos hr0).le))
  have hres_thm := Cycle.classicalResidueTheorem_nullHomologous hU_open hf_diff hf_mero
    hD_in hS_off hD_null
  have hdisj : Disjoint S_in S_out := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    obtain ⟨⟨j, k⟩, _, rfl⟩ := Finset.mem_image.mp hs1
    obtain ⟨⟨i, m⟩, _, heq⟩ := Finset.mem_image.mp hs2
    have h1 := hsep.in_windingNumber j k
    have h0 := hsep.out_windingNumber i m
    change Cycle.windingNumber (outPole (i, m)) C = 0 at h0
    change Cycle.windingNumber (inPole (j, k)) C = 1 at h1
    rw [← heq, h0] at h1
    exact zero_ne_one h1
  have hout_sum : ∑ s ∈ S_out, Cycle.windingNumber s D * residue (gasperTerm q a b) s = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    obtain ⟨⟨i, m⟩, _, rfl⟩ := Finset.mem_image.mp hs
    have hC0 := hsep.out_windingNumber i m
    change Cycle.windingNumber (outPole (i, m)) C = 0 at hC0
    have hlt_r : r < dist (outPole (i, m)) 0 := by
      have hnot := hout_outside_ρ i m
      rw [mem_closedBall, not_le] at hnot
      exact hrρ.trans hnot
    have hD0 : Cycle.windingNumber (outPole (i, m)) D = 0 := by
      dsimp [D]
      rw [map_sub, hC0, Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hr0.le hlt_r, sub_zero]
    rw [hD0, zero_mul]
  have hinPole_inj : ∀ p₁ ∈ Finset.univ ×ˢ Finset.range K_in,
      ∀ p₂ ∈ Finset.univ ×ˢ Finset.range K_in, inPole p₁ = inPole p₂ → p₁ = p₂ := by
    rintro ⟨j₁, k₁⟩ _ ⟨j₂, k₂⟩ _ heq
    dsimp [inPole] at heq
    rcases eq_or_ne j₁ j₂ with rfl | hj
    · have hbj : ![b 1, b 2] j₁ ≠ 0 := by fin_cases j₁ <;> exact hb0 _
      have hnorm : ‖q‖ ^ k₁ = ‖q‖ ^ k₂ := by
        simpa [norm_pow] using congrArg norm (mul_left_cancel₀ hbj heq)
      have hk_eq : k₁ = k₂ := by
        rcases lt_trichotomy k₁ k₂ with hlt | rfl | hlt
        · exfalso; linarith [pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr hq0) hq1 hlt]
        · rfl
        · exfalso; linarith [pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr hq0) hq1 hlt]
      subst hk_eq; rfl
    · exfalso
      fin_cases j₁ <;> fin_cases j₂
      · exact absurd rfl hj
      · refine hb12 ((k₂ : ℤ) - (k₁ : ℤ)) ?_
        rw [zpow_sub₀ hq0, zpow_natCast, zpow_natCast]
        have heq' : b 1 * q ^ k₁ = b 2 * q ^ k₂ := heq
        calc b 1 * (b 2)⁻¹ = (b 1 * q ^ k₁) * (b 2 * q ^ k₁)⁻¹ := by
              field_simp [hb0 2, pow_ne_zero k₁ hq0]
          _ = (b 2 * q ^ k₂) * (b 2 * q ^ k₁)⁻¹ := by rw [heq']
          _ = q ^ k₂ / q ^ k₁ := by field_simp [hb0 2, pow_ne_zero k₁ hq0]
      · refine hb12 ((k₁ : ℤ) - (k₂ : ℤ)) ?_
        rw [zpow_sub₀ hq0, zpow_natCast, zpow_natCast]
        have heq' : b 2 * q ^ k₁ = b 1 * q ^ k₂ := heq
        calc b 1 * (b 2)⁻¹ = (b 1 * q ^ k₂) * (b 2 * q ^ k₂)⁻¹ := by
              field_simp [hb0 2, pow_ne_zero k₂ hq0]
          _ = (b 2 * q ^ k₁) * (b 2 * q ^ k₂)⁻¹ := by rw [heq']
          _ = q ^ k₁ / q ^ k₂ := by field_simp [hb0 2, pow_ne_zero k₂ hq0]
      · exact absurd rfl hj
  have hsum_in : (∑ s ∈ S_in, Cycle.windingNumber s D * residue (gasperTerm q a b) s) =
      ∑ p ∈ (Finset.univ ×ˢ Finset.range K_in).filter
          (fun p : Fin 2 × ℕ ↦ r < ‖inPole p‖),
        residue (gasperTerm q a b) (inPole p) := by
    rw [Finset.sum_image hinPole_inj, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hC1 : Cycle.windingNumber (inPole p) C = 1 := hsep.in_windingNumber p.1 p.2
    split_ifs with hgt
    · have hD1 : Cycle.windingNumber (inPole p) D = 1 := by
        dsimp [D]
        rw [map_sub, hC1, Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hr0.le
          (by simpa [dist_zero_right] using hgt), sub_zero]
      rw [hD1, one_mul]
    · have hlt_r : ‖inPole p‖ < r := lt_of_le_of_ne (not_lt.mp hgt) (hr_avoid p.1 p.2)
      have hD0 : Cycle.windingNumber (inPole p) D = 0 := by
        dsimp [D]
        rw [map_sub, hC1, Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
          (by simpa [dist_zero_right] using hlt_r), sub_self]
      rw [hD0, zero_mul]
  rw [contourIntegral_def, contourIntegral_def]
  change Cycle.integral (gasperTerm q a b) C -
      Cycle.integral (gasperTerm q a b) (circleCycle 0 r) = _
  rw [← map_sub (Cycle.integral (gasperTerm q a b)), hres_thm,
    Finset.sum_union hdisj, hout_sum, add_zero, hsum_in, Finset.mul_sum]

/-! ### Analytic continuation in `(a 1, a 2)` under distinct interior pole towers -/

private noncomputable def gasperP (q u₁ u₂ b₁ b₂ : ℂ) : ℂ :=
  qPochhammerInf (u₁ * b₁) q * qPochhammerInf (u₂ * b₁) q *
    qPochhammerInf (u₁ * b₂) q * qPochhammerInf (u₂ * b₂) q

private noncomputable def resPoly (q a₀ b₁ b₂ : ℂ) (j : Fin 2) (k : ℕ) (u₁ u₂ : ℂ) : ℂ :=
  let bj := ![b₁, b₂] j
  let bOth := ![b₂, b₁] j
  let z₀ := bj * q ^ k
  (qPochhammer (u₁ * bj) q k * qPochhammer (u₂ * bj) q k *
      qPochhammerInf (u₁ * bOth) q * qPochhammerInf (u₂ * bOth) q *
      qPochhammerInf (z₀ * a₀ * u₁ * u₂ * b₁ * b₂) q *
      qPochhammerInf (q * z₀⁻¹ * a₀⁻¹) q *
      qTheta q (z₀ * q * a₀⁻¹ * b₁⁻¹ * b₂⁻¹)) /
    (qPochhammer (q ^ (-(k : ℤ))) q k * qPochhammerInf q q *
      qPochhammerInf (bOth * bj⁻¹ * q ^ (-(k : ℤ))) q)

private noncomputable def rhsPoly (q a₀ b₁ b₂ u₁ u₂ : ℂ) : ℂ :=
  (qPochhammerInf (u₁ * u₂ * b₁ * b₂) q * qPochhammerInf (a₀ * u₂ * b₁ * b₂) q *
      qPochhammerInf (a₀ * u₁ * b₁ * b₂) q *
      qPochhammerInf (q * a₀⁻¹ * b₁⁻¹) q * qPochhammerInf (q * a₀⁻¹ * b₂⁻¹) q) /
    qPochhammerInf q q

private lemma gasperP_swap (q u₁ u₂ b₁ b₂ : ℂ) :
    gasperP q u₂ u₁ b₁ b₂ = gasperP q u₁ u₂ b₁ b₂ := by
  dsimp [gasperP]; ring

private lemma resPoly_swap (q a₀ b₁ b₂ : ℂ) (j : Fin 2) (k : ℕ) (u₁ u₂ : ℂ) :
    resPoly q a₀ b₁ b₂ j k u₂ u₁ = resPoly q a₀ b₁ b₂ j k u₁ u₂ := by
  dsimp only [resPoly]
  rw [mul_comm (qPochhammer (u₂ * ![b₁, b₂] j) q k) (qPochhammer (u₁ * ![b₁, b₂] j) q k),
    show (qPochhammer (u₁ * ![b₁, b₂] j) q k * qPochhammer (u₂ * ![b₁, b₂] j) q k *
        qPochhammerInf (u₂ * ![b₂, b₁] j) q * qPochhammerInf (u₁ * ![b₂, b₁] j) q) =
      (qPochhammer (u₁ * ![b₁, b₂] j) q k * qPochhammer (u₂ * ![b₁, b₂] j) q k *
        qPochhammerInf (u₁ * ![b₂, b₁] j) q * qPochhammerInf (u₂ * ![b₂, b₁] j) q) by ring,
    show ![b₁, b₂] j * q ^ k * a₀ * u₂ * u₁ * b₁ * b₂ =
      ![b₁, b₂] j * q ^ k * a₀ * u₁ * u₂ * b₁ * b₂ by ring]

private lemma rhsPoly_swap (q a₀ b₁ b₂ u₁ u₂ : ℂ) :
    rhsPoly q a₀ b₁ b₂ u₂ u₁ = rhsPoly q a₀ b₁ b₂ u₁ u₂ := by
  dsimp only [rhsPoly]
  rw [show u₂ * u₁ * b₁ * b₂ = u₁ * u₂ * b₁ * b₂ by ring,
    show qPochhammerInf (u₁ * u₂ * b₁ * b₂) q * qPochhammerInf (a₀ * u₁ * b₁ * b₂) q *
        qPochhammerInf (a₀ * u₂ * b₁ * b₂) q =
      qPochhammerInf (u₁ * u₂ * b₁ * b₂) q * qPochhammerInf (a₀ * u₂ * b₁ * b₂) q *
        qPochhammerInf (a₀ * u₁ * b₁ * b₂) q by ring]

private lemma analyticOnNhd_gasperP_left {q u₂ b₁ b₂ : ℂ} (hq1 : ‖q‖ < 1) :
    AnalyticOnNhd ℂ (fun u₁ ↦ gasperP q u₁ u₂ b₁ b₂) univ := by
  have hd := differentiable_qPochhammerInf_left hq1
  refine DifferentiableOn.analyticOnNhd (Differentiable.differentiableOn ?_) isOpen_univ
  exact (((hd.comp (differentiable_id.mul_const b₁)).mul (differentiable_const _)).mul
    (hd.comp (differentiable_id.mul_const b₂))).mul (differentiable_const _)

private lemma analyticOnNhd_gasperP_right {q u₁ b₁ b₂ : ℂ} (hq1 : ‖q‖ < 1) :
    AnalyticOnNhd ℂ (fun u₂ ↦ gasperP q u₁ u₂ b₁ b₂) univ := by
  simpa [gasperP_swap] using analyticOnNhd_gasperP_left (u₂ := u₁) (b₁ := b₁) (b₂ := b₂) hq1

private lemma analyticOnNhd_resPoly_left {q a₀ b₁ b₂ u₂ : ℂ} (hq1 : ‖q‖ < 1)
    (j : Fin 2) (k : ℕ) :
    AnalyticOnNhd ℂ (fun u₁ ↦ resPoly q a₀ b₁ b₂ j k u₁ u₂) univ := by
  have hd := differentiable_qPochhammerInf_left hq1
  let bj := ![b₁, b₂] j
  let bOth := ![b₂, b₁] j
  let z₀ := bj * q ^ k
  have hfin := differentiable_qPochhammer_left bj q k
  have hlast : Differentiable ℂ (fun u₁ ↦ qPochhammerInf (z₀ * a₀ * u₁ * u₂ * b₁ * b₂) q) :=
    hd.comp ((((differentiable_id.const_mul (z₀ * a₀)).mul_const u₂).mul_const b₁).mul_const b₂)
  have hnum : Differentiable ℂ (fun u₁ ↦
      qPochhammer (u₁ * bj) q k * qPochhammer (u₂ * bj) q k *
        qPochhammerInf (u₁ * bOth) q * qPochhammerInf (u₂ * bOth) q *
        qPochhammerInf (z₀ * a₀ * u₁ * u₂ * b₁ * b₂) q *
        qPochhammerInf (q * z₀⁻¹ * a₀⁻¹) q *
        qTheta q (z₀ * q * a₀⁻¹ * b₁⁻¹ * b₂⁻¹)) :=
    (((((hfin.mul_const _).mul (hd.comp (differentiable_id.mul_const bOth))).mul_const _).mul
      hlast).mul_const _).mul_const _
  exact (hnum.div_const _).differentiableOn.analyticOnNhd isOpen_univ

private lemma analyticOnNhd_resPoly_right {q a₀ b₁ b₂ u₁ : ℂ} (hq1 : ‖q‖ < 1)
    (j : Fin 2) (k : ℕ) :
    AnalyticOnNhd ℂ (fun u₂ ↦ resPoly q a₀ b₁ b₂ j k u₁ u₂) univ := by
  simpa [resPoly_swap] using analyticOnNhd_resPoly_left (a₀ := a₀) (b₁ := b₁) (b₂ := b₂)
    (u₂ := u₁) hq1 j k

private lemma analyticOnNhd_rhsPoly_left {q a₀ b₁ b₂ u₂ : ℂ} (hq1 : ‖q‖ < 1) :
    AnalyticOnNhd ℂ (fun u₁ ↦ rhsPoly q a₀ b₁ b₂ u₁ u₂) univ := by
  have hd := differentiable_qPochhammerInf_left hq1
  have hnum : Differentiable ℂ (fun u₁ ↦
      qPochhammerInf (u₁ * u₂ * b₁ * b₂) q * qPochhammerInf (a₀ * u₂ * b₁ * b₂) q *
        qPochhammerInf (a₀ * u₁ * b₁ * b₂) q *
        qPochhammerInf (q * a₀⁻¹ * b₁⁻¹) q * qPochhammerInf (q * a₀⁻¹ * b₂⁻¹) q) :=
    ((((hd.comp (((differentiable_id.mul_const u₂).mul_const b₁).mul_const b₂)).mul_const _).mul
      (hd.comp (((differentiable_id.const_mul a₀).mul_const b₁).mul_const b₂))).mul_const
      _).mul_const _
  exact (hnum.div_const _).differentiableOn.analyticOnNhd isOpen_univ

private lemma analyticOnNhd_rhsPoly_right {q a₀ b₁ b₂ u₁ : ℂ} (hq1 : ‖q‖ < 1) :
    AnalyticOnNhd ℂ (fun u₂ ↦ rhsPoly q a₀ b₁ b₂ u₁ u₂) univ := by
  simpa [rhsPoly_swap] using analyticOnNhd_rhsPoly_left (a₀ := a₀) (b₁ := b₁) (b₂ := b₂)
    (u₂ := u₁) hq1

private lemma gasperP_mul_residue_eq_resPoly {q a₀ b₁ b₂ u₁ u₂ : ℂ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha₀ : a₀ ≠ 0) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hb12 : ∀ m : ℤ, b₁ * b₂⁻¹ ≠ q ^ m)
    (j : Fin 2) (k : ℕ)
    (hu₁_ne : qPochhammerInf (![b₁, b₂] j * q ^ k * u₁) q ≠ 0)
    (hu₂_ne : qPochhammerInf (![b₁, b₂] j * q ^ k * u₂) q ≠ 0) :
    gasperP q u₁ u₂ b₁ b₂ * (2 * Real.pi * Complex.I *
      residue (gasperTerm q ![a₀, u₁, u₂] ![q / (a₀ * u₁ * u₂ * b₁ * b₂), b₁, b₂])
        (![b₁, b₂] j * q ^ k)) =
      resPoly q a₀ b₁ b₂ j k u₁ u₂ := by
  have ha0' : ∀ i : Fin 3, ![a₀, u₁, u₂] i ≠ 0 := fun i ↦ by fin_cases i <;> assumption
  have hb0' : ∀ i : Fin 3, ![q / (a₀ * u₁ * u₂ * b₁ * b₂), b₁, b₂] i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact div_ne_zero hq0 (by simp [mul_eq_zero, ha₀, hu₁, hu₂, hb₁, hb₂])
    · exact hb₁
    · exact hb₂
  have hres := residue_gasperTerm_at_pole hq0 hq1 ha0' hb0' hb12 j k hu₁_ne hu₂_ne
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
  rw [hres]
  let bj : ℂ := ![b₁, b₂] j
  let bOth : ℂ := ![b₂, b₁] j
  let z₀ : ℂ := bj * q ^ k
  have hsplit1 : qPochhammerInf (u₁ * bj) q =
      qPochhammer (u₁ * bj) q k * qPochhammerInf (z₀ * u₁) q := by
    rw [qPochhammerInf_eq_qPochhammer_mul hq1 (u₁ * bj) k,
      show u₁ * bj * q ^ k = z₀ * u₁ by dsimp [z₀]; ring]
  have hsplit2 : qPochhammerInf (u₂ * bj) q =
      qPochhammer (u₂ * bj) q k * qPochhammerInf (z₀ * u₂) q := by
    rw [qPochhammerInf_eq_qPochhammer_mul hq1 (u₂ * bj) k,
      show u₂ * bj * q ^ k = z₀ * u₂ by dsimp [z₀]; ring]
  have hP_eq : gasperP q u₁ u₂ b₁ b₂ =
      (qPochhammer (u₁ * bj) q k * qPochhammer (u₂ * bj) q k *
        qPochhammerInf (u₁ * bOth) q * qPochhammerInf (u₂ * bOth) q) *
      (qPochhammerInf (z₀ * u₁) q * qPochhammerInf (z₀ * u₂) q) := by
    fin_cases j <;> (dsimp [gasperP, bj, bOth] at hsplit1 hsplit2 ⊢; rw [hsplit1, hsplit2]; ring)
  have hb0_inv : z₀ * q * (q / (a₀ * u₁ * u₂ * b₁ * b₂))⁻¹ = z₀ * a₀ * u₁ * u₂ * b₁ * b₂ := by
    field_simp [hq0]
  rw [hP_eq, hb0_inv]
  set P₀ := qPochhammer (u₁ * bj) q k * qPochhammer (u₂ * bj) q k *
    qPochhammerInf (u₁ * bOth) q * qPochhammerInf (u₂ * bOth) q
  set A₁₂ := qPochhammerInf (z₀ * u₁) q * qPochhammerInf (z₀ * u₂) q
  set N₁ := qPochhammerInf (z₀ * a₀ * u₁ * u₂ * b₁ * b₂) q *
    qPochhammerInf (q * z₀⁻¹ * a₀⁻¹) q * qTheta q (z₀ * q * a₀⁻¹ * b₁⁻¹ * b₂⁻¹)
  set D₁ := qPochhammer (q ^ (-(k : ℤ))) q k * qPochhammerInf q q *
    qPochhammerInf (bOth * bj⁻¹ * q ^ (-(k : ℤ))) q
  have h12 : A₁₂ ≠ 0 := mul_ne_zero hu₁_ne hu₂_ne
  have hL : (P₀ * A₁₂) * (N₁ / (qPochhammerInf (z₀ * u₁) q * qPochhammerInf (z₀ * u₂) q *
      qPochhammer (q ^ (-(k : ℤ))) q k * qPochhammerInf q q *
      qPochhammerInf (bOth * bj⁻¹ * q ^ (-(k : ℤ))) q)) = (P₀ * N₁ * A₁₂) / (D₁ * A₁₂) := by
    dsimp only [A₁₂, D₁]; ring
  have hR : resPoly q a₀ b₁ b₂ j k u₁ u₂ = (P₀ * N₁) / D₁ := by
    dsimp only [resPoly, P₀, N₁, D₁]; ring
  change (P₀ * A₁₂) * _ = _
  rw [hL, hR]
  exact mul_div_mul_right _ _ h12

private lemma gasperP_mul_gasperRHS_eq_rhsPoly {q a₀ b₁ b₂ u₁ u₂ : ℂ}
    (hq0 : q ≠ 0) (ha₀ : a₀ ≠ 0) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (hP : gasperP q u₁ u₂ b₁ b₂ ≠ 0) :
    gasperP q u₁ u₂ b₁ b₂ *
        gasperRHS q ![a₀, u₁, u₂] ![q / (a₀ * u₁ * u₂ * b₁ * b₂), b₁, b₂] =
      rhsPoly q a₀ b₁ b₂ u₁ u₂ := by
  rw [gasperRHS_def]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h00 : q * a₀⁻¹ * (q / (a₀ * u₁ * u₂ * b₁ * b₂))⁻¹ = u₁ * u₂ * b₁ * b₂ := by
    field_simp [hq0, ha₀]
  have h10 : q * u₁⁻¹ * (q / (a₀ * u₁ * u₂ * b₁ * b₂))⁻¹ = a₀ * u₂ * b₁ * b₂ := by
    field_simp [hq0, hu₁]
  have h20 : q * u₂⁻¹ * (q / (a₀ * u₁ * u₂ * b₁ * b₂))⁻¹ = a₀ * u₁ * b₁ * b₂ := by
    field_simp [hq0, hu₂]
  rw [h00, h10, h20]
  dsimp only [rhsPoly]
  set P := gasperP q u₁ u₂ b₁ b₂
  set Q := qPochhammerInf q q
  set N := qPochhammerInf (u₁ * u₂ * b₁ * b₂) q * qPochhammerInf (a₀ * u₂ * b₁ * b₂) q *
    qPochhammerInf (a₀ * u₁ * b₁ * b₂) q * qPochhammerInf (q * a₀⁻¹ * b₁⁻¹) q *
    qPochhammerInf (q * a₀⁻¹ * b₂⁻¹) q
  have hden_eq : Q * qPochhammerInf (u₁ * b₁) q * qPochhammerInf (u₂ * b₁) q *
      qPochhammerInf (u₁ * b₂) q * qPochhammerInf (u₂ * b₂) q = Q * P := by
    dsimp only [P, gasperP]; ring
  rw [hden_eq, show P * (N / (Q * P)) = (N * P) / (Q * P) by ring]
  exact mul_div_mul_right N Q hP

private lemma gasperIntegrand_swap_u (q a₀ b₁ b₂ u₁ u₂ z : ℂ) :
    gasperIntegrand q ![a₀, u₂, u₁] ![q / (a₀ * u₂ * u₁ * b₁ * b₂), b₁, b₂] z =
      gasperIntegrand q ![a₀, u₁, u₂] ![q / (a₀ * u₁ * u₂ * b₁ * b₂), b₁, b₂] z := by
  rw [gasperIntegrand_def, gasperIntegrand_def]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [show a₀ * u₂ * u₁ * b₁ * b₂ = a₀ * u₁ * u₂ * b₁ * b₂ by ring,
    mul_comm (qPochhammerInf (z * u₂) q) (qPochhammerInf (z * u₁) q)]

private lemma analyticOnNhd_circle_gasper_left {q a₀ b₁ b₂ u₂ : ℂ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha₀ : a₀ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    {r : ℝ} (hr0 : 0 < r) (hr_avoid : ∀ j : Fin 2, ∀ k : ℕ, ‖![b₁, b₂] j * q ^ k‖ ≠ r)
    (hu₂ : u₂ ∈ ball (0 : ℂ) r⁻¹ \ {0}) :
    AnalyticOnNhd ℂ (fun u₁ ↦ contourIntegral (circleCycle 0 r)
        (gasperIntegrand q ![a₀, u₁, u₂] ![q / (a₀ * u₁ * u₂ * b₁ * b₂), b₁, b₂]))
      (ball (0 : ℂ) r⁻¹ \ {0}) := by
  let Ω : Set ℂ := ball (0 : ℂ) r⁻¹ \ {0}
  have hΩ : IsOpen Ω := isOpen_ball.sdiff isClosed_singleton
  have hz0 : (0 : ℂ) ∉ Cycle.trace (circleCycle 0 r) := by
    rw [Cycle.trace_circleCycle, abs_of_pos hr0, mem_sphere_zero_iff_norm]
    simpa using hr0.ne
  have htrace_norm : ∀ z ∈ Cycle.trace (circleCycle 0 r), ‖z‖ = r := fun z hz ↦ by
    rwa [Cycle.trace_circleCycle, abs_of_pos hr0, mem_sphere_zero_iff_norm] at hz
  have htrace_ne : ∀ z ∈ Cycle.trace (circleCycle 0 r), z ≠ 0 :=
    fun z hz h0 ↦ hz0 (h0 ▸ hz)
  have hu₂_ne : u₂ ≠ 0 := fun h0 ↦ hu₂.2 (mem_singleton_iff.mpr h0)
  have hu₂_lt : ‖u₂‖ < r⁻¹ := by simpa [mem_ball, dist_zero_right] using hu₂.1
  have hden_ne : ∀ u₁ ∈ Ω, ∀ z ∈ Cycle.trace (circleCycle 0 r),
      qPochhammerInf (z * u₁) q * qPochhammerInf (z * u₂) q *
        qPochhammerInf (b₁ * z⁻¹) q * qPochhammerInf (b₂ * z⁻¹) q ≠ 0 := by
    intro u₁ hu₁ z hz
    have hzn := htrace_norm z hz
    have hu₁_lt : ‖u₁‖ < r⁻¹ := by simpa [mem_ball, dist_zero_right] using hu₁.1
    have h1 : ‖z * u₁‖ < 1 := by
      rw [norm_mul, hzn]
      exact (mul_lt_mul_of_pos_left hu₁_lt hr0).trans_eq (mul_inv_cancel₀ hr0.ne')
    have h2 : ‖z * u₂‖ < 1 := by
      rw [norm_mul, hzn]
      exact (mul_lt_mul_of_pos_left hu₂_lt hr0).trans_eq (mul_inv_cancel₀ hr0.ne')
    have hb_ne : ∀ j : Fin 2, qPochhammerInf (![b₁, b₂] j * z⁻¹) q ≠ 0 := fun j ↦
      qPochhammerInf_ne_zero hq1 fun k hk ↦ by
        have hnorm : ‖![b₁, b₂] j * z⁻¹ * q ^ k‖ = ‖![b₁, b₂] j * q ^ k‖ / r := by
          rw [norm_mul, norm_mul, norm_inv, hzn, norm_mul, div_eq_mul_inv]; ring
        rw [hk, norm_one] at hnorm
        exact hr_avoid j k (by linarith [(eq_div_iff hr0.ne').mp hnorm])
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (qPochhammerInf_ne_zero_of_norm_lt_one hq1 h1)
      (qPochhammerInf_ne_zero_of_norm_lt_one hq1 h2)) (hb_ne 0)) (hb_ne 1)
  let G : ℂ → ℂ → ℂ := fun u₁ z ↦
    gasperIntegrand q ![a₀, u₁, u₂] ![q / (a₀ * u₁ * u₂ * b₁ * b₂), b₁, b₂] z
  refine analyticOnNhd_contourIntegral hz0 hΩ (G := G) ?_ ?_
  · let K := Ω ×ˢ Cycle.trace (circleCycle 0 r)
    have hPoch : ∀ {f : ℂ × ℂ → ℂ}, ContinuousOn f K →
        ContinuousOn (fun p ↦ qPochhammerInf (f p) q) K := fun hf ↦
      (continuous_qPochhammerInf_left hq1).continuousOn.comp hf (fun _ _ ↦ mem_univ _)
    have hz_cont : ContinuousOn (fun p : ℂ × ℂ ↦ p.2) K := continuousOn_snd
    have hzinv : ContinuousOn (fun p : ℂ × ℂ ↦ p.2⁻¹) K :=
      hz_cont.inv₀ fun p hp ↦ htrace_ne p.2 hp.2
    have hb0_inv : ContinuousOn (fun p : ℂ × ℂ ↦ (q / (a₀ * p.1 * u₂ * b₁ * b₂))⁻¹) K := by
      have hne : ∀ p ∈ K, a₀ * p.1 * u₂ * b₁ * b₂ ≠ 0 := fun p hp ↦ by
        have hp1 : p.1 ≠ 0 := fun h0 ↦ hp.1.2 (mem_singleton_iff.mpr h0)
        simp [mul_eq_zero, ha₀, hp1, hu₂_ne, hb₁, hb₂]
      exact ContinuousOn.inv₀ (continuousOn_const.div
        ((((continuousOn_const.mul continuousOn_fst).mul continuousOn_const).mul
          continuousOn_const).mul continuousOn_const) hne)
        fun p hp ↦ div_ne_zero hq0 (hne p hp)
    have hth : ContinuousOn (fun p : ℂ × ℂ ↦ qTheta q (p.2 * q * a₀⁻¹ * b₁⁻¹ * b₂⁻¹)) K :=
      (differentiableOn_qTheta hq1).continuousOn.comp
        ((((hz_cont.mul continuousOn_const).mul continuousOn_const).mul continuousOn_const).mul
          continuousOn_const) fun p hp ↦ by
        simp [mul_eq_zero, htrace_ne p.2 hp.2, hq0, ha₀, hb₁, hb₂]
    have hnum : ContinuousOn (fun p : ℂ × ℂ ↦
        qPochhammerInf (p.2 * q * (q / (a₀ * p.1 * u₂ * b₁ * b₂))⁻¹) q *
          qPochhammerInf (q * p.2⁻¹ * a₀⁻¹) q * qTheta q (p.2 * q * a₀⁻¹ * b₁⁻¹ * b₂⁻¹)) K :=
      ((hPoch ((hz_cont.mul continuousOn_const).mul hb0_inv)).mul
        (hPoch ((continuousOn_const.mul hzinv).mul continuousOn_const))).mul hth
    have hden : ContinuousOn (fun p : ℂ × ℂ ↦
        qPochhammerInf (p.2 * p.1) q * qPochhammerInf (p.2 * u₂) q *
          qPochhammerInf (b₁ * p.2⁻¹) q * qPochhammerInf (b₂ * p.2⁻¹) q) K :=
      (((hPoch (hz_cont.mul continuousOn_fst)).mul
        (hPoch (hz_cont.mul continuousOn_const))).mul
        (hPoch (continuousOn_const.mul hzinv))).mul (hPoch (continuousOn_const.mul hzinv))
    have hfun : Function.uncurry G = fun p : ℂ × ℂ ↦
        (qPochhammerInf (p.2 * q * (q / (a₀ * p.1 * u₂ * b₁ * b₂))⁻¹) q *
          qPochhammerInf (q * p.2⁻¹ * a₀⁻¹) q * qTheta q (p.2 * q * a₀⁻¹ * b₁⁻¹ * b₂⁻¹)) /
        (qPochhammerInf (p.2 * p.1) q * qPochhammerInf (p.2 * u₂) q *
          qPochhammerInf (b₁ * p.2⁻¹) q * qPochhammerInf (b₂ * p.2⁻¹) q) := by
      ext ⟨u₁, z⟩; exact gasperIntegrand_def q ![a₀, u₁, u₂] _ z
    rw [hfun]
    exact hnum.div hden fun p hp ↦ hden_ne p.1 hp.1 p.2 hp.2
  · intro z hz
    have hPoch : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f Ω →
        DifferentiableOn ℂ (fun u₁ ↦ qPochhammerInf (f u₁) q) Ω := fun hf ↦
      (differentiable_qPochhammerInf_left hq1).differentiableOn.comp hf (fun _ _ ↦ mem_univ _)
    have hb0_diff : DifferentiableOn ℂ (fun u₁ ↦ (q / (a₀ * u₁ * u₂ * b₁ * b₂))⁻¹) Ω := by
      have hne : ∀ u₁ ∈ Ω, a₀ * u₁ * u₂ * b₁ * b₂ ≠ 0 := fun u₁ hu₁ ↦ by
        have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ hu₁.2 (mem_singleton_iff.mpr h0)
        simp [mul_eq_zero, ha₀, hu₁_ne, hu₂_ne, hb₁, hb₂]
      exact DifferentiableOn.inv ((differentiableOn_const q).div
        ((((differentiableOn_id.const_mul a₀).mul_const u₂).mul_const b₁).mul_const b₂) hne)
        fun u₁ hu₁ ↦ div_ne_zero hq0 (hne u₁ hu₁)
    have hnum : DifferentiableOn ℂ (fun u₁ ↦
        qPochhammerInf (z * q * (q / (a₀ * u₁ * u₂ * b₁ * b₂))⁻¹) q *
          qPochhammerInf (q * z⁻¹ * a₀⁻¹) q * qTheta q (z * q * a₀⁻¹ * b₁⁻¹ * b₂⁻¹)) Ω :=
      ((hPoch (hb0_diff.const_mul (z * q))).mul_const _).mul_const _
    have hden : DifferentiableOn ℂ (fun u₁ ↦
        qPochhammerInf (z * u₁) q * qPochhammerInf (z * u₂) q *
          qPochhammerInf (b₁ * z⁻¹) q * qPochhammerInf (b₂ * z⁻¹) q) Ω :=
      (((hPoch (differentiableOn_id.const_mul z)).mul_const _).mul_const _).mul_const _
    have hfun : (fun u₁ ↦ G u₁ z) = fun u₁ ↦
        (qPochhammerInf (z * q * (q / (a₀ * u₁ * u₂ * b₁ * b₂))⁻¹) q *
          qPochhammerInf (q * z⁻¹ * a₀⁻¹) q * qTheta q (z * q * a₀⁻¹ * b₁⁻¹ * b₂⁻¹)) /
        (qPochhammerInf (z * u₁) q * qPochhammerInf (z * u₂) q *
          qPochhammerInf (b₁ * z⁻¹) q * qPochhammerInf (b₂ * z⁻¹) q) := by
      ext u₁; exact gasperIntegrand_def q ![a₀, u₁, u₂] _ z
    rw [hfun]
    exact hnum.div hden fun u₁ hu₁ ↦ hden_ne u₁ hu₁ z hz

private lemma analyticOnNhd_circle_gasper_right {q a₀ b₁ b₂ u₁ : ℂ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha₀ : a₀ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    {r : ℝ} (hr0 : 0 < r) (hr_avoid : ∀ j : Fin 2, ∀ k : ℕ, ‖![b₁, b₂] j * q ^ k‖ ≠ r)
    (hu₁ : u₁ ∈ ball (0 : ℂ) r⁻¹ \ {0}) :
    AnalyticOnNhd ℂ (fun u₂ ↦ contourIntegral (circleCycle 0 r)
        (gasperIntegrand q ![a₀, u₁, u₂] ![q / (a₀ * u₁ * u₂ * b₁ * b₂), b₁, b₂]))
      (ball (0 : ℂ) r⁻¹ \ {0}) := by
  have heq : (fun u₂ ↦ contourIntegral (circleCycle 0 r)
        (gasperIntegrand q ![a₀, u₁, u₂] ![q / (a₀ * u₁ * u₂ * b₁ * b₂), b₁, b₂])) =
      fun u₂ ↦ contourIntegral (circleCycle 0 r)
        (gasperIntegrand q ![a₀, u₂, u₁] ![q / (a₀ * u₂ * u₁ * b₁ * b₂), b₁, b₂]) := by
    ext u₂; exact contourIntegral_congr fun z _ ↦ (gasperIntegrand_swap_u q a₀ b₁ b₂ u₁ u₂ z).symm
  rw [heq]
  exact analyticOnNhd_circle_gasper_left hq0 hq1 ha₀ hb₁ hb₂ hr0 hr_avoid hu₁

private lemma gasperIntegral_of_hb12 {q : ℂ} {a b : Fin 3 → ℂ} {C : Cycle}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hbal : ∏ i : Fin 3, a i * b i = q)
    (hsep : SeparatesPoles q ![a 1, a 2] ![b 1, b 2] C)
    (hb12 : ∀ m : ℤ, b 1 * (b 2)⁻¹ ≠ q ^ m) :
    contourIntegral C (gasperIntegrand q a b) = gasperRHS q a b := by
  have hprod_ne : ∏ i : Fin 3, a i * b i ≠ 0 := hbal.symm ▸ hq0
  have ha0 : ∀ i, a i ≠ 0 := fun i hi ↦
    hprod_ne <| Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_mul])
  have hb0 : ∀ j, b j ≠ 0 := fun j hj ↦
    hprod_ne <| Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, mul_zero])
  obtain ⟨ρ, R_C, hρ, hRC, hρC, hCRC⟩ := exists_contour_annulus_bounds hsep.zero_not_mem
  let S_rad : Set ℝ :=
    Set.range (fun k : ℕ ↦ ‖b 1 * q ^ k‖) ∪ Set.range (fun k : ℕ ↦ ‖b 2 * q ^ k‖)
  have hS_rad : S_rad.Countable := (Set.countable_range _).union (Set.countable_range _)
  obtain ⟨r, hr_compl, hr_Ioo⟩ :=
    (hS_rad.dense_compl ℝ).exists_mem_open isOpen_Ioo ⟨ρ / 2, half_pos hρ, half_lt_self hρ⟩
  have hr0 : 0 < r := hr_Ioo.1
  have hrρ : r < ρ := hr_Ioo.2
  have hr_avoid : ∀ j : Fin 2, ∀ k : ℕ, ‖![b 1, b 2] j * q ^ k‖ ≠ r := fun j k hk ↦
    hr_compl (by fin_cases j <;> [exact Or.inl ⟨k, hk⟩; exact Or.inr ⟨k, hk⟩])
  have hqnorm1 : ‖‖q‖‖ < 1 := by simpa using hq1
  have hKin_ex : ∀ j : Fin 2, ∃ K : ℕ, ∀ k ≥ K, ‖![b 1, b 2] j * q ^ k‖ < r / 2 := fun j ↦ by
    have ht : Tendsto (fun k : ℕ ↦ ‖![b 1, b 2] j‖ * ‖q‖ ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ‖![b 1, b 2] j‖)).mul
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqnorm1)
    obtain ⟨K, hK⟩ := (ht.eventually (Iio_mem_nhds (half_pos hr0))).exists_forall_of_atTop
    exact ⟨K, fun k hk ↦ by simpa [norm_mul, norm_pow] using hK k hk⟩
  choose K_fn hK_fn using hKin_ex
  let K_in : ℕ := max (K_fn 0) (K_fn 1)
  have hKin : ∀ j : Fin 2, ∀ k ≥ K_in, ‖![b 1, b 2] j * q ^ k‖ < r / 2 := fun j k hk ↦ by
    fin_cases j
    · exact hK_fn 0 k ((le_max_left _ _).trans hk)
    · exact hK_fn 1 k ((le_max_right _ _).trans hk)
  let S_r : Finset (Fin 2 × ℕ) :=
    (Finset.univ ×ˢ Finset.range K_in).filter (fun p ↦ r < ‖![b 1, b 2] p.1 * q ^ p.2‖)
  let R_big_circ : ℝ := max (r + 1) (max ‖b 1‖ ‖b 2‖) + 1
  have hRbc_gt_r : r + 1 < R_big_circ := by
    dsimp [R_big_circ]; linarith [le_max_left (r + 1) (max ‖b 1‖ ‖b 2‖)]
  have hRbc_gt_b1 : ‖b 1‖ < R_big_circ := by
    dsimp [R_big_circ]; linarith [le_max_left ‖b 1‖ ‖b 2‖, le_max_right (r + 1) (max ‖b 1‖ ‖b 2‖)]
  have hRbc_gt_b2 : ‖b 2‖ < R_big_circ := by
    dsimp [R_big_circ]; linarith [le_max_right ‖b 1‖ ‖b 2‖, le_max_right (r + 1) (max ‖b 1‖ ‖b 2‖)]
  have hRbc_pos : 0 < R_big_circ := by linarith
  have hRbc_inv_lt : R_big_circ⁻¹ < r⁻¹ := (inv_lt_inv₀ hRbc_pos hr0).mpr (by linarith)
  let Ω_r : Set ℂ := ball (0 : ℂ) r⁻¹ \ {0}
  let Ω_bc : Set ℂ := ball (0 : ℂ) R_big_circ⁻¹ \ {0}
  have hΩ_r_open : IsOpen Ω_r := isOpen_ball.sdiff isClosed_singleton
  have hΩ_bc_open : IsOpen Ω_bc := isOpen_ball.sdiff isClosed_singleton
  have hΩ_r_pre : IsPreconnected Ω_r := by
    simpa [Ω_r] using TauCeti.Complex.isPreconnected_ball_diff_closedBall le_rfl r⁻¹
  have hΩ_bc_sub : Ω_bc ⊆ Ω_r := fun u hu ↦ ⟨(ball_subset_ball hRbc_inv_lt.le) hu.1, hu.2⟩
  let w₀ : ℂ := ((R_big_circ⁻¹ / 2 : ℝ) : ℂ)
  have hw₀_bc : w₀ ∈ Ω_bc := by
    have hpos : 0 < R_big_circ⁻¹ / 2 := half_pos (inv_pos.mpr hRbc_pos)
    have hn : ‖w₀‖ = R_big_circ⁻¹ / 2 := by
      dsimp [w₀]; rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
    refine ⟨by rw [mem_ball, dist_zero_right, hn]; exact half_lt_self (inv_pos.mpr hRbc_pos), ?_⟩
    rw [mem_singleton_iff]; exact norm_pos_iff.mp (by rw [hn]; exact hpos)
  have ha_mem_Ωr : ∀ i : Fin 2, ![a 1, a 2] i ∈ Ω_r := fun i ↦ by
    have hai0 : ![a 1, a 2] i ≠ 0 := by fin_cases i <;> exact ha0 _
    have hinv_out : (![a 1, a 2] i)⁻¹ ∉ closedBall (0 : ℂ) ρ := fun hmem ↦ by
      have h1 := windingNumber_eq_one_of_closedBall_subset_compl
        hsep.windingNumber_zero hρ.le hρC hmem
      have h0 := hsep.out_windingNumber i 0
      rw [pow_zero, mul_one] at h0
      rw [h0] at h1
      exact zero_ne_one h1
    have hinv_gt : ρ < ‖(![a 1, a 2] i)⁻¹‖ := by
      rwa [mem_closedBall, dist_zero_right, not_le] at hinv_out
    have halt : ‖![a 1, a 2] i‖ < r⁻¹ := by
      rw [norm_inv] at hinv_gt
      exact ((lt_inv_comm₀ hρ (norm_pos_iff.mpr hai0)).mp hinv_gt).trans
        ((inv_lt_inv₀ hρ hr0).mpr hrρ)
    exact ⟨by simpa [mem_ball, dist_zero_right] using halt, hai0⟩
  let L : ℂ → ℂ → ℂ := fun u₁ u₂ ↦
    gasperP q u₁ u₂ (b 1) (b 2) * contourIntegral (circleCycle 0 r)
      (gasperIntegrand q ![a 0, u₁, u₂] ![q / (a 0 * u₁ * u₂ * b 1 * b 2), b 1, b 2]) +
      ∑ p ∈ S_r, resPoly q (a 0) (b 1) (b 2) p.1 p.2 u₁ u₂
  let R_fn : ℂ → ℂ → ℂ := fun u₁ u₂ ↦ rhsPoly q (a 0) (b 1) (b 2) u₁ u₂
  have hbc_eq : ∀ u₁ ∈ Ω_bc, ∀ u₂ ∈ Ω_bc, L u₁ u₂ = R_fn u₁ u₂ := by
    intro u₁ hu₁ u₂ hu₂
    have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ hu₁.2 (mem_singleton_iff.mpr h0)
    have hu₂_ne : u₂ ≠ 0 := fun h0 ↦ hu₂.2 (mem_singleton_iff.mpr h0)
    have hu₁_lt : ‖u₁‖ < R_big_circ⁻¹ := by simpa [mem_ball, dist_zero_right] using hu₁.1
    have hu₂_lt : ‖u₂‖ < R_big_circ⁻¹ := by simpa [mem_ball, dist_zero_right] using hu₂.1
    let a' : Fin 3 → ℂ := ![a 0, u₁, u₂]
    let b' : Fin 3 → ℂ := ![q / (a 0 * u₁ * u₂ * b 1 * b 2), b 1, b 2]
    have ha'0 : ∀ i : Fin 3, a' i ≠ 0 := fun i ↦ by fin_cases i <;> first | exact ha0 0 | assumption
    have hb'0 : ∀ j : Fin 3, b' j ≠ 0 := fun j ↦ by
      fin_cases j
      · exact div_ne_zero hq0 (by simp [mul_eq_zero, ha0 0, hu₁_ne, hu₂_ne, hb0 1, hb0 2])
      · exact hb0 1
      · exact hb0 2
    have hbal' : ∏ i : Fin 3, a' i * b' i = q := by
      rw [Fin.prod_univ_three]; dsimp [a', b']; field_simp [ha0 0, hu₁_ne, hu₂_ne, hb0 1, hb0 2]
    have hsep_bc : SeparatesPoles q ![u₁, u₂] ![b 1, b 2] (circleCycle 0 R_big_circ) := by
      rw [separatesPoles_def]
      refine ⟨?_, Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simpa using hRbc_pos),
        ?_, ?_⟩
      · rw [Cycle.trace_circleCycle, abs_of_pos hRbc_pos, mem_sphere_zero_iff_norm]
        simpa using hRbc_pos.ne
      · intro i m
        have hui_lt : ‖![u₁, u₂] i‖ < R_big_circ⁻¹ := by fin_cases i <;> assumption
        have hui_ne : ![u₁, u₂] i ≠ 0 := by fin_cases i <;> assumption
        have hmul_pos : 0 < ‖![u₁, u₂] i * q ^ m‖ :=
          norm_pos_iff.mpr (mul_ne_zero hui_ne (pow_ne_zero m hq0))
        have hmul_lt : ‖![u₁, u₂] i * q ^ m‖ < R_big_circ⁻¹ := by
          rw [norm_mul, norm_pow]
          exact (mul_le_of_le_one_right (norm_nonneg _)
            (pow_le_one₀ (norm_nonneg q) hq1.le)).trans_lt hui_lt
        have hinv_gt : R_big_circ < ‖(![u₁, u₂] i * q ^ m)⁻¹‖ := by
          rw [norm_inv]; exact (lt_inv_comm₀ hmul_pos hRbc_pos).mp hmul_lt
        exact ⟨by rw [Cycle.trace_circleCycle, abs_of_pos hRbc_pos, mem_sphere_zero_iff_norm]
                  exact hinv_gt.ne',
          Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hRbc_pos.le
            (by simpa [dist_zero_right] using hinv_gt)⟩
      · intro j k
        have hbj_lt : ‖![b 1, b 2] j‖ < R_big_circ := by fin_cases j <;> assumption
        have hmul_lt : ‖![b 1, b 2] j * q ^ k‖ < R_big_circ := by
          rw [norm_mul, norm_pow]
          exact (mul_le_of_le_one_right (norm_nonneg _)
            (pow_le_one₀ (norm_nonneg q) hq1.le)).trans_lt hbj_lt
        exact ⟨by rw [Cycle.trace_circleCycle, abs_of_pos hRbc_pos, mem_sphere_zero_iff_norm]
                  exact hmul_lt.ne,
          Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
            (by simpa [dist_zero_right] using hmul_lt)⟩
    have hcirc_eval := gasperIntegral_circle hq0 hq1 hbal' hRbc_pos hsep_bc
    have hρ_bc : closedBall (0 : ℂ) (r + 1 / 2) ⊆ (Cycle.trace (circleCycle 0 R_big_circ))ᶜ := by
      intro z hz htrace
      rw [mem_closedBall, dist_zero_right] at hz
      rw [Cycle.trace_circleCycle, abs_of_pos hRbc_pos, mem_sphere_zero_iff_norm] at htrace
      linarith
    have htr_bc : Cycle.trace (circleCycle 0 R_big_circ) ⊆ ball (0 : ℂ) (R_big_circ + 1) := by
      intro z hz
      rw [Cycle.trace_circleCycle, abs_of_pos hRbc_pos, mem_sphere_zero_iff_norm] at hz
      rw [mem_ball, dist_zero_right, hz]; linarith
    have hres_bc := cycle_sub_circle_residue_eq hq0 hq1 ha'0 hb'0 hb12 hsep_bc
      hr0 (by linarith : r < r + 1 / 2) hρ_bc (by linarith) htr_bc hr_avoid hKin
    have hnorm_bqu : ∀ (j : Fin 2) (k : ℕ) (u : ℂ), ‖u‖ < R_big_circ⁻¹ →
        qPochhammerInf (![b 1, b 2] j * q ^ k * u) q ≠ 0 := fun j k u hu ↦ by
      have hbj_lt : ‖![b 1, b 2] j‖ < R_big_circ := by fin_cases j <;> assumption
      have hbq_lt : ‖![b 1, b 2] j * q ^ k‖ < R_big_circ := by
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg q) hq1.le)).trans_lt hbj_lt
      have hprod_lt : ‖![b 1, b 2] j * q ^ k * u‖ < 1 := by
        rw [norm_mul]
        calc ‖![b 1, b 2] j * q ^ k‖ * ‖u‖
            ≤ R_big_circ * ‖u‖ := mul_le_mul_of_nonneg_right hbq_lt.le (norm_nonneg u)
          _ < R_big_circ * R_big_circ⁻¹ := mul_lt_mul_of_pos_left hu hRbc_pos
          _ = 1 := mul_inv_cancel₀ hRbc_pos.ne'
      exact qPochhammerInf_ne_zero_of_norm_lt_one hq1 hprod_lt
    have hP_ne : gasperP q u₁ u₂ (b 1) (b 2) ≠ 0 := by
      dsimp [gasperP]
      have hb0_ne : ∀ (i : Fin 2) (u : ℂ), ‖u‖ < R_big_circ⁻¹ →
          qPochhammerInf (u * ![b 1, b 2] i) q ≠ 0 := fun i u hu ↦ by
        rw [mul_comm]; simpa using hnorm_bqu i 0 u hu
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero
        (hb0_ne 0 u₁ hu₁_lt) (hb0_ne 0 u₂ hu₂_lt))
        (hb0_ne 1 u₁ hu₁_lt)) (hb0_ne 1 u₂ hu₂_lt)
    have hsum_eq : gasperP q u₁ u₂ (b 1) (b 2) * ∑ p ∈ S_r, 2 * Real.pi * Complex.I *
          residue (gasperTerm q a' b') (![b 1, b 2] p.1 * q ^ p.2) =
        ∑ p ∈ S_r, resPoly q (a 0) (b 1) (b 2) p.1 p.2 u₁ u₂ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ gasperP_mul_residue_eq_resPoly hq0 hq1 (ha0 0) hu₁_ne
        hu₂_ne (hb0 1) (hb0 2) hb12 p.1 p.2 (hnorm_bqu p.1 p.2 u₁ hu₁_lt)
        (hnorm_bqu p.1 p.2 u₂ hu₂_lt)
    have hcirc_id : contourIntegral (circleCycle 0 r) (gasperIntegrand q a' b') +
        ∑ p ∈ S_r, 2 * Real.pi * Complex.I *
          residue (gasperTerm q a' b') (![b 1, b 2] p.1 * q ^ p.2) =
        gasperRHS q a' b' := by
      have hvec :
          ![![q / (a 0 * u₁ * u₂ * b 1 * b 2), b 1, b 2] 1,
            ![q / (a 0 * u₁ * u₂ * b 1 * b 2), b 1, b 2] 2] = ![b 1, b 2] := by
        ext j; fin_cases j <;> rfl
      dsimp only [a', b', S_r] at hcirc_eval hres_bc ⊢
      rw [hvec] at hres_bc
      linear_combination hcirc_eval - hres_bc
    dsimp [L, R_fn]
    calc gasperP q u₁ u₂ (b 1) (b 2) *
          contourIntegral (circleCycle 0 r) (gasperIntegrand q a' b') +
          ∑ p ∈ S_r, resPoly q (a 0) (b 1) (b 2) p.1 p.2 u₁ u₂
        = gasperP q u₁ u₂ (b 1) (b 2) *
            (contourIntegral (circleCycle 0 r) (gasperIntegrand q a' b') +
            ∑ p ∈ S_r, 2 * Real.pi * Complex.I *
              residue (gasperTerm q a' b') (![b 1, b 2] p.1 * q ^ p.2)) := by
          rw [← hsum_eq, mul_add]
      _ = gasperP q u₁ u₂ (b 1) (b 2) * gasperRHS q a' b' := by rw [hcirc_id]
      _ = rhsPoly q (a 0) (b 1) (b 2) u₁ u₂ :=
          gasperP_mul_gasperRHS_eq_rhsPoly hq0 (ha0 0) hu₁_ne hu₂_ne hP_ne
  have hstep1 : ∀ u₁ ∈ Ω_bc, ∀ u₂ ∈ Ω_r, L u₁ u₂ = R_fn u₁ u₂ := by
    intro u₁ hu₁ u₂ hu₂
    have hL_an : AnalyticOnNhd ℂ (fun v ↦ L u₁ v) Ω_r :=
      (((analyticOnNhd_gasperP_right hq1).mono (subset_univ _)).mul
        (analyticOnNhd_circle_gasper_right hq0 hq1 (ha0 0) (hb0 1) (hb0 2) hr0 hr_avoid
          (hΩ_bc_sub hu₁))).add
        ((DifferentiableOn.fun_sum (u := S_r) fun p _ ↦
          ((analyticOnNhd_resPoly_right (u₁ := u₁) hq1 p.1 p.2).differentiableOn.mono
            (subset_univ _))).analyticOnNhd hΩ_r_open)
    have hR_an : AnalyticOnNhd ℂ (fun v ↦ R_fn u₁ v) Ω_r :=
      (analyticOnNhd_rhsPoly_right hq1).mono (subset_univ _)
    have : (𝓝[≠] w₀).NeBot := inferInstance
    have hfreq : ∃ᶠ v in 𝓝[≠] w₀, L u₁ v = R_fn u₁ v :=
      ((hΩ_bc_open.eventually_mem hw₀_bc).filter_mono nhdsWithin_le_nhds).frequently.mono
        fun v hv ↦ hbc_eq u₁ hu₁ v hv
    exact hL_an.eqOn_of_preconnected_of_frequently_eq hR_an hΩ_r_pre (hΩ_bc_sub hw₀_bc) hfreq hu₂
  have hstep2 : ∀ u₁ ∈ Ω_r, L u₁ (a 2) = R_fn u₁ (a 2) := by
    intro u₁ hu₁
    have ha2_mem : a 2 ∈ Ω_r := ha_mem_Ωr 1
    have hL_an : AnalyticOnNhd ℂ (fun u ↦ L u (a 2)) Ω_r :=
      (((analyticOnNhd_gasperP_left hq1).mono (subset_univ _)).mul
        (analyticOnNhd_circle_gasper_left hq0 hq1 (ha0 0) (hb0 1) (hb0 2) hr0 hr_avoid
          ha2_mem)).add
        ((DifferentiableOn.fun_sum (u := S_r) fun p _ ↦
          ((analyticOnNhd_resPoly_left (u₂ := a 2) hq1 p.1 p.2).differentiableOn.mono
            (subset_univ _))).analyticOnNhd hΩ_r_open)
    have hR_an : AnalyticOnNhd ℂ (fun u ↦ R_fn u (a 2)) Ω_r :=
      (analyticOnNhd_rhsPoly_left hq1).mono (subset_univ _)
    have : (𝓝[≠] w₀).NeBot := inferInstance
    have hfreq : ∃ᶠ u in 𝓝[≠] w₀, L u (a 2) = R_fn u (a 2) :=
      ((hΩ_bc_open.eventually_mem hw₀_bc).filter_mono nhdsWithin_le_nhds).frequently.mono
        fun u hu ↦ hstep1 u hu (a 2) ha2_mem
    exact hL_an.eqOn_of_preconnected_of_frequently_eq hR_an hΩ_r_pre (hΩ_bc_sub hw₀_bc) hfreq hu₁
  have hLR_a := hstep2 (a 1) (ha_mem_Ωr 0)
  have ha_eq : ![a 0, a 1, a 2] = a := by ext i; fin_cases i <;> rfl
  have hb_eq : ![q / (a 0 * a 1 * a 2 * b 1 * b 2), b 1, b 2] = b := by
    ext j; fin_cases j
    · change q / (a 0 * a 1 * a 2 * b 1 * b 2) = b 0
      rw [← hbal, Fin.prod_univ_three]; field_simp [ha0 0, ha0 1, ha0 2, hb0 1, hb0 2]
    · rfl
    · rfl
  have hP_a_ne : gasperP q (a 1) (a 2) (b 1) (b 2) ≠ 0 := by
    dsimp [gasperP]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (separatesPoles_qPochhammerInf_ne_zero hq0 hq1 hsep 0 0)
      (separatesPoles_qPochhammerInf_ne_zero hq0 hq1 hsep 1 0))
      (separatesPoles_qPochhammerInf_ne_zero hq0 hq1 hsep 0 1))
      (separatesPoles_qPochhammerInf_ne_zero hq0 hq1 hsep 1 1)
  have hbq_ne : ∀ (j : Fin 2) (k : ℕ) (i : Fin 2),
      qPochhammerInf (![b 1, b 2] j * q ^ k * ![a 1, a 2] i) q ≠ 0 := fun j k i ↦ by
    have hprod := separatesPoles_qPochhammerInf_ne_zero hq0 hq1 hsep i j
    rw [qPochhammerInf_eq_qPochhammer_mul hq1 (![a 1, a 2] i * ![b 1, b 2] j) k] at hprod
    have hright := right_ne_zero_of_mul hprod
    rwa [show ![a 1, a 2] i * ![b 1, b 2] j * q ^ k =
      ![b 1, b 2] j * q ^ k * ![a 1, a 2] i by ring] at hright
  have hres_C := cycle_sub_circle_residue_eq hq0 hq1 ha0 hb0 hb12 hsep hr0 hrρ hρC hRC hCRC
    hr_avoid hKin
  have hsum_a : gasperP q (a 1) (a 2) (b 1) (b 2) * ∑ p ∈ S_r, 2 * Real.pi * Complex.I *
        residue (gasperTerm q a b) (![b 1, b 2] p.1 * q ^ p.2) =
      ∑ p ∈ S_r, resPoly q (a 0) (b 1) (b 2) p.1 p.2 (a 1) (a 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have heq := gasperP_mul_residue_eq_resPoly hq0 hq1 (ha0 0) (ha0 1) (ha0 2) (hb0 1) (hb0 2)
      hb12 p.1 p.2 (hbq_ne p.1 p.2 0) (hbq_ne p.1 p.2 1)
    rwa [ha_eq, hb_eq] at heq
  have hRHS_a := gasperP_mul_gasperRHS_eq_rhsPoly hq0 (ha0 0) (ha0 1) (ha0 2) hP_a_ne
  rw [ha_eq, hb_eq] at hRHS_a
  dsimp [L, R_fn] at hLR_a
  rw [ha_eq, hb_eq] at hLR_a
  have hmul_eq : gasperP q (a 1) (a 2) (b 1) (b 2) *
        contourIntegral C (gasperIntegrand q a b) =
      gasperP q (a 1) (a 2) (b 1) (b 2) * gasperRHS q a b := by
    calc gasperP q (a 1) (a 2) (b 1) (b 2) * contourIntegral C (gasperIntegrand q a b)
        = gasperP q (a 1) (a 2) (b 1) (b 2) *
            contourIntegral (circleCycle 0 r) (gasperIntegrand q a b) +
          gasperP q (a 1) (a 2) (b 1) (b 2) * ∑ p ∈ S_r, 2 * Real.pi * Complex.I *
            residue (gasperTerm q a b) (![b 1, b 2] p.1 * q ^ p.2) := by
          linear_combination gasperP q (a 1) (a 2) (b 1) (b 2) * hres_C
      _ = gasperP q (a 1) (a 2) (b 1) (b 2) *
            contourIntegral (circleCycle 0 r) (gasperIntegrand q a b) +
          ∑ p ∈ S_r, resPoly q (a 0) (b 1) (b 2) p.1 p.2 (a 1) (a 2) := by rw [hsum_a]
      _ = rhsPoly q (a 0) (b 1) (b 2) (a 1) (a 2) := hLR_a
      _ = gasperP q (a 1) (a 2) (b 1) (b 2) * gasperRHS q a b := hRHS_a.symm
  exact mul_left_cancel₀ hP_a_ne hmul_eq

/-! ### General contour theorem via continuous perturbation -/

private lemma continuousAt_contourIntegral_perturb {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a b : Fin 3 → ℂ} (ha0 : ∀ i, a i ≠ 0) (hb0 : ∀ i, b i ≠ 0)
    {C : Cycle} (hsep : SeparatesPoles q ![a 1, a 2] ![b 1, b 2] C) :
    ContinuousAt (fun t ↦ contourIntegral C
      (gasperIntegrand q a ![b 0 * b 1 * t⁻¹, t, b 2])) (b 1) := by
  let b' : ℂ → Fin 3 → ℂ := fun t ↦ ![b 0 * b 1 * t⁻¹, t, b 2]
  rcases (Cycle.trace C).eq_empty_or_nonempty with hemp | hne
  · have hconst : (fun t ↦ contourIntegral C (gasperIntegrand q a (b' t))) = fun _ ↦ 0 := by
      ext t
      rw [contourIntegral_def, Cycle.integral_eq_sum_support]
      refine Finset.sum_eq_zero fun γ hγ ↦ ?_
      exfalso
      have hmem : γ γ.a ∈ Cycle.trace C :=
        Cycle.mem_trace_iff.mpr ⟨γ, hγ, ⟨γ.a, left_mem_uIcc, rfl⟩⟩
      rw [hemp] at hmem
      exact hmem
    rw [hconst]
    exact continuousAt_const
  · let δ₀ : ℝ := ‖b 1‖ / 2
    have hδ₀ : 0 < δ₀ := half_pos (norm_pos_iff.mpr (hb0 1))
    let K₀ : Set (ℂ × ℂ) := closedBall (b 1) δ₀ ×ˢ Cycle.trace C
    have hK₀ : IsCompact K₀ := (isCompact_closedBall (b 1) δ₀).prod (Cycle.isCompact_trace C)
    have htrace_ne0 : ∀ z ∈ Cycle.trace C, z ≠ 0 := fun z hz h0 ↦ hsep.zero_not_mem (h0 ▸ hz)
    have ht_ne0 : ∀ t ∈ closedBall (b 1) δ₀, t ≠ 0 := fun t ht ↦ by
      rw [mem_closedBall, dist_eq_norm] at ht
      have hle := norm_sub_norm_le (b 1) t
      rw [norm_sub_rev] at hle
      have hpos : δ₀ ≤ ‖t‖ := by dsimp [δ₀] at ht ⊢; linarith
      exact norm_pos_iff.mp (hδ₀.trans_le hpos)
    have hH_cont : ContinuousOn (fun p : ℂ × ℂ ↦ qPochhammerInf (p.1 * p.2⁻¹) q) K₀ :=
      (continuous_qPochhammerInf_left hq1).continuousOn.comp
        (continuousOn_fst.mul (continuousOn_snd.inv₀ fun p hp ↦ htrace_ne0 p.2 hp.2))
        (fun _ _ ↦ mem_univ _)
    have hHz_cont : ContinuousOn (fun z : ℂ ↦ ‖qPochhammerInf (b 1 * z⁻¹) q‖) (Cycle.trace C) :=
      ((continuous_qPochhammerInf_left hq1).continuousOn.comp
        (continuousOn_const.mul (continuousOn_id.inv₀ htrace_ne0)) (fun _ _ ↦ mem_univ _)).norm
    obtain ⟨z_min, hz_min, hmin⟩ := (Cycle.isCompact_trace C).exists_isMinOn hne hHz_cont
    let c₀ : ℝ := ‖qPochhammerInf (b 1 * z_min⁻¹) q‖
    have hc₀ : 0 < c₀ := norm_pos_iff.mpr (hsep.qPochhammerInf_div_ne_zero hq1 0 hz_min)
    have hH_uc := hK₀.uniformContinuousOn_of_continuous hH_cont
    rw [Metric.uniformContinuousOn_iff] at hH_uc
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := hH_uc (c₀ / 2) (half_pos hc₀)
    let δ : ℝ := min δ₀ (δ₁ / 2)
    have hδ : 0 < δ := lt_min hδ₀ (half_pos hδ₁)
    have hH_ne : ∀ t ∈ closedBall (b 1) δ, ∀ z ∈ Cycle.trace C,
        qPochhammerInf (t * z⁻¹) q ≠ 0 := fun t ht z hz ↦ by
      have ht₀ : t ∈ closedBall (b 1) δ₀ := closedBall_subset_closedBall (min_le_left _ _) ht
      have hdist : dist (t, z) (b 1, z) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        have hlt : dist t (b 1) ≤ δ := mem_closedBall.mp ht
        linarith [min_le_right δ₀ (δ₁ / 2)]
      have hclose := hδ₁_spec (t, z) ⟨ht₀, hz⟩ (b 1, z) ⟨mem_closedBall_self hδ₀.le, hz⟩ hdist
      rw [dist_eq_norm, norm_sub_rev] at hclose
      have hge : c₀ ≤ ‖qPochhammerInf (b 1 * z⁻¹) q‖ := hmin hz
      have htri := norm_sub_norm_le (qPochhammerInf (b 1 * z⁻¹) q) (qPochhammerInf (t * z⁻¹) q)
      exact norm_pos_iff.mp ((half_pos hc₀).trans (by linarith))
    let K : Set (ℂ × ℂ) := closedBall (b 1) δ ×ˢ Cycle.trace C
    have hK : IsCompact K := (isCompact_closedBall (b 1) δ).prod (Cycle.isCompact_trace C)
    have hG_cont : ContinuousOn (Function.uncurry (fun t z ↦ gasperTerm q a (b' t) z)) K := by
      have hPoch : ∀ {f : ℂ × ℂ → ℂ}, ContinuousOn f K →
          ContinuousOn (fun p ↦ qPochhammerInf (f p) q) K := fun hf ↦
        (continuous_qPochhammerInf_left hq1).continuousOn.comp hf (fun _ _ ↦ mem_univ _)
      have hz_cont : ContinuousOn (fun p : ℂ × ℂ ↦ p.2) K := continuousOn_snd
      have hzinv : ContinuousOn (fun p : ℂ × ℂ ↦ p.2⁻¹) K :=
        hz_cont.inv₀ fun p hp ↦ htrace_ne0 p.2 hp.2
      have ht_ne : ∀ p ∈ K, p.1 ≠ 0 := fun p hp ↦
        ht_ne0 p.1 (closedBall_subset_closedBall (min_le_left _ _) hp.1)
      have hb0_inv : ContinuousOn (fun p : ℂ × ℂ ↦ (b' p.1 0)⁻¹) K :=
        ContinuousOn.inv₀ (continuousOn_const.mul (continuousOn_fst.inv₀ ht_ne)) fun p hp ↦
          mul_ne_zero (mul_ne_zero (hb0 0) (hb0 1)) (inv_ne_zero (ht_ne p hp))
      have hpre : ContinuousOn (fun p : ℂ × ℂ ↦ (2 * Real.pi * Complex.I * p.2)⁻¹) K :=
        (continuousOn_const.mul hz_cont).inv₀ fun p hp ↦
          mul_ne_zero two_pi_I_ne_zero (htrace_ne0 p.2 hp.2)
      have hth : ContinuousOn
          (fun p : ℂ × ℂ ↦ qTheta q (p.2 * q * (a 0)⁻¹ * (p.1)⁻¹ * (b 2)⁻¹)) K :=
        (differentiableOn_qTheta hq1).continuousOn.comp
          ((((hz_cont.mul continuousOn_const).mul continuousOn_const).mul
            (continuousOn_fst.inv₀ ht_ne)).mul continuousOn_const) fun p hp ↦ by
          simp [mul_eq_zero, htrace_ne0 p.2 hp.2, hq0, ha0 0, ht_ne p hp, hb0 2]
      have hnum : ContinuousOn (fun p : ℂ × ℂ ↦
          qPochhammerInf (p.2 * q * (b' p.1 0)⁻¹) q * qPochhammerInf (q * p.2⁻¹ * (a 0)⁻¹) q *
            qTheta q (p.2 * q * (a 0)⁻¹ * (p.1)⁻¹ * (b 2)⁻¹)) K :=
        ((hPoch ((hz_cont.mul continuousOn_const).mul hb0_inv)).mul
          (hPoch ((continuousOn_const.mul hzinv).mul continuousOn_const))).mul hth
      have hden : ContinuousOn (fun p : ℂ × ℂ ↦
          qPochhammerInf (p.2 * a 1) q * qPochhammerInf (p.2 * a 2) q *
            qPochhammerInf (p.1 * p.2⁻¹) q * qPochhammerInf (b 2 * p.2⁻¹) q) K :=
        (((hPoch (hz_cont.mul continuousOn_const)).mul
          (hPoch (hz_cont.mul continuousOn_const))).mul
          (hPoch (continuousOn_fst.mul hzinv))).mul (hPoch (continuousOn_const.mul hzinv))
      have hden_ne : ∀ p ∈ K, qPochhammerInf (p.2 * a 1) q * qPochhammerInf (p.2 * a 2) q *
          qPochhammerInf (p.1 * p.2⁻¹) q * qPochhammerInf (b 2 * p.2⁻¹) q ≠ 0 := fun p hp ↦
        mul_ne_zero (mul_ne_zero (mul_ne_zero (hsep.qPochhammerInf_mul_ne_zero hq1 0 hp.2)
          (hsep.qPochhammerInf_mul_ne_zero hq1 1 hp.2)) (hH_ne p.1 hp.1 p.2 hp.2))
          (hsep.qPochhammerInf_div_ne_zero hq1 1 hp.2)
      have hfun : Function.uncurry (fun t z ↦ gasperTerm q a (b' t) z) = fun p : ℂ × ℂ ↦
          (2 * Real.pi * Complex.I * p.2)⁻¹ *
            ((qPochhammerInf (p.2 * q * (b' p.1 0)⁻¹) q * qPochhammerInf (q * p.2⁻¹ * (a 0)⁻¹) q *
              qTheta q (p.2 * q * (a 0)⁻¹ * (p.1)⁻¹ * (b 2)⁻¹)) /
            (qPochhammerInf (p.2 * a 1) q * qPochhammerInf (p.2 * a 2) q *
              qPochhammerInf (p.1 * p.2⁻¹) q * qPochhammerInf (b 2 * p.2⁻¹) q)) := by
        ext ⟨t, z⟩; exact gasperTerm_def q a (b' t) z
      rw [hfun]
      exact hpre.mul (hnum.div hden hden_ne)
    have hG_uc := hK.uniformContinuousOn_of_continuous hG_cont
    rw [Metric.uniformContinuousOn_iff] at hG_uc
    rw [Metric.continuousAt_iff]
    intro ε hε
    let L_C : ℝ := ∑ γ ∈ FreeAbelianGroup.support C,
      |(FreeAbelianGroup.coeff γ C : ℝ)| *
        ∫ t in Set.uIoc γ.a γ.b, ‖deriv (Function.extend Subtype.val γ.toFun 0) t‖
    have hL_nn : 0 ≤ L_C := Finset.sum_nonneg fun γ _ ↦
      mul_nonneg (abs_nonneg _) (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
    have hL_pos : 0 < L_C + 1 := by linarith
    obtain ⟨η₁, hη₁, hη₁_spec⟩ := hG_uc (ε / (L_C + 1)) (div_pos hε hL_pos)
    refine ⟨min δ η₁, lt_min hδ hη₁, fun {t} ht ↦ ?_⟩
    have ht_cb : t ∈ closedBall (b 1) δ := mem_closedBall.mpr (ht.le.trans (min_le_left _ _))
    have hbound : ∀ z ∈ Cycle.trace C,
        ‖gasperTerm q a (b' t) z - gasperTerm q a (b' (b 1)) z‖ ≤ ε / (L_C + 1) := by
      intro z hz
      have hdist : dist (t, z) (b 1, z) < η₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact ht.trans_le (min_le_right _ _)
      have hclose := hη₁_spec (t, z) ⟨ht_cb, hz⟩ (b 1, z) ⟨mem_closedBall_self hδ.le, hz⟩ hdist
      rw [dist_eq_norm] at hclose
      exact hclose.le
    rw [dist_eq_norm, contourIntegral_def, contourIntegral_def]
    change ‖Cycle.integral (gasperTerm q a (b' t)) C -
      Cycle.integral (gasperTerm q a (b' (b 1))) C‖ < ε
    have hf_cont : ContinuousOn (gasperTerm q a (b' t)) (Cycle.trace C) :=
      hG_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz ↦ ⟨ht_cb, hz⟩
    have hg_cont : ContinuousOn (gasperTerm q a (b' (b 1))) (Cycle.trace C) :=
      hG_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz ↦
        ⟨mem_closedBall_self hδ.le, hz⟩
    rw [← Cycle.integral_sub hf_cont hg_cont]
    refine (Cycle.norm_integral_le_of_norm_le_const hbound).trans_lt ?_
    calc L_C * (ε / (L_C + 1)) < (L_C + 1) * (ε / (L_C + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one L_C) (div_pos hε hL_pos)
      _ = ε := mul_div_cancel₀ ε hL_pos.ne'

/-- Evaluation of the specialized Gasper contour integral `\eqref{gci}` on any pole-separating
contour cycle `C` under `0 < ‖q‖ < 1` and the balancing condition `∏ i, a i * b i = q`. -/
theorem gasperIntegral {q : ℂ} {a b : Fin 3 → ℂ} {C : TauCeti.Contour.Cycle}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hbal : ∏ i : Fin 3, a i * b i = q)
    (hsep : SeparatesPoles q ![a 1, a 2] ![b 1, b 2] C) :
    contourIntegral C (gasperIntegrand q a b) = gasperRHS q a b := by
  have hprod_ne : ∏ i : Fin 3, a i * b i ≠ 0 := hbal.symm ▸ hq0
  have ha0 : ∀ i, a i ≠ 0 := fun i hi ↦
    hprod_ne <| Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_mul])
  have hb0 : ∀ j, b j ≠ 0 := fun j hj ↦
    hprod_ne <| Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, mul_zero])
  let b' : ℂ → Fin 3 → ℂ := fun t ↦ ![b 0 * b 1 * t⁻¹, t, b 2]
  have hb'1 : b' (b 1) = b := by
    ext i; fin_cases i
    · change b 0 * b 1 * (b 1)⁻¹ = b 0; field_simp [hb0 1]
    · rfl
    · rfl
  have hcont_LHS : ContinuousAt (fun t ↦ contourIntegral C (gasperIntegrand q a (b' t))) (b 1) :=
    continuousAt_contourIntegral_perturb hq0 hq1 ha0 hb0 hsep
  have hcont_RHS : ContinuousAt (fun t ↦ gasperRHS q a (b' t)) (b 1) := by
    have hPoch : ∀ {f : ℂ → ℂ}, ContinuousAt f (b 1) →
        ContinuousAt (fun t ↦ qPochhammerInf (f t) q) (b 1) := fun hf ↦
      (continuous_qPochhammerInf_left hq1).continuousAt.comp hf
    have hinv : ContinuousAt (fun t : ℂ ↦ t⁻¹) (b 1) := continuousAt_inv₀ (hb0 1)
    have hb0_inv : ContinuousAt (fun t ↦ (b' t 0)⁻¹) (b 1) :=
      (hinv.const_mul (b 0 * b 1)).inv₀
        (mul_ne_zero (mul_ne_zero (hb0 0) (hb0 1)) (inv_ne_zero (hb0 1)))
    have hnum := ((((hPoch (hb0_inv.const_mul (q * (a 0)⁻¹))).mul
        (hPoch (hb0_inv.const_mul (q * (a 1)⁻¹)))).mul
        (hPoch (hb0_inv.const_mul (q * (a 2)⁻¹)))).mul
      (hPoch (hinv.const_mul (q * (a 0)⁻¹)))).mul
      (continuousAt_const (y := qPochhammerInf (q * (a 0)⁻¹ * (b 2)⁻¹) q))
    have hden := (((hPoch (continuousAt_id.const_mul (a 1))).const_mul (qPochhammerInf q q)).mul
        (hPoch (continuousAt_id.const_mul (a 2)))).mul
      (continuousAt_const (y := qPochhammerInf (a 1 * b 2) q)) |>.mul
      (continuousAt_const (y := qPochhammerInf (a 2 * b 2) q))
    have hden_ne : qPochhammerInf q q *
        qPochhammerInf (a 1 * b' (b 1) 1) q * qPochhammerInf (a 2 * b' (b 1) 1) q *
        qPochhammerInf (a 1 * b' (b 1) 2) q * qPochhammerInf (a 2 * b' (b 1) 2) q ≠ 0 := by
      rw [hb'1]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (qPochhammerInf_ne_zero_of_norm_lt_one hq1 hq1)
        (separatesPoles_qPochhammerInf_ne_zero hq0 hq1 hsep 0 0))
        (separatesPoles_qPochhammerInf_ne_zero hq0 hq1 hsep 1 0))
        (separatesPoles_qPochhammerInf_ne_zero hq0 hq1 hsep 0 1))
        (separatesPoles_qPochhammerInf_ne_zero hq0 hq1 hsep 1 1)
    have hfun : (fun t ↦ gasperRHS q a (b' t)) = fun t ↦
        (qPochhammerInf (q * (a 0)⁻¹ * (b' t 0)⁻¹) q *
          qPochhammerInf (q * (a 1)⁻¹ * (b' t 0)⁻¹) q *
          qPochhammerInf (q * (a 2)⁻¹ * (b' t 0)⁻¹) q *
          qPochhammerInf (q * (a 0)⁻¹ * (b' t 1)⁻¹) q *
          qPochhammerInf (q * (a 0)⁻¹ * (b' t 2)⁻¹) q) /
        (qPochhammerInf q q *
          qPochhammerInf (a 1 * b' t 1) q * qPochhammerInf (a 2 * b' t 1) q *
          qPochhammerInf (a 1 * b' t 2) q * qPochhammerInf (a 2 * b' t 2) q) := by
      ext t; exact gasperRHS_def q a (b' t)
    rw [hfun]
    exact hnum.div hden hden_ne
  have hsep_ev : ∀ᶠ t in 𝓝 (b 1), SeparatesPoles q ![a 1, a 2] ![t, b 2] C :=
    separatesPoles_eventually hq0 hq1 hsep (fun i ↦ by fin_cases i <;> exact ha0 _)
      continuousAt_const ((continuousAt_pi.mpr fun j ↦ by
        fin_cases j <;> [exact continuousAt_id; exact continuousAt_const])) rfl rfl
  have hne0_ev : ∀ᶠ t in 𝓝 (b 1), t ≠ 0 := isOpen_compl_singleton.eventually_mem (hb0 1)
  have hS : (Set.range (fun m : ℤ ↦ b 2 * q ^ m)).Countable := Set.countable_range _
  have hfreq : ∃ᶠ t in 𝓝 (b 1),
      contourIntegral C (gasperIntegrand q a (b' t)) = gasperRHS q a (b' t) := by
    rw [Filter.frequently_iff]
    intro T hT
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hT (hsep_ev.and hne0_ev))
    obtain ⟨t, ht_compl, ht_ball⟩ :=
      (hS.dense_compl ℂ).exists_mem_open isOpen_ball ⟨b 1, mem_ball_self hδ⟩
    obtain ⟨ht_T, ht_sep, ht_ne0⟩ := hδ_sub ht_ball
    refine ⟨t, ht_T, ?_⟩
    have hbal_t : ∏ i : Fin 3, a i * b' t i = q := by
      rw [← hbal, Fin.prod_univ_three, Fin.prod_univ_three]; dsimp [b']; field_simp [ht_ne0]
    have hb12_t : ∀ m : ℤ, b' t 1 * (b' t 2)⁻¹ ≠ q ^ m := fun m hm ↦ ht_compl ⟨m, by
      change t * (b 2)⁻¹ = q ^ m at hm
      calc b 2 * q ^ m = b 2 * (t * (b 2)⁻¹) := by rw [hm]
        _ = t := by field_simp [hb0 2]⟩
    exact gasperIntegral_of_hb12 hq0 hq1 hbal_t ht_sep hb12_t
  simpa [hb'1] using tendsto_nhds_unique_of_frequently_eq hcont_LHS.tendsto hcont_RHS.tendsto hfreq

end Papers.arxiv_2606_29409
