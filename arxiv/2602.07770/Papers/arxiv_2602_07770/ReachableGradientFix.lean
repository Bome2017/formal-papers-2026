module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Kunisch, Donato Vásquez-Varas,
   "Structure Preserving Approximation of Semiconcave Functions", arXiv:2602.07770 (v2),
   https://arxiv.org/abs/2602.07770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2602_07770.Defs
public import Papers.arxiv_2602_07770.GradientConvergence
public import Papers.arxiv_2602_07770.ProbabilisticActive
public import Papers.arxiv_2602_07770.ViscosityHJB

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PaperLib.Analysis.Viscosity.Semijet

/-!
# Active-Gradient Counterexample and Smooth Bump Repair on Closure

Formalization in Lean with standard Lean axioms of the active-gradient reachability counterexample
and its smooth bump repair from Section 3 of
*Structure Preserving Approximation of Semiconcave Functions* (`arXiv:2602.07770v2`):

1. **Active-gradient counterexample**: the `n = 2` positive property on `ℝ^d`, the explicit
   `n = 3` counterexample on `ℝ¹` (`D^* v₃(0) = {-e, e}` while `∇ φ₂(0) = 0 ∉ D^* v₃(0)`), and
   its explicit 1D `expNegInvGlue` bump repair.
2. **General `C²` bump repair on `closure Ω`**: relative openness of `nonReachableActiveSet`,
   alternative active-index existence on `nonReachableActiveSet`, Lindelöf covering and smooth
   `expNegInvGlue` bump series construction producing a repaired `C²(closure Ω)` family
   preserving `minEnvelope` and forcing every active gradient into `reachableGradient`, and the
   resulting repaired HJB evaluation limit `F(x, ∇ v_{n,ε}(x)) → 0`.

## Main declarations

* `Papers.«arxiv-2602.07770».reachableGradient_mem_of_active_fin_two`,
  `Papers.«arxiv-2602.07770».counterexamplePhi`,
  `Papers.«arxiv-2602.07770».counterexampleDomain`,
  `Papers.«arxiv-2602.07770».isPaperDomain_counterexampleDomain`,
  `Papers.«arxiv-2602.07770».counterexamplePhi_contDiff`,
  `Papers.«arxiv-2602.07770».counterexamplePhi_contDiffOn`,
  `Papers.«arxiv-2602.07770».counterexample_minEnvelope_eq`,
  `Papers.«arxiv-2602.07770».counterexample_active_at_zero`,
  `Papers.«arxiv-2602.07770».counterexample_reachableGradient_zero`,
  `Papers.«arxiv-2602.07770».counterexample_hamiltonian_eval`,
  `Papers.«arxiv-2602.07770».counterexamplePhiRepaired`,
  `Papers.«arxiv-2602.07770».counterexamplePhiRepaired_props`
* `Papers.«arxiv-2602.07770».nonReachableActiveSet`,
  `Papers.«arxiv-2602.07770».exists_open_inter_eq_nonReachableActiveSet`,
  `Papers.«arxiv-2602.07770».isOpen_nonReachableActiveSet_subtype`,
  `Papers.«arxiv-2602.07770».exists_ne_eq_minEnvelope_of_mem_nonReachableActiveSet`,
  `Papers.«arxiv-2602.07770».exists_repaired_family_reachableGradient`,
  `Papers.«arxiv-2602.07770».tendsto_hamiltonian_smoothMinEnvelope_repaired_eq_zero`

## Source correspondence

Corresponds to `rem:counterexample` (lines 760–806) and `rem:FixingCounterExample`
(lines 892–918) in Section 3 of `main.tex` (`arXiv:2602.07770v2`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_07770

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

private lemma toDual_symm_innerSL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (v : E) : (InnerProductSpace.toDual ℝ E).symm (innerSL ℝ v) = v := by
  have heq : innerSL ℝ v = InnerProductSpace.toDual ℝ E v :=
    ContinuousLinearMap.ext fun w ↦ by simp [InnerProductSpace.toDual_apply_apply]
  rw [heq, LinearIsometryEquiv.symm_apply_apply]

private lemma isLocalMin_sub_gradient_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f g : E → ℝ} {y : E}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y)
    (hmin : IsLocalMin (fun z ↦ f z - g z) y) : ∇ g y = ∇ f y := by
  have hf0 := hmin.fderiv_eq_zero; rw [fderiv_fun_sub hf hg, sub_eq_zero] at hf0
  simp only [gradient, hf0]

private lemma exists_differentiableAt_in_open_ball {d : ℕ} {C : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsOpen Ω) (hv_sc : TauCeti.IsSemiConcaveOn C Ω v)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ Ω ∩ ball x r, DifferentiableAt ℝ v y := by
  obtain ⟨z, hz_Ω, hz_ball⟩ := Metric.mem_closure_iff.1 hx r hr
  have hmeas := (hΩ.inter isOpen_ball).measure_ne_zero volume
    ⟨z, hz_Ω, by rwa [mem_ball, dist_comm]⟩
  by_contra hno; push Not at hno
  have hae : ∀ᵐ y ∂volume, y ∉ Ω ∩ ball x r :=
    (hv_sc.ae_existsUnique_isSymmetric_isLittleO (μ := volume) hΩ).mono fun y hy ⟨hyΩ, hyb⟩ ↦
      hno y ⟨hyΩ, hyb⟩ (hy hyΩ).1
  exact hmeas (measure_eq_zero_iff_ae_notMem.2 hae)

/-! ### `n = 2` active-gradient property and the `n = 3` counterexample -/

section Counterexample

/-- For `n = 2` on any `ℝ^d`, every active index `i : Fin 2` of `minEnvelope φ` at `x ∈ Ω`
automatically satisfies `∇ (φ i) x ∈ reachableGradient Ω (minEnvelope φ) x`. -/
theorem reachableGradient_mem_of_active_fin_two {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    {φ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ∀ k, ContDiffOn ℝ 2 (φ k) (closure Ω))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) {i : Fin 2}
    (hi : φ i x = minEnvelope φ x) :
    ∇ (φ i) x ∈ reachableGradient Ω (minEnvelope φ) x := by
  let j : Fin 2 := 1 - i
  have hmin_pair : ∀ z, minEnvelope φ z = min (φ i z) (φ j z) := fun z ↦ by
    rw [minEnvelope_eq_inf' (by decide : 0 < 2)]
    fin_cases i
    · simp [j, Finset.inf'_insert, Finset.univ_fin2]
    · simpa [j, Finset.inf'_insert, Finset.univ_fin2] using min_comm (φ 0 z) (φ 1 z)
  have hcont : ∀ k : Fin 2, ContinuousAt (φ k) x := fun k ↦
    ((hφ k).mono subset_closure).continuousOn.continuousAt (hΩ.isOpen.mem_nhds hx)
  have hdiff : ∀ k : Fin 2, DifferentiableAt ℝ (φ k) x := fun k ↦
    ((hφ k).mono subset_closure).differentiableOn (by norm_num) x hx |>.differentiableAt
      (hΩ.isOpen.mem_nhds hx)
  by_cases hlt : φ i x < φ j x
  · have hlt_ev : ∀ᶠ z in 𝓝 x, φ i z < φ j z := by
      simpa [sub_neg] using ((hcont i).sub (hcont j)).tendsto.eventually
        (Iio_mem_nhds (sub_neg.2 hlt))
    have hev : minEnvelope φ =ᶠ[𝓝 x] φ i :=
      hlt_ev.mono fun z hz ↦ by rw [hmin_pair z, min_eq_left hz.le]
    rw [← hev.gradient_eq]
    exact gradient_mem_reachableGradient hx ((hdiff i).congr_of_eventuallyEq hev)
  · have hφ_eq : φ j x = φ i x := le_antisymm (not_lt.1 hlt)
      (by rw [hi]; exact minEnvelope_le φ x j)
    by_cases hgrad_eq : ∇ (φ i) x = ∇ (φ j) x
    · obtain ⟨L, C, _, hv_lip, hv_sc⟩ :=
        exists_lip_isSemiConcaveOn_minEnvelope hΩ (by decide : 1 ≤ 2) hφ
      obtain ⟨p, hp⟩ := reachableGradient_nonempty hΩ (hv_lip.mono subset_closure) hv_sc
        (subset_closure hx)
      obtain ⟨xs, hxs, hxlim, hglim⟩ := mem_reachableGradient_iff.1 hp
      have hgrad_all : ∀ k, ∇ (minEnvelope φ) (xs k) = ∇ (φ i) (xs k) ∨
          ∇ (minEnvelope φ) (xs k) = ∇ (φ j) (xs k) := fun k ↦ by
        have hloc : ∀ r : Fin 2, minEnvelope φ (xs k) = φ r (xs k) →
            ∇ (minEnvelope φ) (xs k) = ∇ (φ r) (xs k) := fun r hr ↦
          isLocalMin_sub_gradient_eq (((hφ r).mono subset_closure).differentiableOn (by norm_num)
            (xs k) (hxs k).1 |>.differentiableAt (hΩ.isOpen.mem_nhds (hxs k).1)) (hxs k).2
            (Eventually.of_forall fun z ↦ by
              simp only; linarith [minEnvelope_le φ z r, hr])
        rcases min_choice (φ i (xs k)) (φ j (xs k)) with h0 | h1
        · exact Or.inl (hloc i (by rw [hmin_pair, h0]))
        · exact Or.inr (hloc j (by rw [hmin_pair, h1]))
      have hlim_k : ∀ r : Fin 2, Tendsto (fun k ↦ ∇ (φ r) (xs k)) atTop (𝓝 (∇ (φ r) x)) :=
        fun r ↦ by
          have hc := ((continuousOn_gradWithin hΩ ((hφ r).of_le (by norm_num))).continuousAt
            (mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure)).tendsto.comp hxlim
          dsimp only [Function.comp_def] at hc
          simpa [gradWithin_eq_gradient hΩ.isOpen _ hx] using hc.congr fun k ↦
            gradWithin_eq_gradient hΩ.isOpen _ (hxs k).1
      have hp_eq : p = ∇ (φ i) x := by
        refine tendsto_nhds_unique hglim (Metric.tendsto_nhds.2 fun ε hε ↦ ?_)
        filter_upwards [Metric.tendsto_nhds.1 (hlim_k i) ε hε,
          Metric.tendsto_nhds.1 (hgrad_eq ▸ hlim_k j) ε hε] with k hk_i hk_j
        rcases hgrad_all k with h | h <;> rwa [h]
      rwa [← hp_eq]
    · set w := ∇ (φ j) x - ∇ (φ i) x
      have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hgrad_eq)))
      let ψ : ℝ → ℝ := fun t ↦ φ j (x + t • w) - φ i (x + t • w)
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
      have hψ0 : ψ 0 = 0 := by simp [ψ, hφ_eq]
      have hψ_deriv : HasDerivAt ψ (‖w‖ ^ 2) 0 := by
        have hj_x0 : HasFDerivAt (φ j)
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (∇ (φ j) x))
            (x + (0 : ℝ) • w) := by simpa using (hdiff j).hasGradientAt.hasFDerivAt
        have hi_x0 : HasFDerivAt (φ i)
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (∇ (φ i) x))
            (x + (0 : ℝ) • w) := by simpa using (hdiff i).hasGradientAt.hasFDerivAt
        have heq : ⟪∇ (φ j) x, w⟫_ℝ - ⟪∇ (φ i) x, w⟫_ℝ = ‖w‖ ^ 2 := by
          rw [← inner_sub_left, real_inner_self_eq_norm_sq]
        have h1 : HasDerivAt ψ
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (∇ (φ j) x)) w -
              (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (∇ (φ i) x)) w) 0 :=
          (hj_x0.comp_hasDerivAt 0 hline).fun_sub (hi_x0.comp_hasDerivAt 0 hline)
        rwa [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply, heq] at h1
      have hbd := (hψ_deriv.isLittleO).bound (half_pos hw_pos)
      have hΩ_t : ∀ᶠ t : ℝ in 𝓝 0, x + t • w ∈ Ω :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
          (hΩ.isOpen.mem_nhds (by simpa using hx))
      obtain ⟨r, hr, hr_sub⟩ := Metric.eventually_nhds_iff.1 (hbd.and hΩ_t)
      let tseq : ℕ → ℝ := fun k ↦ r / (2 * ((k : ℝ) + 1))
      let xs : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ x + tseq k • w
      have htseq_pos : ∀ k, 0 < tseq k := fun k ↦ by positivity
      have htseq_ball : ∀ k, dist (tseq k) 0 < r := fun k ↦ by
        rw [Real.dist_eq, sub_zero, abs_of_pos (htseq_pos k)]
        exact (div_le_div_of_nonneg_left hr.le (by positivity) (by linarith)).trans_lt
          (half_lt_self hr)
      have hxs_Ω : ∀ k, xs k ∈ Ω := fun k ↦ (hr_sub (htseq_ball k)).2
      have hxs_lt : ∀ k, φ i (xs k) < φ j (xs k) := fun k ↦ by
        have h1 := (hr_sub (htseq_ball k)).1
        rw [sub_zero, hψ0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (htseq_pos k), smul_eq_mul] at h1
        have h2 := (abs_le.1 h1).1
        have hpos_t : 0 < (‖w‖ ^ 2 / 2) * tseq k := mul_pos (half_pos hw_pos) (htseq_pos k)
        have : 0 < ψ (tseq k) := by linarith
        simpa [ψ, xs] using this
      have hxs_diff : ∀ k, DifferentiableAt ℝ (minEnvelope φ) (xs k) ∧
          ∇ (minEnvelope φ) (xs k) = ∇ (φ i) (xs k) := fun k ↦ by
        have hc_i := ((hφ i).mono subset_closure).continuousOn.continuousAt
          (hΩ.isOpen.mem_nhds (hxs_Ω k))
        have hc_j := ((hφ j).mono subset_closure).continuousOn.continuousAt
          (hΩ.isOpen.mem_nhds (hxs_Ω k))
        have hlt_ev : ∀ᶠ z in 𝓝 (xs k), φ i z < φ j z := by
          simpa [sub_neg] using (hc_i.sub hc_j).tendsto.eventually
            (Iio_mem_nhds (sub_neg.2 (hxs_lt k)))
        have hev : minEnvelope φ =ᶠ[𝓝 (xs k)] φ i :=
          hlt_ev.mono fun z hz ↦ by rw [hmin_pair z, min_eq_left hz.le]
        have hd_i := ((hφ i).mono subset_closure).differentiableOn (by norm_num) (xs k)
          (hxs_Ω k) |>.differentiableAt (hΩ.isOpen.mem_nhds (hxs_Ω k))
        exact ⟨hd_i.congr_of_eventuallyEq hev, hev.gradient_eq⟩
      have htseq_lim : Tendsto tseq atTop (𝓝 0) := by
        have h0 : Tendsto (fun k : ℕ ↦ (r / 2) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (r / 2)
        exact h0.congr fun k ↦ by simp only [tseq]; field_simp
      have hxs_lim : Tendsto xs atTop (𝓝 x) := by
        simpa [xs] using tendsto_const_nhds.add (htseq_lim.smul_const w)
      have hgrad_lim : Tendsto (fun k ↦ ∇ (minEnvelope φ) (xs k)) atTop (𝓝 (∇ (φ i) x)) := by
        have hc := ((continuousOn_gradWithin hΩ ((hφ i).of_le (by norm_num))).continuousAt
          (mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure)).tendsto.comp hxs_lim
        dsimp only [Function.comp_def] at hc
        rw [gradWithin_eq_gradient hΩ.isOpen _ hx] at hc
        exact hc.congr fun k ↦ by
          rw [gradWithin_eq_gradient hΩ.isOpen (φ i) (hxs_Ω k), (hxs_diff k).2]
      exact mem_reachableGradient_iff.2
        ⟨xs, fun k ↦ ⟨hxs_Ω k, (hxs_diff k).1⟩, hxs_lim, hgrad_lim⟩

/-- Explicit `n = 3` family on `ℝ¹` illustrating `∇ φ_2(0) ∉ reachableGradient`:
`φ_0(x) = -x`, `φ_1(x) = exp x - 1`, `φ_2(x) = -x^3`. -/
def counterexamplePhi : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ :=
  ![fun x ↦ -x 0, fun x ↦ Real.exp (x 0) - 1, fun x ↦ -(x 0) ^ 3]

/-- Domain `(-1, 1) ⊂ ℝ¹` for the `n = 3` HJB viscosity solution counterexample. -/
def counterexampleDomain : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo (-1 : ℝ) 1}

theorem isPaperDomain_counterexampleDomain : IsPaperDomain counterexampleDomain :=
  isPaperDomain_Ioo (by norm_num)

private lemma coord0_eq_inner (x : EuclideanSpace ℝ (Fin 1)) :
    x 0 = innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) x := by
  simp [EuclideanSpace.inner_single_left]

private lemma contDiff_coord0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by
  rw [show (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) =
    innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) from funext coord0_eq_inner]
  exact (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).contDiff

theorem counterexamplePhi_contDiff (i : Fin 3) : ContDiff ℝ ⊤ (counterexamplePhi i) := by
  fin_cases i
  · exact contDiff_coord0.neg
  · exact contDiff_coord0.exp.sub contDiff_const
  · exact (contDiff_coord0.pow 3).neg

theorem counterexamplePhi_contDiffOn (i : Fin 3) :
    ContDiffOn ℝ 2 (counterexamplePhi i) (closure counterexampleDomain) :=
  ((counterexamplePhi_contDiff i).of_le le_top).contDiffOn

/-- Exact piecewise evaluation of `minEnvelope counterexamplePhi` across `ℝ¹`. -/
theorem counterexample_minEnvelope_eq (x : EuclideanSpace ℝ (Fin 1)) :
    minEnvelope counterexamplePhi x =
      if x 0 ≤ 0 then Real.exp (x 0) - 1
      else if x 0 ≤ 1 then -x 0 else -(x 0) ^ 3 := by
  rw [minEnvelope_eq_inf' (by decide : 0 < 3)]
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 3 ↦ counterexamplePhi i x) =
      min (-x 0) (min (Real.exp (x 0) - 1) (-(x 0) ^ 3)) := by
    simp [Fin.univ_succ, counterexamplePhi]
  rw [hinf]; split_ifs with hx0 hx1
  · have hexp : Real.exp (x 0) - 1 ≤ 0 := sub_nonpos.2 (Real.exp_le_one_iff.2 hx0)
    have hneg : 0 ≤ -x 0 := neg_nonneg.2 hx0
    have hcube : 0 ≤ -(x 0) ^ 3 := neg_nonneg.2 (Odd.pow_nonpos (by decide) hx0)
    exact le_antisymm (min_le_of_right_le (min_le_left _ _))
      (le_min (hexp.trans hneg) (le_min le_rfl (hexp.trans hcube)))
  · have hx0_pos : 0 < x 0 := lt_of_not_ge hx0
    have hexp : 0 ≤ Real.exp (x 0) - 1 := sub_nonneg.2 (Real.one_le_exp hx0_pos.le)
    have hcube : -x 0 ≤ -(x 0) ^ 3 :=
      neg_le_neg (pow_le_of_le_one hx0_pos.le hx1 (by decide : 3 ≠ 0))
    exact le_antisymm (min_le_left _ _) (le_min le_rfl (le_min (by linarith) hcube))
  · have hx1_gt : 1 < x 0 := lt_of_not_ge hx1
    have hcube : -(x 0) ^ 3 ≤ -x 0 := neg_le_neg (le_self_pow₀ hx1_gt.le (by decide : 3 ≠ 0))
    have hexp : 0 ≤ Real.exp (x 0) - 1 := sub_nonneg.2 (Real.one_le_exp (by linarith))
    exact le_antisymm (min_le_of_right_le (min_le_right _ _))
      (le_min hcube (le_min (by linarith) le_rfl))

theorem counterexample_active_at_zero :
    ∀ i : Fin 3, counterexamplePhi i 0 = minEnvelope counterexamplePhi 0 := fun i ↦ by
  rw [counterexample_minEnvelope_eq]; fin_cases i <;> simp [counterexamplePhi]

private lemma grad_counterexamplePhi_zero_at (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ (counterexamplePhi 0) x = -EuclideanSpace.single 0 (1 : ℝ) := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hf : HasFDerivAt (counterexamplePhi 0) (-innerSL ℝ e) x := by
    have : counterexamplePhi 0 = fun z ↦ -innerSL ℝ e z :=
      funext fun z ↦ by simp [counterexamplePhi, coord0_eq_inner, e]
    rw [this]; exact (innerSL ℝ e).hasFDerivAt.neg
  rw [gradient, hf.fderiv, map_neg, toDual_symm_innerSL]

private lemma grad_counterexamplePhi_one_at (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ (counterexamplePhi 1) x = (Real.exp (x 0)) • EuclideanSpace.single 0 (1 : ℝ) := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hf : HasFDerivAt (counterexamplePhi 1) ((Real.exp (x 0)) • innerSL ℝ e) x := by
    have : counterexamplePhi 1 = fun z ↦ Real.exp (innerSL ℝ e z) - 1 :=
      funext fun z ↦ by simp [counterexamplePhi, coord0_eq_inner, e]
    rw [this]
    simpa [coord0_eq_inner, e] using
      ((Real.hasDerivAt_exp (innerSL ℝ e x)).comp_hasFDerivAt x
        (innerSL ℝ e).hasFDerivAt).sub_const 1
  rw [gradient, hf.fderiv, map_smul, toDual_symm_innerSL]

private lemma grad_counterexamplePhi_two_zero : ∇ (counterexamplePhi 2) 0 = 0 := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hf : HasFDerivAt (counterexamplePhi 2) (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) 0 := by
    have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ -((innerSL ℝ e z) ^ 3))
        (-(0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) 0 := by
      simpa [e] using ((hasDerivAt_pow 3
        (innerSL ℝ e (0 : EuclideanSpace ℝ (Fin 1)))).comp_hasFDerivAt
        (0 : EuclideanSpace ℝ (Fin 1)) (innerSL ℝ e).hasFDerivAt).fun_neg
    simpa [counterexamplePhi, coord0_eq_inner, e] using h0
  rw [gradient, hf.fderiv]; simp

private lemma counterexample_eventuallyEq_one {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 < 0) :
    minEnvelope counterexamplePhi =ᶠ[𝓝 x] counterexamplePhi 1 := by
  have hc : Continuous (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) := continuous_const
  filter_upwards [(isOpen_lt contDiff_coord0.continuous hc).mem_nhds hx] with y hy
  rw [counterexample_minEnvelope_eq, ite_eq_left hy.le]; rfl

private lemma counterexample_eventuallyEq_zero {x : EuclideanSpace ℝ (Fin 1)}
    (hx0 : 0 < x 0) (hx1 : x 0 < 1) :
    minEnvelope counterexamplePhi =ᶠ[𝓝 x] counterexamplePhi 0 := by
  have hc0 : Continuous (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) := continuous_const
  have hc1 : Continuous (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) := continuous_const
  have hopen := (isOpen_lt hc0 contDiff_coord0.continuous).inter
    (isOpen_lt contDiff_coord0.continuous hc1)
  filter_upwards [hopen.mem_nhds ⟨hx0, hx1⟩] with y hy
  rw [counterexample_minEnvelope_eq, ite_eq_right (not_le.2 hy.1), ite_eq_left hy.2.le]; rfl

/-- For `counterexamplePhi`, `D^* v₃(0) = {-e, e}` while `∇ φ₂(0) = 0 ∉ D^* v₃(0)`. -/
theorem counterexample_reachableGradient_zero :
    let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    reachableGradient counterexampleDomain (minEnvelope counterexamplePhi) 0 = {-e, e} ∧
      ∇ (counterexamplePhi 2) 0 = 0 ∧
      ∇ (counterexamplePhi 2) 0 ∉
        reachableGradient counterexampleDomain (minEnvelope counterexamplePhi) 0 := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he0 : e 0 = 1 := by simp [e, EuclideanSpace.single]
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hsub_neg :
      -e ∈ reachableGradient counterexampleDomain (minEnvelope counterexamplePhi) 0 := by
    let xs : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ (1 / ((k : ℝ) + 2)) • e
    have hxs_pos : ∀ k, 0 < xs k 0 := fun k ↦ by
      simp only [xs, PiLp.smul_apply, smul_eq_mul, he0, mul_one]; positivity
    have hxs_lt1 : ∀ k, xs k 0 < 1 := fun k ↦ by
      simp only [xs, PiLp.smul_apply, smul_eq_mul, he0, mul_one, one_div]
      rw [inv_lt_one_iff₀]; right; linarith
    have hxs_Ω : ∀ k, xs k ∈ counterexampleDomain := fun k ↦ ⟨by linarith [hxs_pos k], hxs_lt1 k⟩
    have hxs_ev : ∀ k, minEnvelope counterexamplePhi =ᶠ[𝓝 (xs k)] counterexamplePhi 0 :=
      fun k ↦ counterexample_eventuallyEq_zero (hxs_pos k) (hxs_Ω k).2
    have ht : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun k ↦ by
          dsimp [Function.comp_def]; push_cast; ring
    have hxs_lim : Tendsto xs atTop (𝓝 0) := by simpa [xs] using ht.smul_const e
    exact mem_reachableGradient_iff.2 ⟨xs, fun k ↦ ⟨hxs_Ω k,
      ((counterexamplePhi_contDiff 0).differentiable (by simp) (xs k)).congr_of_eventuallyEq
        (hxs_ev k)⟩, hxs_lim, tendsto_const_nhds.congr fun k ↦ by
      rw [(hxs_ev k).gradient_eq, grad_counterexamplePhi_zero_at]⟩
  have hsub_pos : e ∈ reachableGradient counterexampleDomain (minEnvelope counterexamplePhi) 0 := by
    let xs : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ (-1 / ((k : ℝ) + 2)) • e
    have hxs_neg : ∀ k, xs k 0 < 0 := fun k ↦ by
      simp only [xs, PiLp.smul_apply, smul_eq_mul, he0, mul_one]
      exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
    have hxs_Ω : ∀ k, xs k ∈ counterexampleDomain := fun k ↦ by
      simp only [counterexampleDomain, Set.mem_ofPred_eq, mem_Ioo, xs, PiLp.smul_apply,
        smul_eq_mul, he0, mul_one, neg_div]
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      have hlt : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one (by positivity)).2 (by linarith)
      exact ⟨by linarith, by linarith⟩
    have hxs_ev : ∀ k, minEnvelope counterexamplePhi =ᶠ[𝓝 (xs k)] counterexamplePhi 1 :=
      fun k ↦ counterexample_eventuallyEq_one (hxs_neg k)
    have ht : Tendsto (fun k : ℕ ↦ -1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ -((1 : ℝ) / ((k : ℝ) + 1 + 1))) atTop (𝓝 0) := by
        simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)).neg
      exact h0.congr fun k ↦ by ring
    have hxs_lim : Tendsto xs atTop (𝓝 0) := by simpa [xs] using ht.smul_const e
    have hexp : Tendsto (fun k ↦ Real.exp (xs k 0)) atTop (𝓝 1) := by
      simpa [Function.comp_def, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp
        ((contDiff_coord0.continuous.tendsto 0).comp hxs_lim)
    have hexp_smul : Tendsto (fun k ↦ Real.exp (xs k 0) • e) atTop (𝓝 e) := by
      simpa using hexp.smul_const e
    exact mem_reachableGradient_iff.2 ⟨xs, fun k ↦ ⟨hxs_Ω k,
      ((counterexamplePhi_contDiff 1).differentiable (by simp) (xs k)).congr_of_eventuallyEq
        (hxs_ev k)⟩, hxs_lim, hexp_smul.congr fun k ↦ by
      rw [(hxs_ev k).gradient_eq, grad_counterexamplePhi_one_at]⟩
  have hsub :
      reachableGradient counterexampleDomain (minEnvelope counterexamplePhi) 0 ⊆ {-e, e} := by
    intro p hp; obtain ⟨xs, hxs, hxlim, hglim⟩ := mem_reachableGradient_iff.1 hp
    have hne0 : ∀ k, xs k 0 ≠ 0 := fun k hk0 ↦ by
      have hxsk0 : xs k = 0 := by ext i; fin_cases i; exact hk0
      have hdk :
          DifferentiableAt ℝ (minEnvelope counterexamplePhi) (0 : EuclideanSpace ℝ (Fin 1)) :=
        hxsk0 ▸ (hxs k).2
      have hline0 : HasDerivAt (fun t : ℝ ↦ t • e) e 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
      have hdk0 : HasFDerivAt (minEnvelope counterexamplePhi)
          (fderiv ℝ (minEnvelope counterexamplePhi) ((0 : ℝ) • e)) ((0 : ℝ) • e) := by
        simpa using hdk.hasFDerivAt
      have h0d := hdk0.comp_hasDerivAt 0 hline0
      have hevL : (fun t : ℝ ↦ minEnvelope counterexamplePhi (t • e)) =ᶠ[𝓝[<] 0]
          fun t ↦ Real.exp t - 1 := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
        rw [counterexample_minEnvelope_eq]; simp [PiLp.smul_apply, he0, ht.le]
      have hevR : (fun t : ℝ ↦ minEnvelope counterexamplePhi (t • e)) =ᶠ[𝓝[>] 0]
          fun t ↦ -t := by
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
        rw [counterexample_minEnvelope_eq]; simp [PiLp.smul_apply, he0, ht.1.not_ge, ht.2.le]
      have hL := (h0d.hasDerivWithinAt (s := Iio 0)).congr_of_eventuallyEq hevL.symm
        (by simp [counterexample_minEnvelope_eq])
      have hR := (h0d.hasDerivWithinAt (s := Ioi 0)).congr_of_eventuallyEq hevR.symm
        (by simp [counterexample_minEnvelope_eq])
      have hL_val : (fderiv ℝ (minEnvelope counterexamplePhi) ((0 : ℝ) • e)) e = 1 := by
        have hclm := (uniqueDiffWithinAt_Iio 0).eq hL (by
          have hexp : HasDerivWithinAt (fun t : ℝ ↦ Real.exp t - 1) (Real.exp 0) (Iio 0) 0 :=
            ((Real.hasDerivAt_exp (0 : ℝ)).sub_const 1).hasDerivWithinAt
          rwa [Real.exp_zero] at hexp)
        simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hclm
      have hR_val : (fderiv ℝ (minEnvelope counterexamplePhi) ((0 : ℝ) • e)) e = -1 := by
        have hclm := (uniqueDiffWithinAt_Ioi 0).eq hR
          (hasDerivAt_id (0 : ℝ)).neg.hasDerivWithinAt
        simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hclm
      linarith
    by_cases hneg_freq : ∃ᶠ k in atTop, xs k 0 < 0
    · obtain ⟨φ, hφ_mono, hφ_neg⟩ := extraction_of_frequently_atTop hneg_freq
      have hexp : Tendsto (fun m ↦ Real.exp (xs (φ m) 0)) atTop (𝓝 1) := by
        simpa [Function.comp_def, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp
          ((contDiff_coord0.continuous.tendsto 0).comp (hxlim.comp hφ_mono.tendsto_atTop))
      have hexp_smul : Tendsto (fun m ↦ Real.exp (xs (φ m) 0) • e) atTop (𝓝 e) := by
        simpa using hexp.smul_const e
      have hp_eq : p = e := tendsto_nhds_unique (hglim.comp hφ_mono.tendsto_atTop)
        (hexp_smul.congr fun m ↦ by
          dsimp only [Function.comp_def]
          rw [(counterexample_eventuallyEq_one (hφ_neg m)).gradient_eq,
            grad_counterexamplePhi_one_at])
      simp [hp_eq]
    · have hev_pos : ∀ᶠ k in atTop, 0 < xs k 0 := (Filter.not_frequently.1 hneg_freq).mono
        fun k hk ↦ lt_of_le_of_ne (not_lt.1 hk) (hne0 k).symm
      have hp_eq : p = -e := tendsto_nhds_unique hglim (tendsto_const_nhds.congr'
        (hev_pos.mono fun k hk ↦ by
          have heq : ∇ (minEnvelope counterexamplePhi) (xs k) = -e := by
            rw [(counterexample_eventuallyEq_zero hk (hxs k).1.2).gradient_eq,
              grad_counterexamplePhi_zero_at]
          exact heq.symm))
      simp [hp_eq]
  have hset_eq : reachableGradient counterexampleDomain (minEnvelope counterexamplePhi) 0 =
      {-e, e} := Subset.antisymm hsub (by rintro p (rfl | rfl); exacts [hsub_neg, hsub_pos])
  have h0_not : (0 : EuclideanSpace ℝ (Fin 1)) ∉ ({-e, e} : Set (EuclideanSpace ℝ (Fin 1))) := by
    rintro (h | h) <;> have := congrArg norm h <;> simp [he_norm] at this
  exact ⟨hset_eq, grad_counterexamplePhi_two_zero, by
    rwa [hset_eq, grad_counterexamplePhi_two_zero]⟩

/-- For the Hamiltonian `F(p) = ‖p‖ - 1`, `F (∇ φ₂(0)) = -1 ≠ 0` while `F p = 0` on
`reachableGradient counterexampleDomain (minEnvelope counterexamplePhi) 0`. -/
theorem counterexample_hamiltonian_eval :
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ ‖p‖ - 1
    F (∇ (counterexamplePhi 2) 0) = -1 ∧
      ∀ p ∈ reachableGradient counterexampleDomain (minEnvelope counterexamplePhi) 0, F p = 0 := by
  intro F
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  refine ⟨by rw [counterexample_reachableGradient_zero.2.1]; simp [F], fun p hp ↦ ?_⟩
  rw [counterexample_reachableGradient_zero.1] at hp
  rcases hp with rfl | rfl <;> simp [F]

/-- Explicit 1D smooth bump repair for `counterexamplePhi`, modifying `φ₂` by
`expNegInvGlue (1 - ‖(2 : ℝ) • x‖ ^ 2)`. -/
def counterexamplePhiRepaired : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ :=
  ![counterexamplePhi 0, counterexamplePhi 1,
    fun x ↦ counterexamplePhi 2 x + expNegInvGlue (1 - ‖(2 : ℝ) • x‖ ^ 2)]

theorem counterexamplePhiRepaired_props :
    (∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (counterexamplePhiRepaired i)) ∧
    (∀ x : EuclideanSpace ℝ (Fin 1),
      minEnvelope counterexamplePhiRepaired x = minEnvelope counterexamplePhi x) ∧
    (∀ i : Fin 3, ∀ x ∈ counterexampleDomain,
      counterexamplePhiRepaired i x = minEnvelope counterexamplePhi x →
      ∇ (counterexamplePhiRepaired i) x ∈
        reachableGradient counterexampleDomain (minEnvelope counterexamplePhi) x) := by
  have hbump_cd : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ expNegInvGlue (1 - ‖(2 : ℝ) • x‖ ^ 2)) :=
    (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.sub
      ((contDiff_norm_sq ℝ).comp (contDiff_id.const_smul (2 : ℝ))))
  have h2_gt : ∀ x ∈ counterexampleDomain,
      minEnvelope counterexamplePhi x < counterexamplePhiRepaired 2 x := fun x hx ↦ by
    have hnorm_sq : ‖(2 : ℝ) • x‖ ^ 2 = (2 * x 0) ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, EuclideanSpace.norm_sq_eq]
      simp; ring
    rw [counterexample_minEnvelope_eq]
    change _ < -(x 0) ^ 3 + expNegInvGlue (1 - ‖(2 : ℝ) • x‖ ^ 2)
    by_cases h0 : x 0 = 0
    · have hglue_pos : 0 < expNegInvGlue (1 - ‖(2 : ℝ) • x‖ ^ 2) :=
        expNegInvGlue.pos_of_pos (by rw [hnorm_sq, h0]; norm_num)
      simp [h0]; linarith
    · have hglue_nn := expNegInvGlue.nonneg (1 - ‖(2 : ℝ) • x‖ ^ 2)
      rcases lt_or_gt_of_ne h0 with hxneg | hxpos
      · have hexp_neg : Real.exp (x 0) - 1 < 0 := sub_neg.2 (Real.exp_lt_one_iff.2 hxneg)
        have hcube_nn : 0 ≤ -(x 0) ^ 3 := neg_nonneg.2 (Odd.pow_nonpos (by decide) hxneg.le)
        rw [ite_eq_left hxneg.le]; linarith
      · have hcube_gt : -x 0 < -(x 0) ^ 3 := by
          have : (x 0) ^ 3 < x 0 := by nlinarith [sq_nonneg (x 0), hx.2]
          linarith
        rw [ite_eq_right hxpos.not_ge, ite_eq_left hx.2.le]; linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact (counterexamplePhi_contDiff 0).of_le le_top
    · exact (counterexamplePhi_contDiff 1).of_le le_top
    · exact ((counterexamplePhi_contDiff 2).of_le le_top).add hbump_cd
  · intro x; refine le_antisymm ?_ ?_
    · by_cases hxdom : x ∈ counterexampleDomain
      · rcases le_or_gt (x 0) 0 with hxle | hxpos
        · refine (minEnvelope_le counterexamplePhiRepaired x 1).trans_eq ?_
          rw [counterexample_minEnvelope_eq, ite_eq_left hxle]; rfl
        · refine (minEnvelope_le counterexamplePhiRepaired x 0).trans_eq ?_
          rw [counterexample_minEnvelope_eq, ite_eq_right hxpos.not_ge, ite_eq_left hxdom.2.le]; rfl
      · have hnorm_ge : 1 ≤ ‖(2 : ℝ) • x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          have heq : ‖x‖ = |x 0| := by
            have := congrArg Real.sqrt (by simp [EuclideanSpace.norm_sq_eq] : ‖x‖ ^ 2 = x 0 ^ 2)
            rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at this
          have h1 : 1 ≤ ‖x‖ := by
            rw [heq]; by_contra hlt; push Not at hlt; exact hxdom (abs_lt.1 hlt)
          linarith
        have hglue0 := expNegInvGlue.zero_of_nonpos
          (by nlinarith [norm_nonneg ((2 : ℝ) • x)] : 1 - ‖(2 : ℝ) • x‖ ^ 2 ≤ 0)
        refine le_minEnvelope (by decide : 1 ≤ 3) fun i ↦ ?_
        have hle := minEnvelope_le counterexamplePhiRepaired x i
        have hre : counterexamplePhiRepaired i x = counterexamplePhi i x := by
          fin_cases i
          · rfl
          · rfl
          · change counterexamplePhi 2 x + expNegInvGlue (1 - ‖(2 : ℝ) • x‖ ^ 2) =
              counterexamplePhi 2 x
            rw [hglue0, add_zero]
        rw [← hre]
        exact hle
    · refine le_minEnvelope (by decide : 1 ≤ 3) fun i ↦ ?_
      have hle := minEnvelope_le counterexamplePhi x i
      fin_cases i
      · exact hle
      · exact hle
      · exact hle.trans (le_add_of_nonneg_right (expNegInvGlue.nonneg _))
  · intro i x hx hact; fin_cases i
    · have hge0 : x 0 ≥ 0 := by
        by_contra hlt; push Not at hlt
        rw [counterexample_minEnvelope_eq, ite_eq_left hlt.le] at hact
        change -x 0 = Real.exp (x 0) - 1 at hact
        linarith [sub_neg.2 (Real.exp_lt_one_iff.2 hlt)]
      rcases eq_or_lt_of_le hge0 with hx0 | hxpos
      · have hx_zero : x = 0 := by ext k; fin_cases k; exact hx0.symm
        subst hx_zero
        dsimp only
        change ∇ (counterexamplePhi 0) 0 ∈
          reachableGradient counterexampleDomain (minEnvelope counterexamplePhi) 0
        rw [grad_counterexamplePhi_zero_at, counterexample_reachableGradient_zero.1]; simp
      · have hev := counterexample_eventuallyEq_zero hxpos hx.2
        have hd :=
          ((counterexamplePhi_contDiff 0).differentiable (by simp) x).congr_of_eventuallyEq hev
        dsimp only
        change ∇ (counterexamplePhi 0) x ∈
          reachableGradient counterexampleDomain (minEnvelope counterexamplePhi) x
        rw [← hev.gradient_eq]
        exact gradient_mem_reachableGradient hx hd
    · have hle0 : x 0 ≤ 0 := by
        by_contra hlt; push Not at hlt
        rw [counterexample_minEnvelope_eq, ite_eq_right hlt.not_ge, ite_eq_left hx.2.le] at hact
        change Real.exp (x 0) - 1 = -x 0 at hact
        linarith [sub_pos.2 (Real.one_lt_exp_iff.2 hlt)]
      rcases eq_or_lt_of_le hle0 with hx0 | hxneg
      · have hx_zero : x = 0 := by ext k; fin_cases k; exact hx0
        subst hx_zero
        dsimp only
        change ∇ (counterexamplePhi 1) 0 ∈
          reachableGradient counterexampleDomain (minEnvelope counterexamplePhi) 0
        rw [grad_counterexamplePhi_one_at, counterexample_reachableGradient_zero.1]; simp
      · have hev := counterexample_eventuallyEq_one hxneg
        have hd :=
          ((counterexamplePhi_contDiff 1).differentiable (by simp) x).congr_of_eventuallyEq hev
        dsimp only
        change ∇ (counterexamplePhi 1) x ∈
          reachableGradient counterexampleDomain (minEnvelope counterexamplePhi) x
        rw [← hev.gradient_eq]
        exact gradient_mem_reachableGradient hx hd
    · exact absurd hact (h2_gt x hx).ne'

end Counterexample

/-! ### General `C²` bump repair on `closure Ω` -/

section GeneralBumpRepair

/-- The set of points in `closure Ω` where `gradWithin Ω (φ i) x` lies outside
`reachableGradient Ω (minEnvelope φ) x`. -/
def nonReachableActiveSet {d n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin n) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ closure Ω | gradWithin Ω (φ i) x ∉ reachableGradient Ω (minEnvelope φ) x}

/-- Definitional unfolding of `nonReachableActiveSet`. -/
theorem nonReachableActiveSet_def {d n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin n) :
    nonReachableActiveSet Ω φ i =
      {x ∈ closure Ω | gradWithin Ω (φ i) x ∉ reachableGradient Ω (minEnvelope φ) x} := rfl

/-- Membership characterization for `nonReachableActiveSet`. -/
@[simp, grind =]
theorem mem_nonReachableActiveSet_iff {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {i : Fin n}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ nonReachableActiveSet Ω φ i ↔
      x ∈ closure Ω ∧ gradWithin Ω (φ i) x ∉ reachableGradient Ω (minEnvelope φ) x := Iff.rfl

private lemma exists_ball_sub_nonReachableActiveSet {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ∀ k, ContDiffOn ℝ 2 (φ k) (closure Ω))
    (i : Fin n) {xbar : EuclideanSpace ℝ (Fin d)} (hxbar : xbar ∈ nonReachableActiveSet Ω φ i) :
    ∃ δ > 0, δ ≤ 1 ∧ closure Ω ∩ ball xbar δ ⊆ nonReachableActiveSet Ω φ i := by
  by_contra hno; push Not at hno
  choose xs hxs_mem hxs_reach using fun m : ℕ ↦
    show ∃ x ∈ closure Ω ∩ ball xbar (1 / ((m : ℝ) + 1)),
        gradWithin Ω (φ i) x ∈ reachableGradient Ω (minEnvelope φ) x from by
      obtain ⟨x, hx_int, hx_not⟩ := Set.not_subset.1 (hno (1 / ((m : ℝ) + 1)) (by positivity)
        ((div_le_one (by positivity)).2 (by linarith)))
      exact ⟨x, hx_int, by by_contra hnot; exact hx_not ⟨hx_int.1, hnot⟩⟩
  choose zs hzs_Ω hzs_dist hzs_diff hzs_gdist using fun m : ℕ ↦
    show ∃ y ∈ Ω, dist y (xs m) < 1 / ((m : ℝ) + 1) ∧ DifferentiableAt ℝ (minEnvelope φ) y ∧
        dist (∇ (minEnvelope φ) y) (gradWithin Ω (φ i) (xs m)) < 1 / ((m : ℝ) + 1) from by
      obtain ⟨ys, hys, hys_lim, hyg_lim⟩ := mem_reachableGradient_iff.1 (hxs_reach m)
      obtain ⟨k, hk1, hk2⟩ := (((Metric.tendsto_nhds.1 hys_lim) (1 / ((m : ℝ) + 1))
        (by positivity)).and ((Metric.tendsto_nhds.1 hyg_lim) (1 / ((m : ℝ) + 1))
        (by positivity))).exists
      exact ⟨ys k, (hys k).1, hk1, (hys k).2, hk2⟩
  have hxs_lim : Tendsto xs atTop (𝓝 xbar) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    exact ((mem_ball.1 (hxs_mem m).2).trans_le
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm))).trans hN
  have hzs_lim : Tendsto zs atTop (𝓝 xbar) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    filter_upwards [Metric.tendsto_nhds.1 hxs_lim (ε / 2) (half_pos hε),
      Filter.eventually_ge_atTop N] with m hxm hm
    have hdm := (hzs_dist m).trans ((one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hm)).trans_lt hN)
    exact (dist_triangle (zs m) (xs m) xbar).trans_lt (by linarith)
  have hgrad_xs : Tendsto (fun m ↦ gradWithin Ω (φ i) (xs m)) atTop
      (𝓝 (gradWithin Ω (φ i) xbar)) :=
    ((continuousOn_gradWithin hΩ ((hφ i).of_le (by norm_num))).continuousWithinAt
      hxbar.1).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxs_lim
        (Eventually.of_forall fun m ↦ (hxs_mem m).1))
  have hgrad_zs : Tendsto (fun m ↦ ∇ (minEnvelope φ) (zs m)) atTop
      (𝓝 (gradWithin Ω (φ i) xbar)) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    filter_upwards [Metric.tendsto_nhds.1 hgrad_xs (ε / 2) (half_pos hε),
      Filter.eventually_ge_atTop N] with m hm_gx hm
    have hd1 := (hzs_gdist m).trans ((one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hm)).trans_lt hN)
    exact (dist_triangle (∇ (minEnvelope φ) (zs m)) (gradWithin Ω (φ i) (xs m))
      (gradWithin Ω (φ i) xbar)).trans_lt (by linarith)
  exact hxbar.2 (mem_reachableGradient_iff.2 ⟨zs, fun m ↦ ⟨hzs_Ω m, hzs_diff m⟩, hzs_lim, hgrad_zs⟩)

/-- `nonReachableActiveSet Ω φ i` is relatively open in `closure Ω`: there exists an open set
`U ⊆ ℝ^d` such that `nonReachableActiveSet Ω φ i = closure Ω ∩ U`. -/
theorem exists_open_inter_eq_nonReachableActiveSet {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ∀ k, ContDiffOn ℝ 2 (φ k) (closure Ω))
    (i : Fin n) :
    ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧
      nonReachableActiveSet Ω φ i = closure Ω ∩ U := by
  choose δ hδ_pos _ hδ_sub using
    fun x : ↥(nonReachableActiveSet Ω φ i) ↦ exists_ball_sub_nonReachableActiveSet hΩ hφ i x.2
  refine ⟨⋃ x : ↥(nonReachableActiveSet Ω φ i), ball x.1 (δ x),
    isOpen_iUnion fun _ ↦ isOpen_ball, Subset.antisymm ?_ ?_⟩
  · exact fun x hx ↦ ⟨hx.1, mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hδ_pos ⟨x, hx⟩)⟩⟩
  · rintro x ⟨hx_clos, hxU⟩; obtain ⟨y, hy⟩ := mem_iUnion.1 hxU; exact hδ_sub y ⟨hx_clos, hy⟩

/-- Relative openness of `nonReachableActiveSet Ω φ i` in the subtype topology of `closure Ω`. -/
theorem isOpen_nonReachableActiveSet_subtype {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ∀ k, ContDiffOn ℝ 2 (φ k) (closure Ω))
    (i : Fin n) : IsOpen {x : ↥(closure Ω) | x.1 ∈ nonReachableActiveSet Ω φ i} := by
  obtain ⟨U, hU, hEq⟩ := exists_open_inter_eq_nonReachableActiveSet hΩ hφ i
  have hsub : {x : ↥(closure Ω) | x.1 ∈ nonReachableActiveSet Ω φ i} = Subtype.val ⁻¹' U := by
    ext x; simp [hEq]
  rw [hsub]; exact hU.preimage continuous_subtype_val

/-- On `nonReachableActiveSet Ω φ i`, every point `x` admits an active index `j ≠ i` with
`φ j x = minEnvelope φ x` and `gradWithin Ω (φ j) x ∈ reachableGradient Ω (minEnvelope φ) x`. -/
theorem exists_ne_eq_minEnvelope_of_mem_nonReachableActiveSet {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n)
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ∀ k, ContDiffOn ℝ 2 (φ k) (closure Ω))
    {i : Fin n} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ nonReachableActiveSet Ω φ i) :
    ∃ j : Fin n, j ≠ i ∧ φ j x = minEnvelope φ x ∧
      gradWithin Ω (φ j) x ∈ reachableGradient Ω (minEnvelope φ) x := by
  let a : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦ φ k x
  let I : Finset (Fin n) := activeIndices a
  have hnotI : ∀ k ∉ I, minEnvelope φ x < φ k x := fun k hk ↦
    lt_of_le_of_ne (minEnvelope_le φ x k) fun heq ↦ hk ((mem_activeIndices_iff a k).2
      (by simpa [a, minEnvelope_def] using heq))
  obtain ⟨L, C, _, hv_lip, hv_sc⟩ := exists_lip_isSemiConcaveOn_minEnvelope hΩ hn hφ
  choose rk hrk_pos hrk_lt using fun k : Fin n ↦
    show ∃ r > 0, ∀ y ∈ closure Ω ∩ ball x r, k ∉ I → minEnvelope φ y < φ k y from by
      by_cases hk : k ∈ I
      · exact ⟨1, zero_lt_one, fun _ _ hno ↦ absurd hk hno⟩
      · have hcont_diff := (hv_lip.continuousOn.continuousWithinAt hx.1).sub
          (((hφ k).continuousOn).continuousWithinAt hx.1)
        obtain ⟨r, hr, hr_lt⟩ := Metric.mem_nhdsWithin_iff.1
          (hcont_diff.tendsto.eventually (Iio_mem_nhds (sub_neg.2 (hnotI k hk))))
        exact ⟨r, hr, fun y hy _ ↦ sub_neg.1 (hr_lt ⟨hy.2, hy.1⟩)⟩
  let δ := (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ rk
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).2 fun k _ ↦ hrk_pos k
  have hδ_lt : ∀ y ∈ Ω ∩ ball x δ, ∀ k ∉ I, minEnvelope φ y < φ k y := fun y hy k hk ↦
    hrk_lt k y ⟨subset_closure hy.1, ball_subset_ball (Finset.inf'_le rk (Finset.mem_univ k)) hy.2⟩
      hk
  choose ys hys_mem hys_diff using fun m : ℕ ↦ exists_differentiableAt_in_open_ball
    hΩ.isOpen hv_sc hx.1 (lt_min hδ_pos (by positivity : (0 : ℝ) < 1 / (m + 1)))
  choose js hjs_I hjs_eq using fun m : ℕ ↦ show ∃ j ∈ I, minEnvelope φ (ys m) = φ j (ys m) from by
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf'
      (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (fun j : Fin n ↦ φ j (ys m))
    have hmin_j : minEnvelope φ (ys m) = φ j (ys m) := by rw [minEnvelope_eq_inf' hn, hj]
    refine ⟨j, ?_, hmin_j⟩
    by_contra hjI
    linarith [hδ_lt (ys m) ⟨(hys_mem m).1, ball_subset_ball (min_le_left _ _) (hys_mem m).2⟩ j hjI]
  obtain ⟨j, hj_inf⟩ := Finite.exists_infinite_fiber js
  obtain ⟨σ, hσ_mono, hσ_eq⟩ := extraction_of_frequently_atTop
    (Filter.frequently_atTop.2 fun N ↦ by
      obtain ⟨m, hm_set, hm_ge⟩ := (Set.infinite_coe_iff.1 hj_inf).exists_gt N
      exact ⟨m, hm_ge.le, hm_set⟩)
  have hσ_j : ∀ m, js (σ m) = j := fun m ↦ hσ_eq m
  have hjI : j ∈ I := by have := hjs_I (σ 0); rwa [hσ_j 0] at this
  have hj_eq_x : φ j x = minEnvelope φ x := by
    simpa [a, minEnvelope_def] using ((mem_activeIndices_iff a j).1 hjI).symm
  have hys_lim : Tendsto (ys ∘ σ) atTop (𝓝 x) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [hσ_mono.tendsto_atTop.eventually (Filter.eventually_ge_atTop N)] with m hm
    exact (((mem_ball.1 (hys_mem (σ m)).2).trans_le (min_le_right _ _)).trans_le
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm))).trans hN
  have hgrad_sub : ∀ m, ∇ (minEnvelope φ) (ys (σ m)) = gradWithin Ω (φ j) (ys (σ m)) := fun m ↦ by
    rw [gradWithin_eq_gradient hΩ.isOpen _ (hys_mem (σ m)).1]
    have hjm : minEnvelope φ (ys (σ m)) = φ j (ys (σ m)) := by
      have h1 := hjs_eq (σ m); rwa [hσ_j m] at h1
    exact isLocalMin_sub_gradient_eq (((hφ j).mono subset_closure).differentiableOn (by norm_num)
      (ys (σ m)) (hys_mem (σ m)).1 |>.differentiableAt (hΩ.isOpen.mem_nhds (hys_mem (σ m)).1))
      (hys_diff (σ m)) (Eventually.of_forall fun z ↦ by
        simp only; linarith [minEnvelope_le φ z j, hjm])
  have hgrad_lim : Tendsto (fun m ↦ ∇ (minEnvelope φ) (ys (σ m))) atTop
      (𝓝 (gradWithin Ω (φ j) x)) :=
    ((continuousOn_gradWithin hΩ ((hφ j).of_le (by norm_num))).continuousWithinAt hx.1).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hys_lim
        (Eventually.of_forall fun m ↦ subset_closure (hys_mem (σ m)).1)) |>.congr
      fun m ↦ (hgrad_sub m).symm
  have hj_reach : gradWithin Ω (φ j) x ∈ reachableGradient Ω (minEnvelope φ) x :=
    mem_reachableGradient_iff.2 ⟨ys ∘ σ, fun m ↦ ⟨(hys_mem (σ m)).1, hys_diff (σ m)⟩,
      hys_lim, hgrad_lim⟩
  exact ⟨j, fun heq ↦ hx.2 (heq ▸ hj_reach), hj_eq_x, hj_reach⟩

private def bumpNu {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ := expNegInvGlue (1 - ‖x‖ ^ 2)

private lemma contDiff_bumpNu {d : ℕ} : ContDiff ℝ (⊤ : ℕ∞) (bumpNu (d := d)) :=
  (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.sub (contDiff_norm_sq ℝ))

private lemma bumpNu_pos_of_mem_ball {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ ball 0 1) : 0 < bumpNu x :=
  expNegInvGlue.pos_of_pos (by rw [mem_ball, dist_zero_right] at hx; nlinarith [norm_nonneg x])

private lemma bumpNu_eq_zero_of_notMem_ball {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ ball 0 1) : bumpNu x = 0 :=
  expNegInvGlue.zero_of_nonpos (by rw [mem_ball, dist_zero_right, not_lt] at hx; nlinarith)

private lemma exists_bound_iteratedFDeriv_bumpNu {d : ℕ} (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ k (bumpNu (d := d)) x‖ ≤ M := by
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖iteratedFDeriv ℝ k bumpNu x‖) :=
    ((contDiff_bumpNu (d := d)).continuous_iteratedFDeriv (by simp)).norm
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
    1).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  · exact ((le_abs_self _).trans (hM₀ x hx)).trans (le_max_left _ _)
  · let U : Set (EuclideanSpace ℝ (Fin d)) := (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ
    have hU_open : IsOpen U := isClosed_closedBall.isOpen_compl
    have hxU : x ∈ U := by simpa [U] using hx
    have heq_on : Set.EqOn (bumpNu (d := d)) (fun _ ↦ (0 : ℝ)) U := fun y hy ↦
      bumpNu_eq_zero_of_notMem_ball fun hmem ↦ hy (ball_subset_closedBall hmem)
    have hid : iteratedFDeriv ℝ k (bumpNu (d := d)) x = 0 := by
      rw [← iteratedFDerivWithin_eq_iteratedFDeriv hU_open.uniqueDiffOn
        (((contDiff_bumpNu (d := d)).of_le (by simp)).contDiffAt) hxU,
        iteratedFDerivWithin_congr heq_on hxU k, iteratedFDerivWithin_fun_zero]
      simp
    rw [hid, norm_zero]
    exact le_max_right _ _

private def bumpTerm {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (δ c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := c * bumpNu (δ⁻¹ • (x - x₀))

private lemma norm_iteratedFDeriv_bumpTerm_le {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) (j k : ℕ) (hk : k ≤ 2)
    {M : ℝ} (hM : ∀ z : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ k bumpNu z‖ ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ k (bumpTerm x₀ δ (δ ^ 2 / (2 : ℝ) ^ j)) x‖ ≤ (1 / (2 : ℝ) ^ j) * M := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ bumpNu (δ⁻¹ • z)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
    (contDiff_bumpNu (d := d)).comp (contDiff_id.const_smul δ⁻¹)
  have hterm_eq : bumpTerm x₀ δ (δ ^ 2 / (2 : ℝ) ^ j) =
      fun y ↦ ((δ ^ 2 / (2 : ℝ) ^ j) • g) (y - x₀) := rfl
  have hg_eq : g = fun z ↦ bumpNu (δ⁻¹ • z) := rfl
  rw [hterm_eq, iteratedFDeriv_comp_sub,
    iteratedFDeriv_const_smul_apply ((hg_cd.of_le (by simp)).contDiffAt),
    hg_eq, iteratedFDeriv_comp_const_smul δ⁻¹ ((contDiff_bumpNu (d := d)).of_le (by simp)),
    norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.2 hδ_pos.le) _)]
  have hpow : (δ ^ 2 / (2 : ℝ) ^ j) * (δ⁻¹) ^ k ≤ 1 / (2 : ℝ) ^ j := by
    interval_cases k
    · simp only [pow_zero, mul_one]
      exact div_le_div_of_nonneg_right (pow_le_one₀ hδ_pos.le hδ_le) (by positivity)
    · simp only [pow_one]
      rw [show δ ^ 2 / (2 : ℝ) ^ j * δ⁻¹ = δ / (2 : ℝ) ^ j by field_simp [hδ_pos.ne']]
      exact div_le_div_of_nonneg_right hδ_le (by positivity)
    · rw [show δ ^ 2 / (2 : ℝ) ^ j * (δ⁻¹) ^ 2 = 1 / (2 : ℝ) ^ j by field_simp [hδ_pos.ne']]
  calc (δ ^ 2 / (2 : ℝ) ^ j) * ((δ⁻¹) ^ k * ‖iteratedFDeriv ℝ k bumpNu (δ⁻¹ • (x - x₀))‖)
      = ((δ ^ 2 / (2 : ℝ) ^ j) * (δ⁻¹) ^ k) * ‖iteratedFDeriv ℝ k bumpNu (δ⁻¹ • (x - x₀))‖ := by
        ring
    _ ≤ (1 / (2 : ℝ) ^ j) * M := mul_le_mul hpow (hM _) (norm_nonneg _) (by positivity)

private lemma exists_smooth_bump_on_nonReachableActiveSet {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ∀ k, ContDiffOn ℝ 2 (φ k) (closure Ω))
    (i : Fin n) :
    ∃ η : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 η ∧
      (∀ x, 0 ≤ η x) ∧
      (∀ x ∈ nonReachableActiveSet Ω φ i, 0 < η x) ∧
      (∀ x ∈ closure Ω \ nonReachableActiveSet Ω φ i, η x = 0 ∧ fderiv ℝ η x = 0) := by
  by_cases hne : (nonReachableActiveSet Ω φ i).Nonempty
  · choose δ hδ_pos hδ_le1 hδ_sub using
      fun x : ↥(nonReachableActiveSet Ω φ i) ↦ exists_ball_sub_nonReachableActiveSet hΩ hφ i x.2
    obtain ⟨T, hT_count, hT_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun x : ↥(nonReachableActiveSet Ω φ i) ↦ ball x.1 (δ x)) (fun _ ↦ isOpen_ball)
    have hT_ne : T.Nonempty := by
      by_contra hT_emp; rw [not_nonempty_iff_eq_empty] at hT_emp
      obtain ⟨x₀, hx₀⟩ := hne
      have hx_in : x₀ ∈ ⋃ x : ↥(nonReachableActiveSet Ω φ i), ball x.1 (δ x) :=
        mem_iUnion.2 ⟨⟨x₀, hx₀⟩, mem_ball_self (hδ_pos ⟨x₀, hx₀⟩)⟩
      rw [← hT_cov, hT_emp] at hx_in; simp at hx_in
    have : Countable T := hT_count.to_subtype
    have : Nonempty T := hT_ne.to_subtype
    obtain ⟨g, hg_surj⟩ := exists_surjective_nat T
    let xs : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦ (g j).1.1
    let δs : ℕ → ℝ := fun j ↦ δ (g j).1
    let η : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ ∑' j : ℕ, bumpTerm (xs j) (δs j) ((δs j) ^ 2 / (2 : ℝ) ^ j) x
    choose M _ hM_bd using fun k : ℕ ↦ exists_bound_iteratedFDeriv_bumpNu (d := d) k
    have hcd_term : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (bumpTerm (xs j) (δs j) ((δs j) ^ 2 / (2 : ℝ) ^ j)) :=
      fun j ↦ contDiff_const.mul ((contDiff_bumpNu (d := d)).comp
        ((contDiff_id.sub contDiff_const).const_smul (δs j)⁻¹))
    have hη_cd : ContDiff ℝ 2 η := by
      refine contDiff_tsum (fun j ↦ (hcd_term j).of_le (by simp))
        (fun k _ ↦ summable_geometric_two.mul_right (M k)) fun k j x hk ↦ ?_
      simpa [one_div] using norm_iteratedFDeriv_bumpTerm_le (xs j) (hδ_pos (g j).1)
        (hδ_le1 (g j).1) j k (by exact_mod_cast hk) (hM_bd k) x
    have hη_sum : ∀ x, Summable fun j : ℕ ↦
        bumpTerm (xs j) (δs j) ((δs j) ^ 2 / (2 : ℝ) ^ j) x := fun x ↦
      Summable.of_norm_bounded (summable_geometric_two.mul_right (M 0)) fun j ↦ by
        simpa [one_div, norm_iteratedFDeriv_zero] using
          norm_iteratedFDeriv_bumpTerm_le (xs j) (hδ_pos (g j).1) (hδ_le1 (g j).1) j 0
            (by norm_num) (hM_bd 0) x
    have hη_nonneg : ∀ x, 0 ≤ η x := fun x ↦
      tsum_nonneg fun j ↦ mul_nonneg (by positivity) (expNegInvGlue.nonneg _)
    refine ⟨η, hη_cd, hη_nonneg, ?_, ?_⟩
    · intro x hx
      have hx_U : x ∈ ⋃ y ∈ T, ball y.1 (δ y) := by
        rw [hT_cov]; exact mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hδ_pos ⟨x, hx⟩)⟩
      obtain ⟨y, hyT, hxy⟩ := mem_iUnion₂.1 hx_U
      obtain ⟨j, hj⟩ := hg_surj ⟨y, hyT⟩
      have hterm_pos : 0 < bumpTerm (xs j) (δs j) ((δs j) ^ 2 / (2 : ℝ) ^ j) x := by
        have hδj := hδ_pos (g j).1
        have hball : (δs j)⁻¹ • (x - xs j) ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
          rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hδj.le),
            inv_mul_lt_iff₀ hδj, mul_one]
          simpa [xs, δs, hj, mem_ball, dist_eq_norm] using hxy
        exact mul_pos (by positivity) (bumpNu_pos_of_mem_ball hball)
      exact (hη_sum x).tsum_pos
        (fun k ↦ mul_nonneg (by positivity) (expNegInvGlue.nonneg _)) j hterm_pos
    · rintro x ⟨hx_clos, hx_not⟩
      have hzero : ∀ j : ℕ, bumpTerm (xs j) (δs j) ((δs j) ^ 2 / (2 : ℝ) ^ j) x = 0 := fun j ↦ by
        have hnot_unit :
            (δs j)⁻¹ • (x - xs j) ∉ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := fun hb ↦ by
          have hδj := hδ_pos (g j).1
          rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hδj.le),
            inv_mul_lt_iff₀ hδj, mul_one] at hb
          exact hx_not (hδ_sub (g j).1 ⟨hx_clos, by simpa [mem_ball, dist_eq_norm] using hb⟩)
        simp [bumpTerm, bumpNu_eq_zero_of_notMem_ball hnot_unit]
      have hη0 : η x = 0 := by simp [η, hzero]
      have hmin : IsLocalMin η x := Eventually.of_forall fun y ↦ hη0.symm ▸ hη_nonneg y
      exact ⟨hη0, hmin.fderiv_eq_zero⟩
  · have hA_emp : nonReachableActiveSet Ω φ i = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    refine ⟨fun _ ↦ 0, contDiff_const, fun _ ↦ le_rfl, fun x hx ↦ by simp [hA_emp] at hx,
      fun _ _ ↦ ⟨rfl, fderiv_const_apply 0⟩⟩

/-- **General `C²` bump repair on `closure Ω`**: given any finite family `φ` of `C²(closure Ω)`
functions on an admissible domain `Ω`, there exists a repaired family `φtilde` of `C²(closure Ω)`
functions preserving `minEnvelope` on `closure Ω` such that every active component gradient
`gradWithin Ω (φtilde i) x` belongs to `reachableGradient Ω (minEnvelope φ) x`. -/
theorem exists_repaired_family_reachableGradient {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n)
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω)) :
    ∃ φtilde : Fin n → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ i, ContDiffOn ℝ 2 (φtilde i) (closure Ω)) ∧
      (∀ x ∈ closure Ω, minEnvelope φtilde x = minEnvelope φ x) ∧
      (∀ i, ∀ x ∈ closure Ω, φtilde i x = minEnvelope φ x →
        gradWithin Ω (φtilde i) x ∈ reachableGradient Ω (minEnvelope φ) x) := by
  choose η hη_cd hη_nn hη_pos hη_zero using
    fun i : Fin n ↦ exists_smooth_bump_on_nonReachableActiveSet hΩ hφ i
  let φtilde : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦ φ i x + η i x
  refine ⟨φtilde, fun i ↦ (hφ i).add (hη_cd i).contDiffOn, ?_, ?_⟩
  · intro x hx
    refine le_antisymm ?_ (le_minEnvelope hn fun i ↦
      (minEnvelope_le φ x i).trans (le_add_of_nonneg_right (hη_nn i x)))
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf'
      (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (fun k : Fin n ↦ φ k x)
    have hi₀_min : φ i₀ x = minEnvelope φ x := by rw [minEnvelope_eq_inf' hn, hi₀]
    by_cases hxA : x ∈ nonReachableActiveSet Ω φ i₀
    · obtain ⟨j, _, hj_eq, hj_reach⟩ :=
        exists_ne_eq_minEnvelope_of_mem_nonReachableActiveSet hΩ hn hφ hxA
      exact (minEnvelope_le φtilde x j).trans_eq
        (by simp [φtilde, (hη_zero j x ⟨hx, fun h ↦ h.2 hj_reach⟩).1, hj_eq])
    · exact (minEnvelope_le φtilde x i₀).trans_eq
        (by simp [φtilde, (hη_zero i₀ x ⟨hx, hxA⟩).1, hi₀_min])
  · intro i x hx hact
    have hηi0 : η i x = 0 := by
      have h1 := minEnvelope_le φ x i; have h2 := hη_nn i x
      dsimp [φtilde] at hact; linarith
    have hx_notA : x ∉ nonReachableActiveSet Ω φ i := fun hxA ↦ (hη_pos i x hxA).ne' hηi0
    have hi_reach : gradWithin Ω (φ i) x ∈ reachableGradient Ω (minEnvelope φ) x := by
      by_contra hnot; exact hx_notA ⟨hx, hnot⟩
    have hgrad_η : gradWithin Ω (η i) x = 0 := by
      rw [gradWithin_eq_gradient_of_differentiableAt hΩ hx
        ((hη_cd i).differentiable (by norm_num) x)]
      simp [gradient, (hη_zero i x ⟨hx, hx_notA⟩).2]
    have hadd := gradWithin_add hΩ hx ((hφ i).differentiableOn (by norm_num) x hx)
      ((hη_cd i).differentiable (by norm_num) x).differentiableWithinAt
    change gradWithin Ω (φ i + η i) x ∈ _
    rwa [hadd, hgrad_η, add_zero]

/-- Combining the general `C²` bump repair with the active-gradient HJB evaluation: after
repairing `φ` to `φtilde`, `F x (∇ (smoothMinEnvelope (g ε) φtilde) x) → 0` as `ε → 0⁺` at every
`x ∈ Ω` whenever `minEnvelope φ` is a viscosity solution of `F(x, ∇ v) = 0`. -/
theorem tendsto_hamiltonian_smoothMinEnvelope_repaired_eq_zero {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n)
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω))
    {g : ℝ → ℝ → ℝ} (hg : IsPositivePartApprox g)
    (hupper : ∀ ε > 0, IsPositivePartUpperBound (g ε)) (hleft : HasLeftZeroGradLimit g)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ F q.1 q.2))
    (hsol : IsViscosityFirstOrderSolOn Ω F (minEnvelope φ)) :
    ∃ φtilde : Fin n → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ i, ContDiffOn ℝ 2 (φtilde i) (closure Ω)) ∧
      (∀ x ∈ closure Ω, minEnvelope φtilde x = minEnvelope φ x) ∧
      ∀ x ∈ Ω, Tendsto (fun ε ↦ F x (∇ (smoothMinEnvelope (g ε) φtilde) x)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨φtilde, hφt_cd, hφt_eq, hφt_reach⟩ :=
    exists_repaired_family_reachableGradient hΩ hn hφ
  have hcongr : ∀ y ∈ Ω, minEnvelope φtilde y = minEnvelope φ y := fun y hy ↦
    hφt_eq y (subset_closure hy)
  have hsol_tilde : IsViscosityFirstOrderSolOn Ω F (minEnvelope φtilde) := by
    refine ⟨fun x hx ψ hψ ht ↦ hsol.1 x hx ψ hψ ?_, fun x hx ψ hψ ht ↦ hsol.2 x hx ψ hψ ?_⟩
    · rcases TauCeti.PDE.touchesFromAboveOn_iff.1 ht with ⟨htx, hteq, htle⟩
      rw [TauCeti.PDE.touchesFromAboveOn_iff]
      exact ⟨htx, by rw [← hcongr x htx]; exact hteq, by
        filter_upwards [htle, self_mem_nhdsWithin] with y hy hyΩ; rwa [← hcongr y hyΩ]⟩
    · rcases TauCeti.PDE.touchesFromBelowOn_iff.1 ht with ⟨htx, hteq, htle⟩
      rw [TauCeti.PDE.touchesFromBelowOn_iff]
      exact ⟨htx, by rw [← hcongr x htx]; exact hteq, by
        filter_upwards [htle, self_mem_nhdsWithin] with y hy hyΩ; rwa [← hcongr y hyΩ]⟩
  have hreach_eq : ∀ x, reachableGradient Ω (minEnvelope φtilde) x =
      reachableGradient Ω (minEnvelope φ) x := fun x ↦ by
    have hsub : ∀ {u w : EuclideanSpace ℝ (Fin d) → ℝ}, (∀ y ∈ Ω, u y = w y) →
        reachableGradient Ω u x ⊆ reachableGradient Ω w x := fun {u w} huw p hp ↦ by
      obtain ⟨xs, hxs, hxlim, hglim⟩ := mem_reachableGradient_iff.1 hp
      have hev : ∀ k, u =ᶠ[𝓝 (xs k)] w := fun k ↦
        eventually_of_mem (hΩ.isOpen.mem_nhds (hxs k).1) huw
      exact mem_reachableGradient_iff.2 ⟨xs, fun k ↦ ⟨(hxs k).1,
        (hxs k).2.congr_of_eventuallyEq (hev k).symm⟩, hxlim,
        hglim.congr fun k ↦ (hev k).gradient_eq⟩
    exact Subset.antisymm (hsub hcongr) (hsub fun y hy ↦ (hcongr y hy).symm)
  refine ⟨φtilde, hφt_cd, hφt_eq, fun x hx ↦ ?_⟩
  set iHat : Fin n := maxActiveIndex hn (WithLp.toLp 2 fun k ↦ φtilde k x)
  have hiHat_eq : φtilde iHat x = minEnvelope φ x := by
    rw [← hφt_eq x (subset_closure hx)]
    simpa [minEnvelope_def, iHat] using
      (exactMin_eq_maxActiveIndex hn (WithLp.toLp 2 fun k ↦ φtilde k x)).symm
  have hact_tilde : ∇ (φtilde iHat) x ∈ reachableGradient Ω (minEnvelope φtilde) x := by
    rw [hreach_eq x, ← gradWithin_eq_gradient hΩ.isOpen _ hx]
    exact hφt_reach iHat x (subset_closure hx) hiHat_eq
  exact tendsto_hamiltonian_smoothMinEnvelope_eq_zero hΩ hn hφt_cd hg hupper hleft hF_cont
    hsol_tilde hx hact_tilde

end GeneralBumpRepair

end Papers.arxiv_2602_07770
