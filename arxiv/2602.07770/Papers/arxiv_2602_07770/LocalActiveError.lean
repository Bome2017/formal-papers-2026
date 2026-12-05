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

public import Papers.arxiv_2602_07770.ProbabilisticActive

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.Lipschitz
import Papers.arxiv_2602_07770.GradientConvergence

/-!
# Local Active-Set Gradient Error Bounds (`Theorem 4.3`)

Formalization in Lean with standard Lean axioms of Theorem 4.3 (`Theo:errorboundsLoc`) from
Section 4 of *Structure Preserving Approximation of Semiconcave Functions* (`arXiv:2602.07770v2`),
together with explicit counterexamples and repairs for the two statement discrepancies in
`(4.21)` and `(4.22)`–`(4.23)`:

1. **Counterexample and repair for `(4.21)`**: requiring only
   `‖v_n - v_{n,m}‖_{C(closure Ω)} < δ / 2` fails to imply `I_{n,m}(x) ⊆ I_n(x)` or `(4.21)`
   (`not_activeIndices_subset_of_env_close`). Under the componentwise hypothesis
   `sup_{i, x ∈ closure Ω} |φ_{i,m}(x) - φ_i(x)| < δ / 2` used in the paper's proof, both
   `I_{n,m}(x) ⊆ I_n(x)` (`activeIndices_subset_of_component_close`) and the `L^∞(Ω_δ)` gradient
   bound (`eLpNorm_top_gradient_minEnvelope_sub_le`) hold.
2. **Counterexample and repair for `(4.22)`–`(4.23)`**: writing `g'_ε(δ)^{n - 1}` instead of
   `g'_ε(δ / 2)^{n - 1}` in `(4.22)`–`(4.23)` fails for `n = 3`, `δ = 5 ε`, and a convex
   combination of shifted Moreau regularizations (`not_localActive_bound_with_gDeriv_delta`).
   Replacing `g'_ε(δ)^{n - 1}` by `g'_ε(δ / 2)^{n - 1}` restores `(4.25)`
   (`Theo:errorboundsLoc:eq6`, `abs_one_sub_probWeight_maxActiveIndex_le`), `(4.22)`
   (`eLpNorm_top_gradient_smoothMinEnvelope_sub_minEnvelope_le`), and `(4.23)`
   (`eLpNorm_top_gradient_paramApprox_sub_minEnvelope_le`).

## Main declarations

* `Papers.«arxiv-2602.07770».not_activeIndices_subset_of_env_close`
* `Papers.«arxiv-2602.07770».activeIndices_subset_of_component_close`
* `Papers.«arxiv-2602.07770».eLpNorm_top_gradient_minEnvelope_sub_le`
* `Papers.«arxiv-2602.07770».not_localActive_bound_with_gDeriv_delta`
* `Papers.«arxiv-2602.07770».abs_one_sub_probWeight_maxActiveIndex_le`
* `Papers.«arxiv-2602.07770».eLpNorm_top_gradient_smoothMinEnvelope_sub_minEnvelope_le`
* `Papers.«arxiv-2602.07770».eLpNorm_top_gradient_paramApprox_sub_minEnvelope_le`

## Source correspondence

Corresponds to Theorem 4.3 (`Theo:errorboundsLoc`, lines 1175–1336) of
`main.tex` (`arXiv:2602.07770v2`).

## Formalization notes

* Line 1184 (`Theo:errorboundsLoc`) assumes `‖v_n - v_{n,m}‖_{C(closure Ω)} < δ / 2` in place of
  `sup_{i ∈ {1,…,n}} ‖φ_i - φ_{i,m}‖_{C(closure Ω)} < δ / 2`: for `d = 1`, `Ω = (-1, 1)`, `n = 2`,
  `δ = 1`, `φ = (0, 2 + x / 4)`, and `φ_m = (2, x / 4)`, we have
  `‖v_2 - v_{2,m}‖_{C(closure Ω)} = 1 / 4 < δ / 2`, yet `I_{2,m}(x) = {1} ⊈ {0} = I_2(x)` and
  `‖∇ v_2 - ∇ v_{2,m}‖_{L^∞(Ω_1)} = 1 / 4 > 0` (`not_activeIndices_subset_of_env_close`).
* Lines 1190 and 1196 (`(4.22)` and `(4.23)`) write `1 - g'_ε(δ)^{n - 1}` where the proof's own
  intermediate bound `(4.25)` (`Theo:errorboundsLoc:eq6`, line 1231) establishes
  `1 - g'_ε(δ / 2)^{n - 1}`: for `n = 3`, `δ = 5 ε`, and
  `g_ε(s) = (9 / 10) g_{ε/2,M}(s) + (1 / 10) g_{ε,M}(s - 4 ε)`, `g'_ε(δ) = 1` gives a right-hand
  side of `0` while `‖∇ v_3 - ∇ v_{3,ε}‖_{L^∞(Ω_δ)} > 0`
  (`not_localActive_bound_with_gDeriv_delta`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_07770

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### Shared differentiability, Lipschitz, and 1D interval helpers -/

section SharedHelpers

private lemma exists_lip_minEnvelope_of_c1 {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n)
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 1 (φ i) (closure Ω)) :
    ∃ L : ℝ≥0, LipschitzOnWith L (minEnvelope φ) (closure Ω) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  choose M hM using fun i : Fin n ↦ show ∃ M : ℝ, ∀ x ∈ closure Ω,
      ‖fderivWithin ℝ (φ i) (closure Ω) x‖ ≤ M from by
    obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
      ((hφ i).continuousOn_fderivWithin hΩ.uniqueDiffOn_closure le_rfl).norm
    exact ⟨M, fun x hx ↦ (le_abs_self _).trans (hM x hx)⟩
  set L₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty M
  have hL₀_nn : 0 ≤ L₀ := (norm_nonneg _).trans
    ((hM ⟨0, hn⟩ _ hΩ.closure_nonempty.some_mem).trans (Finset.le_sup' M (Finset.mem_univ _)))
  have hcomp_lip : ∀ i : Fin n, LipschitzOnWith L₀.toNNReal (φ i) (closure Ω) := fun i ↦ by
    refine Convex.lipschitzOnWith_of_nnNorm_fderivWithin_le ((hφ i).differentiableOn one_ne_zero)
      (fun x hx ↦ ?_) hΩ.convex_closure
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hL₀_nn]
    exact (hM i x hx).trans (Finset.le_sup' M (Finset.mem_univ i))
  refine ⟨(Real.sqrt n).toNNReal * L₀.toNNReal,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [minEnvelope_def, minEnvelope_def]
  let ax : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦ φ k x
  let ay : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦ φ k y
  have hofLp : dist ax.ofLp ay.ofLp ≤ dist ax ay :=
    (dist_pi_le_iff dist_nonneg).2 fun i ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact PiLp.norm_apply_le (ax - ay) i
  refine (((lipschitzWith_exactMin_ofLp n).dist_le_mul ax.ofLp ay.ofLp).trans
    (mul_le_mul_of_nonneg_left hofLp (NNReal.coe_nonneg 1))).trans ?_
  rw [NNReal.coe_one, one_mul]
  refine (PiLp.dist_eq_of_L2 ax ay).trans_le ?_
  have hsq : ∑ i : Fin n, dist ((WithLp.toLp 2 fun k ↦ φ k x).ofLp i)
      ((WithLp.toLp 2 fun k ↦ φ k y).ofLp i) ^ 2 ≤
      (n : ℝ) * (L₀ * dist x y) ^ 2 := by
    have hsum : ∑ i : Fin n, dist ((WithLp.toLp 2 fun k ↦ φ k x).ofLp i)
        ((WithLp.toLp 2 fun k ↦ φ k y).ofLp i) ^ 2 ≤
        ∑ _i : Fin n, (L₀ * dist x y) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        have hli := (hcomp_lip i).dist_le_mul x hx y hy
        rw [Real.coe_toNNReal _ hL₀_nn] at hli
        exact pow_le_pow_left₀ dist_nonneg hli 2
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum
  calc √(∑ i : Fin n, dist ((WithLp.toLp 2 fun k ↦ φ k x).ofLp i)
          ((WithLp.toLp 2 fun k ↦ φ k y).ofLp i) ^ 2)
      ≤ √((n : ℝ) * (L₀ * dist x y) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt n * (L₀ * dist x y) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (mul_nonneg hL₀_nn dist_nonneg)]
    _ = ↑((Real.sqrt n).toNNReal * L₀.toNNReal) * dist x y := by
        rw [NNReal.coe_mul, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
          Real.coe_toNNReal _ hL₀_nn, mul_assoc]

private lemma fderiv_minEnvelope_eq_of_mem_activeIndices {d n : ℕ}
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hv_diff : DifferentiableAt ℝ (minEnvelope φ) x)
    {i : Fin n} (hφ_diff : DifferentiableAt ℝ (φ i) x)
    (hi_eq : φ i x = minEnvelope φ x) :
    fderiv ℝ (minEnvelope φ) x = fderiv ℝ (φ i) x := by
  have hmin : IsLocalMin (fun y ↦ φ i y - minEnvelope φ y) x :=
    Filter.Eventually.of_forall fun y ↦ by
      simp only [hi_eq, sub_self]
      exact sub_nonneg.2 (minEnvelope_le φ y i)
  have h0 : fderiv ℝ (fun y ↦ φ i y - minEnvelope φ y) x = 0 := hmin.fderiv_eq_zero
  rw [fderiv_fun_sub hφ_diff hv_diff, sub_eq_zero] at h0
  exact h0.symm

private lemma gradient_minEnvelope_eq_of_mem_activeIndices {d n : ℕ}
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hv_diff : DifferentiableAt ℝ (minEnvelope φ) x)
    {i : Fin n} (hφ_diff : DifferentiableAt ℝ (φ i) x)
    (hi_eq : φ i x = minEnvelope φ x) :
    ∇ (minEnvelope φ) x = ∇ (φ i) x := by
  rw [gradient, gradient, fderiv_minEnvelope_eq_of_mem_activeIndices hv_diff hφ_diff hi_eq]

private lemma ae_mem_open_of_subset_closure {d : ℕ}
    {Ω S : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    (hS_meas : MeasurableSet S) (hS : S ⊆ closure Ω) :
    ∀ᵐ x ∂(volume.restrict S), x ∈ Ω := by
  have hfront : volume.restrict S (frontier Ω) = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans
      (le_of_eq (hΩ.convex.addHaar_frontier (μ := volume)))) bot_le
  have hae_nf : ∀ᵐ x ∂(volume.restrict S), x ∉ frontier Ω :=
    ae_iff.2 (by simpa using hfront)
  filter_upwards [ae_restrict_mem hS_meas, hae_nf] with x hxS hxnf
  by_contra hx_not
  exact hxnf ⟨hS hxS, by rwa [hΩ.isOpen.interior_eq]⟩

private lemma ae_mem_open_and_differentiableAt_of_subset_closure {d : ℕ}
    {Ω S : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    (hS_meas : MeasurableSet S) (hS : S ⊆ closure Ω) {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ≥0}
    (hf_lip : LipschitzOnWith L f (closure Ω)) :
    ∀ᵐ x ∂(volume.restrict S), x ∈ Ω ∧ DifferentiableAt ℝ f x := by
  obtain ⟨g, hg_lip, hg_eq⟩ := hf_lip.extend_real
  have hae_diff : ∀ᵐ x ∂(volume.restrict S), DifferentiableAt ℝ g x :=
    ae_iff.2 (le_antisymm ((Measure.restrict_apply_le _ _).trans
      (le_of_eq (ae_iff.1 (hg_lip.ae_differentiableAt (μ := volume))))) bot_le)
  filter_upwards [ae_mem_open_of_subset_closure hΩ hS_meas hS, hae_diff] with x hx_Ω hxg
  have hev_eq : g =ᶠ[𝓝 x] f :=
    Filter.eventually_of_mem (mem_of_superset (hΩ.isOpen.mem_nhds hx_Ω) subset_closure)
      fun _ hy ↦ (hg_eq hy).symm
  exact ⟨hx_Ω, hxg.congr_of_eventuallyEq hev_eq.symm⟩

private lemma mem_closure_Ioo_one_iff {a b : ℝ} (hab : a < b) (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ closure ({y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Ioo a b}) ↔ x 0 ∈ Icc a b := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  constructor
  · intro hx
    have hcl : IsClosed ({y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Icc a b}) :=
      isClosed_Icc.preimage p0.continuous
    exact hcl.closure_subset_iff.2 (fun _ hy ↦ Ioo_subset_Icc_self hy) hx
  · intro hx
    rw [Metric.mem_closure_iff]
    intro r hr
    let mid : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (a + b) / 2
    have hmid : mid 0 = (a + b) / 2 := rfl
    set d : ℝ := dist x mid
    set t : ℝ := min (1 / 2 : ℝ) (r / (2 * (d + 1)))
    have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let y : EuclideanSpace ℝ (Fin 1) := (1 - t) • x + t • mid
    have hy0 : y 0 = (1 - t) * x 0 + t * ((a + b) / 2) := by
      simp [y, PiLp.add_apply, PiLp.smul_apply, hmid]
    refine ⟨y, ?_, ?_⟩
    · change y 0 ∈ Ioo a b
      rw [hy0]
      constructor <;> nlinarith [hx.1, hx.2]
    · rw [dist_eq_norm, show x - y = t • (x - mid) by simp only [y]; module,
        norm_smul, Real.norm_of_nonneg ht0.le]
      have hd_le : ‖x - mid‖ ≤ d + 1 := by simp [d, dist_eq_norm]
      have htd : t * ‖x - mid‖ ≤ (r / (2 * (d + 1))) * (d + 1) :=
        mul_le_mul (min_le_right _ _) hd_le (norm_nonneg _) (by positivity)
      have hpos : (0 : ℝ) < d + 1 := by positivity
      calc t * ‖x - mid‖ ≤ (r / (2 * (d + 1))) * (d + 1) := htd
        _ = r / 2 := by field_simp [hpos.ne']
        _ < r := half_lt_self hr

private lemma finset_prod_ge_pow {ι : Type*} {s : Finset ι} {f : ι → ℝ} {c : ℝ}
    (hc0 : 0 ≤ c) (hf : ∀ i ∈ s, c ≤ f i) : c ^ s.card ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ']
    exact mul_le_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))) (pow_nonneg hc0 _)
      (hc0.trans (hf a (Finset.mem_insert_self a s)))

private lemma finset_prod_le_one {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := hf1 a (Finset.mem_insert_self a s)
    have hp0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hp1 : ∏ i ∈ s, f i ≤ 1 := ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi))
    nlinarith

end SharedHelpers

/-! ### `(4.21)` counterexample and componentwise repair -/

section Estimate49

/-- **Counterexample for `(4.21)` (`Theo:errorboundsLoc`, `main.tex` line 1184,
`arXiv:2602.07770v2`)**: requiring only `‖v_n - v_{n,m}‖_{C(closure Ω)} < δ / 2` does not
imply `I_{n,m}(x) ⊆ I_n(x)` or `(4.21)`: for `d = 1`, `Ω = (-1, 1)`, `n = 2`, `δ = 1`,
`φ = (0, 2 + x / 4)`, and `φ_m = (2, x / 4)`,
`‖v_2 - v_{2,m}‖_{C(closure Ω)} = 1 / 4 < 1 / 2`, yet `1 ∈ I_{2,m}(0) \ I_2(0)` and
`‖∇ v_2 - ∇ v_{2,m}‖_{L^∞(Ω_1)} = 1 / 4 > 0`. -/
theorem not_activeIndices_subset_of_env_close :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo (-1 : ℝ) 1}
    let φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      ![fun _ ↦ (0 : ℝ), fun x ↦ 2 + x 0 / 4]
    let φ_m : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      ![fun _ ↦ (2 : ℝ), fun x ↦ x 0 / 4]
    let δ : ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    (∀ x ∈ closure Ω, |minEnvelope φ x - minEnvelope φ_m x| < δ / 2) ∧
      x₀ ∈ marginActiveSet Ω φ δ ∧
      ¬ (activeIndices (WithLp.toLp 2 fun k ↦ φ_m k x₀) ⊆
          activeIndices (WithLp.toLp 2 fun k ↦ φ k x₀)) ∧
      (⨆ i : Fin 2, ⨆ x : ↥(closure Ω),
        ‖fderivWithin ℝ (φ i) (closure Ω) x.1 - fderivWithin ℝ (φ_m i) (closure Ω) x.1‖) <
        (eLpNorm (fun x ↦ ∇ (minEnvelope φ) x - ∇ (minEnvelope φ_m) x) ⊤
          (volume.restrict (marginActiveSet Ω φ δ))).toReal := by
  intro Ω φ φ_m δ x₀
  have hΩ : IsPaperDomain Ω := isPaperDomain_Ioo (by norm_num : (-1 : ℝ) < 1)
  have hcl_iff : ∀ x : EuclideanSpace ℝ (Fin 1), x ∈ closure Ω ↔ x 0 ∈ Icc (-1 : ℝ) 1 :=
    mem_closure_Ioo_one_iff (by norm_num : (-1 : ℝ) < 1)
  have hv_eq : ∀ x ∈ closure Ω, minEnvelope φ x = 0 := fun x hx ↦ by
    have hxI := (hcl_iff x).1 hx
    refine le_antisymm ((minEnvelope_le φ x 0).trans_eq (by simp [φ])) ?_
    refine le_minEnvelope (by norm_num) fun i ↦ ?_
    rcases i with ⟨_ | _ | i, hi⟩
    · exact le_rfl
    · change 0 ≤ 2 + x 0 / 4; linarith [hxI.1]
    · omega
  have hvm_eq : ∀ x ∈ closure Ω, minEnvelope φ_m x = x 0 / 4 := fun x hx ↦ by
    have hxI := (hcl_iff x).1 hx
    refine le_antisymm ((minEnvelope_le φ_m x 1).trans_eq (by simp [φ_m])) ?_
    refine le_minEnvelope (by norm_num) fun i ↦ ?_
    rcases i with ⟨_ | _ | i, hi⟩
    · change x 0 / 4 ≤ 2; linarith [hxI.2]
    · exact le_rfl
    · omega
  have hx₀_cl : x₀ ∈ closure Ω := (hcl_iff x₀).2 ⟨by simp [x₀], by simp [x₀]⟩
  have hmargin_eq : marginActiveSet Ω φ δ = closure Ω := by
    ext x
    simp only [mem_marginActiveSet_iff, and_iff_left_iff_imp]
    intro hx j hne
    have hxI := (hcl_iff x).1 hx
    rw [hv_eq x hx]
    rcases j with ⟨_ | _ | j, hj⟩
    · exact absurd (hv_eq x hx) hne
    · change 0 ≤ 2 + x 0 / 4 - δ; dsimp only [δ]; linarith [hxI.1]
    · omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have hxI := (hcl_iff x).1 hx
    rw [hv_eq x hx, hvm_eq x hx, zero_sub, abs_neg, abs_lt]
    dsimp only [δ]
    constructor <;> linarith [hxI.1, hxI.2]
  · rw [hmargin_eq]; exact hx₀_cl
  · intro hsub
    have h1_mem : (1 : Fin 2) ∈ activeIndices (WithLp.toLp 2 fun k ↦ φ_m k x₀) := by
      rw [mem_activeIndices_iff, ← minEnvelope_def, hvm_eq x₀ hx₀_cl]
      simp [φ_m, x₀]
    have h1_in := hsub h1_mem
    rw [mem_activeIndices_iff, ← minEnvelope_def, hv_eq x₀ hx₀_cl] at h1_in
    simp [φ, x₀] at h1_in
  · have : Nonempty ↥(closure Ω) := hΩ.closure_nonempty.to_subtype
    have hsup0 : (⨆ i : Fin 2, ⨆ x : ↥(closure Ω),
        ‖fderivWithin ℝ (φ i) (closure Ω) x.1 - fderivWithin ℝ (φ_m i) (closure Ω) x.1‖) = 0 := by
      refine le_antisymm (ciSup_le fun i ↦ ciSup_le fun x ↦ ?_) ?_
      · have hdiff_eq : φ i - φ_m i = fun _ ↦ if i = 0 then (-2 : ℝ) else 2 := by
          ext y
          rcases i with ⟨_ | _ | i, hi⟩ <;> simp [φ, φ_m]
        have hfd_sub : fderivWithin ℝ (φ i) (closure Ω) x.1 -
            fderivWithin ℝ (φ_m i) (closure Ω) x.1 =
            fderivWithin ℝ (φ i - φ_m i) (closure Ω) x.1 := by
          let p0' : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
          have hp0 : (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 / 4) = fun y ↦ p0' y / 4 := rfl
          have hp0_diff :
              DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ p0' y * (1 / 4 : ℝ)) x.1 :=
            p0'.differentiableAt.mul_const (1 / 4 : ℝ)
          refine (fderivWithin_sub (hΩ.uniqueDiffOn_closure x.1 x.2) ?_ ?_).symm
          · rcases i with ⟨_ | _ | i, hi⟩
            · exact differentiableWithinAt_const _
            · rw [show φ ⟨0 + 1, hi⟩ = fun y ↦ 2 + p0' y * (1 / 4 : ℝ) by
                ext y; simp [φ, p0']; ring]
              exact (differentiableWithinAt_const (2 : ℝ)).add
                (DifferentiableAt.differentiableWithinAt hp0_diff)
            · omega
          · rcases i with ⟨_ | _ | i, hi⟩
            · exact differentiableWithinAt_const _
            · rw [show φ_m ⟨0 + 1, hi⟩ = fun y ↦ p0' y * (1 / 4 : ℝ) by
                ext y; simp [φ_m, p0']; ring]
              exact DifferentiableAt.differentiableWithinAt hp0_diff
            · omega
        rw [hfd_sub, hdiff_eq, fderivWithin_const_apply, norm_zero]
      · have hbdd_i : BddAbove (Set.range fun i : Fin 2 ↦ ⨆ x : ↥(closure Ω),
            ‖fderivWithin ℝ (φ i) (closure Ω) x.1 - fderivWithin ℝ (φ_m i) (closure Ω) x.1‖) :=
          (Set.finite_range fun i : Fin 2 ↦ ⨆ x : ↥(closure Ω),
            ‖fderivWithin ℝ (φ i) (closure Ω) x.1 -
              fderivWithin ℝ (φ_m i) (closure Ω) x.1‖).bddAbove
        have hbdd_x : BddAbove (Set.range fun x : ↥(closure Ω) ↦
            ‖fderivWithin ℝ (φ 0) (closure Ω) x.1 - fderivWithin ℝ (φ_m 0) (closure Ω) x.1‖) := by
          have heq0 : (fun x : ↥(closure Ω) ↦
              ‖fderivWithin ℝ (φ 0) (closure Ω) x.1 - fderivWithin ℝ (φ_m 0) (closure Ω) x.1‖) =
              fun _ ↦ (0 : ℝ) := funext fun x ↦ by
            have h0 : φ 0 = fun _ ↦ (0 : ℝ) := rfl
            have hm0 : φ_m 0 = fun _ ↦ (2 : ℝ) := rfl
            rw [h0, hm0, fderivWithin_const_apply, fderivWithin_const_apply, sub_self, norm_zero]
          rw [heq0, Set.range_const]
          exact bddAbove_singleton
        exact (norm_nonneg _).trans
          ((le_ciSup (f := fun x : ↥(closure Ω) ↦
              ‖fderivWithin ℝ (φ 0) (closure Ω) x.1 - fderivWithin ℝ (φ_m 0) (closure Ω) x.1‖)
            hbdd_x ⟨x₀, hx₀_cl⟩).trans
            (le_ciSup (f := fun i : Fin 2 ↦ ⨆ x : ↥(closure Ω),
              ‖fderivWithin ℝ (φ i) (closure Ω) x.1 - fderivWithin ℝ (φ_m i) (closure Ω) x.1‖)
              hbdd_i 0))
    rw [hsup0, hmargin_eq]
    let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have he_norm : ‖e‖ = 1 := by simp [e]
    have hgrad_Ω : ∀ x ∈ Ω,
        ∇ (minEnvelope φ) x - ∇ (minEnvelope φ_m) x = (-1 / 4 : ℝ) • e := fun x hx ↦ by
      have hnhds := mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure
      have gv : ∇ (minEnvelope φ) x = 0 := by
        have heq : minEnvelope φ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem hnhds hv_eq
        rw [gradient, heq.fderiv_eq, fderiv_const_apply]; simp
      have gvm : ∇ (minEnvelope φ_m) x = (1 / 4 : ℝ) • e := by
        have heq : minEnvelope φ_m =ᶠ[𝓝 x] fun y ↦ (1 / 4 : ℝ) * ⟪e, y⟫_ℝ :=
          Filter.eventually_of_mem hnhds fun y hy ↦ by
            rw [hvm_eq y hy]; simp [e, EuclideanSpace.inner_single_left]; ring
        have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 4 : ℝ) * ⟪e, y⟫_ℝ)
            ((1 / 4 : ℝ) • innerSL ℝ e) x :=
          (innerSL ℝ e).hasFDerivAt.const_mul (1 / 4)
        rw [gradient, heq.fderiv_eq, hfd.fderiv, map_smul]
        have hdual : innerSL ℝ e = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e :=
          ContinuousLinearMap.ext fun w ↦ by simp [InnerProductSpace.toDual_apply_apply]
        rw [hdual, LinearIsometryEquiv.symm_apply_apply]
      rw [gv, gvm, zero_sub, ← neg_smul]; ring_nf
    have hmeas_res : volume.restrict (closure Ω) Ω ≠ 0 := by
      rw [Measure.restrict_apply hΩ.isOpen.measurableSet, inter_eq_left.2 subset_closure]
      exact hΩ.isOpen.measure_ne_zero volume hΩ.nonempty
    have hge : ENNReal.ofReal (1 / 4) ≤
        eLpNorm (fun x ↦ ∇ (minEnvelope φ) x - ∇ (minEnvelope φ_m) x) ⊤
          (volume.restrict (closure Ω)) := by
      rw [eLpNorm_exponent_top
        (f := fun x ↦ ∇ (minEnvelope φ) x - ∇ (minEnvelope φ_m) x)
        ((TauCeti.measurable_gradient _).sub (TauCeti.measurable_gradient _)).aestronglyMeasurable]
      by_contra hlt; push Not at hlt
      have hae_not : ∀ᵐ x ∂(volume.restrict (closure Ω)), x ∉ Ω := by
        filter_upwards [ae_le_eLpNormEssSup
          (f := fun x ↦ ∇ (minEnvelope φ) x - ∇ (minEnvelope φ_m) x)
          (μ := volume.restrict (closure Ω))] with x hx hxΩ
        rw [hgrad_Ω x hxΩ, ← ofReal_norm, norm_smul, he_norm, mul_one,
          Real.norm_eq_abs, abs_of_neg (by norm_num : (-1 / 4 : ℝ) < 0), neg_div, neg_neg] at hx
        exact not_le_of_gt hlt hx
      exact hmeas_res (by simpa only [Classical.not_not, Set.ofPred_mem_eq] using ae_iff.1 hae_not)
    have hlt_top : eLpNorm (fun x ↦ ∇ (minEnvelope φ) x - ∇ (minEnvelope φ_m) x) ⊤
        (volume.restrict (closure Ω)) < ⊤ := by
      rw [eLpNorm_exponent_top
        (f := fun x ↦ ∇ (minEnvelope φ) x - ∇ (minEnvelope φ_m) x)
        ((TauCeti.measurable_gradient _).sub (TauCeti.measurable_gradient _)).aestronglyMeasurable]
      have hae_bd : ∀ᵐ x ∂(volume.restrict (closure Ω)),
          ‖∇ (minEnvelope φ) x - ∇ (minEnvelope φ_m) x‖ ≤ 1 / 4 := by
        filter_upwards [ae_mem_open_of_subset_closure hΩ isClosed_closure.measurableSet
          Subset.rfl] with x hxΩ
        rw [hgrad_Ω x hxΩ, norm_smul, he_norm, mul_one, Real.norm_eq_abs,
          abs_of_neg (by norm_num : (-1 / 4 : ℝ) < 0)]; norm_num
      exact (eLpNormEssSup_le_of_ae_bound hae_bd).trans_lt ENNReal.ofReal_lt_top
    have hreal_ge : 1 / 4 ≤
        (eLpNorm (fun x ↦ ∇ (minEnvelope φ) x - ∇ (minEnvelope φ_m) x) ⊤
          (volume.restrict (closure Ω))).toReal := by
      have h1 := ENNReal.toReal_mono hlt_top.ne hge
      rw [ENNReal.toReal_ofReal (by norm_num)] at h1
      exact h1
    linarith

/-- **Repaired active-set inclusion (`Theo:errorboundsLoc`, `main.tex` lines 1205–1217,
`arXiv:2602.07770v2`)**: if `sup_{i, x ∈ closure Ω} |φ_{i,m}(x) - φ_i(x)| < δ / 2`, then
`I_{n,m}(x) ⊆ I_n(x)` for every `x ∈ marginActiveSet Ω φ δ`. -/
theorem activeIndices_subset_of_component_close {d n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ φ_m : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {δ : ℝ} (hclose : ∀ i : Fin n, ∀ x ∈ closure Ω, |φ_m i x - φ i x| < δ / 2)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ marginActiveSet Ω φ δ) :
    activeIndices (WithLp.toLp 2 fun k ↦ φ_m k x) ⊆
      activeIndices (WithLp.toLp 2 fun k ↦ φ k x) := by
  intro i hi
  by_contra hi_not
  have hgap := (mem_marginActiveSet_iff_not_mem_activeIndices.1 hx).2 i hi_not
  have hmi : minEnvelope φ_m x = φ_m i x := by
    simpa [minEnvelope_def] using (mem_activeIndices_iff _ i).1 hi
  have hci := abs_lt.1 (hclose i x hx.1)
  obtain ⟨j, hj⟩ := activeIndices_nonempty hn (WithLp.toLp 2 fun k ↦ φ k x)
  have hvj : minEnvelope φ x = φ j x := by
    simpa [minEnvelope_def] using (mem_activeIndices_iff _ j).1 hj
  have hcj := abs_lt.1 (hclose j x hx.1)
  have hmj : minEnvelope φ_m x ≤ φ_m j x := minEnvelope_le φ_m x j
  linarith

/-- **Repaired `(4.21)` (`Theo:errorboundsLoc`, `main.tex` line 1185, `arXiv:2602.07770v2`)**:
under componentwise `C(closure Ω)` closeness `< δ / 2`,
`‖∇ v_n - ∇ v_{n,m}‖_{L^∞(Ω_δ)} ≤ sup_i ‖∇ φ_i - ∇ φ_{i,m}‖_{C(closure Ω)}`. -/
theorem eLpNorm_top_gradient_minEnvelope_sub_le {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n)
    {φ φ_m : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 1 (φ i) (closure Ω))
    (hφ_m : ∀ i, ContDiffOn ℝ 1 (φ_m i) (closure Ω))
    {δ : ℝ} (hclose : ∀ i : Fin n, ∀ x ∈ closure Ω, |φ_m i x - φ i x| < δ / 2) :
    eLpNorm (fun x ↦ ∇ (minEnvelope φ) x - ∇ (minEnvelope φ_m) x) ⊤
      (volume.restrict (marginActiveSet Ω φ δ)) ≤
      ENNReal.ofReal (⨆ i : Fin n, ⨆ x : ↥(closure Ω),
        ‖fderivWithin ℝ (φ i) (closure Ω) x.1 - fderivWithin ℝ (φ_m i) (closure Ω) x.1‖) := by
  have hnpos : 0 < n := Nat.zero_lt_of_lt hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty ↥(closure Ω) := hΩ.closure_nonempty.to_subtype
  have : CompactSpace ↥(closure Ω) := isCompact_iff_compactSpace.1 hΩ.isCompact_closure
  set M : ℝ := ⨆ i : Fin n, ⨆ x : ↥(closure Ω),
    ‖fderivWithin ℝ (φ i) (closure Ω) x.1 - fderivWithin ℝ (φ_m i) (closure Ω) x.1‖
  have hinner_bdd : ∀ i : Fin n, BddAbove (Set.range fun x : ↥(closure Ω) ↦
      ‖fderivWithin ℝ (φ i) (closure Ω) x.1 - fderivWithin ℝ (φ_m i) (closure Ω) x.1‖) := fun i ↦
    (isCompact_range ((((hφ i).continuousOn_fderivWithin hΩ.uniqueDiffOn_closure le_rfl).sub
      ((hφ_m i).continuousOn_fderivWithin hΩ.uniqueDiffOn_closure le_rfl)).norm.comp_continuous
      continuous_subtype_val fun x ↦ x.2)).bddAbove
  have hM_ge : ∀ i : Fin n, ∀ x ∈ closure Ω,
      ‖fderivWithin ℝ (φ i) (closure Ω) x - fderivWithin ℝ (φ_m i) (closure Ω) x‖ ≤ M :=
    fun i x hx ↦
      (le_ciSup (hinner_bdd i) ⟨x, hx⟩).trans
        (le_ciSup (f := fun i : Fin n ↦ ⨆ x : ↥(closure Ω),
          ‖fderivWithin ℝ (φ i) (closure Ω) x.1 - fderivWithin ℝ (φ_m i) (closure Ω) x.1‖)
          (Set.finite_range _).bddAbove i)
  obtain ⟨Lv, hLv⟩ := exists_lip_minEnvelope_of_c1 hΩ hn hφ
  obtain ⟨Lvm, hLvm⟩ := exists_lip_minEnvelope_of_c1 hΩ hn hφ_m
  have hS_closed : IsClosed (marginActiveSet Ω φ δ) :=
    isClosed_marginActiveSet (fun j ↦ (hφ j).continuousOn) δ
  rw [eLpNorm_exponent_top
    (f := fun x ↦ ∇ (minEnvelope φ) x - ∇ (minEnvelope φ_m) x)
    ((TauCeti.measurable_gradient _).sub (TauCeti.measurable_gradient _)).aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [ae_restrict_mem hS_closed.measurableSet,
    ae_mem_open_and_differentiableAt_of_subset_closure hΩ hS_closed.measurableSet
      (fun _ hx ↦ hx.1) hLv,
    ae_mem_open_and_differentiableAt_of_subset_closure hΩ hS_closed.measurableSet
      (fun _ hx ↦ hx.1) hLvm] with x hxS ⟨hxΩ, hdv⟩ ⟨_, hdvm⟩
  set i := maxActiveIndex hnpos (WithLp.toLp 2 fun k ↦ φ_m k x)
  have hi_m : i ∈ activeIndices (WithLp.toLp 2 fun k ↦ φ_m k x) := maxActiveIndex_mem _ _
  have hi_v : i ∈ activeIndices (WithLp.toLp 2 fun k ↦ φ k x) :=
    activeIndices_subset_of_component_close hnpos hclose hxS hi_m
  have hφ_diff : DifferentiableAt ℝ (φ i) x :=
    ((hφ i).mono subset_closure).differentiableOn one_ne_zero x hxΩ |>.differentiableAt
      (hΩ.isOpen.mem_nhds hxΩ)
  have hφm_diff : DifferentiableAt ℝ (φ_m i) x :=
    ((hφ_m i).mono subset_closure).differentiableOn one_ne_zero x hxΩ |>.differentiableAt
      (hΩ.isOpen.mem_nhds hxΩ)
  have hvi_eq : φ i x = minEnvelope φ x := by
    simpa [minEnvelope_def] using ((mem_activeIndices_iff _ i).1 hi_v).symm
  have hvmi_eq : φ_m i x = minEnvelope φ_m x := by
    simpa [minEnvelope_def] using ((mem_activeIndices_iff _ i).1 hi_m).symm
  rw [gradient_minEnvelope_eq_of_mem_activeIndices hdv hφ_diff hvi_eq,
    gradient_minEnvelope_eq_of_mem_activeIndices hdvm hφm_diff hvmi_eq,
    gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map,
    ← fderivWithin_of_mem_nhds (mem_of_superset (hΩ.isOpen.mem_nhds hxΩ) subset_closure),
    ← fderivWithin_of_mem_nhds (mem_of_superset (hΩ.isOpen.mem_nhds hxΩ) subset_closure)]
  exact hM_ge i x (subset_closure hxΩ)

end Estimate49

/-! ### `(4.22)`–`(4.23)` counterexample for `g'_ε(δ)^{n - 1}` -/

section Estimate410Note

/-- Convex combination of shifted Moreau regularizations witnessing the failure of `(4.22)`–`(4.23)`
(`main.tex` lines 1190 & 1196, `arXiv:2602.07770v2`) when `g'_ε(δ / 2)^{n - 1}` is replaced by
`g'_ε(δ)^{n - 1}` at `n = 3`, `δ = 5 ε`. -/
def gPiece (ε s : ℝ) : ℝ :=
  (9 / 10 : ℝ) * moreauPosPart (ε / 2) s + (1 / 10 : ℝ) * moreauPosPart ε (s - 4 * ε)

private lemma hasDerivAt_gPiece {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (gPiece ε)
      ((9 / 10 : ℝ) * deriv (moreauPosPart (ε / 2)) s +
        (1 / 10 : ℝ) * deriv (moreauPosPart ε) (s - 4 * ε)) s := by
  have h1 : HasDerivAt (moreauPosPart (ε / 2)) (deriv (moreauPosPart (ε / 2)) s) s :=
    ((isPositivePartReg_moreauPosPart (half_pos hε)).differentiable s).hasDerivAt
  have hc : HasDerivAt (moreauPosPart ε ∘ fun t : ℝ ↦ t - 4 * ε)
      (deriv (moreauPosPart ε) (s - 4 * ε)) s := by
    simpa using ((isPositivePartReg_moreauPosPart hε).differentiable (s - 4 * ε)).hasDerivAt.comp
      s ((hasDerivAt_id s).sub_const (4 * ε))
  exact (h1.const_mul (9 / 10 : ℝ)).add (hc.const_mul (1 / 10 : ℝ))

private lemma deriv_gPiece_eq {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    deriv (gPiece ε) s =
      (9 / 10 : ℝ) * deriv (moreauPosPart (ε / 2)) s +
        (1 / 10 : ℝ) * deriv (moreauPosPart ε) (s - 4 * ε) :=
  (hasDerivAt_gPiece hε s).deriv

private lemma isPositivePartReg_gPiece {ε : ℝ} (hε : 0 < ε) :
    IsPositivePartReg ε (gPiece ε) := by
  have hr1 := isPositivePartReg_moreauPosPart (half_pos hε)
  have hr2 := isPositivePartReg_moreauPosPart hε
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hr1.contDiff.const_smul (9 / 10 : ℝ)).add
      ((hr2.contDiff.comp (contDiff_id.sub contDiff_const)).const_smul (1 / 10 : ℝ))
  · obtain ⟨M₁, hM₁⟩ := hr1.exists_lipschitzWith_deriv
    obtain ⟨M₂, hM₂⟩ := hr2.exists_lipschitzWith_deriv
    refine ⟨(9 / 10 : ℝ≥0) * M₁ + (1 / 10 : ℝ≥0) * M₂, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [deriv_gPiece_eq hε x, deriv_gPiece_eq hε y, Real.dist_eq]
    have h1 := hM₁.dist_le_mul x y
    have h2 := hM₂.dist_le_mul (x - 4 * ε) (y - 4 * ε)
    rw [Real.dist_eq, Real.dist_eq] at h1 h2
    rw [show (x - 4 * ε) - (y - 4 * ε) = x - y by ring] at h2
    calc |(9 / 10 : ℝ) * deriv (moreauPosPart (ε / 2)) x +
            (1 / 10 : ℝ) * deriv (moreauPosPart ε) (x - 4 * ε) -
            ((9 / 10 : ℝ) * deriv (moreauPosPart (ε / 2)) y +
              (1 / 10 : ℝ) * deriv (moreauPosPart ε) (y - 4 * ε))|
        = |(9 / 10 : ℝ) * (deriv (moreauPosPart (ε / 2)) x - deriv (moreauPosPart (ε / 2)) y) +
            (1 / 10 : ℝ) * (deriv (moreauPosPart ε) (x - 4 * ε) -
              deriv (moreauPosPart ε) (y - 4 * ε))| := by ring_nf
      _ ≤ |(9 / 10 : ℝ) * (deriv (moreauPosPart (ε / 2)) x - deriv (moreauPosPart (ε / 2)) y)| +
            |(1 / 10 : ℝ) * (deriv (moreauPosPart ε) (x - 4 * ε) -
              deriv (moreauPosPart ε) (y - 4 * ε))| := abs_add_le _ _
      _ = (9 / 10 : ℝ) * |deriv (moreauPosPart (ε / 2)) x - deriv (moreauPosPart (ε / 2)) y| +
            (1 / 10 : ℝ) * |deriv (moreauPosPart ε) (x - 4 * ε) -
              deriv (moreauPosPart ε) (y - 4 * ε)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
      _ ≤ (9 / 10 : ℝ) * ((M₁ : ℝ) * |x - y|) + (1 / 10 : ℝ) * ((M₂ : ℝ) * |x - y|) := by
          gcongr
      _ = (((9 / 10 : ℝ≥0) * M₁ + (1 / 10 : ℝ≥0) * M₂ : ℝ≥0) : ℝ) * |x - y| := by
          push_cast; ring
  · intro s
    have h1 := hr1.nonneg s
    have h2 := hr2.nonneg (s - 4 * ε)
    dsimp only [gPiece]; positivity
  · intro s
    rw [deriv_gPiece_eq hε s]
    have h1 := hr1.deriv_mem_Icc s
    have h2 := hr2.deriv_mem_Icc (s - 4 * ε)
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have hmono : Monotone (deriv (gPiece ε)) := by
      intro a b hab
      rw [deriv_gPiece_eq hε a, deriv_gPiece_eq hε b]
      have h1 := hr1.monotone_deriv hab
      have h2 := hr2.monotone_deriv (by linarith : a - 4 * ε ≤ b - 4 * ε)
      linarith
    have hlip_deriv : LipschitzWith (2 / ε).toNNReal (deriv (gPiece ε)) := by
      refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      wlog hab : b ≤ a generalizing a b
      · rw [abs_sub_comm, abs_sub_comm a b]
        exact this b a (le_of_not_ge hab)
      rw [abs_of_nonneg (sub_nonneg.2 (hmono hab)), abs_of_nonneg (sub_nonneg.2 hab)]
      rw [deriv_gPiece_eq hε a, deriv_gPiece_eq hε b]
      have hclamp : ∀ u v : ℝ, min 1 (max 0 u) - min 1 (max 0 v) ≤ max 0 (u - v) := by
        intro u v
        rcases le_total u 0 with hu | hu <;> rcases le_total u 1 with hu1 | hu1 <;>
          rcases le_total v 0 with hv | hv <;> rcases le_total v 1 with hv1 | hv1 <;>
          simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right,
            hu, hu1, hv, hv1, zero_le_one] <;>
          linarith [le_max_left (0 : ℝ) (u - v), le_max_right (0 : ℝ) (u - v)]
      have hd1 : deriv (moreauPosPart (ε / 2)) a - deriv (moreauPosPart (ε / 2)) b ≤
          (2 / ε) * (a - b) := by
        simp only [deriv_moreauPosPart (half_pos hε)]
        have h1 := hclamp (a / (ε / 2)) (b / (ε / 2))
        have hsub_nn : 0 ≤ a / (ε / 2) - b / (ε / 2) := by
          rw [← sub_div]; exact div_nonneg (sub_nonneg.2 hab) (by positivity)
        rw [max_eq_right hsub_nn] at h1
        calc min 1 (max 0 (a / (ε / 2))) - min 1 (max 0 (b / (ε / 2)))
            ≤ a / (ε / 2) - b / (ε / 2) := h1
          _ = (2 / ε) * (a - b) := by field_simp [hε.ne']
      have hd2 : deriv (moreauPosPart ε) (a - 4 * ε) - deriv (moreauPosPart ε) (b - 4 * ε) ≤
          (1 / ε) * (a - b) := by
        simp only [deriv_moreauPosPart hε]
        have h1 := hclamp ((a - 4 * ε) / ε) ((b - 4 * ε) / ε)
        have hsub_nn : 0 ≤ (a - 4 * ε) / ε - (b - 4 * ε) / ε := by
          rw [← sub_div]; exact div_nonneg (by linarith) hε.le
        rw [max_eq_right hsub_nn] at h1
        calc min 1 (max 0 ((a - 4 * ε) / ε)) - min 1 (max 0 ((b - 4 * ε) / ε))
            ≤ (a - 4 * ε) / ε - (b - 4 * ε) / ε := h1
          _ = (1 / ε) * (a - b) := by field_simp [hε.ne']; ring
      have hpos : 0 ≤ (1 / ε) * (a - b) := by
        have : 0 ≤ a - b := sub_nonneg.2 hab
        positivity
      have h12 : (1 / ε) * (a - b) ≤ (2 / ε) * (a - b) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hε.le)
          (sub_nonneg.2 hab)
      linarith
    filter_upwards [hlip_deriv.ae_differentiableAt (μ := volume)] with s hs
    have ht : Tendsto (fun t : ℝ ↦ t⁻¹ • (deriv (gPiece ε) (s + t) - deriv (gPiece ε) s))
        (𝓝[>] 0) (𝓝 (deriv (deriv (gPiece ε)) s)) :=
      hs.hasDerivAt.tendsto_slope_zero.mono_left
        (nhdsWithin_mono _ fun _ (ht0 : 0 < _) ↦ ht0.ne')
    exact ge_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht0 : 0 < t) ↦ by
      rw [smul_eq_mul, inv_mul_eq_div]
      exact div_nonneg (sub_nonneg.2 (hmono (by linarith))) ht0.le)
  · intro s
    have hup1 := isPositivePartUpperBound_moreauPosPart (half_pos hε) s
    have hup2 := isPositivePartUpperBound_moreauPosPart hε (s - 4 * ε)
    have hle_max : gPiece ε s ≤ max s 0 := by
      dsimp only [gPiece]
      have hmax_shift : max (s - 4 * ε) 0 ≤ max s 0 :=
        max_le_max (by linarith : s - 4 * ε ≤ s) le_rfl
      linarith
    rw [abs_of_nonneg (sub_nonneg.2 hle_max)]
    by_cases hs0 : s ≤ 0
    · rw [max_eq_right hs0]
      have h1 := hr1.nonneg s
      have h2 := hr2.nonneg (s - 4 * ε)
      dsimp only [gPiece]; linarith
    · push Not at hs0
      rw [max_eq_left hs0.le]
      have hd1 : s - moreauPosPart (ε / 2) s ≤ ε / 2 := by
        have := abs_le.1 (hr1.abs_posPart_sub_le s)
        rw [max_eq_left hs0.le] at this
        exact this.2
      by_cases hs4 : s ≤ 4 * ε
      · have h2 : 0 ≤ moreauPosPart ε (s - 4 * ε) := hr2.nonneg _
        dsimp only [gPiece]; linarith
      · push Not at hs4
        have hd2 : (s - 4 * ε) - moreauPosPart ε (s - 4 * ε) ≤ ε := by
          have := abs_le.1 (hr2.abs_posPart_sub_le (s - 4 * ε))
          rw [max_eq_left (by linarith)] at this
          exact this.2
        dsimp only [gPiece]; linarith

private lemma isPositivePartUpperBound_gPiece {ε : ℝ} (hε : 0 < ε) :
    IsPositivePartUpperBound (gPiece ε) := fun s ↦ by
  dsimp only [gPiece]
  have h1 := isPositivePartUpperBound_moreauPosPart (half_pos hε) s
  have h2 := (isPositivePartUpperBound_moreauPosPart hε (s - 4 * ε)).trans
    (max_le_max (by linarith : s - 4 * ε ≤ s) le_rfl)
  linarith

private lemma deriv_gPiece_of_nonpos {ε s : ℝ} (hε : 0 < ε) (hs : s ≤ 0) :
    deriv (gPiece ε) s = 0 := by
  rw [deriv_gPiece_eq hε s, deriv_moreauPosPart (half_pos hε), deriv_moreauPosPart hε]
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hs (by positivity)),
    max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)]
  simp

private lemma deriv_gPiece_five_mul {ε : ℝ} (hε : 0 < ε) :
    deriv (gPiece ε) (5 * ε) = 1 := by
  rw [deriv_gPiece_eq hε (5 * ε), deriv_moreauPosPart (half_pos hε), deriv_moreauPosPart hε]
  have h1 : (5 * ε) / (ε / 2) = 10 := by field_simp [hε.ne']; ring
  have h2 : (5 * ε - 4 * ε) / ε = 1 := by field_simp [hε.ne']; ring
  rw [h1, h2]
  norm_num

/-- **Counterexample for `(4.22)`–`(4.23)` (`Theo:errorboundsLoc`, `main.tex` lines 1190 & 1196,
`arXiv:2602.07770v2`)**: replacing `g'_ε(δ / 2)^{n - 1}` by `g'_ε(δ)^{n - 1}` fails for `n = 3`,
`ε = 1 / 10`, `δ = 5 ε`, `φ = (0, 5 ε, 5 ε + x / 2)`, and `g_ε = gPiece ε`, where `g'_ε(0) = 0`
and `g'_ε(δ) = 1` give a right-hand side of `0` while `‖∇ v_3 - ∇ v_{3,ε}‖_{L^∞(Ω_δ)} > 0`. -/
theorem not_localActive_bound_with_gDeriv_delta :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo (-1 : ℝ) 1}
    let ε : ℝ := 1 / 10
    let δ : ℝ := 5 * ε
    let φ : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      ![fun _ ↦ (0 : ℝ), fun _ ↦ 5 * ε, fun x ↦ 5 * ε + x 0 / 2]
    let L : ℝ := 1 / 2
    0 < ε ∧ ε < δ / (2 * ((3 : ℝ) - 1)) ∧
      IsPositivePartReg ε (gPiece ε) ∧
      IsPositivePartUpperBound (gPiece ε) ∧
      2 * L * (deriv (gPiece ε) 0 + (1 - (deriv (gPiece ε) δ) ^ (3 - 1))) <
        (eLpNorm (fun x ↦ ∇ (minEnvelope φ) x - ∇ (smoothMinEnvelope (gPiece ε) φ) x) ⊤
          (volume.restrict (marginActiveSet Ω φ δ))).toReal := by
  intro Ω ε δ φ L
  have hε : 0 < ε := by dsimp only [ε]; norm_num
  have hΩ : IsPaperDomain Ω := isPaperDomain_Ioo (by norm_num : (-1 : ℝ) < 1)
  have hφ_c2 : ∀ i : Fin 3, ContDiffOn ℝ 2 (φ i) (closure Ω) := fun i ↦ by
    fin_cases i <;> dsimp
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const.add
        ((EuclideanSpace.proj (0 : Fin 1) :
          EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.contDiffOn.div_const 2)
  have hrhs0 : 2 * L * (deriv (gPiece ε) 0 + (1 - (deriv (gPiece ε) δ) ^ (3 - 1))) = 0 := by
    rw [deriv_gPiece_of_nonpos hε le_rfl]
    dsimp only [δ]
    rw [deriv_gPiece_five_mul hε]
    norm_num
  refine ⟨hε, by dsimp only [δ, ε]; norm_num, isPositivePartReg_gPiece hε,
    isPositivePartUpperBound_gPiece hε, ?_⟩
  rw [hrhs0]
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo 0 (ε / 2)}
  have hU_open : IsOpen U :=
    isOpen_Ioo.preimage
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous
  have hU_ne : U.Nonempty := ⟨WithLp.toLp 2 fun _ ↦ ε / 4, by
    change (WithLp.toLp 2 fun _ ↦ ε / 4) 0 ∈ Ioo 0 (ε / 2)
    simp only; constructor <;> linarith⟩
  have hU_sub_Ω : U ⊆ Ω := fun x hx ↦ by
    change x 0 ∈ Ioo (-1 : ℝ) 1
    change x 0 ∈ Ioo 0 (ε / 2) at hx
    dsimp only [ε] at hx; constructor <;> linarith [hx.1, hx.2]
  have hU_sub_margin : U ⊆ marginActiveSet Ω φ δ := fun x hx ↦ by
    change x 0 ∈ Ioo 0 (ε / 2) at hx
    refine ⟨subset_closure (hU_sub_Ω hx), fun j hne ↦ ?_⟩
    have hv0 : minEnvelope φ x = 0 := by
      refine le_antisymm ((minEnvelope_le φ x 0).trans_eq (by simp [φ])) ?_
      refine le_minEnvelope (by norm_num) fun i ↦ ?_
      rcases i with ⟨_ | _ | _ | i, hi⟩
      · exact le_rfl
      · change 0 ≤ 5 * ε; linarith
      · change 0 ≤ 5 * ε + x 0 / 2; linarith [hx.1]
      · omega
    rw [hv0]
    rcases j with ⟨_ | _ | _ | j, hj⟩
    · exact absurd hv0 hne
    · change 0 ≤ 5 * ε - δ; dsimp only [δ]; linarith
    · change 0 ≤ (5 * ε + x 0 / 2) - δ; dsimp only [δ]; linarith [hx.1]
    · omega
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hg_5ε : gPiece ε (5 * ε) = (173 / 40 : ℝ) * ε := by
    dsimp only [gPiece]
    rw [moreauPosPart_of_le (by positivity) (by linarith),
      moreauPosPart_of_le hε.le (by linarith)]
    ring
  have hdiff_ge : ∀ x ∈ U,
      17 / 800 ≤ ‖∇ (minEnvelope φ) x - ∇ (smoothMinEnvelope (gPiece ε) φ) x‖ := fun x hx ↦ by
    have hxΩ : x ∈ Ω := hU_sub_Ω hx
    change x 0 ∈ Ioo 0 (ε / 2) at hx
    have gv : ∇ (minEnvelope φ) x = 0 := by
      have heq : minEnvelope φ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hU_open.mem_nhds hx) fun y hy ↦ by
          change y 0 ∈ Ioo 0 (ε / 2) at hy
          refine le_antisymm ((minEnvelope_le φ y 0).trans_eq (by simp [φ])) ?_
          refine le_minEnvelope (by norm_num) fun i ↦ ?_
          rcases i with ⟨_ | _ | _ | i, hi⟩
          · exact le_rfl
          · change 0 ≤ 5 * ε; linarith
          · change 0 ≤ 5 * ε + y 0 / 2; linarith [hy.1]
          · omega
      rw [gradient, heq.fderiv_eq, fderiv_const_apply]; simp
    have g0 : ∇ (φ 0) x = 0 := by
      have hp : φ 0 = fun _ ↦ (0 : ℝ) := rfl
      rw [gradient, hp, fderiv_const_apply]; simp
    have g1 : ∇ (φ 1) x = 0 := by
      have hp : φ 1 = fun _ ↦ 5 * ε := rfl
      rw [gradient, hp, fderiv_const_apply]; simp
    have g2 : ∇ (φ 2) x = (1 / 2 : ℝ) • e := by
      have hp : φ 2 = fun y ↦ 5 * ε + (1 / 2 : ℝ) * ⟪e, y⟫_ℝ := funext fun y ↦ by
        simp [φ, e, EuclideanSpace.inner_single_left]; ring
      have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ 5 * ε + (1 / 2 : ℝ) * ⟪e, y⟫_ℝ)
          ((1 / 2 : ℝ) • innerSL ℝ e) x :=
        ((innerSL ℝ e).hasFDerivAt.const_mul (1 / 2)).const_add (5 * ε)
      rw [gradient, hp, hfd.fderiv, map_smul]
      have hdual : innerSL ℝ e = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e :=
        ContinuousLinearMap.ext fun w ↦ by simp [InnerProductSpace.toDual_apply_apply]
      rw [hdual, LinearIsometryEquiv.symm_apply_apply]
    set a : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun k ↦ φ k x
    have hp2 : probWeight (gPiece ε) 3 2 a =
        1 - deriv (gPiece ε) ((173 / 40 : ℝ) * ε + x 0 / 2) := by
      change probWeight (gPiece ε) 3 (Fin.last 2) a = _
      rw [probWeight_succ_last (isPositivePartReg_gPiece hε).contDiff (by norm_num : 1 ≤ 2) a,
        smoothMin_succ (gPiece ε) (by norm_num : 1 ≤ 1) (dropLast a), smoothMin_one]
      have ha0 : (dropLast (dropLast a)).ofLp 0 = 0 := rfl
      have ha1 : (dropLast a).ofLp (Fin.last 1) = 5 * ε := rfl
      have ha2 : a.ofLp (Fin.last 2) = 5 * ε + x 0 / 2 := rfl
      rw [ha0, ha1, ha2, sub_zero, hg_5ε]
      congr 2; ring
    set s₂ : ℝ := (173 / 40 : ℝ) * ε + x 0 / 2
    have hderiv_s₂ : deriv (gPiece ε) s₂ = 9 / 10 + (s₂ - 4 * ε) / (10 * ε) := by
      rw [deriv_gPiece_eq hε s₂, deriv_moreauPosPart (half_pos hε), deriv_moreauPosPart hε]
      have h1 : min 1 (max 0 (s₂ / (ε / 2))) = 1 := by
        rw [max_eq_right (div_nonneg (by dsimp only [s₂]; linarith [hx.1]) (by positivity)),
          min_eq_left ((one_le_div (by positivity)).2 (by dsimp only [s₂]; linarith [hx.1]))]
      have h2 : min 1 (max 0 ((s₂ - 4 * ε) / ε)) = (s₂ - 4 * ε) / ε := by
        rw [max_eq_right (div_nonneg (by dsimp only [s₂]; linarith [hx.1]) hε.le),
          min_eq_right ((div_le_one hε).2 (by dsimp only [s₂]; linarith [hx.2]))]
      rw [h1, h2]; ring
    have hp2_ge : 17 / 400 ≤ probWeight (gPiece ε) 3 2 a := by
      rw [hp2, hderiv_s₂]
      dsimp only [s₂]
      have hfrac : ((173 / 40 : ℝ) * ε + x 0 / 2 - 4 * ε) / (10 * ε) ≤ 23 / 400 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [hx.2]
      linarith
    rw [gv, gradient_smoothMinEnvelope_eq hΩ hφ_c2 (isPositivePartReg_gPiece hε) hxΩ,
      Fin.sum_univ_three, g0, g1, g2, smul_zero, smul_zero, zero_add, zero_add, zero_sub,
      norm_neg, smul_smul, norm_smul, he_norm, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith
  have hS_closed : IsClosed (marginActiveSet Ω φ δ) :=
    isClosed_marginActiveSet (fun j ↦ (hφ_c2 j).continuousOn) δ
  have hmeas_res : volume.restrict (marginActiveSet Ω φ δ) U ≠ 0 := by
    rw [Measure.restrict_apply hU_open.measurableSet, inter_eq_left.2 hU_sub_margin]
    exact hU_open.measure_ne_zero volume hU_ne
  have hge : ENNReal.ofReal (17 / 800) ≤
      eLpNorm (fun x ↦ ∇ (minEnvelope φ) x - ∇ (smoothMinEnvelope (gPiece ε) φ) x) ⊤
        (volume.restrict (marginActiveSet Ω φ δ)) := by
    rw [eLpNorm_exponent_top
      (f := fun x ↦ ∇ (minEnvelope φ) x - ∇ (smoothMinEnvelope (gPiece ε) φ) x)
      ((TauCeti.measurable_gradient _).sub (TauCeti.measurable_gradient _)).aestronglyMeasurable]
    by_contra hlt; push Not at hlt
    have hae_not : ∀ᵐ x ∂(volume.restrict (marginActiveSet Ω φ δ)), x ∉ U := by
      filter_upwards [ae_le_eLpNormEssSup
        (f := fun x ↦ ∇ (minEnvelope φ) x - ∇ (smoothMinEnvelope (gPiece ε) φ) x)
        (μ := volume.restrict (marginActiveSet Ω φ δ))] with x hx hxU
      rw [← ofReal_norm] at hx
      exact not_le_of_gt hlt ((ENNReal.ofReal_le_ofReal (hdiff_ge x hxU)).trans hx)
    exact hmeas_res (by simpa only [Classical.not_not, Set.ofPred_mem_eq] using ae_iff.1 hae_not)
  have hlt_top : eLpNorm (fun x ↦ ∇ (minEnvelope φ) x - ∇ (smoothMinEnvelope (gPiece ε) φ) x) ⊤
      (volume.restrict (marginActiveSet Ω φ δ)) < ⊤ := by
    have hL_bd : ∀ i : Fin 3, ∀ x ∈ closure Ω,
        ‖fderivWithin ℝ (φ i) (closure Ω) x‖ ≤ 1 := fun i x hx ↦ by
      rcases i with ⟨_ | _ | _ | i, hi⟩
      · change ‖fderivWithin ℝ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) (closure Ω) x‖ ≤ 1
        rw [fderivWithin_const_apply, norm_zero]; exact zero_le_one
      · change ‖fderivWithin ℝ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ 5 * ε) (closure Ω) x‖ ≤ 1
        rw [fderivWithin_const_apply, norm_zero]; exact zero_le_one
      · let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
        have hp2 : φ ⟨2, hi⟩ = fun y ↦ 5 * ε + ((1 / 2 : ℝ) • p0) y := funext fun y ↦ by
          change 5 * ε + y 0 / 2 = _; simp [p0]; ring
        rw [hp2, (((1 / 2 : ℝ) • p0).hasFDerivAt.const_add (5 * ε)).hasFDerivWithinAt.fderivWithin
          (hΩ.uniqueDiffOn_closure x hx)]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
          simp only [smul_apply, p0, PiLp.proj_apply, smul_eq_mul,
            Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have hv0 : |v.ofLp 0| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v (0 : Fin 1)
          have hv_nn : 0 ≤ ‖v‖ := norm_nonneg v
          linarith
      · omega
    rw [eLpNorm_exponent_top
      (f := fun x ↦ ∇ (minEnvelope φ) x - ∇ (smoothMinEnvelope (gPiece ε) φ) x)
      ((TauCeti.measurable_gradient _).sub (TauCeti.measurable_gradient _)).aestronglyMeasurable]
    have hae_bd : ∀ᵐ x ∂(volume.restrict (marginActiveSet Ω φ δ)),
        ‖∇ (minEnvelope φ) x - ∇ (smoothMinEnvelope (gPiece ε) φ) x‖ ≤ 2 := by
      filter_upwards [ae_mem_open_of_subset_closure hΩ hS_closed.measurableSet
        (fun _ hx ↦ hx.1)] with x hxΩ
      have h1 : ‖∇ (minEnvelope φ) x‖ ≤ 1 := by
        have hlip_eq : LipschitzOnWith 1 (minEnvelope φ) (closure Ω) := by
          refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
          rw [NNReal.coe_one, one_mul, Real.dist_eq]
          let ay : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun k ↦ φ k y
          let az : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun k ↦ φ k z
          have hofLp : dist ay.ofLp az.ofLp ≤ dist ay az :=
            (dist_pi_le_iff dist_nonneg).2 fun i ↦ by
              rw [dist_eq_norm, dist_eq_norm]; exact PiLp.norm_apply_le (ay - az) i
          refine (((lipschitzWith_exactMin_ofLp 3).dist_le_mul ay.ofLp az.ofLp).trans
            (mul_le_mul_of_nonneg_left hofLp (NNReal.coe_nonneg 1))).trans ?_
          rw [NNReal.coe_one, one_mul]
          refine (PiLp.dist_eq_of_L2 ay az).trans_le ?_
          have hsq : ∑ i : Fin 3, dist ((WithLp.toLp 2 fun k ↦ φ k y).ofLp i)
              ((WithLp.toLp 2 fun k ↦ φ k z).ofLp i) ^ 2 ≤
              1 * dist y z ^ 2 := by
            have hsum : ∑ i : Fin 3, dist ((WithLp.toLp 2 fun k ↦ φ k y).ofLp i)
                ((WithLp.toLp 2 fun k ↦ φ k z).ofLp i) ^ 2 ≤
                ∑ _i : Fin 3, ((1 / 2 : ℝ) * ‖y - z‖) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ by
                rw [PiLp.toLp_apply, PiLp.toLp_apply, Real.dist_eq]
                have hli : |φ i y - φ i z| ≤ (1 / 2 : ℝ) * ‖y - z‖ := by
                  rcases i with ⟨_ | _ | _ | i, hi⟩
                  · simp [φ]
                  · simp [φ]
                  · have hd : φ ⟨2, hi⟩ y - φ ⟨2, hi⟩ z = (1 / 2 : ℝ) * (y.ofLp 0 - z.ofLp 0) := by
                      change (5 * ε + y.ofLp 0 / 2) - (5 * ε + z.ofLp 0 / 2) = _; ring
                    rw [hd, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
                    have hc : |y.ofLp 0 - z.ofLp 0| ≤ ‖y - z‖ := by
                      simpa using PiLp.norm_apply_le (y - z) (0 : Fin 1)
                    gcongr
                  · omega
                exact pow_le_pow_left₀ (abs_nonneg _) hli 2
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
            rw [dist_eq_norm]
            linarith [sq_nonneg ‖y - z‖]
          calc √(∑ i : Fin 3, dist ((WithLp.toLp 2 fun k ↦ φ k y).ofLp i)
                  ((WithLp.toLp 2 fun k ↦ φ k z).ofLp i) ^ 2)
              ≤ √(1 * dist y z ^ 2) := Real.sqrt_le_sqrt hsq
            _ = dist y z := by rw [one_mul, Real.sqrt_sq dist_nonneg]
        simpa using norm_gradient_le_of_lipschitzOnWith hΩ.isOpen
          (hlip_eq.mono subset_closure) x hxΩ
      have h2 := norm_gradient_smoothMinEnvelope_le hΩ (by norm_num : 1 ≤ 3) hφ_c2 hL_bd
        (isPositivePartReg_gPiece hε) hxΩ
      exact (norm_sub_le _ _).trans (by linarith)
    exact (eLpNormEssSup_le_of_ae_bound hae_bd).trans_lt ENNReal.ofReal_lt_top
  have hreal_ge : 17 / 800 ≤
      (eLpNorm (fun x ↦ ∇ (minEnvelope φ) x - ∇ (smoothMinEnvelope (gPiece ε) φ) x) ⊤
        (volume.restrict (marginActiveSet Ω φ δ))).toReal := by
    have h1 := ENNReal.toReal_mono hlt_top.ne hge
    rw [ENNReal.toReal_ofReal (by norm_num)] at h1
    exact h1
  exact lt_of_lt_of_le (by norm_num) hreal_ge

end Estimate410Note

/-! ### Repaired `(4.25)`, `(4.22)`, and `(4.23)` (`Theorem 4.3`) -/

section RepairedTheorem43

/-- **Repaired `(4.25)` (`Theo:errorboundsLoc:eq6`, `main.tex` line 1231, `arXiv:2602.07770v2`)**:
for `1 ≤ n`, `x ∈ marginActiveSet Ω φ δ`, `0 < ε`, and `((n : ℝ) - 1) * ε ≤ δ / 2`, the maximal
active weight satisfies `|1 - p_{n, î, ε}(Φ(x))| ≤ g'_ε(0) + (1 - g'_ε(δ / 2)^{n - 1})`. -/
theorem abs_one_sub_probWeight_maxActiveIndex_le {d n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {ε δ : ℝ} {g : ℝ → ℝ} (hg : IsPositivePartReg ε g) (hupper : IsPositivePartUpperBound g)
    (hε : 0 < ε) (hε_le : ((n : ℝ) - 1) * ε ≤ δ / 2)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ marginActiveSet Ω φ δ) :
    let a : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦ φ k x
    let iHat : Fin n := maxActiveIndex (Nat.zero_lt_of_lt hn) a
    |1 - probWeight g n iHat a| ≤ deriv g 0 + (1 - (deriv g (δ / 2)) ^ (n - 1)) := by
  intro a iHat
  have hnpos : 0 < n := Nat.zero_lt_of_lt hn
  have hw_le1 : probWeight g n iHat a ≤ 1 := probWeight_le_one hg hn iHat a
  rw [abs_of_nonneg (sub_nonneg.2 hw_le1), probWeight_eq_prod hg.contDiff hn iHat a]
  set S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ iHat.1 < k.1
  set P : ℝ := ∏ k ∈ S, deriv g (a.ofLp k - smoothMin g k.1 (prefixVec k.1 k.isLt.le a))
  set R : ℝ := if iHat.1 = 0 then 1 else
    1 - deriv g (a.ofLp iHat - smoothMin g iHat.1 (prefixVec iHat.1 iHat.isLt.le a))
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun k _ ↦ hg.deriv_nonneg _
  have hP1 : P ≤ 1 :=
    finset_prod_le_one (fun k _ ↦ hg.deriv_nonneg _) (fun k _ ↦ hg.deriv_le_one _)
  have hR1 : R ≤ 1 := by
    dsimp only [R]; split_ifs
    · exact le_rfl
    · linarith [hg.deriv_nonneg
        (a.ofLp iHat - smoothMin g iHat.1 (prefixVec iHat.1 iHat.isLt.le a))]
  have h1R : 1 - R ≤ deriv g 0 := by
    dsimp only [R]; split_ifs with hi0
    · simp only [sub_self]; exact hg.deriv_nonneg 0
    · simp only [sub_sub_cancel]
      refine hg.monotone_deriv ?_
      have hi_act : exactMin n a = a.ofLp iHat := exactMin_eq_maxActiveIndex hnpos a
      have hpref := exactMin_le_exactMin_prefixVec (Nat.pos_of_ne_zero hi0) iHat.isLt.le a
      have hsm := exactMin_le_smoothMin hupper iHat.1 (prefixVec iHat.1 iHat.isLt.le a)
      linarith
  have hS_card : S.card ≤ n - 1 := by
    have hsub : S ⊆ Finset.univ.erase ⟨0, hnpos⟩ := fun k hk ↦ by
      have hlt : iHat.1 < k.1 := (Finset.mem_filter.1 hk).2
      exact Finset.mem_erase.2 ⟨fun h0 ↦ by simp [Fin.ext_iff] at h0; omega, Finset.mem_univ k⟩
    exact (Finset.card_le_card hsub).trans (by simp [Finset.card_erase_of_mem])
  have hP_ge : (deriv g (δ / 2)) ^ (n - 1) ≤ P := by
    have hpow_le : (deriv g (δ / 2)) ^ (n - 1) ≤ (deriv g (δ / 2)) ^ S.card :=
      pow_le_pow_of_le_one (hg.deriv_nonneg _) (hg.deriv_le_one _) hS_card
    refine hpow_le.trans (finset_prod_ge_pow (hg.deriv_nonneg _) fun k hk ↦ ?_)
    have hlt : iHat.1 < k.1 := (Finset.mem_filter.1 hk).2
    have hk_not : k ∉ activeIndices a := fun hk_act ↦ by
      have := le_maxActiveIndex hnpos hk_act
      change k.1 ≤ iHat.1 at this
      omega
    have hgap := (mem_marginActiveSet_iff_not_mem_activeIndices.1 hx).2 k hk_not
    have hmin_eq : minEnvelope φ x = exactMin n a := rfl
    have hφk_eq : φ k x = a.ofLp k := rfl
    rw [hmin_eq, hφk_eq] at hgap
    have hk1 : 1 ≤ k.1 := by omega
    have hpref_le : exactMin k.1 (prefixVec k.1 k.isLt.le a) ≤ exactMin n a := by
      rw [exactMin_eq_maxActiveIndex hnpos a]
      exact (exactMin_le_ofLp (prefixVec k.1 k.isLt.le a) ⟨iHat.1, hlt⟩).trans_eq rfl
    have hsm_err := abs_le.1 (abs_smoothMin_sub_exactMin_le hg hk1 (prefixVec k.1 k.isLt.le a))
    have hk_le_n : ((k.1 : ℝ) - 1) * ε ≤ ((n : ℝ) - 1) * ε := by
      gcongr
      exact_mod_cast k.isLt.le
    refine hg.monotone_deriv ?_
    linarith [hsm_err.2]
  have hmul_le : P * (1 - R) ≤ 1 * (1 - R) :=
    mul_le_mul_of_nonneg_right hP1 (by linarith)
  linarith

private lemma gradient_smoothMinEnvelope_eq_of_c1 {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 1 (φ i) (closure Ω)) {ε : ℝ} {g : ℝ → ℝ}
    (hg : IsPositivePartReg ε g) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    ∇ (smoothMinEnvelope g φ) x =
      ∑ i : Fin n, probWeight g n i (WithLp.toLp 2 fun k ↦ φ k x) • ∇ (φ i) x := by
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ WithLp.toLp 2 fun k ↦ φ k z
  have hΦ_eq : Φ = ∑ k : Fin n, fun z ↦ φ k z • EuclideanSpace.single k (1 : ℝ) := by
    ext z i; simp [Φ, Finset.sum_apply, Pi.single_apply]
  have hφ_diff : ∀ i : Fin n, DifferentiableAt ℝ (φ i) x := fun i ↦
    ((hφ i).mono subset_closure).differentiableOn one_ne_zero x hx
      |>.differentiableAt (hΩ.isOpen.mem_nhds hx)
  have hΦ_deriv : HasFDerivAt Φ
      (∑ k : Fin n, (fderiv ℝ (φ k) x).smulRight (EuclideanSpace.single k (1 : ℝ))) x := by
    rw [hΦ_eq]; exact HasFDerivAt.sum fun k _ ↦ (hφ_diff k).hasFDerivAt.smul_const _
  have hcomp := (differentiable_smoothMin hg.contDiff n (Φ x)).hasFDerivAt.comp x hΦ_deriv
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2 (hcomp.congr_fderiv ?_))
  ext v
  have hdual_sm : ∀ a b, ⟪∇ (smoothMin g n) a, b⟫_ℝ = fderiv ℝ (smoothMin g n) a b :=
    fun a b ↦ by simp [gradient, InnerProductSpace.toDual_symm_apply]
  have hdual_φ : ∀ i, ⟪∇ (φ i) x, v⟫_ℝ = fderiv ℝ (φ i) x v :=
    fun i ↦ by simp [gradient, InnerProductSpace.toDual_symm_apply]
  simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
    sum_apply, ContinuousLinearMap.smulRight_apply]
  rw [← hdual_sm, inner_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, real_inner_smul_left, ← hdual_φ i,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, gradient_smoothMin_ofLp]
  ring

/-- **Repaired `(4.22)` (`Theo:errorboundsLoc`, `main.tex` line 1190, `arXiv:2602.07770v2`)**:
for `0 < ε` and `((n : ℝ) - 1) * ε ≤ δ / 2`,
`‖∇ v_n - ∇ v_{n,ε}‖_{L^∞(Ω_δ)} ≤ 2 L (g'_ε(0) + (1 - g'_ε(δ / 2)^{n - 1}))`. -/
theorem eLpNorm_top_gradient_smoothMinEnvelope_sub_minEnvelope_le {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n)
    {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 1 (φ i) (closure Ω))
    {L : ℝ} (hL : ∀ i, ∀ x ∈ closure Ω, ‖fderivWithin ℝ (φ i) (closure Ω) x‖ ≤ L)
    {ε δ : ℝ} {g : ℝ → ℝ} (hg : IsPositivePartReg ε g) (hupper : IsPositivePartUpperBound g)
    (hε : 0 < ε) (hε_le : ((n : ℝ) - 1) * ε ≤ δ / 2) :
    eLpNorm (fun x ↦ ∇ (minEnvelope φ) x - ∇ (smoothMinEnvelope g φ) x) ⊤
      (volume.restrict (marginActiveSet Ω φ δ)) ≤
      ENNReal.ofReal (2 * L * (deriv g 0 + (1 - (deriv g (δ / 2)) ^ (n - 1)))) := by
  have hnpos : 0 < n := Nat.zero_lt_of_lt hn
  have hL_nn : 0 ≤ L := by
    obtain ⟨x₀, hx₀⟩ := hΩ.closure_nonempty
    exact (norm_nonneg _).trans (hL ⟨0, hn⟩ x₀ hx₀)
  obtain ⟨Lv, hLv⟩ := exists_lip_minEnvelope_of_c1 hΩ hn hφ
  have hS_closed : IsClosed (marginActiveSet Ω φ δ) :=
    isClosed_marginActiveSet (fun j ↦ (hφ j).continuousOn) δ
  rw [eLpNorm_exponent_top
    (f := fun x ↦ ∇ (minEnvelope φ) x - ∇ (smoothMinEnvelope g φ) x)
    ((TauCeti.measurable_gradient _).sub (TauCeti.measurable_gradient _)).aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [ae_restrict_mem hS_closed.measurableSet,
    ae_mem_open_and_differentiableAt_of_subset_closure hΩ hS_closed.measurableSet
      (fun _ hx ↦ hx.1) hLv] with x hxS ⟨hxΩ, hdv⟩
  set a : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦ φ k x
  set iHat : Fin n := maxActiveIndex hnpos a
  have hφ_diff : DifferentiableAt ℝ (φ iHat) x :=
    ((hφ iHat).mono subset_closure).differentiableOn one_ne_zero x hxΩ |>.differentiableAt
      (hΩ.isOpen.mem_nhds hxΩ)
  have hvi_eq : φ iHat x = minEnvelope φ x := by
    simpa [minEnvelope_def] using
      ((mem_activeIndices_iff a iHat).1 (maxActiveIndex_mem hnpos a)).symm
  rw [gradient_minEnvelope_eq_of_mem_activeIndices hdv hφ_diff hvi_eq,
    gradient_smoothMinEnvelope_eq_of_c1 hΩ hφ hg hxΩ]
  have hsum_w := sum_probWeight_eq_one hg hn a
  have hsplit : ∇ (φ iHat) x - ∑ j : Fin n, probWeight g n j a • ∇ (φ j) x =
      (1 - probWeight g n iHat a) • ∇ (φ iHat) x -
        ∑ j ∈ Finset.univ.erase iHat, probWeight g n j a • ∇ (φ j) x := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ probWeight g n j a • ∇ (φ j) x)
      (Finset.mem_univ iHat), sub_smul, one_smul]
    abel
  have hgrad_bd : ∀ j : Fin n, ‖∇ (φ j) x‖ ≤ L := fun j ↦ by
    rw [TauCeti.norm_gradient_eq_norm_fderiv,
      ← fderivWithin_of_mem_nhds (mem_of_superset (hΩ.isOpen.mem_nhds hxΩ) subset_closure)]
    exact hL j x (subset_closure hxΩ)
  have h1 : ‖(1 - probWeight g n iHat a) • ∇ (φ iHat) x‖ ≤
      (1 - probWeight g n iHat a) * L := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (probWeight_le_one hg hn iHat a))]
    exact mul_le_mul_of_nonneg_left (hgrad_bd iHat)
      (sub_nonneg.2 (probWeight_le_one hg hn iHat a))
  have h2 : ‖∑ j ∈ Finset.univ.erase iHat, probWeight g n j a • ∇ (φ j) x‖ ≤
      (1 - probWeight g n iHat a) * L := by
    calc ‖∑ j ∈ Finset.univ.erase iHat, probWeight g n j a • ∇ (φ j) x‖
        ≤ ∑ j ∈ Finset.univ.erase iHat, ‖probWeight g n j a • ∇ (φ j) x‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase iHat, probWeight g n j a * L :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (probWeight_nonneg hg hn j a)]
            exact mul_le_mul_of_nonneg_left (hgrad_bd j) (probWeight_nonneg hg hn j a)
      _ = (∑ j ∈ Finset.univ.erase iHat, probWeight g n j a) * L := (Finset.sum_mul _ _ _).symm
      _ = (1 - probWeight g n iHat a) * L := by
          rw [← Finset.add_sum_erase Finset.univ (fun j ↦ probWeight g n j a)
            (Finset.mem_univ iHat)] at hsum_w
          congr 1; linarith
  have hw_abs := abs_one_sub_probWeight_maxActiveIndex_le hn hg hupper hε hε_le hxS
  dsimp only at hw_abs
  rw [abs_of_nonneg (sub_nonneg.2 (probWeight_le_one hg hn iHat a))] at hw_abs
  rw [hsplit]
  calc ‖(1 - probWeight g n iHat a) • ∇ (φ iHat) x -
          ∑ j ∈ Finset.univ.erase iHat, probWeight g n j a • ∇ (φ j) x‖
      ≤ ‖(1 - probWeight g n iHat a) • ∇ (φ iHat) x‖ +
          ‖∑ j ∈ Finset.univ.erase iHat, probWeight g n j a • ∇ (φ j) x‖ := norm_sub_le _ _
    _ ≤ (1 - probWeight g n iHat a) * L + (1 - probWeight g n iHat a) * L := add_le_add h1 h2
    _ = 2 * L * (1 - probWeight g n iHat a) := by ring
    _ ≤ 2 * L * (deriv g 0 + (1 - (deriv g (δ / 2)) ^ (n - 1))) :=
        mul_le_mul_of_nonneg_left hw_abs (by positivity)

private lemma norm_gradient_smoothMinEnvelope_sub_le {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n)
    {φ φ_m : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 1 (φ i) (closure Ω))
    (hφ_m : ∀ i, ContDiffOn ℝ 1 (φ_m i) (closure Ω))
    {L E₀ E₁ : ℝ}
    (hL : ∀ i, ∀ x ∈ closure Ω, ‖fderivWithin ℝ (φ i) (closure Ω) x‖ ≤ L)
    (hE₀ : ∀ i, ∀ x ∈ closure Ω, |φ i x - φ_m i x| ≤ E₀)
    (hE₁ : ∀ i, ∀ x ∈ closure Ω,
      ‖fderivWithin ℝ (φ i) (closure Ω) x - fderivWithin ℝ (φ_m i) (closure Ω) x‖ ≤ E₁)
    {ε : ℝ} {g : ℝ → ℝ} (hg : IsPositivePartReg ε g)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    ‖∇ (smoothMinEnvelope g φ) x - ∇ (smoothMinEnvelope g φ_m) x‖ ≤
      2 * (n : ℝ) * ((n : ℝ) - 1) * L * hessianBound g * E₀ + E₁ := by
  have hL_nn : 0 ≤ L := by
    obtain ⟨x₀, hx₀⟩ := hΩ.closure_nonempty
    exact (norm_nonneg _).trans (hL ⟨0, hn⟩ x₀ hx₀)
  have hE₀_nn : 0 ≤ E₀ := (abs_nonneg _).trans (hE₀ ⟨0, hn⟩ _ hΩ.closure_nonempty.some_mem)
  have hM_nn : 0 ≤ 2 * ((n : ℝ) - 1) * hessianBound g :=
    mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 (by exact_mod_cast hn)))
      (hessianBound_nonneg g)
  rw [gradient_smoothMinEnvelope_eq_of_c1 hΩ hφ hg hx,
    gradient_smoothMinEnvelope_eq_of_c1 hΩ hφ_m hg hx]
  set ax := WithLp.toLp 2 fun k ↦ φ k x
  set ay := WithLp.toLp 2 fun k ↦ φ_m k x
  set wx : Fin n → ℝ := fun i ↦ probWeight g n i ax
  set wy : Fin n → ℝ := fun i ↦ probWeight g n i ay
  have hsplit : (∑ i : Fin n, wx i • ∇ (φ i) x) - (∑ i : Fin n, wy i • ∇ (φ_m i) x) =
      (∑ i : Fin n, (wx i - wy i) • ∇ (φ i) x) +
        ∑ i : Fin n, wy i • (∇ (φ i) x - ∇ (φ_m i) x) := by
    simp only [sub_smul, smul_sub, Finset.sum_sub_distrib]; abel
  have hΦ_diff : ‖ax - ay‖ ^ 2 ≤ (n : ℝ) * E₀ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum_le : ∑ i : Fin n, ‖(ax - ay).ofLp i‖ ^ 2 ≤ ∑ _i : Fin n, E₀ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        simpa [ax, ay, Real.norm_eq_abs] using
          pow_le_pow_left₀ (abs_nonneg _) (hE₀ i x (subset_closure hx)) 2
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum_le
  have hsum_w : (∑ i : Fin n, |wx i - wy i|) ^ 2 ≤
      (n : ℝ) * ‖∇ (smoothMin g n) ax - ∇ (smoothMin g n) ay‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ |wx i - wy i|)
    have hnorm_sq : ∑ i : Fin n, |wx i - wy i| ^ 2 =
        ‖∇ (smoothMin g n) ax - ∇ (smoothMin g n) ay‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, gradient_smoothMin_ofLp, wx, wy]
    simp only [one_mul, one_pow] at hcs
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      hnorm_sq] at hcs
    exact hcs
  have hgrad_sm_lip := (lipschitzWith_gradient_smoothMin hg hn).dist_le_mul ax ay
  rw [Real.coe_toNNReal _ hM_nn, dist_eq_norm, dist_eq_norm] at hgrad_sm_lip
  have hterm1_sq : (L * ∑ i : Fin n, |wx i - wy i|) ^ 2 ≤
      (2 * (n : ℝ) * ((n : ℝ) - 1) * L * hessianBound g * E₀) ^ 2 := by
    set M := 2 * ((n : ℝ) - 1) * hessianBound g
    have h1 := hsum_w.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hgrad_sm_lip 2) (Nat.cast_nonneg n))
    have h2 : L ^ 2 * (∑ i : Fin n, |wx i - wy i|) ^ 2 ≤ L ^ 2 * ((n : ℝ) * (M * ‖ax - ay‖) ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    have h3 : L ^ 2 * (n : ℝ) * M ^ 2 * ‖ax - ay‖ ^ 2 ≤
        L ^ 2 * (n : ℝ) * M ^ 2 * ((n : ℝ) * E₀ ^ 2) := by gcongr
    have heq : (2 * (n : ℝ) * ((n : ℝ) - 1) * L * hessianBound g * E₀) ^ 2 =
        L ^ 2 * (n : ℝ) * M ^ 2 * ((n : ℝ) * E₀ ^ 2) := by simp only [M]; ring
    rw [mul_pow]; linarith
  have hterm1 : ‖∑ i : Fin n, (wx i - wy i) • ∇ (φ i) x‖ ≤
      2 * (n : ℝ) * ((n : ℝ) - 1) * L * hessianBound g * E₀ := by
    have hle1 : ‖∑ i : Fin n, (wx i - wy i) • ∇ (φ i) x‖ ≤ L * ∑ i : Fin n, |wx i - wy i| := by
      have h1 : ‖∑ i : Fin n, (wx i - wy i) • ∇ (φ i) x‖ ≤
          ∑ i : Fin n, |wx i - wy i| * ‖∇ (φ i) x‖ :=
        (norm_sum_le (Finset.univ : Finset (Fin n)) fun i ↦ (wx i - wy i) • ∇ (φ i) x).trans_eq
          (Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs])
      have h2 : ∑ i : Fin n, |wx i - wy i| * ‖∇ (φ i) x‖ ≤ ∑ i : Fin n, |wx i - wy i| * L :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by
          rw [TauCeti.norm_gradient_eq_norm_fderiv,
            ← fderivWithin_of_mem_nhds (mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure)]
          exact hL i x (subset_closure hx)) (abs_nonneg _)
      rw [← Finset.sum_mul, mul_comm] at h2; exact h1.trans h2
    have hn1_nn : 0 ≤ (n : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hn)
    have hbd_nn : 0 ≤ 2 * (n : ℝ) * ((n : ℝ) - 1) * L * hessianBound g * E₀ := by
      have := hessianBound_nonneg g; positivity
    exact hle1.trans (abs_le_of_sq_le_sq' hterm1_sq hbd_nn |>.2)
  have hterm2 : ‖∑ i : Fin n, wy i • (∇ (φ i) x - ∇ (φ_m i) x)‖ ≤ E₁ := by
    have h1 : ‖∑ i : Fin n, wy i • (∇ (φ i) x - ∇ (φ_m i) x)‖ ≤
        ∑ i : Fin n, wy i * ‖∇ (φ i) x - ∇ (φ_m i) x‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (probWeight_nonneg hg hn i ay)])
    have h2 : ∑ i : Fin n, wy i * ‖∇ (φ i) x - ∇ (φ_m i) x‖ ≤ ∑ i : Fin n, wy i * E₁ :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by
        rw [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map,
          ← fderivWithin_of_mem_nhds (mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure),
          ← fderivWithin_of_mem_nhds (mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure)]
        exact hE₁ i x (subset_closure hx)) (probWeight_nonneg hg hn i ay)
    rw [← Finset.sum_mul, sum_probWeight_eq_one hg hn ay, one_mul] at h2
    exact h1.trans h2
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- **Repaired `(4.23)` (`Theo:errorboundsLoc`, `main.tex` line 1196, `arXiv:2602.07770v2`)**:
combined `L^∞(Ω_δ)` gradient error bound between `minEnvelope φ` and `smoothMinEnvelope g φ_m`
with `deriv g (δ / 2) ^ (n - 1)`. -/
theorem eLpNorm_top_gradient_paramApprox_sub_minEnvelope_le {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n)
    {φ φ_m : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 1 (φ i) (closure Ω))
    (hφ_m : ∀ i, ContDiffOn ℝ 1 (φ_m i) (closure Ω))
    {L E₀ E₁ : ℝ}
    (hL : ∀ i, ∀ x ∈ closure Ω, ‖fderivWithin ℝ (φ i) (closure Ω) x‖ ≤ L)
    (hE₀ : ∀ i, ∀ x ∈ closure Ω, |φ i x - φ_m i x| ≤ E₀)
    (hE₁ : ∀ i, ∀ x ∈ closure Ω,
      ‖fderivWithin ℝ (φ i) (closure Ω) x - fderivWithin ℝ (φ_m i) (closure Ω) x‖ ≤ E₁)
    {ε δ : ℝ} {g : ℝ → ℝ} (hg : IsPositivePartReg ε g) (hupper : IsPositivePartUpperBound g)
    (hε : 0 < ε) (hε_le : ((n : ℝ) - 1) * ε ≤ δ / 2) :
    eLpNorm (fun x ↦ ∇ (minEnvelope φ) x - ∇ (smoothMinEnvelope g φ_m) x) ⊤
      (volume.restrict (marginActiveSet Ω φ δ)) ≤
      ENNReal.ofReal
        (2 * L * (deriv g 0 + (1 - (deriv g (δ / 2)) ^ (n - 1))) +
          2 * (n : ℝ) * ((n : ℝ) - 1) * L * hessianBound g * E₀ + E₁) := by
  have hS_closed : IsClosed (marginActiveSet Ω φ δ) :=
    isClosed_marginActiveSet (fun j ↦ (hφ j).continuousOn) δ
  have h1 := eLpNorm_top_gradient_smoothMinEnvelope_sub_minEnvelope_le
    hΩ hn hφ hL hg hupper hε hε_le
  have h2 : eLpNorm (fun x ↦ ∇ (smoothMinEnvelope g φ) x - ∇ (smoothMinEnvelope g φ_m) x) ⊤
      (volume.restrict (marginActiveSet Ω φ δ)) ≤
      ENNReal.ofReal (2 * (n : ℝ) * ((n : ℝ) - 1) * L * hessianBound g * E₀ + E₁) := by
    rw [eLpNorm_exponent_top
      (f := fun x ↦ ∇ (smoothMinEnvelope g φ) x - ∇ (smoothMinEnvelope g φ_m) x)
      ((TauCeti.measurable_gradient _).sub (TauCeti.measurable_gradient _)).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [ae_mem_open_of_subset_closure hΩ hS_closed.measurableSet
      (fun _ hx ↦ hx.1)] with x hxΩ
    exact norm_gradient_smoothMinEnvelope_sub_le hΩ hn hφ hφ_m hL hE₀ hE₁ hg hxΩ
  have heq : (fun x ↦ ∇ (minEnvelope φ) x - ∇ (smoothMinEnvelope g φ_m) x) =
      (fun x ↦ ∇ (minEnvelope φ) x - ∇ (smoothMinEnvelope g φ) x) +
        (fun x ↦ ∇ (smoothMinEnvelope g φ) x - ∇ (smoothMinEnvelope g φ_m) x) := by
    ext x; simp [sub_add_sub_cancel]
  have hL_nn : 0 ≤ L := by
    obtain ⟨x₀, hx₀⟩ := hΩ.closure_nonempty
    exact (norm_nonneg _).trans (hL ⟨0, hn⟩ x₀ hx₀)
  have hE₀_nn : 0 ≤ E₀ := (abs_nonneg _).trans (hE₀ ⟨0, hn⟩ _ hΩ.closure_nonempty.some_mem)
  have hE₁_nn : 0 ≤ E₁ := (norm_nonneg _).trans (hE₁ ⟨0, hn⟩ _ hΩ.closure_nonempty.some_mem)
  have hterm1_nn : 0 ≤ 2 * L * (deriv g 0 + (1 - (deriv g (δ / 2)) ^ (n - 1))) := by
    have h0 := hg.deriv_nonneg 0
    have hpow := pow_le_one₀ (hg.deriv_nonneg (δ / 2)) (hg.deriv_le_one (δ / 2)) (n := n - 1)
    positivity
  have hterm2_nn : 0 ≤ 2 * (n : ℝ) * ((n : ℝ) - 1) * L * hessianBound g * E₀ + E₁ := by
    have hn1_nn : 0 ≤ (n : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hn)
    have := hessianBound_nonneg g; positivity
  rw [heq]
  calc eLpNorm ((fun x ↦ ∇ (minEnvelope φ) x - ∇ (smoothMinEnvelope g φ) x) +
          (fun x ↦ ∇ (smoothMinEnvelope g φ) x - ∇ (smoothMinEnvelope g φ_m) x)) ⊤
          (volume.restrict (marginActiveSet Ω φ δ))
      ≤ eLpNorm (fun x ↦ ∇ (minEnvelope φ) x - ∇ (smoothMinEnvelope g φ) x) ⊤
          (volume.restrict (marginActiveSet Ω φ δ)) +
        eLpNorm (fun x ↦ ∇ (smoothMinEnvelope g φ) x - ∇ (smoothMinEnvelope g φ_m) x) ⊤
          (volume.restrict (marginActiveSet Ω φ δ)) := eLpNorm_add_le le_top
    _ ≤ ENNReal.ofReal (2 * L * (deriv g 0 + (1 - (deriv g (δ / 2)) ^ (n - 1)))) +
          ENNReal.ofReal (2 * (n : ℝ) * ((n : ℝ) - 1) * L * hessianBound g * E₀ + E₁) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal
          (2 * L * (deriv g 0 + (1 - (deriv g (δ / 2)) ^ (n - 1))) +
            2 * (n : ℝ) * ((n : ℝ) - 1) * L * hessianBound g * E₀ + E₁) := by
        rw [← ENNReal.ofReal_add hterm1_nn hterm2_nn, add_assoc]

end RepairedTheorem43

end Papers.arxiv_2602_07770
