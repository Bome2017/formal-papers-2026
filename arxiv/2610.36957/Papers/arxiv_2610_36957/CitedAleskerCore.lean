module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyajyoti Achar, Md Hasan Ali Biswas,
   Ramesh Manna, "Characterization of Fourier transform of Hilbert space Valued functions",
   arXiv:2610.36957 (v1), https://arxiv.org/abs/2610.36957v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36957.CitedAleskerLemmas

import PaperLib.Analysis.Complex.MultiplicativeCharacter
import PaperLib.Analysis.Distribution.TemperedSupport
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft

/-!
# Core Structural Step for the Alesker–Artstein-Avidan–Milman Theorem

This module proves `th12_core_step`, the main distributional support and multi-index degree
reduction for convolution-and-product preserving automorphisms of `𝓢(ℝⁿ, ℂ)`, used in
`CitedClassical.lean` to prove `th_1_2` and `th_alesker` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_36957.th12_core_step`: extracts the linear spatial map `v : ℝⁿ →L[ℝ] ℝⁿ`
  and multiplicative scalar transformation `β : ℂ → ℂ` (differentiable along `ℝ` at `0`) from a
  convolution-and-product preserving bijection pair `(W, W')`.

## Source correspondence

* `Fourier_Char.tex` (arXiv:2610.36957v1): Section 1, core step
  for `th: 1.2` (`L62-68`).
-/

public section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff FourierTransform SchwartzMap Topology

namespace Papers.arxiv_2610_36957

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

section AleskerCore

/-- Core structural step for `th_1_2`: for `n ≥ 1`, any bijective map
`W : 𝓢(ℝⁿ, ℂ) → 𝓢(ℝⁿ, ℂ)` with a bijective extension `W' : 𝓢'(ℝⁿ, ℂ) → 𝓢'(ℝⁿ, ℂ)`
intertwining `temperedConv` and `TemperedDistribution.smulLeftCLM` preserves the Lebesgue
constant distribution, maps Dirac deltas to Dirac deltas along an `ℝ`-continuous linear map `v`,
and satisfies `W g (v x) = β (g x)` for a multiplicative `β : ℂ → ℂ` differentiable along `ℝ` at
`0`. -/
theorem th12_core_step {n : ℕ} [NeZero n]
    (W : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (W' : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) → 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
    (hW : Function.Bijective W) (hW' : Function.Bijective W')
    (hextW : ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      W' (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) = (W f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)))
    (hconvW : ∀ (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
        (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
      W' (temperedConv f g) = temperedConv (W' f) (W g))
    (hmulW : ∀ (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
        (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
      W' (TemperedDistribution.smulLeftCLM ℂ (g : EuclideanSpace ℝ (Fin n) → ℂ) f) =
        TemperedDistribution.smulLeftCLM ℂ
          ((W g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : EuclideanSpace ℝ (Fin n) → ℂ) (W' f)) :
    W' (volume : Measure (EuclideanSpace ℝ (Fin n))).toTemperedDistribution =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toTemperedDistribution ∧
    ∃ (v : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (β : ℂ → ℂ),
      (∀ x : EuclideanSpace ℝ (Fin n),
        W' (TemperedDistribution.delta x) = TemperedDistribution.delta (v x)) ∧
      (∀ (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)),
        W g (v x) = β (g x)) ∧
      (∀ a b : ℂ, β (a * b) = β a * β b) ∧
      DifferentiableAt ℝ (fun t : ℝ ↦ β (t : ℂ)) 0 := by
  classical
  let invW : 𝓢(Euc n, ℂ) → 𝓢(Euc n, ℂ) := (Equiv.ofBijective W hW).symm
  have hWinv : ∀ f, W (invW f) = f := (Equiv.ofBijective W hW).apply_symm_apply
  have hW'0 : W' 0 = 0 := by
    have h0 := hmulW 0 (invW 0)
    rw [map_zero, hWinv 0] at h0
    refine h0.trans ?_
    ext φ
    rw [TemperedDistribution.smulLeftCLM_apply_apply, zero_apply]
    have hsm0 : SchwartzMap.smulLeftCLM ℂ ((0 : 𝓢(Euc n, ℂ)) : Euc n → ℂ) φ = 0 := by
      ext x
      rw [SchwartzMap.smulLeftCLM_apply_apply (0 : 𝓢(Euc n, ℂ)).hasTemperateGrowth]
      simp
    rw [hsm0, map_zero]
  have hW0 : W 0 = 0 := schwartz_coe_injective (by
    change ((W 0 : 𝓢(Euc n, ℂ)) : 𝓢'(Euc n, ℂ)) = ((0 : 𝓢(Euc n, ℂ)) : 𝓢'(Euc n, ℂ))
    rw [← hextW 0, map_zero, hW'0])
  let oneDist : 𝓢'(Euc n, ℂ) := (volume : Measure (Euc n)).toTemperedDistribution
  have hone_smul : ∀ g : 𝓢(Euc n, ℂ),
      TemperedDistribution.smulLeftCLM ℂ (g : Euc n → ℂ) oneDist = (g : 𝓢'(Euc n, ℂ)) := by
    intro g; ext φ
    simp [oneDist, TemperedDistribution.smulLeftCLM_apply_apply,
      SchwartzMap.smulLeftCLM_apply_apply g.hasTemperateGrowth, mul_comm]
  have hW'_one : W' oneDist = oneDist := sub_eq_zero.mp
    (eq_zero_of_forall_smulLeftCLM_eq_zero fun h ↦ by
      rw [map_sub, ← hWinv h, ← hmulW oneDist (invW h), hone_smul, hextW, hone_smul, sub_self])
  have hW'_delta0 : W' (TemperedDistribution.delta 0) = TemperedDistribution.delta 0 := by
    refine sub_eq_zero.mp (eq_zero_of_forall_temperedConv_eq_zero fun h ↦ ?_)
    have hd0 : ∀ f : 𝓢(Euc n, ℂ),
        temperedConv (TemperedDistribution.delta 0) f = (f : 𝓢'(Euc n, ℂ)) := fun f ↦ by
      rw [temperedConv_delta_eq]; congr 1; ext x; simp
    have hsub : temperedConv (W' (TemperedDistribution.delta 0) - TemperedDistribution.delta 0) h =
        temperedConv (W' (TemperedDistribution.delta 0)) h -
          temperedConv (TemperedDistribution.delta 0) h := by ext φ; simp [temperedConv_apply]
    rw [hsub, ← hWinv h, ← hconvW (TemperedDistribution.delta 0) (invW h), hd0, hextW, hd0,
      sub_self]
  have hW_mul : ∀ f g : 𝓢(Euc n, ℂ),
      W (SchwartzMap.smulLeftCLM ℂ (f : Euc n → ℂ) g) =
        SchwartzMap.smulLeftCLM ℂ ((W f : 𝓢(Euc n, ℂ)) : Euc n → ℂ) (W g) := by
    intro f g; apply schwartz_coe_injective
    change ((W _) : 𝓢'(Euc n, ℂ)) = ((SchwartzMap.smulLeftCLM ℂ _ (W g)) : 𝓢'(Euc n, ℂ))
    rw [← hextW, ← TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq, hmulW, hextW,
      TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
  have hdelta_ne : ∀ x : Euc n, W' (TemperedDistribution.delta x) ≠ 0 := by
    intro x hx
    have h0 : TemperedDistribution.delta x = 0 := hW'.injective (hx.trans hW'0.symm)
    have hpi : (0 : ℝ) < (Real.pi : ℂ).re := by simp [Real.pi_pos]
    have hev := congrArg (fun u : 𝓢'(Euc n, ℂ) ↦ u (SchwartzMap.gaussian hpi)) h0
    simp [TemperedDistribution.delta_apply, SchwartzMap.gaussian_apply, Complex.exp_ne_zero] at hev
  -- Helper: if `q ∈ dsupport (W' (delta x))` and `r > 0`, bump at `q` gives `(invW χ) x ≠ 0`.
  have hbump_eval_ne : ∀ (x q : Euc n) {r R : ℝ} (hr : 0 < r) (hrR : r < R),
      q ∈ Distribution.dsupport (W' (TemperedDistribution.delta x)) →
      (invW (ballBumpSchwartz q r R hr hrR)) x ≠ 0 := by
    intro x q r R hr hrR hq hx0
    obtain ⟨φ, hφ_supp, hφ_ne⟩ :=
      (Distribution.mem_dsupport_iff_forall_exists_ne q).mp hq (Metric.ball q r)
        (Metric.mem_ball_self hr) Metric.isOpen_ball
    let χ : 𝓢(Euc n, ℂ) := ballBumpSchwartz q r R hr hrR
    have h1 : SchwartzMap.smulLeftCLM ℂ (χ : Euc n → ℂ) φ = φ := by
      ext w
      rw [SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth, smul_eq_mul]
      by_cases hw : φ w = 0
      · simp [hw]
      · have hw_mem : w ∈ Metric.closedBall q r :=
          Metric.ball_subset_closedBall (hφ_supp (subset_tsupport _ hw))
        have hb1 : (⟨r, R, hr, hrR⟩ : ContDiffBump q) w = 1 :=
          ContDiffBump.one_of_mem_closedBall _ hw_mem
        dsimp [χ]; rw [ballBumpSchwartz_apply, hb1]; simp
    have hdx : TemperedDistribution.smulLeftCLM ℂ ((invW χ : 𝓢(Euc n, ℂ)) : Euc n → ℂ)
        (TemperedDistribution.delta x) = 0 := by
      ext ψ
      rw [TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.delta_apply,
        SchwartzMap.smulLeftCLM_apply_apply (invW χ).hasTemperateGrowth]
      simp [χ, hx0]
    have hsm0 : TemperedDistribution.smulLeftCLM ℂ (χ : Euc n → ℂ)
        (W' (TemperedDistribution.delta x)) = 0 := by
      rw [← hWinv χ, ← hmulW, hdx, hW'0]
    have hev := congrArg (fun u : 𝓢'(Euc n, ℂ) ↦ u φ) hsm0
    rw [TemperedDistribution.smulLeftCLM_apply_apply, h1, zero_apply] at hev
    exact hφ_ne hev
  have hdsupp_single : ∀ x : Euc n, ∃! p : Euc n,
      Distribution.dsupport (W' (TemperedDistribution.delta x)) = {p} := by
    intro x
    obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr
      ((TemperedDistribution.dsupport_eq_empty_iff _).not.mpr (hdelta_ne x))
    have hsub : ∀ q ∈ Distribution.dsupport (W' (TemperedDistribution.delta x)), q = p := by
      intro q hq
      by_contra hqp
      have hd : 0 < dist q p := dist_pos.mpr hqp
      have hr : 0 < dist q p / 3 := by positivity
      have hrR : dist q p / 3 < dist q p / 2 := by linarith
      let χq := ballBumpSchwartz q (dist q p / 3) (dist q p / 2) hr hrR
      let χp := ballBumpSchwartz p (dist q p / 3) (dist q p / 2) hr hrR
      have hprod0 : SchwartzMap.smulLeftCLM ℂ (χq : Euc n → ℂ) χp = 0 := by
        ext w
        rw [SchwartzMap.smulLeftCLM_apply_apply χq.hasTemperateGrowth, smul_eq_mul, zero_apply]
        by_cases hw : (⟨dist q p / 3, dist q p / 2, hr, hrR⟩ : ContDiffBump q) w = 0
        · dsimp [χq]; rw [ballBumpSchwartz_apply q, hw]; simp
        · have hwq : w ∈ Metric.ball q (dist q p / 2) :=
            (ContDiffBump.support_eq (c := q) (f := ⟨dist q p / 3, dist q p / 2, hr, hrR⟩)) ▸ hw
          have hbp0 : (⟨dist q p / 3, dist q p / 2, hr, hrR⟩ : ContDiffBump p) w = 0 := by
            by_contra hne0
            have hwp : w ∈ Metric.ball p (dist q p / 2) :=
              (ContDiffBump.support_eq
                (c := p) (f := ⟨dist q p / 3, dist q p / 2, hr, hrR⟩)) ▸ hne0
            have hlt := dist_triangle_left q p w
            rw [Metric.mem_ball] at hwq hwp; linarith
          dsimp [χp]; rw [ballBumpSchwartz_apply p, hbp0]; simp
      have hfqp0 : SchwartzMap.smulLeftCLM ℂ ((invW χq : 𝓢(Euc n, ℂ)) : Euc n → ℂ) (invW χp) =
          0 :=
        hW.injective (by rw [hW_mul, hWinv, hWinv, hprod0, hW0])
      have hevx := congrArg (fun f : 𝓢(Euc n, ℂ) ↦ f x) hfqp0
      rw [SchwartzMap.smulLeftCLM_apply_apply (invW χq).hasTemperateGrowth, smul_eq_mul,
        zero_apply] at hevx
      exact mul_ne_zero (hbump_eval_ne x q hr hrR hq) (hbump_eval_ne x p hr hrR hp) hevx
    have hp_eq : Distribution.dsupport (W' (TemperedDistribution.delta x)) = {p} :=
      Set.Subset.antisymm (fun q hq ↦ Set.mem_singleton_iff.mpr (hsub q hq))
        (Set.singleton_subset_iff.mpr hp)
    exact ⟨p, hp_eq, fun r hr ↦ Set.singleton_eq_singleton_iff.mp (hr.symm.trans hp_eq)⟩
  let v : Euc n → Euc n := fun x ↦ (hdsupp_single x).choose
  have hv_supp : ∀ x : Euc n, Distribution.dsupport (W' (TemperedDistribution.delta x)) = {v x} :=
    fun x ↦ (hdsupp_single x).choose_spec.1
  have hv0 : v 0 = 0 := by
    have h0 := hv_supp 0
    rw [hW'_delta0, Distribution.TemperedDistribution.dsupport_delta] at h0
    exact Set.singleton_eq_singleton_iff.mp h0.symm
  have hex_rep : ∀ x : Euc n, ∃ (s : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℂ) (αm : Fin n → ℕ),
      W' (TemperedDistribution.delta x) =
        ∑ α ∈ s, c α • TemperedDistribution.multiIndexDeriv α (TemperedDistribution.delta (v x)) ∧
      (∀ α ∈ s, c α ≠ 0) ∧ αm ∈ s ∧ ∀ α ∈ s, lexLe α αm := by
    intro x
    obtain ⟨s₀, c₀, hs₀⟩ := (TemperedDistribution.dsupport_subset_singleton_iff
      (W' (TemperedDistribution.delta x)) (v x)).mp (hv_supp x).le
    let s := s₀.filter fun α ↦ c₀ α ≠ 0
    have hs_eq : W' (TemperedDistribution.delta x) =
        ∑ α ∈ s, c₀ α • TemperedDistribution.multiIndexDeriv α
          (TemperedDistribution.delta (v x)) := by
      rw [hs₀, Finset.sum_filter_of_ne]
      intro α _ h0; exact (smul_ne_zero_iff.mp h0).1
    have hs_ne : s.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hs_eq; exact hdelta_ne x hs_eq
    obtain ⟨αm, hαm, hmax⟩ := exists_lexMax hs_ne
    exact ⟨s, c₀, αm, hs_eq, fun α hα ↦ (Finset.mem_filter.mp hα).2, hαm, hmax⟩
  let sOf : Euc n → Finset (Fin n → ℕ) := fun x ↦ (hex_rep x).choose
  let cOf : Euc n → (Fin n → ℕ) → ℂ := fun x ↦ (hex_rep x).choose_spec.choose
  let αMax : Euc n → Fin n → ℕ := fun x ↦ (hex_rep x).choose_spec.choose_spec.choose
  have hrep_eq : ∀ x : Euc n, W' (TemperedDistribution.delta x) =
      ∑ α ∈ sOf x, cOf x α • TemperedDistribution.multiIndexDeriv α
        (TemperedDistribution.delta (v x)) :=
    fun x ↦ (hex_rep x).choose_spec.choose_spec.choose_spec.1
  have hc_ne : ∀ x : Euc n, ∀ α ∈ sOf x, cOf x α ≠ 0 :=
    fun x ↦ (hex_rep x).choose_spec.choose_spec.choose_spec.2.1
  have hαMax_mem : ∀ x : Euc n, αMax x ∈ sOf x :=
    fun x ↦ (hex_rep x).choose_spec.choose_spec.choose_spec.2.2.1
  have hαMax_le : ∀ x : Euc n, ∀ α ∈ sOf x, lexLe α (αMax x) :=
    fun x ↦ (hex_rep x).choose_spec.choose_spec.choose_spec.2.2.2
  have hdelta_conv : ∀ x y : Euc n,
      W' (TemperedDistribution.delta (x + y)) =
        ∑ α ∈ sOf x, ∑ β ∈ sOf y, (cOf x α * cOf y β) •
          TemperedDistribution.multiIndexDeriv (α + β)
            (TemperedDistribution.delta (v x + v y)) := by
    intro x y
    have hshift_W : ∀ (z : Euc n) (g : 𝓢(Euc n, ℂ)),
        W (g.compSubConstCLM ℂ z) =
          ∑ β ∈ sOf z, cOf z β •
            (SchwartzMap.multiIndexDeriv β (W g)).compSubConstCLM ℂ (v z) := by
      intro z g; apply schwartz_coe_injective; dsimp only
      rw [← hextW, ← temperedConv_delta_eq, hconvW, hrep_eq z]
      have hlin : temperedConv (∑ β ∈ sOf z, cOf z β • TemperedDistribution.multiIndexDeriv β
          (TemperedDistribution.delta (v z))) (W g) =
          ∑ β ∈ sOf z, cOf z β • temperedConv (TemperedDistribution.multiIndexDeriv β
            (TemperedDistribution.delta (v z))) (W g) := by ext φ; simp [temperedConv_apply]
      rw [hlin, map_sum]
      exact Finset.sum_congr rfl fun β _ ↦ by rw [temperedConv_multiIndexDeriv_delta, map_smul]
    refine sub_eq_zero.mp (eq_zero_of_forall_temperedConv_eq_zero fun h ↦ ?_)
    let g := invW h
    have hsub : ∀ u₁ u₂ : 𝓢'(Euc n, ℂ),
        temperedConv (u₁ - u₂) h = temperedConv u₁ h - temperedConv u₂ h := fun u₁ u₂ ↦ by
      ext φ; simp [temperedConv_apply]
    rw [hsub]; apply sub_eq_zero_of_eq
    have hlhs : temperedConv (W' (TemperedDistribution.delta (x + y))) h =
        temperedConv (W' (TemperedDistribution.delta x)) (W (g.compSubConstCLM ℂ y)) := by
      have hxy : g.compSubConstCLM ℂ (x + y) = (g.compSubConstCLM ℂ y).compSubConstCLM ℂ x := by
        ext w; simp [sub_add_eq_sub_sub, sub_right_comm]
      rw [← hWinv h, ← hconvW, temperedConv_delta_eq, hxy, ← temperedConv_delta_eq, hconvW]
    rw [hlhs, hshift_W y g, hWinv h, hrep_eq x]
    have hsum1 : ∀ (u : 𝓢'(Euc n, ℂ)) (t : Finset (Fin n → ℕ)) (f_t : (Fin n → ℕ) → 𝓢(Euc n, ℂ)),
        temperedConv u (∑ β ∈ t, f_t β) = ∑ β ∈ t, temperedConv u (f_t β) := fun u t f_t ↦ by
      ext φ; simp only [temperedConv_apply, map_sum, sum_apply]
    have hsum2 : ∀ (t : Finset (Fin n → ℕ)) (u_t : (Fin n → ℕ) → 𝓢'(Euc n, ℂ)) (k : 𝓢(Euc n, ℂ)),
        temperedConv (∑ α ∈ t, u_t α) k = ∑ α ∈ t, temperedConv (u_t α) k := fun t u_t k ↦ by
      ext φ; simp [temperedConv_apply]
    have hsmul1 : ∀ (c : ℂ) (u : 𝓢'(Euc n, ℂ)) (k : 𝓢(Euc n, ℂ)),
        temperedConv (c • u) k = c • temperedConv u k := fun c u k ↦ by
      ext φ; simp [temperedConv_apply]
    have hsmul2 : ∀ (c : ℂ) (u : 𝓢'(Euc n, ℂ)) (k : 𝓢(Euc n, ℂ)),
        temperedConv u (c • k) = c • temperedConv u k := fun c u k ↦ by
      ext φ; simp [temperedConv_apply]
    rw [hsum2, hsum2]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [hsum1, hsum2]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [hsmul1, hsmul2, hsmul1, smul_smul, temperedConv_multiIndexDeriv_delta,
      temperedConv_multiIndexDeriv_delta]
    congr 2; ext w
    rw [SchwartzMap.compSubConstCLM_apply, SchwartzMap.multiIndexDeriv_compSubConstCLM,
      SchwartzMap.compSubConstCLM_apply, SchwartzMap.compSubConstCLM_apply,
      ← ContinuousLinearMap.comp_apply, ← SchwartzMap.multiIndexDeriv_add, sub_sub]
  have hv_add_and_max : ∀ x y : Euc n,
      v (x + y) = v x + v y ∧ αMax (x + y) = αMax x + αMax y := by
    intro x y
    let Sxy : Finset (Fin n → ℕ) := (sOf x ×ˢ sOf y).image (fun p ↦ p.1 + p.2)
    let dxy : (Fin n → ℕ) → ℂ := fun γ ↦
      ∑ p ∈ (sOf x ×ˢ sOf y).filter (fun p ↦ p.1 + p.2 = γ), cOf x p.1 * cOf y p.2
    have hregroup : W' (TemperedDistribution.delta (x + y)) =
        ∑ γ ∈ Sxy, dxy γ • TemperedDistribution.multiIndexDeriv γ
          (TemperedDistribution.delta (v x + v y)) := by
      rw [hdelta_conv x y, ← Finset.sum_product']
      rw [← Finset.sum_fiberwise_of_maps_to (s := sOf x ×ˢ sOf y) (t := Sxy)
        (g := fun p ↦ p.1 + p.2) (fun p hp ↦ Finset.mem_image_of_mem _ hp)
        (fun p ↦ (cOf x p.1 * cOf y p.2) •
          TemperedDistribution.multiIndexDeriv (p.1 + p.2)
            (TemperedDistribution.delta (v x + v y)))]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      dsimp [dxy]; rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
    have hlead_ne : dxy (αMax x + αMax y) ≠ 0 := by
      have hfilt : (sOf x ×ˢ sOf y).filter (fun p ↦ p.1 + p.2 = αMax x + αMax y) =
          {(αMax x, αMax y)} := by
        ext ⟨α, β⟩
        simp only [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq, Finset.mem_product]
        refine ⟨fun ⟨⟨hα, hβ⟩, hsum⟩ ↦
          (lexLe_add (hαMax_le x α hα) (hαMax_le y β hβ)).2.mp hsum, ?_⟩
        rintro ⟨rfl, rfl⟩
        exact ⟨⟨hαMax_mem x, hαMax_mem y⟩, rfl⟩
      dsimp [dxy]; rw [hfilt, Finset.sum_singleton]
      exact mul_ne_zero (hc_ne x _ (hαMax_mem x)) (hc_ne y _ (hαMax_mem y))
    have hsupp_sub : Distribution.dsupport (W' (TemperedDistribution.delta (x + y))) ⊆
        {v x + v y} :=
      (TemperedDistribution.dsupport_subset_singleton_iff _ (v x + v y)).mpr ⟨Sxy, dxy, hregroup⟩
    rw [hv_supp (x + y)] at hsupp_sub
    have hv_eq : v (x + y) = v x + v y := Set.singleton_subset_iff.mp hsupp_sub
    refine ⟨hv_eq, ?_⟩
    have hexp_eq :
        ∑ α ∈ sOf (x + y), cOf (x + y) α • TemperedDistribution.multiIndexDeriv α
            (TemperedDistribution.delta (v (x + y))) =
          ∑ γ ∈ Sxy, dxy γ • TemperedDistribution.multiIndexDeriv γ
            (TemperedDistribution.delta (v (x + y))) := by
      rw [← hrep_eq (x + y), hregroup, hv_eq]
    let Uset := sOf (x + y) ∪ Sxy
    have hdiff0 : ∑ γ ∈ Uset, ((if γ ∈ sOf (x + y) then cOf (x + y) γ else 0) -
          (if γ ∈ Sxy then dxy γ else 0)) •
        TemperedDistribution.multiIndexDeriv γ (TemperedDistribution.delta (v (x + y))) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr Finset.subset_union_left,
        Finset.inter_eq_right.mpr Finset.subset_union_right, hexp_eq, sub_self]
    have hcoeff : ∀ γ ∈ Uset, (if γ ∈ sOf (x + y) then cOf (x + y) γ else 0) =
        (if γ ∈ Sxy then dxy γ else 0) := fun γ hγ ↦
      sub_eq_zero.mp
        (TemperedDistribution.eq_zero_of_sum_smul_multiIndexDeriv_delta_eq_zero hdiff0 hγ)
    have hmem_Sxy : αMax x + αMax y ∈ Sxy :=
      Finset.mem_image.mpr ⟨(αMax x, αMax y),
        Finset.mem_product.mpr ⟨hαMax_mem x, hαMax_mem y⟩, rfl⟩
    have hmem_sxy : αMax x + αMax y ∈ sOf (x + y) := by
      by_contra hnot
      have hc := hcoeff (αMax x + αMax y) (Finset.mem_union_right _ hmem_Sxy)
      simp only [hnot, hmem_Sxy, ↓reduceIte] at hc; exact hlead_ne hc.symm
    have hmem_max_Sxy : αMax (x + y) ∈ Sxy := by
      by_contra hnot
      have hc := hcoeff (αMax (x + y)) (Finset.mem_union_left _ (hαMax_mem (x + y)))
      simp only [hαMax_mem (x + y), hnot, ↓reduceIte] at hc
      exact hc_ne (x + y) _ (hαMax_mem (x + y)) hc
    obtain ⟨⟨α, β⟩, hp_mem, hp_eq⟩ := Finset.mem_image.mp hmem_max_Sxy
    obtain ⟨hα_mem, hβ_mem⟩ := Finset.mem_product.mp hp_mem
    exact lexLe_antisymm
      (hp_eq ▸ (lexLe_add (hαMax_le x α hα_mem) (hαMax_le y β hβ_mem)).1)
      (hαMax_le (x + y) _ hmem_sxy)
  have hv_add : ∀ x y : Euc n, v (x + y) = v x + v y := fun x y ↦ (hv_add_and_max x y).1
  have hdeg_zero : ∀ x : Euc n, αMax x = 0 := by
    let deg : Euc n →+ ℕ :=
      { toFun := fun x ↦ ∑ j : Fin n, αMax x j
        map_zero' := by
          have h0 := (hv_add_and_max 0 0).2; rw [add_zero] at h0
          have : αMax 0 = 0 := by
            ext j; have hj := congrFun h0 j
            rw [Pi.add_apply] at hj; rw [Pi.zero_apply]; omega
          simp [this]
        map_add' := fun x y ↦ by rw [(hv_add_and_max x y).2]; exact Finset.sum_add_distrib }
    intro x
    let M : ℕ := deg x + 1
    have hMy : M • ((M : ℝ)⁻¹ • x) = x := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ (by positivity : (M : ℝ) ≠ 0), one_smul]
    have hdeg_eq : deg x = M * deg ((M : ℝ)⁻¹ • x) := by
      have hm := congrArg deg hMy
      rw [map_nsmul, smul_eq_mul] at hm
      exact hm.symm
    have hd0 : ∑ j : Fin n, αMax x j = 0 := by
      change deg x = 0
      rcases Nat.eq_zero_or_pos (deg ((M : ℝ)⁻¹ • x)) with h0 | hpos
      · rw [h0, mul_zero] at hdeg_eq; exact hdeg_eq
      · have h1 : M ≤ M * deg ((M : ℝ)⁻¹ • x) := Nat.le_mul_of_pos_right M hpos
        rw [← hdeg_eq] at h1; dsimp [M] at h1; omega
    ext j; exact Finset.sum_eq_zero_iff.mp hd0 j (Finset.mem_univ j)
  have hpi : (0 : ℝ) < (Real.pi : ℂ).re := by simp [Real.pi_pos]
  let χ₀ : 𝓢(Euc n, ℂ) := SchwartzMap.gaussian hpi
  have hχ₀0 : χ₀ 0 = 1 := by simp [χ₀, SchwartzMap.gaussian_apply]
  have hint_χ₀ : ∫ u : Euc n, χ₀ u = 1 := by
    simpa [χ₀, SchwartzMap.gaussian_apply] using
      (GaussianFourier.integral_cexp_neg_mul_sq_norm (V := Euc n) hpi).trans (by
        rw [div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), Complex.one_cpow])
  have hW'_delta : ∀ x : Euc n,
      W' (TemperedDistribution.delta x) = TemperedDistribution.delta (v x) := by
    intro x
    have hs_single : sOf x = {0} := by
      ext α
      refine ⟨fun hα ↦ Finset.mem_singleton.mpr ?_,
        fun hα ↦ (Finset.mem_singleton.mp hα) ▸ (hdeg_zero x ▸ hαMax_mem x)⟩
      rcases (lexLe_iff _ _).mp (hdeg_zero x ▸ hαMax_le x α hα) with rfl | ⟨_, _, hlt⟩
      · rfl
      · exact absurd hlt (Nat.not_lt_zero _)
    have hγ_eq : W' (TemperedDistribution.delta x) =
        cOf x 0 • TemperedDistribution.delta (v x) := by
      rw [hrep_eq x, hs_single, Finset.sum_singleton, TemperedDistribution.multiIndexDeriv_zero,
        ContinuousLinearMap.id_apply]
    let g0 : 𝓢(Euc n, ℂ) := invW χ₀
    have hW_shift : W (g0.compSubConstCLM ℂ x) = cOf x 0 • χ₀.compSubConstCLM ℂ (v x) := by
      apply schwartz_coe_injective; dsimp only
      rw [← hextW, ← temperedConv_delta_eq, hconvW, hγ_eq, hWinv χ₀]
      have hsm : temperedConv (cOf x 0 • TemperedDistribution.delta (v x)) χ₀ =
          cOf x 0 • temperedConv (TemperedDistribution.delta (v x)) χ₀ := by
        ext φ; simp [temperedConv_apply]
      rw [hsm, temperedConv_delta_eq, map_smul]
    have hinv_int : temperedConv oneDist (g0.compSubConstCLM ℂ x) = temperedConv oneDist g0 := by
      rw [temperedConv_oneDist, temperedConv_oneDist]
      congr 1; exact MeasureTheory.integral_sub_right_eq_self (fun u ↦ g0 u) x
    have h1 := congrArg W' hinv_int
    rw [hconvW, hconvW, hW'_one, hWinv χ₀, hW_shift, temperedConv_oneDist,
      temperedConv_oneDist] at h1
    have hint_rhs : (∫ u : Euc n, (cOf x 0 • χ₀.compSubConstCLM ℂ (v x)) u) = cOf x 0 := by
      have hc : (fun u : Euc n ↦ (cOf x 0 • χ₀.compSubConstCLM ℂ (v x)) u) =
          fun u : Euc n ↦ cOf x 0 * χ₀ (u - v x) := rfl
      rw [hc, integral_const_mul,
        MeasureTheory.integral_sub_right_eq_self (fun u ↦ χ₀ u) (v x), hint_χ₀, mul_one]
    rw [hint_rhs, hint_χ₀, one_smul] at h1
    have hevh := congrArg (fun u : 𝓢'(Euc n, ℂ) ↦ u χ₀) h1
    simp only [smul_apply, MeasureTheory.Measure.toTemperedDistribution_apply, hint_χ₀,
      smul_eq_mul, mul_one] at hevh
    rw [hevh, one_smul] at hγ_eq
    exact hγ_eq
  let β : ℂ → ℂ := fun c ↦ W (c • χ₀) 0
  have hW'_smul_delta0 : ∀ c : ℂ,
      W' (c • TemperedDistribution.delta 0) = β c • TemperedDistribution.delta 0 := by
    intro c
    have hc0 : TemperedDistribution.smulLeftCLM ℂ ((c • χ₀ : 𝓢(Euc n, ℂ)) : Euc n → ℂ)
        (TemperedDistribution.delta 0) = c • TemperedDistribution.delta 0 := by
      ext φ
      rw [TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.delta_apply,
        SchwartzMap.smulLeftCLM_apply_apply (c • χ₀).hasTemperateGrowth]
      simp [hχ₀0]
    rw [← hc0, hmulW, hW'_delta0]
    ext φ
    rw [TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.delta_apply,
      SchwartzMap.smulLeftCLM_apply_apply (W (c • χ₀)).hasTemperateGrowth]
    simp [β]
  have hv_neg : ∀ x : Euc n, v (-x) = -v x := fun x ↦ by
    have h := hv_add x (-x); rw [add_neg_cancel, hv0] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have hW_eval : ∀ (g : 𝓢(Euc n, ℂ)) (x : Euc n), W g (v x) = β (g x) := by
    intro g x
    have hshift : W (g.compSubConstCLM ℂ (-x)) = (W g).compSubConstCLM ℂ (-v x) := by
      apply schwartz_coe_injective
      change ((W _) : 𝓢'(Euc n, ℂ)) = (((W g).compSubConstCLM ℂ (-v x)) : 𝓢'(Euc n, ℂ))
      rw [← hextW, ← temperedConv_delta_eq, hconvW, hW'_delta (-x), hv_neg, temperedConv_delta_eq]
    have hlhs : TemperedDistribution.smulLeftCLM ℂ
        ((g.compSubConstCLM ℂ (-x) : 𝓢(Euc n, ℂ)) : Euc n → ℂ) (TemperedDistribution.delta 0) =
        g x • TemperedDistribution.delta 0 := by
      ext φ
      simp [TemperedDistribution.smulLeftCLM_apply_apply,
        SchwartzMap.smulLeftCLM_apply_apply (g.compSubConstCLM ℂ (-x)).hasTemperateGrowth,
        TemperedDistribution.delta_apply]
    have heq := congrArg W' hlhs
    rw [hmulW, hshift, hW'_delta0, hW'_smul_delta0] at heq
    have hev := congrArg (fun u : 𝓢'(Euc n, ℂ) ↦ u χ₀) heq
    simpa [TemperedDistribution.smulLeftCLM_apply_apply,
      SchwartzMap.smulLeftCLM_apply_apply ((W g).compSubConstCLM ℂ (-v x)).hasTemperateGrowth,
      TemperedDistribution.delta_apply, hχ₀0] using hev
  have hβ_mul : ∀ a b : ℂ, β (a * b) = β a * β b := by
    intro a b
    have hprod := hW_eval (SchwartzMap.smulLeftCLM ℂ ((a • χ₀ : 𝓢(Euc n, ℂ)) : Euc n → ℂ)
      (b • χ₀)) 0
    rw [hv0, hW_mul] at hprod
    simp only [SchwartzMap.smulLeftCLM_apply_apply (a • χ₀).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (W (a • χ₀)).hasTemperateGrowth,
      smul_apply, hχ₀0, smul_eq_mul, mul_one] at hprod
    exact hprod.symm
  have hβ1 : β 1 = 1 := by
    have h11 : β 1 * β 1 = β 1 := by rw [← hβ_mul 1 1, mul_one]
    have hne0 : β 1 ≠ 0 := fun h0 ↦ by
      have hev : W (invW χ₀) 0 = 0 := by
        rw [← hv0, hW_eval (invW χ₀) 0, ← mul_one ((invW χ₀) 0), hβ_mul, h0, mul_zero]
      rw [hWinv χ₀, hχ₀0] at hev; exact one_ne_zero hev
    exact mul_left_cancel₀ hne0 (h11.trans (mul_one (β 1)).symm)
  let vHom : Euc n →+ Euc n := { toFun := v, map_zero' := hv0, map_add' := hv_add }
  have hv_bdd : ∃ r > 0, ∃ C : ℝ, ∀ x ∈ Metric.ball (0 : Euc n) r, ‖vHom x‖ ≤ C := by
    let ψ : 𝓢(Euc n, ℂ) := ballBumpSchwartz 0 1 2 zero_lt_one one_lt_two
    refine ⟨1, zero_lt_one, SchwartzMap.seminorm ℝ 1 0 (W ψ), fun x hx ↦ ?_⟩
    have hb1 : (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : Euc n)) x = 1 :=
      ContDiffBump.one_of_mem_closedBall _ (Metric.ball_subset_closedBall hx)
    have hψx : ψ x = 1 := by
      dsimp [ψ]; rw [ballBumpSchwartz_apply, hb1]; simp
    have hsem := SchwartzMap.le_seminorm ℝ 1 0 (W ψ) (v x)
    rw [pow_one, norm_iteratedFDeriv_zero, hW_eval ψ x, hψx, hβ1, norm_one, mul_one] at hsem
    exact hsem
  let vCLM : Euc n →L[ℝ] Euc n := vHom.toContinuousLinearMapOfBddOnBall hv_bdd
  have hvCLM_apply : ∀ x : Euc n, vCLM x = v x := vHom.toContinuousLinearMapOfBddOnBall_apply hv_bdd
  have hβ_diff : DifferentiableAt ℝ (fun t : ℝ ↦ β (t : ℂ)) 0 := by
    let e₀ : Euc n := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
    let b1 : ContDiffBump (0 : Euc n) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    have hcoord : ContDiff ℝ (⊤ : ℕ∞) (fun x : Euc n ↦ (x 0 : ℂ)) :=
      (Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞))).comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).contDiff (n := (⊤ : ℕ∞)))
    let g_lin : 𝓢(Euc n, ℂ) :=
      (HasCompactSupport.mul_right
        (b1.hasCompactSupport.comp_left Complex.ofReal_zero)).toSchwartzMap
        (((Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞))).comp b1.contDiff).mul hcoord)
    have hev_eq : (fun t : ℝ ↦ β (t : ℂ)) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ W g_lin (t • vCLM e₀) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
      have hnorm : ‖t • e₀‖ ≤ 1 := by
        rw [norm_smul, show ‖e₀‖ = 1 by
          simp [e₀], mul_one]
        exact le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
      have hb1_val : b1 (t • e₀) = 1 :=
        b1.one_of_mem_closedBall (by simpa [Metric.mem_closedBall] using hnorm)
      have hglin_t : g_lin (t • e₀) = (t : ℂ) := by
        change (b1 (t • e₀) : ℂ) * ((t • e₀) 0 : ℂ) = (t : ℂ); simp [e₀, hb1_val]
      rw [← hglin_t, ← hW_eval g_lin (t • e₀), ← hvCLM_apply, vCLM.map_smul]
    exact ((((W g_lin).smooth 1).differentiable (by decide : (1 : ℕ∞ω) ≠ 0)).differentiableAt.comp
      0 (differentiableAt_id.smul_const (vCLM e₀))).congr_of_eventuallyEq hev_eq
  exact ⟨hW'_one, vCLM, β, fun x ↦ by rw [hvCLM_apply]; exact hW'_delta x,
    fun g x ↦ by rw [hvCLM_apply]; exact hW_eval g x, hβ_mul, hβ_diff⟩

end AleskerCore

end Papers.arxiv_2610_36957
