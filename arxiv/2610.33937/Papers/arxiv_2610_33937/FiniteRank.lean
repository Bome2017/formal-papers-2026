module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Borichev, Gérard Fantolini,
   El-Hassan Youssfi, "Berezin Transform Commutators", arXiv:2610.33937,
   https://arxiv.org/abs/2610.33937. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33937.BerezinBoundednessLowOrder
public import Papers.arxiv_2610_33937.FiniteRankAsymptotics
public import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.TFAE
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Finite-Rank Property of the Berezin Commutator (Section 6 & Theorem 1.2)

This module formalizes Theorem 6.1 (`\label{thm:finite-rank}`, lines 1009–1012) and Theorem 1.2
(`\label{thm:main2}`, lines 250–261) of Alexander Borichev, Gérard Fantolini, and El-Hassan
Youssfi, *Berezin Transform Commutators* (`arXiv:2610.33937`), unconditionally for all $m > 0$ on
$L^2(\mathbb C, dA)$:

1. **Bounded $L^2(\mathbb C, dA)$ bridge and angular-mode orthogonality**:
   `coeFn_berezinCommutatorOfPos_eq_berezinIteratedDiff` and
   `exists_radialPowerTestLp_eq_zero_of_hasFiniteRange` showing that any finite-rank operator on
   $L^2(\mathbb C, dA)$ sending each $F_{N,\delta}(z) = z^N \mathrm{e}^{-\delta |z|^m}$ into
   angular mode $N$ annihilates $F_{N,\delta}$ for all cofinitely many modes $N \ge N_0$ and all
   $\delta > 0$.
2. **Theorem 6.1 (`\label{thm:finite-rank}`) & Theorem 1.2 (`\label{thm:main2}`)**:
   `not_hasFiniteRange_berezinCommutatorOfPos`, `berezinCommutatorOfPos_hasFiniteRange_iff`,
   `berezinCommutatorOfPos_eq_zero_iff`, and `berezinCommutatorOfPos_tfae` for all $m > 0$,
   together with `not_hasFiniteRange_berezinCommutator`, `berezinCommutator_hasFiniteRange_iff`,
   `berezinCommutator_tfae` ($m \ge 2$), and `berezinIteratedDiff_eq_zero_iff`.
3. **Proof-step counterexample at $N = 0$ (`BFY2-l.tex`, lines 1101–1102)**:
   `radialZeroModeRankOneOp`, a self-adjoint rank-1 operator on $L^2(\mathbb C, dA)$ preserving
   every angular mode $N \ge 0$ while satisfying $T(F_{0,\delta}) \ne 0$ for every $\delta > 0$.

## Main declarations

- `Papers.«arxiv-2610.33937».coeFn_berezinCommutatorOfPos_eq_berezinIteratedDiff`
- `Papers.«arxiv-2610.33937».exists_radialPowerTestLp_eq_zero_of_hasFiniteRange`
- `Papers.«arxiv-2610.33937».not_hasFiniteRange_berezinCommutatorOfPos`
- `Papers.«arxiv-2610.33937».berezinCommutatorOfPos_hasFiniteRange_iff`
- `Papers.«arxiv-2610.33937».berezinCommutatorOfPos_eq_zero_iff`
- `Papers.«arxiv-2610.33937».berezinCommutatorOfPos_tfae`
- `Papers.«arxiv-2610.33937».not_hasFiniteRange_berezinCommutator`
- `Papers.«arxiv-2610.33937».berezinCommutator_hasFiniteRange_iff`
- `Papers.«arxiv-2610.33937».berezinCommutator_tfae`
- `Papers.«arxiv-2610.33937».berezinIteratedDiff_eq_zero_iff`
- `Papers.«arxiv-2610.33937».radialZeroModeRankOneOp`
- `Papers.«arxiv-2610.33937».hasFiniteRange_radialZeroModeRankOneOp`
- `Papers.«arxiv-2610.33937».radialZeroModeRankOneOp_preserves_radialMode`
- `Papers.«arxiv-2610.33937».radialZeroModeRankOneOp_apply_zero_ne_zero`

## Source correspondence

From `BFY2-l.tex` (`arXiv:2610.33937`):

- Theorem 1.2 (`\label{thm:main2}`, lines 250–261): `berezinCommutatorOfPos_tfae`,
  `berezinCommutator_tfae`, `berezinCommutatorOfPos_eq_zero_iff`, `berezinIteratedDiff_eq_zero_iff`.
- Theorem 6.1 (`\label{thm:finite-rank}`, lines 1009–1012):
  `not_hasFiniteRange_berezinCommutatorOfPos`, `not_hasFiniteRange_berezinCommutator`.
- Section 6 (lines 1101–1102, 1134–1137): `exists_radialPowerTestLp_eq_zero_of_hasFiniteRange`,
  `radialZeroModeRankOneOp`.

## Formalization notes

In Section 6 (proof of Theorem 6.1, `BFY2-l.tex`, lines 1101–1102, `arXiv:2610.33937`), the
argument asserts that finite rank of the commutator yields `\eqref{kfin}` for every $N \ge 0$ and
cofinitely many $\delta > 0$. As witnessed by `radialZeroModeRankOneOp`, finite rank together with
angular-mode preservation only implies vanishing on $F_{N,\delta}$ for cofinitely many modes
$N \ge N_0$ (`exists_radialPowerTestLp_eq_zero_of_hasFiniteRange`), and can fail at $N = 0$ for
every $\delta > 0$. Using two consecutive modes $N_0, N_0 + 1$ in `eq_of_frequently_kfin_two`
repairs the deduction for all $m > 0$ with $m \ne 2$, leaving Theorem 6.1 and Theorem 1.2
unconditionally valid.
-/

namespace Papers.arxiv_2610_33937

noncomputable section

open scoped Topology Real ComplexConjugate InnerProductSpace
open Filter Function MeasureTheory Set

/-! ### 1. `L²(ℂ, dA)` Bridge and Angular-Mode Orthogonality -/

public section

/-- Almost-everywhere agreement of the bounded $L^2(\mathbb C, dA)$ commutator
`berezinCommutatorOfPos` with the pointwise iterated integral operator `berezinIteratedDiff`
for all `m > 0`, `α > 0`, and `β > 0`. -/
theorem coeFn_berezinCommutatorOfPos_eq_berezinIteratedDiff {m α β : ℝ} (hm : 0 < m)
    (hα : 0 < α) (hβ : 0 < β) (u : MeasureTheory.Lp ℂ 2 (volume : Measure ℂ))
    {f : ℂ → ℂ} (huf : (u : ℂ → ℂ) =ᵐ[volume] f) :
    (berezinCommutatorOfPos m α β hm hα hβ u : ℂ → ℂ) =ᵐ[volume]
      berezinIteratedDiff m α β f := by
  have hstep : ∀ (γ₁ γ₂ : ℝ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂),
      (berezinTransformCLMOfPos m γ₁ hm hγ₁
          (berezinTransformCLMOfPos m γ₂ hm hγ₂ u) : ℂ → ℂ) =ᵐ[volume]
        berezinTransform m γ₁ (berezinTransform m γ₂ f) := by
    intro γ₁ γ₂ hγ₁ hγ₂
    have hinner : ∀ w : ℂ, berezinTransform m γ₂ u w = berezinTransform m γ₂ f w := fun w ↦ by
      rw [berezinTransform_def, berezinTransform_def]
      exact integral_congr_ae (huf.mono fun x hx ↦ by dsimp only; rw [hx])
    have hclm2 : (berezinTransformCLMOfPos m γ₂ hm hγ₂ u : ℂ → ℂ) =ᵐ[volume]
        berezinTransform m γ₂ f :=
      (coeFn_berezinTransformCLMOfPos m γ₂ hm hγ₂ u).mono fun w hw ↦ by rw [hw, hinner w]
    filter_upwards [coeFn_berezinTransformCLMOfPos m γ₁ hm hγ₁
      (berezinTransformCLMOfPos m γ₂ hm hγ₂ u)] with z hz
    rw [hz, berezinTransform_def, berezinTransform_def]
    exact integral_congr_ae (hclm2.mono fun w hw ↦ by dsimp only; rw [hw])
  rw [berezinCommutatorOfPos_def, FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  filter_upwards [Lp.coeFn_sub
      (berezinTransformCLMOfPos m α hm hα (berezinTransformCLMOfPos m β hm hβ u))
      (berezinTransformCLMOfPos m β hm hβ (berezinTransformCLMOfPos m α hm hα u)),
    hstep α β hα hβ, hstep β α hβ hα] with z hsub h1 h2
  rw [hsub, Pi.sub_apply, h1, h2, berezinIteratedDiff_def]

end

private lemma berezinIteratedDiff_radialPowerTestFun_eq_zero_of_clm_eq_zero {m α β δ : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) (N : ℕ)
    (hzero : berezinCommutatorOfPos m α β hm hα hβ (radialPowerTestLp hm hδ N) = 0) :
    berezinIteratedDiff m α β (radialPowerTestFun m δ N) = 0 := by
  obtain ⟨ψ, hψ, hrad⟩ := exists_continuous_radial_berezinIteratedDiff hm hα hβ hδ.le N
  have hcont : Continuous (berezinIteratedDiff m α β (radialPowerTestFun m δ N)) := by
    rw [show berezinIteratedDiff m α β (radialPowerTestFun m δ N) = fun z : ℂ ↦ z ^ N * ψ ‖z‖
      from funext hrad]
    exact (continuous_pow N).mul (hψ.comp continuous_norm)
  have hae_clm : (berezinCommutatorOfPos m α β hm hα hβ (radialPowerTestLp hm hδ N) :
      ℂ → ℂ) =ᵐ[volume] 0 := by
    rw [hzero]; exact Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)
  have hae : berezinIteratedDiff m α β (radialPowerTestFun m δ N) =ᵐ[volume] 0 :=
    (coeFn_berezinCommutatorOfPos_eq_berezinIteratedDiff hm hα hβ (radialPowerTestLp hm hδ N)
      (coeFn_radialPowerTestLp hm hδ N)).symm.trans hae_clm
  exact (hcont.ae_eq_iff_eq (volume : Measure ℂ) continuous_zero).mp hae

private lemma inner_eq_zero_of_ae_eq_radialMode
    {u₁ u₂ : MeasureTheory.Lp ℂ 2 (volume : Measure ℂ)}
    {N₁ N₂ : ℕ} (hN : N₁ ≠ N₂) {ψ₁ ψ₂ : ℝ → ℂ}
    (hu₁ : (u₁ : ℂ → ℂ) =ᵐ[volume] fun z : ℂ ↦ z ^ N₁ * ψ₁ ‖z‖)
    (hu₂ : (u₂ : ℂ → ℂ) =ᵐ[volume] fun z : ℂ ↦ z ^ N₂ * ψ₂ ‖z‖) :
    ⟪u₁, u₂⟫_ℂ = 0 := by
  rw [L2.inner_def]
  let F : ℂ → ℂ := fun z ↦ starRingEnd ℂ (z ^ N₁ * ψ₁ ‖z‖) * (z ^ N₂ * ψ₂ ‖z‖)
  have hae : (fun z : ℂ ↦ ⟪(u₁ : ℂ → ℂ) z, (u₂ : ℂ → ℂ) z⟫_ℂ) =ᵐ[volume] F := by
    filter_upwards [hu₁, hu₂] with z hz₁ hz₂
    dsimp only [F]
    rw [hz₁, hz₂, RCLike.inner_apply']
  have hF_int : Integrable F volume := (L2.integrable_inner u₁ u₂).congr hae
  rw [integral_congr_ae hae, hF_int.integral_eq_integral_circleMap 0]
  refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
  have hr_pos : 0 < r := mem_Ioi.mp hr
  have hcirc : (∫ θ in -π..π, F (circleMap 0 r θ)) = 0 := by
    have hpt : ∀ θ : ℝ, F (circleMap 0 r θ) =
        ((r : ℂ) ^ N₁ * starRingEnd ℂ (ψ₁ r) * ((r : ℂ) ^ N₂ * ψ₂ r)) *
          Complex.exp ((((N₂ : ℤ) - (N₁ : ℤ) : ℤ) : ℂ) * Complex.I * θ) := fun θ ↦ by
      have hnorm : ‖circleMap 0 r θ‖ = r := by simp [circleMap, abs_of_pos hr_pos]
      have hcm : circleMap 0 r θ = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        simp [circleMap]
      have hcmc : starRingEnd ℂ (circleMap 0 r θ) =
          (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
        rw [hcm, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        simp [Complex.conj_I]
      dsimp only [F]
      rw [hnorm, map_mul, map_pow, hcmc, hcm, mul_pow, mul_pow,
        ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have hexp : Complex.exp ((N₁ : ℂ) * -((θ : ℂ) * Complex.I)) *
            Complex.exp ((N₂ : ℂ) * ((θ : ℂ) * Complex.I)) =
          Complex.exp ((((N₂ : ℤ) - (N₁ : ℤ) : ℤ) : ℂ) * Complex.I * θ) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc ((r : ℂ) ^ N₁ * Complex.exp ((N₁ : ℂ) * -((θ : ℂ) * Complex.I)) *
              starRingEnd ℂ (ψ₁ r)) *
            ((r : ℂ) ^ N₂ * Complex.exp ((N₂ : ℂ) * ((θ : ℂ) * Complex.I)) * ψ₂ r)
          = ((r : ℂ) ^ N₁ * starRingEnd ℂ (ψ₁ r) * ((r : ℂ) ^ N₂ * ψ₂ r)) *
              (Complex.exp ((N₁ : ℂ) * -((θ : ℂ) * Complex.I)) *
                Complex.exp ((N₂ : ℂ) * ((θ : ℂ) * Complex.I))) := by ring
        _ = _ := by rw [hexp]
    simp_rw [hpt, intervalIntegral.integral_const_mul]
    rw [integral_exp_mul_complex
      (mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) Complex.I_ne_zero)]
    have hexp : Complex.exp ((((N₂ : ℤ) - (N₁ : ℤ) : ℤ) : ℂ) * Complex.I * (π : ℂ)) =
        Complex.exp ((((N₂ : ℤ) - (N₁ : ℤ) : ℤ) : ℂ) * Complex.I * ((-π : ℝ) : ℂ)) :=
      Complex.exp_eq_exp_iff_exists_int.mpr ⟨(N₂ : ℤ) - (N₁ : ℤ), by push_cast; ring⟩
    rw [hexp, sub_self, zero_div, mul_zero]
  rw [hcirc, smul_zero]

/-! ### 2. Sharp Finite-Rank Mode Vanishing (`N ≥ N₀`) -/

public section

/-- Sharp finite-rank mode vanishing: any finite-rank continuous linear operator `T` on
$L^2(\mathbb C, dA)$ that maps every `radialPowerTestLp hm hδ N` into angular mode `N` must
annihilate `radialPowerTestLp hm hδ N` for all cofinitely many modes `N ≥ N₀` and all `δ > 0`. -/
theorem exists_radialPowerTestLp_eq_zero_of_hasFiniteRange {m : ℝ} (hm : 0 < m)
    {T : MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →L[ℂ]
      MeasureTheory.Lp ℂ 2 (volume : Measure ℂ)}
    (hT : (T : MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →ₗ[ℂ]
      MeasureTheory.Lp ℂ 2 (volume : Measure ℂ)).HasFiniteRange)
    (hmode : ∀ (N : ℕ) {δ : ℝ} (hδ : 0 < δ), ∃ ψ : ℝ → ℂ, Continuous ψ ∧
      (T (radialPowerTestLp hm hδ N) : ℂ → ℂ) =ᵐ[volume] fun z : ℂ ↦ z ^ N * ψ ‖z‖) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ {δ : ℝ} (hδ : 0 < δ),
      T (radialPowerTestLp hm hδ N) = 0 := by
  by_contra h
  push Not at h
  have hstep : ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
      ∃ (δ : ℝ) (hδ : 0 < δ), T (radialPowerTestLp hm hδ N) ≠ 0 := h
  let a : ℕ → ℕ := Nat.rec (hstep 0).choose (fun _ prev ↦ (hstep (prev + 1)).choose)
  have ha_strict : StrictMono a := strictMono_nat_of_lt_succ fun k ↦ by
    have hk := (hstep (a k + 1)).choose_spec.1
    change a k < (hstep (a k + 1)).choose
    omega
  have ha_prop : ∀ k : ℕ, ∃ (δ : ℝ) (hδ : 0 < δ),
      T (radialPowerTestLp hm hδ (a k)) ≠ 0 := fun k ↦ by
    cases k with
    | zero => exact (hstep 0).choose_spec.2
    | succ k => exact (hstep (a k + 1)).choose_spec.2
  let δseq : ℕ → ℝ := fun k ↦ (ha_prop k).choose
  have hδseq : ∀ k : ℕ, 0 < δseq k := fun k ↦ (ha_prop k).choose_spec.choose
  have hne_seq : ∀ k : ℕ, T (radialPowerTestLp hm (hδseq k) (a k)) ≠ 0 :=
    fun k ↦ (ha_prop k).choose_spec.choose_spec
  have : FiniteDimensional ℂ (LinearMap.range (T : MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →ₗ[ℂ]
      MeasureTheory.Lp ℂ 2 (volume : Measure ℂ))) := .of_fg hT
  let d : ℕ := Module.finrank ℂ (LinearMap.range
    (T : MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →ₗ[ℂ]
      MeasureTheory.Lp ℂ 2 (volume : Measure ℂ)))
  let v : Fin (d + 1) → LinearMap.range (T : MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →ₗ[ℂ]
      MeasureTheory.Lp ℂ 2 (volume : Measure ℂ)) :=
    fun i ↦ ⟨T (radialPowerTestLp hm (hδseq i) (a i)),
      LinearMap.mem_range_self _ _⟩
  have hv_ne : ∀ i : Fin (d + 1), v i ≠ 0 := fun i hv0 ↦
    hne_seq i (congrArg Subtype.val hv0)
  have hv_orth : Pairwise fun i j : Fin (d + 1) ↦ ⟪v i, v j⟫_ℂ = 0 := by
    intro i j hij
    have ha_ne : a i ≠ a j := ha_strict.injective.ne (Fin.val_injective.ne hij)
    obtain ⟨ψ₁, _, hψ₁⟩ := hmode (a i) (hδseq i)
    obtain ⟨ψ₂, _, hψ₂⟩ := hmode (a j) (hδseq j)
    rw [Submodule.coe_inner]
    exact inner_eq_zero_of_ae_eq_radialMode ha_ne hψ₁ hψ₂
  have hv_lin : LinearIndependent ℂ v :=
    linearIndependent_of_ne_zero_of_inner_eq_zero hv_ne hv_orth
  have hcard := hv_lin.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-! ### 3. Theorem 6.1 (`\label{thm:finite-rank}`) and Theorem 1.2 (`\label{thm:main2}`) -/

/-- **Theorem 6.1 (`\label{thm:finite-rank}`, lines 1009–1012)**: for every `m > 0` with `m ≠ 2`
and every `α, β > 0` with `α ≠ β`, the bounded Berezin commutator
`berezinCommutatorOfPos m α β hm hα hβ` is not of finite rank on $L^2(\mathbb C, dA)$. -/
theorem not_hasFiniteRange_berezinCommutatorOfPos {m α β : ℝ} (hm : 0 < m) (hm2 : m ≠ 2)
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β) :
    ¬ (berezinCommutatorOfPos m α β hm hα hβ :
        MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →ₗ[ℂ]
          MeasureTheory.Lp ℂ 2 (volume : Measure ℂ)).HasFiniteRange := by
  intro hfin
  have hmode : ∀ (N : ℕ) {δ : ℝ} (hδ : 0 < δ), ∃ ψ : ℝ → ℂ, Continuous ψ ∧
      (berezinCommutatorOfPos m α β hm hα hβ (radialPowerTestLp hm hδ N) : ℂ → ℂ) =ᵐ[volume]
        fun z : ℂ ↦ z ^ N * ψ ‖z‖ := by
    intro N δ hδ
    obtain ⟨ψ, hψ, hrad⟩ := exists_continuous_radial_berezinIteratedDiff hm hα hβ hδ.le N
    refine ⟨ψ, hψ, (coeFn_berezinCommutatorOfPos_eq_berezinIteratedDiff hm hα hβ
      (radialPowerTestLp hm hδ N) (coeFn_radialPowerTestLp hm hδ N)).trans
        (ae_of_all _ hrad)⟩
  obtain ⟨N₀, hN₀⟩ := exists_radialPowerTestLp_eq_zero_of_hasFiniteRange hm hfin hmode
  have hfreq : ∀ N : ℕ, N₀ ≤ N → ∃ᶠ δ : ℝ in atTop,
      berezinIteratedDiff m α β (radialPowerTestFun m δ N) = 0 := by
    intro N hN
    rw [frequently_atTop]
    intro M
    let δ : ℝ := max M 1
    have hδ_pos : 0 < δ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    exact ⟨δ, le_max_left M 1, berezinIteratedDiff_radialPowerTestFun_eq_zero_of_clm_eq_zero
      hm hα hβ hδ_pos N (hN₀ N hN hδ_pos)⟩
  exact hαβ (eq_of_frequently_kfin_two hm hm2 hα hβ N₀
    (hfreq N₀ le_rfl) (hfreq (N₀ + 1) (Nat.le_succ N₀)))

/-- Equivalence characterizing finite rank of `berezinCommutatorOfPos` on $L^2(\mathbb C, dA)$
for all `m > 0`, `α > 0`, and `β > 0`. -/
theorem berezinCommutatorOfPos_hasFiniteRange_iff {m α β : ℝ} (hm : 0 < m)
    (hα : 0 < α) (hβ : 0 < β) :
    (berezinCommutatorOfPos m α β hm hα hβ :
        MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →ₗ[ℂ]
          MeasureTheory.Lp ℂ 2 (volume : Measure ℂ)).HasFiniteRange ↔
      m = 2 ∨ α = β := by
  constructor
  · intro hfin
    by_contra hne
    push Not at hne
    exact not_hasFiniteRange_berezinCommutatorOfPos hm hne.1 hα hβ hne.2 hfin
  · rintro (rfl | rfl)
    · rw [berezinCommutatorOfPos_two_eq_zero hα hβ]; exact LinearMap.HasFiniteRange.zero
    · rw [berezinCommutatorOfPos_def, sub_self]; exact LinearMap.HasFiniteRange.zero

/-- Equivalence characterizing vanishing of `berezinCommutatorOfPos` on $L^2(\mathbb C, dA)$
for all `m > 0`, `α > 0`, and `β > 0` (`[\mathcal B_\alpha, \mathcal B_\beta] = 0 \iff
m = 2 \lor \alpha = \beta`). -/
theorem berezinCommutatorOfPos_eq_zero_iff {m α β : ℝ} (hm : 0 < m)
    (hα : 0 < α) (hβ : 0 < β) :
    berezinCommutatorOfPos m α β hm hα hβ = 0 ↔ m = 2 ∨ α = β := by
  constructor
  · intro hzero
    rw [← berezinCommutatorOfPos_hasFiniteRange_iff hm hα hβ, hzero]
    exact LinearMap.HasFiniteRange.zero
  · rintro (rfl | rfl)
    · exact berezinCommutatorOfPos_two_eq_zero hα hβ
    · rw [berezinCommutatorOfPos_def, sub_self]

/-- **Theorem 1.2 (`\label{thm:main2}`, lines 250–261)**: complete five-way equivalence
characterizing finite rank and vanishing of `berezinCommutatorOfPos` on $L^2(\mathbb C, dA)$
for every `m > 0`. -/
theorem berezinCommutatorOfPos_tfae {m : ℝ} (hm : 0 < m) :
    List.TFAE
      [ ∀ α β : ℝ, ∀ (hα : 0 < α) (hβ : 0 < β),
          (berezinCommutatorOfPos m α β hm hα hβ :
            MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →ₗ[ℂ]
              MeasureTheory.Lp ℂ 2 (volume : Measure ℂ)).HasFiniteRange,
        ∃ α β : ℝ, ∃ (hα : 0 < α) (hβ : 0 < β), α ≠ β ∧
          (berezinCommutatorOfPos m α β hm hα hβ :
            MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →ₗ[ℂ]
              MeasureTheory.Lp ℂ 2 (volume : Measure ℂ)).HasFiniteRange,
        ∀ α β : ℝ, ∀ (hα : 0 < α) (hβ : 0 < β),
          berezinCommutatorOfPos m α β hm hα hβ = 0,
        ∃ α β : ℝ, ∃ (hα : 0 < α) (hβ : 0 < β), α ≠ β ∧
          berezinCommutatorOfPos m α β hm hα hβ = 0,
        m = 2 ] := by
  tfae_have 5 → 3 := fun hm2 α β hα hβ ↦ by
    subst hm2; exact berezinCommutatorOfPos_two_eq_zero hα hβ
  tfae_have 3 → 1 := fun h0 α β hα hβ ↦ by
    rw [h0 α β hα hβ]; exact LinearMap.HasFiniteRange.zero
  tfae_have 1 → 2 := fun hall ↦
    ⟨1, 2, zero_lt_one, zero_lt_two, by norm_num, hall 1 2 zero_lt_one zero_lt_two⟩
  tfae_have 2 → 5 := by
    rintro ⟨α, β, hα, hβ, hαβ, hfin⟩
    rcases (berezinCommutatorOfPos_hasFiniteRange_iff hm hα hβ).mp hfin with rfl | rfl
    · rfl
    · exact absurd rfl hαβ
  tfae_have 3 → 4 := fun h0 ↦
    ⟨1, 2, zero_lt_one, zero_lt_two, by norm_num, h0 1 2 zero_lt_one zero_lt_two⟩
  tfae_have 4 → 2 := by
    rintro ⟨α, β, hα, hβ, hαβ, h0⟩
    exact ⟨α, β, hα, hβ, hαβ, by rw [h0]; exact LinearMap.HasFiniteRange.zero⟩
  tfae_finish

/-- **Theorem 6.1 (`\label{thm:finite-rank}`)** stated directly on `berezinCommutator` for
`2 < m` and `α ≠ β`. -/
theorem not_hasFiniteRange_berezinCommutator {m α β : ℝ} (hm : 2 < m)
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β) :
    ¬ (berezinCommutator m α β hm.le hα hβ :
        MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →ₗ[ℂ]
          MeasureTheory.Lp ℂ 2 (volume : Measure ℂ)).HasFiniteRange := by
  rw [← berezinCommutatorOfPos_eq_berezinCommutator hm.le hα hβ]
  exact not_hasFiniteRange_berezinCommutatorOfPos (by linarith) hm.ne' hα hβ hαβ

/-- Finite-rank characterization for `berezinCommutator` when `2 ≤ m`. -/
theorem berezinCommutator_hasFiniteRange_iff {m α β : ℝ} (hm : 2 ≤ m)
    (hα : 0 < α) (hβ : 0 < β) :
    (berezinCommutator m α β hm hα hβ :
        MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →ₗ[ℂ]
          MeasureTheory.Lp ℂ 2 (volume : Measure ℂ)).HasFiniteRange ↔
      m = 2 ∨ α = β := by
  rw [← berezinCommutatorOfPos_eq_berezinCommutator hm hα hβ]
  exact berezinCommutatorOfPos_hasFiniteRange_iff (by linarith) hα hβ

/-- Five-way equivalence (**Theorem 1.2**, `\label{thm:main2}`) stated on `berezinCommutator`
for `2 ≤ m`. -/
theorem berezinCommutator_tfae {m : ℝ} (hm : 2 ≤ m) :
    List.TFAE
      [ ∀ α β : ℝ, ∀ (hα : 0 < α) (hβ : 0 < β),
          (berezinCommutator m α β hm hα hβ :
            MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →ₗ[ℂ]
              MeasureTheory.Lp ℂ 2 (volume : Measure ℂ)).HasFiniteRange,
        ∃ α β : ℝ, ∃ (hα : 0 < α) (hβ : 0 < β), α ≠ β ∧
          (berezinCommutator m α β hm hα hβ :
            MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →ₗ[ℂ]
              MeasureTheory.Lp ℂ 2 (volume : Measure ℂ)).HasFiniteRange,
        ∀ α β : ℝ, ∀ (hα : 0 < α) (hβ : 0 < β),
          berezinCommutator m α β hm hα hβ = 0,
        ∃ α β : ℝ, ∃ (hα : 0 < α) (hβ : 0 < β), α ≠ β ∧
          berezinCommutator m α β hm hα hβ = 0,
        m = 2 ] := by
  simpa only [← berezinCommutatorOfPos_eq_berezinCommutator hm] using
    berezinCommutatorOfPos_tfae (by linarith : 0 < m)

/-- Pointwise commutator vanishing equivalence for `berezinIteratedDiff` on `L²(ℂ, dA)` for
all `m > 0`, `α > 0`, and `β > 0`. -/
theorem berezinIteratedDiff_eq_zero_iff {m α β : ℝ} (hm : 0 < m)
    (hα : 0 < α) (hβ : 0 < β) :
    (∀ f : ℂ → ℂ, MemLp f 2 (volume : Measure ℂ) → berezinIteratedDiff m α β f = 0) ↔
      m = 2 ∨ α = β := by
  constructor
  · intro hzero
    by_contra hne
    push Not at hne
    have hfreq : ∀ N : ℕ, ∃ᶠ δ : ℝ in atTop,
        berezinIteratedDiff m α β (radialPowerTestFun m δ N) = 0 := by
      intro N
      rw [frequently_atTop]
      intro M
      let δ : ℝ := max M 1
      have hδ_pos : 0 < δ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
      exact ⟨δ, le_max_left M 1,
        hzero (radialPowerTestFun m δ N) (memLp_radialPowerTestFun hm hδ_pos N)⟩
    exact hne.2 (eq_of_frequently_kfin_two hm hne.1 hα hβ 0 (hfreq 0) (hfreq 1))
  · rintro (rfl | rfl) f hf
    · ext z; exact berezinIteratedDiff_two_eq_zero hα hβ hf z
    · ext z; exact berezinIteratedDiff_self m α f z

/-! ### 4. Counterexample at `N = 0` to `BFY2-l.tex`, Lines 1101–1102 -/

/-- The rank-1 orthogonal projection direction $T(u) = \langle F_{0,1}, u \rangle F_{0,1}$ on
$L^2(\mathbb C, dA)$, used to witness that finite rank plus angular-mode preservation does not
force annihilation of $F_{0,\delta}$ for any $\delta > 0$. -/
def radialZeroModeRankOneOp (m : ℝ) (hm : 0 < m) :
    MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →L[ℂ]
      MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) :=
  InnerProductSpace.rankOne ℂ
    (radialPowerTestLp hm zero_lt_one 0) (radialPowerTestLp hm zero_lt_one 0)

/-- Definitional unfolding of `radialZeroModeRankOneOp`. -/
theorem radialZeroModeRankOneOp_def (m : ℝ) (hm : 0 < m) :
    radialZeroModeRankOneOp m hm =
      InnerProductSpace.rankOne ℂ
        (radialPowerTestLp hm zero_lt_one 0) (radialPowerTestLp hm zero_lt_one 0) := by
  rw [radialZeroModeRankOneOp]

/-- `radialZeroModeRankOneOp` has finite rank (`HasFiniteRange`). -/
theorem hasFiniteRange_radialZeroModeRankOneOp (m : ℝ) (hm : 0 < m) :
    (radialZeroModeRankOneOp m hm :
      MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →ₗ[ℂ]
        MeasureTheory.Lp ℂ 2 (volume : Measure ℂ)).HasFiniteRange := by
  rw [radialZeroModeRankOneOp_def]
  let u₀ := radialPowerTestLp hm zero_lt_one 0
  have heq : (InnerProductSpace.rankOne ℂ u₀ u₀ :
      MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →ₗ[ℂ]
        MeasureTheory.Lp ℂ 2 (volume : Measure ℂ)) =
      (LinearMap.toSpanSingleton ℂ _ u₀).comp ((innerSL ℂ u₀).toLinearMap) := by
    ext v; simp [InnerProductSpace.rankOne_apply]
  rw [heq]
  exact (LinearMap.HasFiniteRange.of_finite_dom (K := ℂ)).comp_right _

/-- `radialZeroModeRankOneOp` is symmetric (self-adjoint) on $L^2(\mathbb C, dA)$. -/
theorem isSymmetric_radialZeroModeRankOneOp (m : ℝ) (hm : 0 < m) :
    (radialZeroModeRankOneOp m hm :
      MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →ₗ[ℂ]
        MeasureTheory.Lp ℂ 2 (volume : Measure ℂ)).IsSymmetric := by
  intro u v
  rw [radialZeroModeRankOneOp_def]
  change ⟪InnerProductSpace.rankOne ℂ (radialPowerTestLp hm zero_lt_one 0)
      (radialPowerTestLp hm zero_lt_one 0) u, v⟫_ℂ =
    ⟪u, InnerProductSpace.rankOne ℂ (radialPowerTestLp hm zero_lt_one 0)
      (radialPowerTestLp hm zero_lt_one 0) v⟫_ℂ
  simp only [InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right,
    inner_conj_symm]
  ring

/-- `radialZeroModeRankOneOp` preserves every angular mode $N \ge 0$ in the sense of
`BFY2-l.tex`, lines 1006–1007: if $u \in L^2(\mathbb C, dA)$ represents $z^N g(|z|)$ ($g$
continuous), then `radialZeroModeRankOneOp m hm u` represents $z^N g_1(|z|)$ for a continuous
radial function $g_1$. -/
theorem radialZeroModeRankOneOp_preserves_radialMode {m : ℝ} (hm : 0 < m)
    (N : ℕ) {g : ℝ → ℂ} (u : MeasureTheory.Lp ℂ 2 (volume : Measure ℂ))
    (hu : (u : ℂ → ℂ) =ᵐ[volume] fun z : ℂ ↦ z ^ N * g ‖z‖) :
    ∃ g₁ : ℝ → ℂ, Continuous g₁ ∧
      (radialZeroModeRankOneOp m hm u : ℂ → ℂ) =ᵐ[volume] fun z : ℂ ↦ z ^ N * g₁ ‖z‖ := by
  let u₀ := radialPowerTestLp hm zero_lt_one 0
  have hu₀ : (u₀ : ℂ → ℂ) =ᵐ[volume] fun z : ℂ ↦ z ^ 0 * ((Real.exp (-‖z‖ ^ m) : ℝ) : ℂ) := by
    refine (coeFn_radialPowerTestLp hm zero_lt_one 0).mono fun z hz ↦ ?_
    simpa [radialPowerTestFun_def] using hz
  cases N with
  | zero =>
    let c : ℂ := ⟪u₀, u⟫_ℂ
    refine ⟨fun r ↦ c * ((Real.exp (-r ^ m) : ℝ) : ℂ), ?_, ?_⟩
    · have hrpow : Continuous (fun r : ℝ ↦ r ^ m) :=
        continuous_id.rpow_const fun _ ↦ Or.inr hm.le
      fun_prop
    · rw [radialZeroModeRankOneOp_def, InnerProductSpace.rankOne_apply]
      filter_upwards [Lp.coeFn_smul c u₀, hu₀] with z hzsmul hzu₀
      rw [hzsmul, Pi.smul_apply, smul_eq_mul, hzu₀]
      simp only [pow_zero, one_mul]
  | succ n =>
    have hinner : ⟪u₀, u⟫_ℂ = 0 :=
      inner_eq_zero_of_ae_eq_radialMode (ψ₁ := fun r ↦ ((Real.exp (-r ^ m) : ℝ) : ℂ))
        (Nat.zero_ne_add_one n) hu₀ hu
    refine ⟨fun _ ↦ 0, continuous_const, ?_⟩
    rw [radialZeroModeRankOneOp_def, InnerProductSpace.rankOne_apply, hinner, zero_smul]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)] with z _
    simp

/-- Counterexample to `BFY2-l.tex`, lines 1101–1102 at `N = 0`: although
`radialZeroModeRankOneOp m hm` is a finite-rank self-adjoint operator on $L^2(\mathbb C, dA)$
preserving every angular mode `N ≥ 0`, it maps `radialPowerTestLp hm hδ 0` ($F_{0,\delta}$) to a
nonzero vector for **every** `δ > 0`. -/
theorem radialZeroModeRankOneOp_apply_zero_ne_zero {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    radialZeroModeRankOneOp m hm (radialPowerTestLp hm hδ 0) ≠ 0 := by
  let u₀ := radialPowerTestLp hm zero_lt_one 0
  let uδ := radialPowerTestLp hm hδ 0
  have hinner_val : ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
      ⟪radialPowerTestLp hm ha 0, radialPowerTestLp hm hb 0⟫_ℂ =
        ((2 * Real.pi / m * (a + b) ^ (-2 / m) * Real.Gamma (2 / m) : ℝ) : ℂ) := by
    intro a b ha hb
    rw [L2.inner_def]
    have hae : (fun z : ℂ ↦
          ⟪(radialPowerTestLp hm ha 0 : ℂ → ℂ) z, (radialPowerTestLp hm hb 0 : ℂ → ℂ) z⟫_ℂ) =ᵐ[
          volume] fun z : ℂ ↦ ((Real.exp (-(a + b) * ‖z‖ ^ m) : ℝ) : ℂ) := by
      filter_upwards [coeFn_radialPowerTestLp hm ha 0, coeFn_radialPowerTestLp hm hb 0] with
        z hza hzb
      rw [hza, hzb, RCLike.inner_apply', radialPowerTestFun_def, radialPowerTestFun_def]
      simp only [pow_zero, one_mul, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 2; ring
    rw [integral_congr_ae hae]
    have hofReal : (∫ z : ℂ, ((Real.exp (-(a + b) * ‖z‖ ^ m) : ℝ) : ℂ) ∂volume) =
        ((∫ z : ℂ, Real.exp (-(a + b) * ‖z‖ ^ m) ∂volume : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ)
    rw [hofReal]
    have hpow : (fun z : ℂ ↦ Real.exp (-(a + b) * ‖z‖ ^ m)) =
        fun z : ℂ ↦ ‖z‖ ^ (0 : ℝ) * Real.exp (-(a + b) * ‖z‖ ^ m) := by
      ext z; simp
    rw [hpow, integral_norm_pow_mul_exp_neg_rpow hm (by norm_num : (-2 : ℝ) < 0) (by linarith)]
    simp
  have hc_pos : 0 < (2 * Real.pi / m * (1 + δ) ^ (-2 / m) * Real.Gamma (2 / m) : ℝ) := by
    have h1 : 0 < (1 + δ) ^ (-2 / m) := Real.rpow_pos_of_pos (by linarith) _
    have h2 : 0 < Real.Gamma (2 / m) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hu_pos : 0 < (2 * Real.pi / m * (1 + 1 : ℝ) ^ (-2 / m) * Real.Gamma (2 / m) : ℝ) := by
    have h1 : 0 < (1 + 1 : ℝ) ^ (-2 / m) := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : 0 < Real.Gamma (2 / m) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hc_ne : ⟪u₀, uδ⟫_ℂ ≠ 0 := by
    dsimp only [u₀, uδ]
    rw [hinner_val 1 δ zero_lt_one hδ]
    exact Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have hi : ⟪u₀, u₀⟫_ℂ = 0 := by rw [h0, inner_zero_left]
    dsimp only [u₀] at hi
    rw [hinner_val 1 1 zero_lt_one zero_lt_one] at hi
    exact hu_pos.ne' (Complex.ofReal_eq_zero.mp hi)
  rw [radialZeroModeRankOneOp_def, InnerProductSpace.rankOne_apply]
  exact smul_ne_zero hc_ne hu₀_ne

/-- Filter form of `radialZeroModeRankOneOp_apply_zero_ne_zero`: `radialZeroModeRankOneOp` does
not annihilate $F_{0,\delta}$ for arbitrarily large $\delta$. -/
theorem not_frequently_radialZeroModeRankOneOp_apply_zero_eq_zero {m : ℝ} (hm : 0 < m) :
    ¬ ∃ᶠ δ : ℝ in atTop,
      (∀ (hδ : 0 < δ), radialZeroModeRankOneOp m hm (radialPowerTestLp hm hδ 0) = 0) := by
  intro hfreq
  obtain ⟨δ, h0, hδ_ge⟩ := (hfreq.and_eventually (eventually_ge_atTop (1 : ℝ))).exists
  exact radialZeroModeRankOneOp_apply_zero_ne_zero hm (lt_of_lt_of_le zero_lt_one hδ_ge)
    (h0 (lt_of_lt_of_le zero_lt_one hδ_ge))

end

end

end Papers.arxiv_2610_33937
