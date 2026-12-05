module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia L. Celora, Marjorie Watts, Carles
   Falcó, Mohit P. Dalwadi, "A nonlinear theory for chemotactic fronts of mixed populations",
   arXiv:2606.17891 (v2), https://arxiv.org/abs/2606.17891. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2606_17891.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Outer Sharp-Front Leading-Order Solutions and Sublimits C and D

Formalizes the outer sharp-front analysis (`D_ρ = ε² ≪ 1`) from
*A nonlinear theory for chemotactic fronts of mixed populations* (`arXiv:2606.17891v2`) under
standard Lean axioms: integration and uniqueness of `OuterSharpODE`, matched composite profiles,
and Sublimits C (`D_ρ ≪ χ_ρ ≪ 1`) and D (`χ_ρ ≫ 1`) with sensor maxima.

## Source correspondence (`apssamp.tex`, `arXiv:2606.17891v2`)

- Section 3.1 (`apssamp.tex:189-205`), Appendix C.2.1 (`apssamp.tex:601-642`), Appendix C.2.3 &
  C.2.4 (`apssamp.tex:710-791`, Sublimits C and D with `D_η` and peak `z = ln κ`), Appendix D.3 &
  D.4 (`apssamp.tex:832-860`, `(S58)`–`(S62)` inner-region sensor bridge).

## Formalization Notes

- Appendix C.2.3 (`apssamp.tex:718`): composite consumer argument for `z < 0` omits the square root
  on `1 + χ_ρ`; `compositeConsumerSharp` uses `z / innerWidthScale χ_ρ (ε ^ 2)` matching `(S40)`
  (`apssamp.tex:646`) and Sublimit D (`apssamp.tex:780`).
- Section 3.1 (`apssamp.tex:190`): Sublimit C consumer exponent omits denominator factor `2`;
  `consumerSublimitC` includes `2` consistently with Appendix C.2.4 (`apssamp.tex:754`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_17891

open Filter Set Topology

/-! ### Outer sharp-front leading-order profiles -/

/-- Outer leading-order chemotactic signal `S₀(z) = χ_ρ / (K_s exp(z) - 1)`. -/
def outerSignal (chiRho K_s z : ℝ) : ℝ := chiRho / (K_s * Real.exp z - 1)
@[simp] theorem outerSignal_apply (chiRho K_s z : ℝ) :
    outerSignal chiRho K_s z = chiRho / (K_s * Real.exp z - 1) := by rfl
theorem outerSignal_def :
    outerSignal = fun chiRho K_s z ↦ chiRho / (K_s * Real.exp z - 1) := by rfl

/-- Outer WKB exponent `f₀(z) = f̄₀ - χ_ρ ln(K_s - exp(-z)) + z`. -/
def outerF0 (f0Bar chiRho K_s z : ℝ) : ℝ :=
  f0Bar - chiRho * Real.log (K_s - Real.exp (-z)) + z
@[simp] theorem outerF0_apply (f0Bar chiRho K_s z : ℝ) :
    outerF0 f0Bar chiRho K_s z = f0Bar - chiRho * Real.log (K_s - Real.exp (-z)) + z := by rfl
theorem outerF0_def : outerF0 =
    fun f0Bar chiRho K_s z ↦ f0Bar - chiRho * Real.log (K_s - Real.exp (-z)) + z := by rfl

/-- Outer leading-order consumer `ρ(z) = K_ρ exp(-(1+χ_ρ)z/ε²) (K_s exp(z)-1)^(χ_ρ/ε²)`. -/
def outerConsumer (eps chiRho K_s K_rho z : ℝ) : ℝ :=
  K_rho * Real.exp (-(1 + chiRho) * z / eps ^ 2) * (K_s * Real.exp z - 1) ^ (chiRho / eps ^ 2)
@[simp] theorem outerConsumer_apply (eps chiRho K_s K_rho z : ℝ) :
    outerConsumer eps chiRho K_s K_rho z = K_rho * Real.exp (-(1 + chiRho) * z / eps ^ 2) *
      (K_s * Real.exp z - 1) ^ (chiRho / eps ^ 2) := by rfl
theorem outerConsumer_def : outerConsumer = fun eps chiRho K_s K_rho z ↦
    K_rho * Real.exp (-(1 + chiRho) * z / eps ^ 2) *
      (K_s * Real.exp z - 1) ^ (chiRho / eps ^ 2) := by rfl

private lemma ks_exp_sub_one_pos {K_s z : ℝ} (hK : 1 ≤ K_s) (hz : 0 < z) :
    0 < K_s * Real.exp z - 1 := by nlinarith [Real.one_lt_exp_iff.2 hz]

private lemma ks_sub_exp_neg_pos {K_s z : ℝ} (hK : 1 ≤ K_s) (hz : 0 < z) :
    0 < K_s - Real.exp (-z) := by linarith [Real.exp_lt_one_iff.2 (neg_lt_zero.2 hz)]

private lemma matched_sub_exp_neg_pos {chiRho z : ℝ} (hchi : 0 < chiRho) (hz : 0 ≤ z) :
    0 < chiRho + 1 - Real.exp (-z) := by linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hz)]

private lemma tendsto_nhdsGT_zero_of_cont {f : ℝ → ℝ} {y : ℝ} (hf : ContinuousAt f 0)
    (hy : f 0 = y) : Tendsto f (𝓝[>] 0) (𝓝 y) := hy ▸ hf.tendsto.mono_left nhdsWithin_le_nhds

private lemma nhdsGT_le_nhdsNE : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 :=
  nhdsWithin_mono 0 fun _ (hx : 0 < _) ↦ hx.ne'

private lemma is_const_on_Ioi_of_deriv_zero {g : ℝ → ℝ} (hg : ∀ z ∈ Ioi 0, HasDerivAt g 0 z)
    {z : ℝ} (hz : z ∈ Ioi 0) : g z = g 1 := isOpen_Ioi.is_const_of_deriv_eq_zero
  isPreconnected_Ioi (fun _ hw ↦ (hg _ hw).differentiableAt.differentiableWithinAt)
  (fun _ hw ↦ (hg _ hw).deriv) hz (by norm_num : (1 : ℝ) ∈ Ioi 0)

private lemma tendsto_sub_exp_neg_atTop (K_s : ℝ) :
    Tendsto (fun z : ℝ ↦ K_s - Real.exp (-z)) atTop (𝓝 K_s) := by
  simpa using (tendsto_const_nhds (x := K_s)).sub Real.tendsto_exp_neg_atTop_nhds_zero

/-- Positivity of `outerSignal` for `0 < χ_ρ`, `1 ≤ K_s`, and `0 < z`. -/
theorem outerSignal_pos {chiRho K_s z : ℝ} (hchi : 0 < chiRho) (hK : 1 ≤ K_s) (hz : 0 < z) :
    0 < outerSignal chiRho K_s z := div_pos hchi (ks_exp_sub_one_pos hK hz)

/-- At `z = 0`, the matched outer signal with `K_s = χ_ρ + 1` equals `1`. -/
theorem outerSignal_at_zero_of_matched {chiRho : ℝ} (hchi : chiRho ≠ 0) :
    outerSignal chiRho (chiRho + 1) 0 = 1 := by
  rw [outerSignal_apply, Real.exp_zero, mul_one, add_sub_cancel_right, div_self hchi]

/-- Matched outer signal takes values in `(0, 1]` on `[0, ∞)`. -/
theorem outerSignal_mem_Ioc_of_matched {chiRho z : ℝ} (hchi : 0 < chiRho) (hz : 0 ≤ z) :
    outerSignal chiRho (chiRho + 1) z ∈ Ioc 0 1 := by
  have hden : chiRho ≤ (chiRho + 1) * Real.exp z - 1 := by nlinarith [Real.one_le_exp hz]
  exact ⟨div_pos hchi (by linarith), (div_le_one (by linarith)).2 hden⟩

/-- Exact derivative of `outerSignal` on `(0, ∞)`. -/
theorem hasDerivAt_outerSignal {chiRho K_s z : ℝ} (hchi : 0 < chiRho) (hK : 1 ≤ K_s)
    (hz : 0 < z) :
    HasDerivAt (outerSignal chiRho K_s)
      (-outerSignal chiRho K_s z * (1 + outerSignal chiRho K_s z / chiRho)) z := by
  have hden_ne := (ks_exp_sub_one_pos hK hz).ne'
  have hS_d : HasDerivAt (outerSignal chiRho K_s) _ z := (hasDerivAt_const z chiRho).fun_div
    (((Real.hasDerivAt_exp z).const_mul K_s).sub_const 1) hden_ne
  convert hS_d using 1; rw [outerSignal_apply]; field_simp [hchi.ne', hden_ne]; ring

/-- Exact derivative of `outerF0` on `(0, ∞)`. -/
theorem hasDerivAt_outerF0 {f0Bar chiRho K_s z : ℝ} (hK : 1 ≤ K_s) (hz : 0 < z) :
    HasDerivAt (outerF0 f0Bar chiRho K_s) (1 - outerSignal chiRho K_s z) z := by
  have hsub_ne := (ks_sub_exp_neg_pos hK hz).ne'
  have hf_d : HasDerivAt (outerF0 f0Bar chiRho K_s) _ z := ((hasDerivAt_const z f0Bar).fun_sub
    ((((hasDerivAt_const z K_s).fun_sub (hasDerivAt_neg' z).exp).log hsub_ne).const_mul
      chiRho)).fun_add (hasDerivAt_id' z)
  convert hf_d using 1; rw [outerSignal_apply, Real.exp_neg]
  field_simp [hsub_ne, (ks_exp_sub_one_pos hK hz).ne', (Real.exp_pos z).ne']; ring

/-- The closed-form profiles `(outerF0, outerSignal)` satisfy `OuterSharpODE` on `(0, ∞)`. -/
theorem outerSharpODE_outerF0_outerSignal {f0Bar chiRho K_s : ℝ} (hchi : 0 < chiRho)
    (hK : 1 ≤ K_s) :
    OuterSharpODE chiRho (Ioi 0) (outerF0 f0Bar chiRho K_s) (outerSignal chiRho K_s) :=
  (outerSharpODE_iff _ _ _ _).2 fun _ hz ↦
    ⟨(hasDerivAt_outerF0 hK hz).deriv, (hasDerivAt_outerSignal hchi hK hz).deriv⟩

/-- Uniqueness of positive outer leading-order signal solutions on `(0, ∞)`. -/
theorem outerSharpODE_unique_of_pos {chiRho : ℝ} (hchi : 0 < chiRho) {f₀ S₀ : ℝ → ℝ}
    (hODE : OuterSharpODE chiRho (Ioi 0) f₀ S₀) (hSdiff : DifferentiableOn ℝ S₀ (Ioi 0))
    (hSpos : ∀ z ∈ Ioi 0, 0 < S₀ z) :
    ∃ K_s : ℝ, 1 ≤ K_s ∧ ∀ z ∈ Ioi 0, S₀ z = outerSignal chiRho K_s z := by
  rw [outerSharpODE_iff] at hODE; let g : ℝ → ℝ := fun z ↦ Real.exp (-z) * (1 + chiRho / S₀ z)
  have hg_c : ∀ z ∈ Ioi 0, g z = g 1 := fun z hz ↦ is_const_on_Ioi_of_deriv_zero (fun w hw ↦ by
    have hSd := (hSdiff.differentiableAt (isOpen_Ioi.mem_nhds hw)).hasDerivAt
    convert (hasDerivAt_neg' w).exp.fun_mul ((hasDerivAt_const w (1 : ℝ)).fun_add
      ((hasDerivAt_const w chiRho).fun_div hSd (hSpos w hw).ne')) using 1
    rw [(hODE w hw).2]; field_simp [hchi.ne', (hSpos w hw).ne']; ring) hz
  have hK_ge : 1 ≤ g 1 := le_of_tendsto (tendsto_nhdsGT_zero_of_cont
      (f := fun z : ℝ ↦ Real.exp (-z)) (by fun_prop) (by simp)) <|
    Filter.Eventually.mono self_mem_nhdsWithin fun z hz ↦ by
      simpa [g, hg_c z hz] using mul_le_mul_of_nonneg_left
        (by linarith [div_pos hchi (hSpos z hz)] : 1 ≤ 1 + chiRho / S₀ z) (Real.exp_pos (-z)).le
  refine ⟨g 1, hK_ge, fun z hz ↦ ?_⟩
  rw [outerSignal_apply, eq_div_iff (ks_exp_sub_one_pos hK_ge hz).ne', ← hg_c z hz]
  dsimp only [g]; rw [Real.exp_neg]; field_simp [(Real.exp_pos z).ne', (hSpos z hz).ne']; ring

/-- Uniqueness of both `f₀` and `S₀` for positive outer sharp-front solutions on `(0, ∞)`. -/
theorem outerSharpODE_unique_pair_of_pos {chiRho : ℝ} (hchi : 0 < chiRho) {f₀ S₀ : ℝ → ℝ}
    (hODE : OuterSharpODE chiRho (Ioi 0) f₀ S₀) (hfdiff : DifferentiableOn ℝ f₀ (Ioi 0))
    (hSdiff : DifferentiableOn ℝ S₀ (Ioi 0)) (hSpos : ∀ z ∈ Ioi 0, 0 < S₀ z) :
    ∃ K_s f0Bar : ℝ, 1 ≤ K_s ∧ (∀ z ∈ Ioi 0, S₀ z = outerSignal chiRho K_s z) ∧
      (∀ z ∈ Ioi 0, f₀ z = outerF0 f0Bar chiRho K_s z) := by
  rcases outerSharpODE_unique_of_pos hchi hODE hSdiff hSpos with ⟨K_s, hK, hS⟩
  rw [outerSharpODE_iff] at hODE; let d : ℝ → ℝ := fun z ↦ f₀ z - outerF0 0 chiRho K_s z
  have hd_d : ∀ z ∈ Ioi 0, HasDerivAt d 0 z := fun z hz ↦ by
    convert (hfdiff.differentiableAt (isOpen_Ioi.mem_nhds hz)).hasDerivAt.fun_sub
      (hasDerivAt_outerF0 (f0Bar := 0) (chiRho := chiRho) hK hz) using 1
    rw [(hODE z hz).1, hS z hz, sub_self]
  refine ⟨K_s, d 1, hK, hS, fun z hz ↦ ?_⟩
  have hdc := is_const_on_Ioi_of_deriv_zero hd_d hz
  dsimp only [d] at hdc; rw [outerF0_apply] at hdc ⊢; linarith

/-- If a positive `OuterSharpODE` signal is bounded near `0⁺`, then `1 < K_s`. -/
theorem outerSharpODE_unique_strict_of_bdd {chiRho : ℝ} (hchi : 0 < chiRho) {f₀ S₀ : ℝ → ℝ}
    (hODE : OuterSharpODE chiRho (Ioi 0) f₀ S₀) (hSdiff : DifferentiableOn ℝ S₀ (Ioi 0))
    (hSpos : ∀ z ∈ Ioi 0, 0 < S₀ z) (hbdd : ∃ M : ℝ, ∀ z ∈ Ioo 0 1, S₀ z ≤ M) :
    ∃ K_s : ℝ, 1 < K_s ∧ ∀ z ∈ Ioi 0, S₀ z = outerSignal chiRho K_s z := by
  rcases outerSharpODE_unique_of_pos hchi hODE hSdiff hSpos with ⟨K_s, hK, hS⟩
  rcases hbdd with ⟨M, hM⟩; refine ⟨K_s, lt_of_le_of_ne hK ?_, hS⟩; rintro rfl
  let B : ℝ := max M 0 + 1; have hB : 0 < B := by positivity
  let z : ℝ := min (1 / 2) (Real.log (1 + chiRho / B / 2))
  have hz0 : 0 < z := lt_min (by norm_num) (Real.log_pos (lt_add_of_pos_right 1 (by positivity)))
  have hlt : Real.exp z - 1 < chiRho / B := by
    have := Real.exp_le_exp.2 (min_le_right (1 / 2 : ℝ) (Real.log (1 + chiRho / B / 2)))
    rw [Real.exp_log (by positivity)] at this; linarith [div_pos hchi hB]
  have hM1 := hM z ⟨hz0, lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  rw [hS z hz0, outerSignal_apply, one_mul,
    div_le_iff₀ (sub_pos.2 (Real.one_lt_exp_iff.2 hz0))] at hM1
  nlinarith [(lt_div_iff₀ hB).1 hlt, le_max_left M 0, sub_pos.2 (Real.one_lt_exp_iff.2 hz0)]

/-- If a positive `OuterSharpODE` signal approaches `1` as `z → 0⁺`, then `K_s = χ_ρ + 1`. -/
theorem outerSharpODE_unique_matched {chiRho : ℝ} (hchi : 0 < chiRho) {f₀ S₀ : ℝ → ℝ}
    (hODE : OuterSharpODE chiRho (Ioi 0) f₀ S₀) (hSdiff : DifferentiableOn ℝ S₀ (Ioi 0))
    (hSpos : ∀ z ∈ Ioi 0, 0 < S₀ z) (hS_zero : Tendsto S₀ (𝓝[>] 0) (𝓝 1)) :
    ∀ z ∈ Ioi 0, S₀ z = outerSignal chiRho (chiRho + 1) z := by
  rcases outerSharpODE_unique_of_pos hchi hODE hSdiff hSpos with ⟨K_s, hK, hS⟩
  have hlim : Tendsto (fun z : ℝ ↦ Real.exp (-z) * (1 + chiRho / S₀ z)) (𝓝[>] 0)
      (𝓝 (1 * (1 + chiRho / 1))) := (tendsto_nhdsGT_zero_of_cont (by fun_prop) (by simp)).mul
    (tendsto_const_nhds.add (tendsto_const_nhds.div hS_zero one_ne_zero))
  have hconst : ∀ᶠ z in 𝓝[>] (0 : ℝ), Real.exp (-z) * (1 + chiRho / S₀ z) = K_s :=
    Filter.Eventually.mono self_mem_nhdsWithin fun z hz ↦ by
      rw [hS z hz, outerSignal_apply, Real.exp_neg]
      field_simp [hchi.ne', (ks_exp_sub_one_pos hK hz).ne', (Real.exp_pos z).ne']; ring
  have h1 := tendsto_const_nhds_iff.1 (hlim.congr' hconst)
  simpa [show K_s = chiRho + 1 by simp only [div_one, one_mul] at h1; linarith] using hS

private lemma outerConsumer_eq_shifted_aux {eps chiRho K_s K_rho z : ℝ}
    (hpos : 0 < K_s - Real.exp (-z)) : outerConsumer eps chiRho K_s K_rho z =
      K_rho * Real.exp (-z / eps ^ 2) * (K_s - Real.exp (-z)) ^ (chiRho / eps ^ 2) := by
  have hfact : K_s * Real.exp z - 1 = Real.exp z * (K_s - Real.exp (-z)) := by
    nlinarith [(Real.exp_add z (-z)).symm.trans (by simp : Real.exp (z + -z) = 1)]
  rw [outerConsumer_apply, hfact, Real.mul_rpow (Real.exp_pos z).le hpos.le,
    Real.rpow_def_of_pos (Real.exp_pos z), Real.log_exp, ← mul_assoc,
    mul_assoc K_rho (Real.exp _), ← Real.exp_add]; congr 3; ring

/-- Outer consumer equals `K_ρ * exp(-outerF0 0 χ_ρ K_s z / ε²)` for `1 ≤ K_s`, `z > 0`. -/
theorem outerConsumer_eq_exp_f0 {eps chiRho K_s K_rho z : ℝ} (hK : 1 ≤ K_s) (hz : 0 < z) :
    outerConsumer eps chiRho K_s K_rho z =
      K_rho * Real.exp (-outerF0 0 chiRho K_s z / eps ^ 2) := by
  have hpos := ks_sub_exp_neg_pos hK hz
  rw [outerConsumer_eq_shifted_aux hpos, Real.rpow_def_of_pos hpos, outerF0_apply, mul_assoc,
    ← Real.exp_add]; congr 2; ring

/-- Matched outer consumer expression at `K_s = χ_ρ + 1` for `0 < χ_ρ` and `0 ≤ z`. -/
theorem outerConsumer_eq_shifted {eps chiRho K_rho z : ℝ} (hchi : 0 < chiRho) (hz : 0 ≤ z) :
    outerConsumer eps chiRho (chiRho + 1) K_rho z =
      K_rho * Real.exp (-z / eps ^ 2) * (chiRho + 1 - Real.exp (-z)) ^ (chiRho / eps ^ 2) :=
  outerConsumer_eq_shifted_aux (matched_sub_exp_neg_pos hchi hz)

/-- The outer consumer profile satisfies `ε² ρ' = ρ (S₀ - 1)` on `(0, ∞)`. -/
theorem outerConsumer_ode {eps chiRho K_s K_rho z : ℝ} (heps : eps ≠ 0) (hK : 1 ≤ K_s)
    (hz : 0 < z) :
    eps ^ 2 * deriv (outerConsumer eps chiRho K_s K_rho) z =
      outerConsumer eps chiRho K_s K_rho z * (outerSignal chiRho K_s z - 1) := by
  have heq : outerConsumer eps chiRho K_s K_rho =ᶠ[𝓝 z]
      fun t ↦ K_rho * Real.exp (-outerF0 0 chiRho K_s t / eps ^ 2) :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds hz) fun _ ht ↦ outerConsumer_eq_exp_f0 hK ht
  rw [heq.deriv_eq, (((hasDerivAt_outerF0 hK hz).fun_neg.div_const
    (eps ^ 2)).exp.const_mul K_rho).deriv, outerConsumer_eq_exp_f0 hK hz]
  field_simp [pow_ne_zero 2 heps]; ring

/-- Far-field divergence `f₀(z) → +∞` as `z → +∞` for `1 ≤ K_s`. -/
theorem tendsto_outerF0_atTop {f0Bar chiRho K_s : ℝ} (hK : 1 ≤ K_s) :
    Tendsto (outerF0 f0Bar chiRho K_s) atTop atTop :=
  (tendsto_const_nhds.sub (tendsto_const_nhds.mul ((Real.continuousAt_log
    (by linarith : K_s ≠ 0)).tendsto.comp (tendsto_sub_exp_neg_atTop K_s)))).add_atTop tendsto_id

/-- Far-field decay `S₀(z) → 0` as `z → +∞` for `0 < K_s`. -/
theorem tendsto_outerSignal_atTop {chiRho K_s : ℝ} (hK : 0 < K_s) :
    Tendsto (outerSignal chiRho K_s) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (by simpa [sub_eq_add_neg] using
    (tendsto_const_nhds.pos_mul_atTop hK Real.tendsto_exp_atTop).atTop_add tendsto_const_nhds)

/-- Far-field decay `ρ(z) → 0` as `z → +∞` for `ε ≠ 0` and `0 < K_s`. -/
theorem tendsto_outerConsumer_atTop {eps chiRho K_s K_rho : ℝ} (heps : eps ≠ 0) (hK : 0 < K_s) :
    Tendsto (outerConsumer eps chiRho K_s K_rho) atTop (𝓝 0) := by
  have heq : outerConsumer eps chiRho K_s K_rho =ᶠ[atTop] fun z ↦
      K_rho * Real.exp (-z / eps ^ 2) * (K_s - Real.exp (-z)) ^ (chiRho / eps ^ 2) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hK)).mono fun _ hz ↦
      outerConsumer_eq_shifted_aux (by linarith)
  have hexp0 : Tendsto (fun z : ℝ ↦ Real.exp (-z / eps ^ 2)) atTop (𝓝 0) := by
    simpa [Function.comp_def, neg_div] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const (sq_pos_of_ne_zero heps))
  simpa using ((tendsto_const_nhds.mul hexp0).mul ((Real.continuousAt_rpow_const K_s
    (chiRho / eps ^ 2) (Or.inl hK.ne')).tendsto.comp (tendsto_sub_exp_neg_atTop K_s))).congr'
    heq.symm

/-! ### Composite sharp-interface profiles -/

/-- Composite sharp-interface signal: `1` for `z < 0` and matched outer signal for `z ≥ 0`. -/
def compositeSignalSharp (chiRho z : ℝ) : ℝ :=
  if z < 0 then 1 else outerSignal chiRho (chiRho + 1) z
@[simp] theorem compositeSignalSharp_apply (chiRho z : ℝ) : compositeSignalSharp chiRho z =
    if z < 0 then 1 else outerSignal chiRho (chiRho + 1) z := by rfl
theorem compositeSignalSharp_def : compositeSignalSharp =
    fun chiRho z ↦ if z < 0 then 1 else outerSignal chiRho (chiRho + 1) z := by rfl

/-- Composite sharp-interface consumer profile joining inner profile `ρ₀` to outer decay. -/
def compositeConsumerSharp (ρ₀ : ℝ → ℝ) (eps chiRho z : ℝ) : ℝ :=
  if z < 0 then ρ₀ (z / innerWidthScale chiRho (eps ^ 2))
  else Real.exp (-z / eps ^ 2 - 1) * ((chiRho + 1 - Real.exp (-z)) / chiRho) ^ (chiRho / eps ^ 2)
@[simp] theorem compositeConsumerSharp_apply (ρ₀ : ℝ → ℝ) (eps chiRho z : ℝ) :
    compositeConsumerSharp ρ₀ eps chiRho z =
      if z < 0 then ρ₀ (z / innerWidthScale chiRho (eps ^ 2))
      else Real.exp (-z / eps ^ 2 - 1) *
        ((chiRho + 1 - Real.exp (-z)) / chiRho) ^ (chiRho / eps ^ 2) := by rfl
theorem compositeConsumerSharp_def : compositeConsumerSharp = fun ρ₀ eps chiRho z ↦
    if z < 0 then ρ₀ (z / innerWidthScale chiRho (eps ^ 2))
    else Real.exp (-z / eps ^ 2 - 1) *
      ((chiRho + 1 - Real.exp (-z)) / chiRho) ^ (chiRho / eps ^ 2) := by rfl

/-- Composite sharp-interface sensor profile across `z < 0` and `z ≥ 0`. -/
def compositeSensorSharp (chiRho dEta kappa K_eta z : ℝ) : ℝ :=
  if z < 0 then K_eta * Real.exp ((kappa - 1) * z / dEta)
  else K_eta * Real.exp (-z / dEta) *
    ((chiRho + 1 - Real.exp (-z)) / chiRho) ^ (chiRho * kappa / dEta)
@[simp] theorem compositeSensorSharp_apply (chiRho dEta kappa K_eta z : ℝ) :
    compositeSensorSharp chiRho dEta kappa K_eta z =
      if z < 0 then K_eta * Real.exp ((kappa - 1) * z / dEta)
      else K_eta * Real.exp (-z / dEta) *
        ((chiRho + 1 - Real.exp (-z)) / chiRho) ^ (chiRho * kappa / dEta) := by rfl
theorem compositeSensorSharp_def : compositeSensorSharp = fun chiRho dEta kappa K_eta z ↦
    if z < 0 then K_eta * Real.exp ((kappa - 1) * z / dEta)
    else K_eta * Real.exp (-z / dEta) *
      ((chiRho + 1 - Real.exp (-z)) / chiRho) ^ (chiRho * kappa / dEta) := by rfl

/-- On `z < 0` (for `0 < ε`, `0 < χ_ρ`), `compositeConsumerSharp` evaluates `ρ₀` at the `(S40)`
inner coordinate `u = z √((χ_ρ + 1) / χ_ρ) / ε`. -/
theorem compositeConsumerSharp_eq_inner_neg (ρ₀ : ℝ → ℝ) {eps chiRho z : ℝ} (heps : 0 < eps)
    (hchi : 0 < chiRho) (hz : z < 0) :
    compositeConsumerSharp ρ₀ eps chiRho z =
      ρ₀ (z * Real.sqrt ((chiRho + 1) / chiRho) / eps) := by
  rw [compositeConsumerSharp_apply, ite_eq_left hz]
  congr 1
  have hcp : 0 < chiRho + 1 := by linarith
  rw [innerWidthScale_apply, Real.sqrt_mul' _ (sq_nonneg eps), Real.sqrt_sq heps.le,
    Real.sqrt_div hchi.le, Real.sqrt_div hcp.le]
  field_simp [heps.ne', (Real.sqrt_pos.2 hchi).ne', (Real.sqrt_pos.2 hcp).ne']

/-- For `z ≥ 0`, `compositeConsumerSharp` matches `outerConsumer` with matched constants. -/
theorem compositeConsumerSharp_eq_outer (ρ₀ : ℝ → ℝ) {eps chiRho z : ℝ} (hchi : 0 < chiRho)
    (hz : 0 ≤ z) : compositeConsumerSharp ρ₀ eps chiRho z =
      outerConsumer eps chiRho (chiRho + 1)
        (Real.exp (-1) * chiRho ^ (-(chiRho / eps ^ 2))) z := by
  rw [compositeConsumerSharp_apply, ite_eq_right (not_lt.2 hz), outerConsumer_eq_shifted hchi hz,
    show -z / eps ^ 2 - 1 = -1 + -z / eps ^ 2 by ring, Real.exp_add, Real.rpow_neg hchi.le,
    ← Real.inv_rpow hchi.le, div_eq_mul_inv (chiRho + 1 - Real.exp (-z)) chiRho,
    Real.mul_rpow (matched_sub_exp_neg_pos hchi hz).le (inv_pos.2 hchi).le]; ring

/-- On `z < 0`, a differentiable solution `ρ₀` of `InnerLeadingODE ρ₀ Y₀` yields the inner
consumer ODE `ε̃ ρ' = -Y₀(z / ε̃) ρ` for `compositeConsumerSharp`. -/
theorem compositeConsumerSharp_ode_neg {ρ₀ Y₀ : ℝ → ℝ} (hdiff : Differentiable ℝ ρ₀)
    (hODE : InnerLeadingODE ρ₀ Y₀) {eps chiRho z : ℝ} (heps : eps ≠ 0) (hchi : 0 < chiRho)
    (hz : z < 0) :
    innerWidthScale chiRho (eps ^ 2) * deriv (compositeConsumerSharp ρ₀ eps chiRho) z =
      -Y₀ (z / innerWidthScale chiRho (eps ^ 2)) * compositeConsumerSharp ρ₀ eps chiRho z := by
  let scale := innerWidthScale chiRho (eps ^ 2)
  have hscale : 0 < scale := innerWidthScale_pos hchi (sq_pos_of_ne_zero heps)
  have heq : compositeConsumerSharp ρ₀ eps chiRho =ᶠ[𝓝 z] fun t ↦ ρ₀ (t / scale) :=
    Filter.Eventually.mono (isOpen_Iio.mem_nhds hz) fun _ (ht : _ < 0) ↦ by
      dsimp only; rw [compositeConsumerSharp_apply, ite_eq_left ht]
  have hd : HasDerivAt (fun t ↦ ρ₀ (t / scale)) (deriv ρ₀ (z / scale) * (1 / scale)) z :=
    (hdiff (z / scale)).hasDerivAt.comp z ((hasDerivAt_id' z).div_const scale)
  rw [heq.deriv_eq, hd.deriv, compositeConsumerSharp_apply, ite_eq_left hz]
  change scale * (deriv ρ₀ (z / scale) * (1 / scale)) = -Y₀ (z / scale) * ρ₀ (z / scale)
  rw [mul_left_comm, mul_one_div_cancel hscale.ne', mul_one,
    ((innerLeadingODE_iff ρ₀ Y₀).1 hODE (z / scale)).1]

/-- On `z < 0`, a differentiable solution `ρ₀` of `InnerScalarODE` yields the scalar inner
ODE `ε̃ ρ' = -√2 ρ √(ρ - 1 - ln ρ)` for `compositeConsumerSharp`. -/
theorem compositeConsumerSharp_scalar_ode_neg {ρ₀ : ℝ → ℝ} (hdiff : Differentiable ℝ ρ₀)
    (hODE : InnerScalarODE ρ₀) {eps chiRho z : ℝ} (heps : eps ≠ 0) (hchi : 0 < chiRho)
    (hz : z < 0) :
    innerWidthScale chiRho (eps ^ 2) * deriv (compositeConsumerSharp ρ₀ eps chiRho) z =
      -Real.sqrt 2 * compositeConsumerSharp ρ₀ eps chiRho z *
        Real.sqrt (compositeConsumerSharp ρ₀ eps chiRho z - 1 -
          Real.log (compositeConsumerSharp ρ₀ eps chiRho z)) := by
  let scale := innerWidthScale chiRho (eps ^ 2)
  have hscale : 0 < scale := innerWidthScale_pos hchi (sq_pos_of_ne_zero heps)
  have heq : compositeConsumerSharp ρ₀ eps chiRho =ᶠ[𝓝 z] fun t ↦ ρ₀ (t / scale) :=
    Filter.Eventually.mono (isOpen_Iio.mem_nhds hz) fun _ (ht : _ < 0) ↦ by
      dsimp only; rw [compositeConsumerSharp_apply, ite_eq_left ht]
  have hd : HasDerivAt (fun t ↦ ρ₀ (t / scale)) (deriv ρ₀ (z / scale) * (1 / scale)) z :=
    (hdiff (z / scale)).hasDerivAt.comp z ((hasDerivAt_id' z).div_const scale)
  rw [heq.deriv_eq, hd.deriv, compositeConsumerSharp_apply, ite_eq_left hz]
  change scale * (deriv ρ₀ (z / scale) * (1 / scale)) =
    -Real.sqrt 2 * ρ₀ (z / scale) * Real.sqrt (ρ₀ (z / scale) - 1 - Real.log (ρ₀ (z / scale)))
  rw [mul_left_comm, mul_one_div_cancel hscale.ne', mul_one,
    (innerScalarODE_iff ρ₀).1 hODE (z / scale)]

/-- On `z < 0`, `compositeConsumerSharp` satisfies `ε² ρ' = ρ (S_inner - 1)` with the
`(S40)` inner signal `S_inner = 1 - ε √((χ_ρ + 1) / χ_ρ) Y₀(z / ε̃)`. -/
theorem compositeConsumerSharp_tw_ode_neg {ρ₀ Y₀ : ℝ → ℝ} (hdiff : Differentiable ℝ ρ₀)
    (hODE : InnerLeadingODE ρ₀ Y₀) {eps chiRho z : ℝ} (heps : 0 < eps) (hchi : 0 < chiRho)
    (hz : z < 0) :
    let scaleY := eps * Real.sqrt ((chiRho + 1) / chiRho)
    let sInner := 1 - scaleY * Y₀ (z / innerWidthScale chiRho (eps ^ 2))
    eps ^ 2 * deriv (compositeConsumerSharp ρ₀ eps chiRho) z =
      compositeConsumerSharp ρ₀ eps chiRho z * (sInner - 1) := by
  intro scaleY sInner
  have hcp : 0 < chiRho + 1 := by linarith
  have hprod : innerWidthScale chiRho (eps ^ 2) * scaleY = eps ^ 2 := by
    dsimp only [scaleY]
    rw [innerWidthScale_apply, Real.sqrt_mul' _ (sq_nonneg eps), Real.sqrt_sq heps.le,
      Real.sqrt_div hchi.le, Real.sqrt_div hcp.le]
    field_simp [(Real.sqrt_pos.2 hchi).ne', (Real.sqrt_pos.2 hcp).ne']
  have hode := compositeConsumerSharp_ode_neg hdiff hODE heps.ne' hchi hz
  calc eps ^ 2 * deriv (compositeConsumerSharp ρ₀ eps chiRho) z
      = scaleY * (innerWidthScale chiRho (eps ^ 2) *
          deriv (compositeConsumerSharp ρ₀ eps chiRho) z) := by nth_rw 1 [← hprod]; ring
    _ = scaleY * (-Y₀ (z / innerWidthScale chiRho (eps ^ 2)) *
          compositeConsumerSharp ρ₀ eps chiRho z) := by rw [hode]
    _ = compositeConsumerSharp ρ₀ eps chiRho z * (sInner - 1) := by dsimp [sInner]; ring

/-- The composite consumer profile satisfies `ε² ρ' = ρ (S - 1)` on `(0, ∞)`. -/
theorem compositeConsumerSharp_ode_pos (ρ₀ : ℝ → ℝ) {eps chiRho z : ℝ} (heps : eps ≠ 0)
    (hchi : 0 < chiRho) (hz : 0 < z) :
    eps ^ 2 * deriv (compositeConsumerSharp ρ₀ eps chiRho) z =
      compositeConsumerSharp ρ₀ eps chiRho z * (compositeSignalSharp chiRho z - 1) := by
  have heq : compositeConsumerSharp ρ₀ eps chiRho =ᶠ[𝓝 z]
      outerConsumer eps chiRho (chiRho + 1) (Real.exp (-1) * chiRho ^ (-(chiRho / eps ^ 2))) :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds hz) fun _ ht ↦
      compositeConsumerSharp_eq_outer ρ₀ hchi ht.le
  rw [heq.deriv_eq, outerConsumer_ode heps (by linarith : 1 ≤ chiRho + 1) hz,
    compositeConsumerSharp_eq_outer ρ₀ hchi hz.le, compositeSignalSharp_apply,
    ite_eq_right (not_lt.2 hz.le)]

/-- The composite sensor profile satisfies `D_η η' = η (κ S - 1)` for `z < 0`. -/
theorem compositeSensorSharp_ode_neg {chiRho dEta kappa K_eta z : ℝ} (hdEta : dEta ≠ 0)
    (hz : z < 0) : dEta * deriv (compositeSensorSharp chiRho dEta kappa K_eta) z =
      compositeSensorSharp chiRho dEta kappa K_eta z *
        (kappa * compositeSignalSharp chiRho z - 1) := by
  have heq : compositeSensorSharp chiRho dEta kappa K_eta =ᶠ[𝓝 z]
      fun t ↦ K_eta * Real.exp ((kappa - 1) * t / dEta) :=
    Filter.Eventually.mono (isOpen_Iio.mem_nhds hz) fun _ (ht : _ < 0) ↦ by
      dsimp only; rw [compositeSensorSharp_apply, ite_eq_left ht]
  rw [heq.deriv_eq, ((((hasDerivAt_id' z).const_mul (kappa - 1)).div_const
      dEta).exp.const_mul K_eta).deriv, compositeSensorSharp_apply, ite_eq_left hz,
    compositeSignalSharp_apply, ite_eq_left hz]; field_simp [hdEta]

private lemma exp_rpow_ode {f q : ℝ → ℝ} {dEta c K_eta z q' : ℝ} (hdEta : dEta ≠ 0)
    (hf : f =ᶠ[𝓝 z] fun t ↦ K_eta * Real.exp (-t / dEta) * q t ^ c)
    (hq_pos : ∀ᶠ t in 𝓝 z, 0 < q t) (hq_d : HasDerivAt q q' z) :
    dEta * deriv f z = f z * (dEta * c * (q' / q z) - 1) := by
  have heq : f =ᶠ[𝓝 z] fun t ↦ K_eta * Real.exp (-t / dEta + c * Real.log (q t)) := by
    filter_upwards [hf, hq_pos] with t hft ht
    rw [hft, Real.rpow_def_of_pos ht, mul_assoc, ← Real.exp_add, mul_comm (Real.log (q t))]
  have hd := (((hasDerivAt_neg' z).div_const dEta).fun_add
    ((hq_d.log hq_pos.self_of_nhds.ne').const_mul c)).exp.const_mul K_eta
  rw [heq.deriv_eq, hd.deriv, heq.self_of_nhds]; field_simp [hdEta]; ring

/-- The composite sensor profile satisfies `D_η η' = η (κ S - 1)` for `0 < z`. -/
theorem compositeSensorSharp_ode_pos {chiRho dEta kappa K_eta z : ℝ} (hchi : 0 < chiRho)
    (hdEta : dEta ≠ 0) (hz : 0 < z) :
    dEta * deriv (compositeSensorSharp chiRho dEta kappa K_eta) z =
      compositeSensorSharp chiRho dEta kappa K_eta z *
        (kappa * compositeSignalSharp chiRho z - 1) := by
  have hf : compositeSensorSharp chiRho dEta kappa K_eta =ᶠ[𝓝 z] fun t ↦ K_eta *
      Real.exp (-t / dEta) * ((chiRho + 1 - Real.exp (-t)) / chiRho) ^ (chiRho * kappa / dEta) :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds hz) fun _ ht ↦ by
      dsimp only; rw [compositeSensorSharp_apply, ite_eq_right (not_lt.2 ht.le)]
  have hq_pos : ∀ᶠ t in 𝓝 z, 0 < (chiRho + 1 - Real.exp (-t)) / chiRho :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds hz) fun _ ht ↦
      div_pos (matched_sub_exp_neg_pos hchi ht.le) hchi
  rw [exp_rpow_ode hdEta hf hq_pos (((hasDerivAt_const z (chiRho + 1)).fun_sub
      (hasDerivAt_neg' z).exp).div_const chiRho), compositeSignalSharp_apply,
    ite_eq_right (not_lt.2 hz.le), outerSignal_apply]; congr 1; rw [Real.exp_neg]
  field_simp [hchi.ne', hdEta, (Real.exp_neg z ▸ (matched_sub_exp_neg_pos hchi hz.le).ne'),
    (ks_exp_sub_one_pos (by linarith : 1 ≤ chiRho + 1) hz).ne', (Real.exp_pos z).ne']; ring

/-! ### Sublimit C (`D_ρ ≪ χ_ρ ≪ 1`) -/

/-- Sublimit C signal profile `S(z) = (1 + z / χ_ρ)⁻¹`. -/
def signalSublimitC (chiRho z : ℝ) : ℝ := (1 + z / chiRho)⁻¹
@[simp] theorem signalSublimitC_apply (chiRho z : ℝ) :
    signalSublimitC chiRho z = (1 + z / chiRho)⁻¹ := by rfl
theorem signalSublimitC_def : signalSublimitC = fun chiRho z ↦ (1 + z / chiRho)⁻¹ := by rfl

/-- Sublimit C consumer profile `ρ(z) = exp(-z² / (2 ε² χ_ρ) - 1)`. -/
def consumerSublimitC (eps chiRho z : ℝ) : ℝ := Real.exp (-z ^ 2 / (2 * eps ^ 2 * chiRho) - 1)
@[simp] theorem consumerSublimitC_apply (eps chiRho z : ℝ) :
    consumerSublimitC eps chiRho z = Real.exp (-z ^ 2 / (2 * eps ^ 2 * chiRho) - 1) := by rfl
theorem consumerSublimitC_def :
  consumerSublimitC = fun eps chiRho z ↦ Real.exp (-z ^ 2 / (2 * eps ^ 2 * chiRho) - 1) := by rfl

/-- Sublimit C sensor profile `η(z) = K_η exp(-z / D_η) (1 + z / χ_ρ)^(χ_ρ κ / D_η)`. -/
def sensorSublimitC (chiRho dEta kappa K_eta z : ℝ) : ℝ :=
  K_eta * Real.exp (-z / dEta) * (1 + z / chiRho) ^ (chiRho * kappa / dEta)
@[simp] theorem sensorSublimitC_apply (chiRho dEta kappa K_eta z : ℝ) :
    sensorSublimitC chiRho dEta kappa K_eta z =
      K_eta * Real.exp (-z / dEta) * (1 + z / chiRho) ^ (chiRho * kappa / dEta) := by rfl
theorem sensorSublimitC_def : sensorSublimitC = fun chiRho dEta kappa K_eta z ↦
    K_eta * Real.exp (-z / dEta) * (1 + z / chiRho) ^ (chiRho * kappa / dEta) := by rfl

/-- Equivalent form `S_C(z) = χ_ρ / (χ_ρ + z)` for `χ_ρ ≠ 0`. -/
theorem signalSublimitC_eq_div {chiRho z : ℝ} (hchi : chiRho ≠ 0) :
    signalSublimitC chiRho z = chiRho / (chiRho + z) := by
  rw [signalSublimitC_apply, inv_eq_one_div]; field_simp [hchi]

/-- Sublimit C signal ODE `S' = -S² / χ_ρ` on `(0, ∞)`. -/
theorem signalSublimitC_ode_pos {chiRho z : ℝ} (hchi : 0 < chiRho) (hz : 0 < z) :
    deriv (signalSublimitC chiRho) z = -signalSublimitC chiRho z ^ 2 / chiRho := by
  have hbase_pos : 0 < 1 + z / chiRho := by positivity
  have hS_d : HasDerivAt (signalSublimitC chiRho) _ z := ((hasDerivAt_const z (1 : ℝ)).fun_add
    ((hasDerivAt_id' z).div_const chiRho)).fun_inv hbase_pos.ne'
  rw [hS_d.deriv, signalSublimitC_apply]; field_simp [hchi.ne', hbase_pos.ne']; ring

/-- Sublimit C consumer tangent ODE `ε² ρ' = ρ (-z / χ_ρ)` matching `S - 1 ≈ -z / χ_ρ`. -/
theorem consumerSublimitC_ode {eps chiRho : ℝ} (heps : eps ≠ 0) (hchi : chiRho ≠ 0) (z : ℝ) :
    eps ^ 2 * deriv (consumerSublimitC eps chiRho) z =
      consumerSublimitC eps chiRho z * (-z / chiRho) := by
  have hd : HasDerivAt (consumerSublimitC eps chiRho) _ z :=
    (((hasDerivAt_pow 2 z).fun_neg.div_const (2 * eps ^ 2 * chiRho)).sub_const 1).exp
  rw [hd.deriv, consumerSublimitC_apply]; field_simp [pow_ne_zero 2 heps, hchi]; ring

/-- Sublimit C sensor ODE `D_η η' = η (κ S_C - 1)` on `(0, ∞)`. -/
theorem sensorSublimitC_ode_pos {chiRho dEta kappa K_eta z : ℝ} (hchi : 0 < chiRho)
    (hdEta : dEta ≠ 0) (hz : 0 < z) :
    dEta * deriv (sensorSublimitC chiRho dEta kappa K_eta) z =
      sensorSublimitC chiRho dEta kappa K_eta z * (kappa * signalSublimitC chiRho z - 1) := by
  have hq_pos : ∀ᶠ t in 𝓝 z, 0 < 1 + t / chiRho :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds hz) fun t ht ↦ add_pos one_pos (div_pos ht hchi)
  rw [exp_rpow_ode hdEta (Filter.Eventually.of_forall fun t ↦ sensorSublimitC_apply _ _ _ _ t)
      hq_pos ((hasDerivAt_const z (1 : ℝ)).fun_add ((hasDerivAt_id' z).div_const chiRho)),
    signalSublimitC_apply]; congr 1; field_simp [hchi.ne', hdEta, hq_pos.self_of_nhds.ne']; ring

private lemma tendsto_exp_slope (a : ℝ) :
    Tendsto (fun t : ℝ ↦ (Real.exp (t * a) - 1) / t) (𝓝[>] 0) (𝓝 a) := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (t * a)) a 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const a).exp
  exact ((hasDerivAt_iff_tendsto_slope_zero.1 hd).mono_left nhdsGT_le_nhdsNE).congr'
    (Filter.Eventually.mono self_mem_nhdsWithin fun t _ ↦ by dsimp only; simp [div_eq_inv_mul])

/-- Rescaled Sublimit C signal convergence at `z = χ_ρ * u` as `χ_ρ → 0⁺`. -/
theorem tendsto_outerSignal_sublimitC {u : ℝ} (hu : 0 < u) :
    Tendsto (fun chiRho ↦ outerSignal chiRho (chiRho + 1) (chiRho * u))
      (𝓝[>] 0) (𝓝 ((1 + u)⁻¹)) := by
  have hinv : Tendsto (fun c : ℝ ↦ (1 + (c + 1) * ((Real.exp (c * u) - 1) / c))⁻¹)
      (𝓝[>] 0) (𝓝 ((1 + u)⁻¹)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (((tendsto_nhdsGT_zero_of_cont continuousAt_id rfl).add
        (tendsto_const_nhds (x := (1 : ℝ)))).mul (tendsto_exp_slope u))).inv₀
      (by dsimp; linarith)
  exact hinv.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun c hc ↦ by
    dsimp only; rw [outerSignal_apply]; field_simp [hc.ne']; ring)

/-- Rescaled Sublimit C convergence of `compositeSignalSharp` at `z = χ_ρ * u` as `χ_ρ → 0⁺`. -/
theorem tendsto_compositeSignalSharp_sublimitC {u : ℝ} (hu : 0 < u) :
    Tendsto (fun chiRho ↦ compositeSignalSharp chiRho (chiRho * u))
      (𝓝[>] 0) (𝓝 ((1 + u)⁻¹)) :=
  (tendsto_outerSignal_sublimitC hu).congr' <| Filter.Eventually.mono self_mem_nhdsWithin fun
    c hc ↦ by
      dsimp only; rw [compositeSignalSharp_apply, ite_eq_right (not_lt.2 (mul_pos hc hu).le)]

private lemma nonneg_on_Ici_of_hasDerivAt {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ x ≥ 0, HasDerivAt f (f' x) x) (hf' : ∀ x ≥ 0, 0 ≤ f' x) :
    ∀ x ≥ 0, 0 ≤ f x := fun x hx ↦ hf0 ▸ monotoneOn_of_deriv_nonneg (convex_Ici 0)
  (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt)
  (by rw [interior_Ici]; exact fun y hy ↦ (hd y hy.le).differentiableAt.differentiableWithinAt)
  (by rw [interior_Ici]; exact fun y hy ↦ (hd y hy.le).deriv ▸ hf' y hy.le) (by simp) hx hx

private lemma sublimitC_g_bounds {chiRho z : ℝ} (hchi : 0 < chiRho) (hz : 0 ≤ z) :
    -(chiRho + 1) / (2 * chiRho) * z ^ 2 ≤
        -z + chiRho * Real.log ((chiRho + 1 - Real.exp (-z)) / chiRho) ∧
      -z + chiRho * Real.log ((chiRho + 1 - Real.exp (-z)) / chiRho) ≤
        -(chiRho + 1) / (2 * chiRho) * z ^ 2 +
          (chiRho + 1) * (chiRho + 2) / (6 * chiRho ^ 2) * z ^ 3 := by
  let N : ℝ → ℝ := fun t ↦ t * (chiRho + 1 - Real.exp (-t)) - chiRho * (1 - Real.exp (-t))
  have hexp : ∀ t ≥ 0, Real.exp (-t) ≤ 1 := fun _ ht ↦ Real.exp_le_one_iff.2 (neg_nonpos.2 ht)
  have hN_d : ∀ t, HasDerivAt N ((chiRho + 1) * (1 - Real.exp (-t)) + t * Real.exp (-t)) t := by
    intro t; convert ((hasDerivAt_id' t).fun_mul ((hasDerivAt_const t (chiRho + 1)).fun_sub
      (hasDerivAt_neg' t).exp)).fun_sub (((hasDerivAt_const t (1 : ℝ)).fun_sub
        (hasDerivAt_neg' t).exp).const_mul chiRho) using 1; ring
  have hN_nn : ∀ t ≥ 0, 0 ≤ N t := nonneg_on_Ici_of_hasDerivAt (by simp [N]) (fun t _ ↦ hN_d t)
    fun t ht ↦ by have := hexp t ht; nlinarith [Real.exp_pos (-t)]
  have hN_up : ∀ t ≥ 0, N t ≤ (chiRho + 2) / 2 * t ^ 2 := fun t ht ↦ sub_nonneg.1 <|
    nonneg_on_Ici_of_hasDerivAt (by simp [N]) (fun s _ ↦ ((hasDerivAt_pow 2 s).const_mul
      ((chiRho + 2) / 2)).fun_sub (hN_d s)) (fun s hs ↦ by
      simp only [Nat.cast_ofNat]; have := hexp s hs; nlinarith [Real.add_one_le_exp (-s)]) t ht
  let L : ℝ → ℝ := fun t ↦ -t + chiRho * Real.log ((chiRho + 1 - Real.exp (-t)) / chiRho) +
    (chiRho + 1) / (2 * chiRho) * t ^ 2
  have hL0 : L 0 = 0 := by simp [L, add_sub_cancel_right, hchi.ne']
  have hL_d : ∀ t ≥ 0, HasDerivAt L
      ((chiRho + 1) * N t / (chiRho * (chiRho + 1 - Real.exp (-t)))) t := fun t ht ↦ by
    have hden := matched_sub_exp_neg_pos hchi ht
    convert ((hasDerivAt_neg' t).fun_add (((((hasDerivAt_const t (chiRho + 1)).fun_sub
      (hasDerivAt_neg' t).exp).div_const chiRho).log (div_pos hden hchi).ne').const_mul
      chiRho)).fun_add ((hasDerivAt_pow 2 t).const_mul ((chiRho + 1) / (2 * chiRho))) using 1
    dsimp only [N]; field_simp [hchi.ne', hden.ne']; ring
  have hL_nn : 0 ≤ L z := nonneg_on_Ici_of_hasDerivAt hL0 hL_d (fun t ht ↦ div_nonneg
    (mul_nonneg (by linarith) (hN_nn t ht)) (mul_pos hchi (matched_sub_exp_neg_pos hchi ht)).le)
    z hz
  have hU_nn : 0 ≤ (chiRho + 1) * (chiRho + 2) / (6 * chiRho ^ 2) * z ^ 3 - L z :=
    nonneg_on_Ici_of_hasDerivAt (by simp [hL0]) (fun t ht ↦ ((hasDerivAt_pow 3 t).const_mul
      ((chiRho + 1) * (chiRho + 2) / (6 * chiRho ^ 2))).fun_sub (hL_d t ht))
      (fun t ht ↦ sub_nonneg.2 <| (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
        (hN_up t ht) (by linarith)) (sq_pos_of_pos hchi) (by nlinarith [hexp t ht])).trans_eq
        (by norm_num; ring)) z hz
  dsimp only [L] at hL_nn hU_nn; simp_rw [neg_div, neg_mul]; exact ⟨by linarith, by linarith⟩

private lemma tendsto_compositeConsumerSharp_sublimitC_filter {α : Type*} {l : Filter α}
    (ρ₀ : ℝ → ℝ) {eps chiRho : α → ℝ} {C Z : ℝ} (heps_pos : ∀ᶠ a in l, 0 < eps a)
    (hchi_pos : ∀ᶠ a in l, 0 < chiRho a) (hchi_lim : Tendsto chiRho l (𝓝 C))
    (hratio_zero : Tendsto (fun a ↦ eps a / Real.sqrt (chiRho a)) l (𝓝 0)) (hZ : 0 ≤ Z) :
    Tendsto (fun a ↦ compositeConsumerSharp ρ₀ (eps a) (chiRho a)
        (eps a * Real.sqrt (chiRho a) * Z)) l
      (𝓝 (Real.exp (-Z ^ 2 * (C + 1) / 2 - 1))) := by
  let L : ℝ := -Z ^ 2 * (C + 1) / 2 - 1; let z a := eps a * Real.sqrt (chiRho a) * Z
  let lo a := -Z ^ 2 * (chiRho a + 1) / 2 - 1
  let err a := eps a / Real.sqrt (chiRho a) * Z ^ 3 * ((chiRho a + 1) * (chiRho a + 2) / 6)
  have hlow : Tendsto lo l (𝓝 L) := by
    simpa [lo, L] using (((tendsto_const_nhds (x := -Z ^ 2)).mul
      (hchi_lim.add tendsto_const_nhds)).div_const 2).sub tendsto_const_nhds
  have herr : Tendsto err l (𝓝 0) := by
    simpa [err] using (hratio_zero.mul tendsto_const_nhds).mul
      (((hchi_lim.add tendsto_const_nhds).mul (hchi_lim.add tendsto_const_nhds)).div_const 6)
  have hbounds : ∀ᶠ a in l,
      Real.exp (lo a) ≤ compositeConsumerSharp ρ₀ (eps a) (chiRho a) (z a) ∧
        compositeConsumerSharp ρ₀ (eps a) (chiRho a) (z a) ≤ Real.exp (lo a + err a) := by
    filter_upwards [heps_pos, hchi_pos] with a heps hchi
    have hz_nn : 0 ≤ z a := mul_nonneg (mul_nonneg heps.le (Real.sqrt_nonneg _)) hZ
    have hb := sublimitC_g_bounds hchi hz_nn
    have hsq : Real.sqrt (chiRho a) ^ 2 = chiRho a := Real.sq_sqrt hchi.le
    have hz2 : -(chiRho a + 1) / (2 * chiRho a) * z a ^ 2 / eps a ^ 2 = lo a + 1 := by
      dsimp only [z, lo]; rw [mul_pow, mul_pow, hsq]; field_simp [heps.ne', hchi.ne']; ring
    have hz3 : (chiRho a + 1) * (chiRho a + 2) / (6 * chiRho a ^ 2) * z a ^ 3 / eps a ^ 2 =
        err a := by
      dsimp only [z, err]; rw [mul_pow, mul_pow]
      field_simp [heps.ne', hchi.ne', (Real.sqrt_pos.2 hchi).ne']
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
    rw [show compositeConsumerSharp ρ₀ (eps a) (chiRho a) (z a) = Real.exp ((-z a + chiRho a *
        Real.log ((chiRho a + 1 - Real.exp (-z a)) / chiRho a)) / eps a ^ 2 - 1) by
      dsimp only [z]; rw [compositeConsumerSharp_apply, ite_eq_right (not_lt.2 hz_nn),
        Real.rpow_def_of_pos (div_pos (matched_sub_exp_neg_pos hchi hz_nn) hchi), ← Real.exp_add]
      congr 1; field_simp [heps.ne']; ring]
    exact ⟨Real.exp_le_exp.2 (by linarith [div_le_div_of_nonneg_right hb.1 (sq_nonneg (eps a)),
      hz2]), Real.exp_le_exp.2 (by linarith [(div_le_div_of_nonneg_right hb.2
        (sq_nonneg (eps a))).trans_eq (by rw [add_div, hz2, hz3])])⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ((Real.continuous_exp.tendsto L).comp hlow)
    ((Real.continuous_exp.tendsto L).comp (by simpa using hlow.add herr))
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

/-- Inner-scale convergence of `compositeConsumerSharp` as `ε → 0⁺` for fixed `χ_ρ > 0`. -/
theorem tendsto_compositeConsumerSharp_eps_zero (ρ₀ : ℝ → ℝ) {chiRho Z : ℝ} (hchi : 0 < chiRho)
    (hZ : 0 ≤ Z) :
    Tendsto (fun eps ↦ compositeConsumerSharp ρ₀ eps chiRho (eps * Real.sqrt chiRho * Z))
      (𝓝[>] 0) (𝓝 (Real.exp (-Z ^ 2 * (chiRho + 1) / 2 - 1))) :=
  tendsto_compositeConsumerSharp_sublimitC_filter ρ₀ self_mem_nhdsWithin
    (Filter.Eventually.of_forall fun _ ↦ hchi) tendsto_const_nhds
    (tendsto_nhdsGT_zero_of_cont (by fun_prop) (zero_div _)) hZ

/-- Inner-scale convergence of the matched `outerConsumer` as `ε → 0⁺` for fixed `χ_ρ > 0`. -/
theorem tendsto_outerConsumer_sublimitC_eps_zero {chiRho Z : ℝ} (hchi : 0 < chiRho) (hZ : 0 ≤ Z) :
    Tendsto (fun eps ↦ outerConsumer eps chiRho (chiRho + 1)
        (Real.exp (-1) * chiRho ^ (-(chiRho / eps ^ 2))) (eps * Real.sqrt chiRho * Z))
      (𝓝[>] 0) (𝓝 (Real.exp (-Z ^ 2 * (chiRho + 1) / 2 - 1))) :=
  (tendsto_compositeConsumerSharp_eps_zero (fun _ ↦ 0) hchi hZ).congr' <|
    Filter.Eventually.mono self_mem_nhdsWithin fun _ heps ↦ compositeConsumerSharp_eq_outer
      (fun _ ↦ 0) hchi (mul_nonneg (mul_nonneg heps.le (Real.sqrt_nonneg chiRho)) hZ)

/-- Iterated Sublimit C limit: sending `χ_ρ → 0⁺` after `ε → 0⁺` recovers `exp(-Z² / 2 - 1)`. -/
theorem tendsto_sublimitC_iterated_chiRho (Z : ℝ) :
    Tendsto (fun chiRho ↦ Real.exp (-Z ^ 2 * (chiRho + 1) / 2 - 1)) (𝓝[>] 0)
      (𝓝 (Real.exp (-Z ^ 2 / 2 - 1))) :=
  tendsto_nhdsGT_zero_of_cont (by fun_prop) (by congr 1; ring)

/-- Joint Sublimit C consumer convergence along any filter with `χ_ρ → 0⁺` and `ε / √χ_ρ → 0`. -/
theorem tendsto_compositeConsumerSharp_sublimitC_joint {α : Type*} {l : Filter α}
    (ρ₀ : ℝ → ℝ) {eps chiRho : α → ℝ} (heps_pos : ∀ᶠ a in l, 0 < eps a)
    (hchi_pos : ∀ᶠ a in l, 0 < chiRho a) (hchi_zero : Tendsto chiRho l (𝓝 0))
    (hratio_zero : Tendsto (fun a ↦ eps a / Real.sqrt (chiRho a)) l (𝓝 0)) {Z : ℝ} (hZ : 0 ≤ Z) :
    Tendsto (fun a ↦ compositeConsumerSharp ρ₀ (eps a) (chiRho a)
        (eps a * Real.sqrt (chiRho a) * Z)) l (𝓝 (Real.exp (-Z ^ 2 / 2 - 1))) := by
  simpa using tendsto_compositeConsumerSharp_sublimitC_filter ρ₀ heps_pos hchi_pos hchi_zero
    hratio_zero hZ

/-- Sublimit C sensor convergence in rescaled coordinates `z = χ_ρ u`, `D_η = χ_ρ D̄_η`. -/
theorem tendsto_compositeSensorSharp_sublimitC {dEtaBar kappa K_eta u : ℝ} (hd : 0 < dEtaBar)
    (hu : 0 ≤ u) :
    Tendsto (fun chiRho ↦ compositeSensorSharp chiRho (chiRho * dEtaBar) kappa K_eta (chiRho * u))
      (𝓝[>] 0) (𝓝 (K_eta * Real.exp (-u / dEtaBar) * (1 + u) ^ (kappa / dEtaBar))) := by
  have h1 : Tendsto (fun c : ℝ ↦ (1 - Real.exp (-(c * u))) / c) (𝓝[>] 0) (𝓝 u) :=
    (neg_neg u ▸ (tendsto_exp_slope (-u)).neg).congr fun c ↦ by rw [mul_neg]; ring
  have hpow := (Real.continuousAt_rpow_const (1 + u) (kappa / dEtaBar)
    (Or.inl (by linarith : 0 < 1 + u).ne')).tendsto.comp (tendsto_const_nhds.add h1)
  refine ((tendsto_const_nhds (x := K_eta * Real.exp (-u / dEtaBar))).mul hpow).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  rw [Function.comp_apply, compositeSensorSharp_apply,
    ite_eq_right (not_lt.2 (mul_nonneg hc.le hu))]
  congr 1; · congr 2; field_simp [hc.ne', hd.ne']
  · congr 1 <;> [ (field_simp [hc.ne']; ring) ; field_simp [hc.ne', hd.ne'] ]

/-- On `z < 0`, `compositeConsumerSharp` at `z = ε √χ_ρ Z` (`Z < 0`) equals `ρ₀ (Z √(χ_ρ + 1))`
and converges to it as `ε → 0⁺` for fixed `χ_ρ > 0`. -/
theorem tendsto_compositeConsumerSharp_eps_zero_neg (ρ₀ : ℝ → ℝ) {chiRho Z : ℝ}
    (hchi : 0 < chiRho) (hZ : Z < 0) :
    Tendsto (fun eps ↦ compositeConsumerSharp ρ₀ eps chiRho (eps * Real.sqrt chiRho * Z))
      (𝓝[>] 0) (𝓝 (ρ₀ (Z * Real.sqrt (chiRho + 1)))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
  have hz : eps * Real.sqrt chiRho * Z < 0 :=
    mul_neg_of_pos_of_neg (mul_pos heps (Real.sqrt_pos.2 hchi)) hZ
  rw [compositeConsumerSharp_eq_inner_neg ρ₀ heps hchi hz]
  congr 1
  rw [Real.sqrt_div (by positivity : 0 ≤ chiRho + 1)]
  field_simp [heps.ne', (Real.sqrt_pos.2 hchi).ne']

/-- Joint Sublimit C consumer convergence on `z < 0`: along any filter with `ε > 0`,
`χ_ρ → 0⁺`, and `z = ε √χ_ρ Z` (`Z < 0`), `compositeConsumerSharp` converges to `ρ₀(z / ε̃)`
(`apssamp.tex:749`). -/
theorem tendsto_compositeConsumerSharp_sublimitC_joint_neg {α : Type*} {l : Filter α}
    {ρ₀ : ℝ → ℝ} {eps chiRho : α → ℝ} (heps_pos : ∀ᶠ a in l, 0 < eps a)
    (hchi_pos : ∀ᶠ a in l, 0 < chiRho a) (hchi_zero : Tendsto chiRho l (𝓝 0))
    {Z : ℝ} (hZ : Z < 0) (hcont : ContinuousAt ρ₀ Z) :
    Tendsto (fun a ↦ compositeConsumerSharp ρ₀ (eps a) (chiRho a)
        (eps a * Real.sqrt (chiRho a) * Z)) l (𝓝 (ρ₀ Z)) := by
  have harg : Tendsto (fun a ↦ Z * Real.sqrt (chiRho a + 1)) l (𝓝 Z) := by
    have h1 : Tendsto (fun a ↦ chiRho a + 1) l (𝓝 1) := by
      simpa using hchi_zero.add (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using (tendsto_const_nhds (x := Z)).mul ((Real.continuous_sqrt.tendsto 1).comp h1)
  refine (hcont.tendsto.comp harg).congr' ?_
  filter_upwards [heps_pos, hchi_pos] with a heps hchi
  have hz : eps a * Real.sqrt (chiRho a) * Z < 0 :=
    mul_neg_of_pos_of_neg (mul_pos heps (Real.sqrt_pos.2 hchi)) hZ
  dsimp only [Function.comp_def]
  rw [compositeConsumerSharp_eq_inner_neg ρ₀ heps hchi hz]
  congr 1
  rw [Real.sqrt_div (by positivity : 0 ≤ chiRho a + 1)]
  field_simp [heps.ne', (Real.sqrt_pos.2 hchi).ne']

/-- Fixed-`z < 0` outer far-back limit of `compositeConsumerSharp` as `ε → 0⁺` (`ρ₀ → 1` at
`-∞`). -/
theorem tendsto_compositeConsumerSharp_farBack_eps_zero {ρ₀ : ℝ → ℝ}
    (hbot : Tendsto ρ₀ atBot (𝓝 1)) {chiRho z : ℝ} (hchi : 0 < chiRho) (hz : z < 0) :
    Tendsto (fun eps ↦ compositeConsumerSharp ρ₀ eps chiRho z) (𝓝[>] 0) (𝓝 1) := by
  have hscale : Tendsto (fun eps ↦ innerWidthScale chiRho (eps ^ 2)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.mono self_mem_nhdsWithin
      fun _ (heps : 0 < _) ↦ innerWidthScale_pos hchi (sq_pos_of_ne_zero heps.ne')⟩
    have hcont : ContinuousAt (fun eps : ℝ ↦ innerWidthScale chiRho (eps ^ 2)) 0 := by
      simp_rw [innerWidthScale_apply]
      exact Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.mul (continuousAt_id.pow 2))
    exact tendsto_nhdsGT_zero_of_cont hcont (by simp [innerWidthScale_apply])
  have hinv : Tendsto (fun eps ↦ (innerWidthScale chiRho (eps ^ 2))⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hscale
  have harg : Tendsto (fun eps ↦ z / innerWidthScale chiRho (eps ^ 2)) (𝓝[>] 0) atBot := by
    simpa [div_eq_mul_inv] using (tendsto_neg_atBot_iff.2 (hinv.const_mul_atTop (neg_pos.2 hz)))
  exact (hbot.comp harg).congr fun eps ↦ by
    dsimp only [Function.comp_def]
    rw [compositeConsumerSharp_apply, ite_eq_left hz]

/-- On `u < 0`, rescaled Sublimit C `compositeSensorSharp` equals the exact exponential
`K_η exp((κ - 1) u / D̄_η)` for all `χ_ρ > 0`. -/
theorem compositeSensorSharp_sublimitC_neg {chiRho dEtaBar kappa K_eta u : ℝ} (hchi : 0 < chiRho)
    (hu : u < 0) :
    compositeSensorSharp chiRho (chiRho * dEtaBar) kappa K_eta (chiRho * u) =
      K_eta * Real.exp ((kappa - 1) * u / dEtaBar) := by
  rw [compositeSensorSharp_apply, ite_eq_left (mul_neg_of_pos_of_neg hchi hu)]
  congr 2
  field_simp [hchi.ne']

/-- Strict global maximum of `sensorSublimitC` on `(-χ_ρ, ∞)` at `z = (κ - 1) χ_ρ` for `1 < κ`. -/
theorem sensorSublimitC_strictMax {chiRho dEta kappa K_eta z : ℝ} (hchi : 0 < chiRho)
    (hdEta : 0 < dEta) (hkappa : 1 < kappa) (hK : 0 < K_eta) (hz : -chiRho < z)
    (hne : z ≠ (kappa - 1) * chiRho) :
    sensorSublimitC chiRho dEta kappa K_eta z <
      sensorSublimitC chiRho dEta kappa K_eta ((kappa - 1) * chiRho) := by
  let z0 : ℝ := (kappa - 1) * chiRho; have hk_ne : kappa ≠ 0 := by linarith
  have hbase_z : 0 < 1 + z / chiRho := by nlinarith [div_mul_cancel₀ z hchi.ne']
  have h0 : 1 + z0 / chiRho = kappa := by dsimp only [z0]; field_simp [hchi.ne']; ring
  have hratio_ne : (1 + z / chiRho) / kappa ≠ 1 := fun heq ↦ hne (by
    have := (div_eq_one_iff_eq hk_ne).1 heq; field_simp [hchi.ne'] at this; linarith)
  have hlog := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos
    (div_pos hbase_z (by linarith)) hratio_ne) (by positivity : 0 < chiRho * kappa / dEta)
  rw [Real.log_div hbase_z.ne' hk_ne, mul_sub, mul_comm _ (Real.log _),
    mul_comm _ (Real.log kappa)] at hlog
  have hdiff : chiRho * kappa / dEta * ((1 + z / chiRho) / kappa - 1) =
      -z0 / dEta - -z / dEta := by dsimp only [z0]; field_simp [hchi.ne', hdEta.ne', hk_ne]; ring
  rw [sensorSublimitC_apply, sensorSublimitC_apply, Real.rpow_def_of_pos hbase_z,
    Real.rpow_def_of_pos (by linarith : 0 < 1 + z0 / chiRho), mul_assoc, mul_assoc,
    ← Real.exp_add, ← Real.exp_add]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by rw [h0]; linarith)) hK

/-- Maximum of `sensorSublimitC` on `[0, ∞)` is attained at `z = (κ - 1) χ_ρ` for `1 < κ`. -/
theorem sensorSublimitC_isMaxOn {chiRho dEta kappa K_eta : ℝ} (hchi : 0 < chiRho)
    (hdEta : 0 < dEta) (hkappa : 1 < kappa) (hK : 0 < K_eta) :
    IsMaxOn (sensorSublimitC chiRho dEta kappa K_eta) (Ici 0) ((kappa - 1) * chiRho) :=
  fun z hz ↦ if h : z = (kappa - 1) * chiRho then h ▸ le_rfl else
    (sensorSublimitC_strictMax hchi hdEta hkappa hK (by linarith [mem_Ici.1 hz]) h).le

/-! ### Sublimit D (`χ_ρ ≫ 1, D_ρ ≪ 1`) -/

/-- Sublimit D signal profile `S(z) = exp(-z)`. -/
def signalSublimitD (z : ℝ) : ℝ := Real.exp (-z)
@[simp] theorem signalSublimitD_apply (z : ℝ) : signalSublimitD z = Real.exp (-z) := by rfl
theorem signalSublimitD_def : signalSublimitD = fun z ↦ Real.exp (-z) := by rfl

/-- Sublimit D consumer profile `ρ(z) = exp(-(z - 1 + exp(-z)) / ε² - 1)`. -/
def consumerSublimitD (eps z : ℝ) : ℝ := Real.exp (-(z - 1 + Real.exp (-z)) / eps ^ 2 - 1)
@[simp] theorem consumerSublimitD_apply (eps z : ℝ) :
    consumerSublimitD eps z = Real.exp (-(z - 1 + Real.exp (-z)) / eps ^ 2 - 1) := by rfl
theorem consumerSublimitD_def :
    consumerSublimitD = fun eps z ↦ Real.exp (-(z - 1 + Real.exp (-z)) / eps ^ 2 - 1) := by rfl

/-- Sublimit D sensor profile `η(z) = K_η exp(-(z - κ (1 - exp(-z))) / D_η)`. -/
def sensorSublimitD (dEta kappa K_eta z : ℝ) : ℝ :=
  K_eta * Real.exp (-(z - kappa * (1 - Real.exp (-z))) / dEta)
@[simp] theorem sensorSublimitD_apply (dEta kappa K_eta z : ℝ) :
    sensorSublimitD dEta kappa K_eta z =
      K_eta * Real.exp (-(z - kappa * (1 - Real.exp (-z))) / dEta) := by rfl
theorem sensorSublimitD_def : sensorSublimitD = fun dEta kappa K_eta z ↦
    K_eta * Real.exp (-(z - kappa * (1 - Real.exp (-z))) / dEta) := by rfl

/-- Sublimit D signal ODE `S' = -S`. -/
theorem signalSublimitD_ode (z : ℝ) : deriv signalSublimitD z = -signalSublimitD z := by
  have hd : HasDerivAt signalSublimitD _ z := (hasDerivAt_neg' z).exp
  rw [hd.deriv, signalSublimitD_apply, mul_neg_one]

/-- Sublimit D consumer ODE `ε² ρ' = ρ (S_D - 1)`. -/
theorem consumerSublimitD_ode {eps : ℝ} (heps : eps ≠ 0) (z : ℝ) :
    eps ^ 2 * deriv (consumerSublimitD eps) z =
      consumerSublimitD eps z * (signalSublimitD z - 1) := by
  have hd : HasDerivAt (consumerSublimitD eps) _ z := ((((((hasDerivAt_id' z).sub_const 1).fun_add
    (hasDerivAt_neg' z).exp).fun_neg).div_const (eps ^ 2)).sub_const 1).exp
  rw [hd.deriv, consumerSublimitD_apply, signalSublimitD_apply]
  field_simp [pow_ne_zero 2 heps]; ring

/-- Sublimit D sensor ODE `D_η η' = η (κ S_D - 1)`. -/
theorem sensorSublimitD_ode {dEta : ℝ} (hdEta : dEta ≠ 0) (kappa K_eta z : ℝ) :
    dEta * deriv (sensorSublimitD dEta kappa K_eta) z =
      sensorSublimitD dEta kappa K_eta z * (kappa * signalSublimitD z - 1) := by
  have hd : HasDerivAt (sensorSublimitD dEta kappa K_eta) _ z := ((((hasDerivAt_id' z).fun_sub
    (((hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_neg' z).exp).const_mul
      kappa)).fun_neg).div_const dEta).exp.const_mul K_eta
  rw [hd.deriv, sensorSublimitD_apply, signalSublimitD_apply]; field_simp [hdEta]; ring

private lemma tendsto_rpow_matched_atTop_chiRho {z : ℝ} (hz : 0 ≤ z) (c : ℝ) :
    Tendsto (fun chiRho : ℝ ↦ ((chiRho + 1 - Real.exp (-z)) / chiRho) ^ (chiRho * c))
      atTop (𝓝 (Real.exp (c * (1 - Real.exp (-z))))) := by
  let a : ℝ := 1 - Real.exp (-z)
  have hd : HasDerivAt (fun h : ℝ ↦ Real.log (1 + a * h)) a 0 := by
    simpa using ((hasDerivAt_const 0 (1 : ℝ)).fun_add ((hasDerivAt_id' 0).const_mul a)).log
      (by norm_num)
  have hlog : Tendsto (fun x : ℝ ↦ x * Real.log (1 + a / x)) atTop (𝓝 a) :=
    (((hasDerivAt_iff_tendsto_slope_zero.1 hd).mono_left nhdsGT_le_nhdsNE).comp
      (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))).congr' (Filter.Eventually.mono
      (eventually_gt_atTop (0 : ℝ)) fun x _ ↦ by dsimp only; simp [div_eq_inv_mul, mul_comm a])
  refine ((Real.continuous_exp.tendsto (c * a)).comp (tendsto_const_nhds.mul hlog)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Function.comp_apply, Real.rpow_def_of_pos (div_pos (matched_sub_exp_neg_pos hx hz) hx),
    show (x + 1 - Real.exp (-z)) / x = 1 + a / x by dsimp only [a]; field_simp [hx.ne']; ring]
  congr 1; ring

/-- Large-`χ_ρ` convergence of `outerSignal` to `signalSublimitD z`. -/
theorem tendsto_outerSignal_atTop_chiRho (z : ℝ) :
    Tendsto (fun chiRho ↦ outerSignal chiRho (chiRho + 1) z) atTop (𝓝 (signalSublimitD z)) := by
  have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhdsGT_zero.mono_right nhdsWithin_le_nhds
  have hlim : Tendsto (fun x : ℝ ↦ ((1 + x⁻¹) * Real.exp z - x⁻¹)⁻¹)
      atTop (𝓝 (signalSublimitD z)) := by
    simpa [signalSublimitD_apply, Real.exp_neg] using
      ((((tendsto_const_nhds (x := (1 : ℝ))).add hinv).mul
        (tendsto_const_nhds (x := Real.exp z))).sub hinv).inv₀ (by simp)
  exact hlim.congr' (Filter.Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun c hc ↦ by
    dsimp only; rw [outerSignal_apply, inv_eq_one_div]; field_simp [hc.ne'])

/-- Large-`χ_ρ` convergence of `compositeSignalSharp` to `signalSublimitD z` for `0 ≤ z`. -/
theorem tendsto_compositeSignalSharp_atTop_chiRho {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun chiRho ↦ compositeSignalSharp chiRho z) atTop (𝓝 (signalSublimitD z)) :=
  (tendsto_outerSignal_atTop_chiRho z).congr fun _ ↦ by
    rw [compositeSignalSharp_apply, ite_eq_right (not_lt.2 hz)]

/-- Large-`χ_ρ` convergence of `compositeConsumerSharp` to `consumerSublimitD` for `0 ≤ z`. -/
theorem tendsto_compositeConsumerSharp_atTop_chiRho (ρ₀ : ℝ → ℝ) (eps : ℝ) {z : ℝ}
    (hz : 0 ≤ z) : Tendsto (fun chiRho ↦ compositeConsumerSharp ρ₀ eps chiRho z) atTop
      (𝓝 (consumerSublimitD eps z)) := by
  have hlim : Tendsto (fun chiRho ↦ compositeConsumerSharp ρ₀ eps chiRho z) atTop
      (𝓝 (Real.exp (-z / eps ^ 2 - 1) * Real.exp (1 / eps ^ 2 * (1 - Real.exp (-z))))) :=
    ((tendsto_const_nhds (x := Real.exp (-z / eps ^ 2 - 1))).mul
      (tendsto_rpow_matched_atTop_chiRho hz (1 / eps ^ 2))).congr fun _ ↦ by
        rw [compositeConsumerSharp_apply, ite_eq_right (not_lt.2 hz)]; congr 2; ring
  convert hlim using 2; rw [← Real.exp_add, consumerSublimitD_apply]; congr 1; ring

/-- Large-`χ_ρ` convergence of `compositeSensorSharp` to `sensorSublimitD` for `0 ≤ z`. -/
theorem tendsto_compositeSensorSharp_atTop_chiRho (dEta kappa K_eta : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun chiRho ↦ compositeSensorSharp chiRho dEta kappa K_eta z) atTop
      (𝓝 (sensorSublimitD dEta kappa K_eta z)) := by
  have hlim : Tendsto (fun chiRho ↦ compositeSensorSharp chiRho dEta kappa K_eta z) atTop
      (𝓝 (K_eta * Real.exp (-z / dEta) * Real.exp (kappa / dEta * (1 - Real.exp (-z))))) :=
    ((tendsto_const_nhds (x := K_eta * Real.exp (-z / dEta))).mul
      (tendsto_rpow_matched_atTop_chiRho hz (kappa / dEta))).congr fun _ ↦ by
        rw [compositeSensorSharp_apply, ite_eq_right (not_lt.2 hz)]; congr 2; ring
  convert hlim using 2; rw [mul_assoc, ← Real.exp_add, sensorSublimitD_apply]; congr 2; ring

/-- Boundary-layer width limit in Sublimit D: `innerWidthScale χ_ρ D_ρ → √D_ρ` as `χ_ρ → ∞`. -/
theorem tendsto_innerWidthScale_atTop_chiRho (dRho : ℝ) :
    Tendsto (fun chiRho ↦ innerWidthScale chiRho dRho) atTop (𝓝 (Real.sqrt dRho)) := by
  have hinv := (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ)).mono_right nhdsWithin_le_nhds
  have hsqrt : Tendsto (fun x : ℝ ↦ Real.sqrt ((1 + x⁻¹)⁻¹ * dRho)) atTop
      (𝓝 (Real.sqrt dRho)) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto ((1 + 0)⁻¹ * dRho)).comp
      ((((tendsto_const_nhds (x := (1 : ℝ))).add hinv).inv₀ (by norm_num)).mul tendsto_const_nhds)
  exact hsqrt.congr' (Filter.Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun c hc ↦ by
    dsimp only; rw [innerWidthScale_apply]; congr 1; field_simp [hc.ne'])

/-- On `z < 0`, `compositeSignalSharp` is identically `1` and converges to `1` as `χ_ρ → ∞`. -/
theorem tendsto_compositeSignalSharp_atTop_chiRho_neg {z : ℝ} (hz : z < 0) :
    Tendsto (fun chiRho ↦ compositeSignalSharp chiRho z) atTop (𝓝 1) :=
  tendsto_const_nhds.congr fun chiRho ↦ by
    rw [compositeSignalSharp_apply, ite_eq_left hz]

/-- Large-`χ_ρ` convergence of `compositeConsumerSharp` to `ρ₀ (z / ε)` for `z < 0` and
`0 < ε` (`apssamp.tex:780`). -/
theorem tendsto_compositeConsumerSharp_atTop_chiRho_neg {ρ₀ : ℝ → ℝ} {eps z : ℝ}
    (heps : 0 < eps) (hz : z < 0) (hcont : ContinuousAt ρ₀ (z / eps)) :
    Tendsto (fun chiRho ↦ compositeConsumerSharp ρ₀ eps chiRho z) atTop (𝓝 (ρ₀ (z / eps))) := by
  have hscale : Tendsto (fun chiRho ↦ innerWidthScale chiRho (eps ^ 2)) atTop (𝓝 eps) :=
    (tendsto_innerWidthScale_atTop_chiRho (eps ^ 2)).trans_eq (congrArg 𝓝 (Real.sqrt_sq heps.le))
  have harg : Tendsto (fun chiRho ↦ z / innerWidthScale chiRho (eps ^ 2)) atTop (𝓝 (z / eps)) :=
    tendsto_const_nhds.div hscale heps.ne'
  exact (hcont.tendsto.comp harg).congr fun chiRho ↦ by
    dsimp only [Function.comp_def]
    rw [compositeConsumerSharp_apply, ite_eq_left hz]

/-- On `z < 0`, `compositeSensorSharp` equals `K_η exp((κ - 1) z / D_η)` and converges to it
as `χ_ρ → ∞`. -/
theorem tendsto_compositeSensorSharp_atTop_chiRho_neg (dEta kappa K_eta : ℝ) {z : ℝ} (hz : z < 0) :
    Tendsto (fun chiRho ↦ compositeSensorSharp chiRho dEta kappa K_eta z) atTop
      (𝓝 (K_eta * Real.exp ((kappa - 1) * z / dEta))) :=
  tendsto_const_nhds.congr fun chiRho ↦ by
    rw [compositeSensorSharp_apply, ite_eq_left hz]

/-- Strict global maximum of `sensorSublimitD` on `ℝ` at `z = ln κ` for `1 < κ`. -/
theorem sensorSublimitD_strictMax {dEta kappa K_eta z : ℝ} (hdEta : 0 < dEta) (hkappa : 1 < kappa)
    (hK : 0 < K_eta) (hne : z ≠ Real.log kappa) :
    sensorSublimitD dEta kappa K_eta z < sensorSublimitD dEta kappa K_eta (Real.log kappa) := by
  have hk : 0 < kappa := by linarith
  have hlog : kappa * Real.exp (-z) = Real.exp (Real.log kappa - z) := by
    nth_rw 1 [← Real.exp_log hk]; rw [← Real.exp_add, sub_eq_add_neg]
  have hat : kappa * Real.exp (-Real.log kappa) = 1 := by
    rw [Real.exp_neg, Real.exp_log hk, mul_inv_cancel₀ hk.ne']
  rw [sensorSublimitD_apply, sensorSublimitD_apply]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (div_lt_div_of_pos_right (by
    nlinarith [Real.add_one_lt_exp (sub_ne_zero.2 hne.symm)]) hdEta)) hK

/-- Global maximum of `sensorSublimitD` on `ℝ` at `z = ln κ`. -/
theorem sensorSublimitD_isMaxOn_univ {dEta kappa K_eta : ℝ} (hdEta : 0 < dEta)
    (hkappa : 1 < kappa) (hK : 0 < K_eta) :
    IsMaxOn (sensorSublimitD dEta kappa K_eta) univ (Real.log kappa) := fun z _ ↦
  if h : z = Real.log kappa then h ▸ le_rfl else (sensorSublimitD_strictMax hdEta hkappa hK h).le

/-- Global maximum of `sensorSublimitD` on `[0, ∞)` is attained at `z = ln κ ∈ (0, ∞)`. -/
theorem sensorSublimitD_isMaxOn {dEta kappa K_eta : ℝ} (hdEta : 0 < dEta) (hkappa : 1 < kappa)
    (hK : 0 < K_eta) :
    IsMaxOn (sensorSublimitD dEta kappa K_eta) (Ici 0) (Real.log kappa) :=
  (sensorSublimitD_isMaxOn_univ hdEta hkappa hK).of_subset (subset_univ _)

/-- Algebraic decay comparison: `signalSublimitD` is eventually strictly smaller than
`signalSublimitC` as `z → +∞`. -/
theorem eventually_signalSublimitD_lt_signalSublimitC {chiRho : ℝ} (hchi : 0 < chiRho) :
    ∀ᶠ z in atTop, signalSublimitD z < signalSublimitC chiRho z := by
  have hexp : ∀ z ≥ 0, 1 + z + z ^ 2 / 2 ≤ Real.exp z := fun z hz ↦ sub_nonneg.1 <|
    nonneg_on_Ici_of_hasDerivAt (by simp) (fun t _ ↦ (Real.hasDerivAt_exp t).fun_sub
      (((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).fun_add
        ((hasDerivAt_pow 2 t).div_const 2))) (fun t _ ↦ by
      simp only [Nat.cast_ofNat]; linarith [Real.add_one_le_exp t]) z hz
  filter_upwards [eventually_gt_atTop (max 0 (2 / chiRho))] with z hz
  have hz0 : 0 < z := lt_of_le_of_lt (le_max_left _ _) hz
  have h1 : z / chiRho < z ^ 2 / 2 := (div_lt_div_iff₀ hchi two_pos).2
    (by nlinarith [(div_lt_iff₀ hchi).1 (lt_of_le_of_lt (le_max_right _ _) hz)])
  rw [signalSublimitD_apply, signalSublimitC_apply, Real.exp_neg]
  exact inv_strictAnti₀ (by positivity) (by linarith [hexp z hz0.le])

/-- Boundary-layer width ratio in Sublimit C: `innerWidthScale χ_ρ D_ρ / √(χ_ρ D_ρ) → 1` as
`χ_ρ → 0⁺`. -/
theorem tendsto_innerWidthScale_div_sublimitC {dRho : ℝ} (hdRho : 0 < dRho) :
    Tendsto (fun chiRho ↦ innerWidthScale chiRho dRho / Real.sqrt (chiRho * dRho))
      (𝓝[>] 0) (𝓝 1) := by
  have hcont : ContinuousAt (fun x : ℝ ↦ Real.sqrt (x + 1)⁻¹) 0 :=
    Real.continuous_sqrt.continuousAt.comp
      ((continuousAt_id.add continuousAt_const).inv₀ (by norm_num))
  refine (tendsto_nhdsGT_zero_of_cont hcont (by norm_num)).congr'
    (Filter.Eventually.mono self_mem_nhdsWithin fun c (hc : 0 < c) ↦ ?_)
  dsimp only; rw [innerWidthScale_apply, ← Real.sqrt_div (by positivity)]
  congr 1; field_simp [hc.ne', hdRho.ne']

/-! ### Inner-region sensor bridge (`(S58)`–`(S62)`) -/

private lemma log_one_add_bounds {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hf_d : ∀ t ≥ 0, HasDerivAt f (t ^ 2 / (1 + t)) t := fun t ht ↦ by
    have h1t : 1 + t ≠ 0 := by linarith
    convert (((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).log h1t).fun_sub
      ((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 2 t).div_const 2)) using 1
    simp only [Nat.cast_ofNat]; field_simp [h1t]; ring
  have hf_nn : 0 ≤ f x := nonneg_on_Ici_of_hasDerivAt (by simp [f]) hf_d
    (fun t ht ↦ div_nonneg (sq_nonneg t) (by linarith)) x hx
  let g : ℝ → ℝ := fun t ↦ (t - t ^ 2 / 2 + t ^ 3 / 3) - Real.log (1 + t)
  have hg_d : ∀ t ≥ 0, HasDerivAt g (t ^ 3 / (1 + t)) t := fun t ht ↦ by
    have h1t : 1 + t ≠ 0 := by linarith
    convert (((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).fun_add
      ((hasDerivAt_pow 3 t).div_const 3)).fun_sub
        (((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).log h1t) using 1
    simp only [Nat.cast_ofNat]; field_simp [h1t]; ring
  have hg_nn : 0 ≤ g x := nonneg_on_Ici_of_hasDerivAt (by simp [g]) hg_d
    (fun t ht ↦ div_nonneg (pow_nonneg ht 3) (by linarith)) x hx
  dsimp only [f, g] at hf_nn hg_nn
  exact ⟨by linarith, by linarith⟩

private lemma decayRateQ_mul_inner_eq {chiRho dRho dEta kappa Z : ℝ}
    (hchi : 0 ≤ chiRho) (hdRho : 0 < dRho) (hdEta : 0 < dEta) :
    (kappa - 1) * (Real.sqrt (chiRho * dRho) * Z) / dEta =
      decayRateQ chiRho dRho dEta kappa * Z := by
  have hsr : Real.sqrt (chiRho * dRho) = Real.sqrt (chiRho / dRho) * dRho := by
    rw [Real.sqrt_mul hchi, Real.sqrt_div hchi, div_mul_eq_mul_div,
      eq_div_iff (Real.sqrt_pos.2 hdRho).ne', mul_assoc, Real.mul_self_sqrt hdRho.le]
  rw [hsr, decayRateQ_apply]
  field_simp [hdRho.ne', hdEta.ne']

/-- On `Z < 0`, the Sublimit C inner-scaled composite sensor profile (`z = √(χ_ρ D_ρ) Z`) equals
`K_η exp(Q Z)` with `Q = decayRateQ χ_ρ D_ρ D_η κ` (`(S58)`–`(S59)`, `apssamp.tex:832-842`). -/
theorem compositeSensorSharp_sublimitC_inner_neg {chiRho dRho dEta kappa K_eta Z : ℝ}
    (hchi : 0 < chiRho) (hdRho : 0 < dRho) (hdEta : 0 < dEta) (hZ : Z < 0) :
    compositeSensorSharp chiRho dEta kappa K_eta (Real.sqrt (chiRho * dRho) * Z) =
      K_eta * Real.exp (decayRateQ chiRho dRho dEta kappa * Z) := by
  have hz : Real.sqrt (chiRho * dRho) * Z < 0 :=
    mul_neg_of_pos_of_neg (Real.sqrt_pos.2 (mul_pos hchi hdRho)) hZ
  rw [compositeSensorSharp_apply, ite_eq_left hz, decayRateQ_mul_inner_eq hchi.le hdRho hdEta]

/-- On `Z < 0`, the Sublimit D inner-scaled composite sensor profile (`z = √D_ρ Z`) equals
`K_η exp(Q Z)` with `Q = decayRateQSharp D_ρ D_η κ` (`(S62)`, `apssamp.tex:856-860`). -/
theorem compositeSensorSharp_sublimitD_inner_neg {chiRho dRho dEta kappa K_eta Z : ℝ}
    (hdRho : 0 < dRho) (hdEta : 0 < dEta) (hZ : Z < 0) :
    compositeSensorSharp chiRho dEta kappa K_eta (Real.sqrt dRho * Z) =
      K_eta * Real.exp (decayRateQSharp dRho dEta kappa * Z) := by
  have hz : Real.sqrt dRho * Z < 0 := mul_neg_of_pos_of_neg (Real.sqrt_pos.2 hdRho) hZ
  have hsqrt : Real.sqrt dRho = dRho / Real.sqrt dRho :=
    (eq_div_iff (Real.sqrt_pos.2 hdRho).ne').2 (Real.mul_self_sqrt hdRho.le)
  rw [compositeSensorSharp_apply, ite_eq_left hz, decayRateQSharp_apply]
  congr 2
  nth_rw 1 [hsqrt]
  field_simp [hdRho.ne', hdEta.ne', (Real.sqrt_pos.2 hdRho).ne']

/-- Two-sided `(S58)` exponential-Gaussian bounds for `sensorSublimitC` at the inner scale
`z = √(χ_ρ D_ρ) Z` (`0 ≤ Z`), with `ν = diffusivityRatio D_η D_ρ` and
`Q = decayRateQ χ_ρ D_ρ D_η κ` (`apssamp.tex:832-842`). -/
theorem sensorSublimitC_inner_bounds {chiRho dRho dEta kappa K_eta Z : ℝ}
    (hchi : 0 < chiRho) (hdRho : 0 < dRho) (hdEta : 0 < dEta) (hkappa : 0 ≤ kappa)
    (hK : 0 < K_eta) (hZ : 0 ≤ Z) :
    let nu := diffusivityRatio dEta dRho
    let Q := decayRateQ chiRho dRho dEta kappa
    K_eta * Real.exp (Q * Z - kappa * Z ^ 2 / (2 * nu)) ≤
        sensorSublimitC chiRho dEta kappa K_eta (Real.sqrt (chiRho * dRho) * Z) ∧
      sensorSublimitC chiRho dEta kappa K_eta (Real.sqrt (chiRho * dRho) * Z) ≤
        K_eta * Real.exp (Q * Z - kappa * Z ^ 2 / (2 * nu) +
          kappa / (3 * nu) * Real.sqrt (dRho / chiRho) * Z ^ 3) := by
  intro nu Q
  let z : ℝ := Real.sqrt (chiRho * dRho) * Z
  let x : ℝ := Real.sqrt (dRho / chiRho) * Z
  have hx_nn : 0 ≤ x := mul_nonneg (Real.sqrt_nonneg _) hZ
  have h1x_pos : 0 < 1 + x := by positivity
  have hx_eq : z / chiRho = x := by
    dsimp only [z, x]
    rw [Real.sqrt_mul hchi.le, Real.sqrt_div hdRho.le]
    have hsq : Real.sqrt chiRho * Real.sqrt chiRho = chiRho := Real.mul_self_sqrt hchi.le
    field_simp [hchi.ne', (Real.sqrt_pos.2 hchi).ne']
    nlinarith
  have hform : sensorSublimitC chiRho dEta kappa K_eta z =
      K_eta * Real.exp (-z / dEta + chiRho * kappa / dEta * Real.log (1 + x)) := by
    rw [sensorSublimitC_apply, hx_eq, Real.rpow_def_of_pos h1x_pos, mul_assoc, ← Real.exp_add,
      mul_comm (Real.log (1 + x))]
  have hb := log_one_add_bounds hx_nn
  have hc_nn : 0 ≤ chiRho * kappa / dEta := by positivity
  have hlo := mul_le_mul_of_nonneg_left hb.1 hc_nn
  have hhi := mul_le_mul_of_nonneg_left hb.2 hc_nn
  have h1 : -z / dEta + chiRho * kappa / dEta * x = Q * Z := by
    have hxz : x = z / chiRho := hx_eq.symm
    rw [hxz]
    calc -z / dEta + chiRho * kappa / dEta * (z / chiRho)
        = (kappa - 1) * z / dEta := by field_simp [hchi.ne', hdEta.ne']; ring
      _ = Q * Z := decayRateQ_mul_inner_eq hchi.le hdRho hdEta
  have h2 : chiRho * kappa / dEta * (x ^ 2 / 2) = kappa * Z ^ 2 / (2 * nu) := by
    dsimp only [x, nu]
    rw [diffusivityRatio_apply, mul_pow, Real.sq_sqrt (div_nonneg hdRho.le hchi.le)]
    field_simp [hchi.ne', hdRho.ne', hdEta.ne']
  have h3 : chiRho * kappa / dEta * (x ^ 3 / 3) =
      kappa / (3 * nu) * Real.sqrt (dRho / chiRho) * Z ^ 3 := by
    dsimp only [x, nu]
    rw [diffusivityRatio_apply, mul_pow, pow_succ (Real.sqrt _),
      Real.sq_sqrt (div_nonneg hdRho.le hchi.le)]
    field_simp [hchi.ne', hdRho.ne', hdEta.ne']
  rw [hform]
  refine ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK.le,
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK.le⟩
  · rw [mul_sub] at hlo; linarith
  · rw [mul_add, mul_sub] at hhi; linarith

/-- Asymptotic inner-region `(S58)` convergence of `sensorSublimitC` to
`K_η exp(Q Z - κ Z² / (2 ν))` along any filter where `κ / ν * √(D_ρ / χ_ρ) → 0`
(`apssamp.tex:832-842`). -/
theorem tendsto_sensorSublimitC_inner_s58 {α : Type*} {l : Filter α}
    {chiRho dRho dEta kappa : α → ℝ} {K_eta Z : ℝ}
    (hchi_pos : ∀ᶠ a in l, 0 < chiRho a) (hdRho_pos : ∀ᶠ a in l, 0 < dRho a)
    (hdEta_pos : ∀ᶠ a in l, 0 < dEta a) (hkappa_nn : ∀ᶠ a in l, 0 ≤ kappa a)
    (hK : 0 < K_eta) (hZ : 0 ≤ Z)
    (herr : Tendsto
      (fun a ↦ kappa a / diffusivityRatio (dEta a) (dRho a) * Real.sqrt (dRho a / chiRho a))
      l (𝓝 0)) :
    Tendsto (fun a ↦
      sensorSublimitC (chiRho a) (dEta a) (kappa a) K_eta (Real.sqrt (chiRho a * dRho a) * Z) /
        (K_eta * Real.exp (decayRateQ (chiRho a) (dRho a) (dEta a) (kappa a) * Z -
          kappa a * Z ^ 2 / (2 * diffusivityRatio (dEta a) (dRho a))))) l (𝓝 1) := by
  let L : α → ℝ := fun a ↦ decayRateQ (chiRho a) (dRho a) (dEta a) (kappa a) * Z -
    kappa a * Z ^ 2 / (2 * diffusivityRatio (dEta a) (dRho a))
  let err : α → ℝ := fun a ↦
    kappa a / (3 * diffusivityRatio (dEta a) (dRho a)) * Real.sqrt (dRho a / chiRho a) * Z ^ 3
  have herr_lim : Tendsto err l (𝓝 0) := by
    have hmul : Tendsto (fun a ↦ (Z ^ 3 / 3) *
        (kappa a / diffusivityRatio (dEta a) (dRho a) * Real.sqrt (dRho a / chiRho a)))
        l (𝓝 ((Z ^ 3 / 3) * 0)) := tendsto_const_nhds.mul herr
    simpa [err, mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using hmul
  have hexp_err : Tendsto (fun a ↦ Real.exp (err a)) l (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp herr_lim
  have hbounds : ∀ᶠ a in l,
      1 ≤ sensorSublimitC (chiRho a) (dEta a) (kappa a) K_eta
          (Real.sqrt (chiRho a * dRho a) * Z) / (K_eta * Real.exp (L a)) ∧
        sensorSublimitC (chiRho a) (dEta a) (kappa a) K_eta
          (Real.sqrt (chiRho a * dRho a) * Z) / (K_eta * Real.exp (L a)) ≤
          Real.exp (err a) := by
    filter_upwards [hchi_pos, hdRho_pos, hdEta_pos, hkappa_nn] with a hchi hdRho hdEta hkappa
    have hb := sensorSublimitC_inner_bounds hchi hdRho hdEta hkappa hK hZ
    dsimp only at hb
    have hden_pos : 0 < K_eta * Real.exp (L a) := mul_pos hK (Real.exp_pos _)
    refine ⟨(le_div_iff₀ hden_pos).2 (by simpa [L] using hb.1),
      (div_le_iff₀ hden_pos).2 ?_⟩
    calc sensorSublimitC (chiRho a) (dEta a) (kappa a) K_eta (Real.sqrt (chiRho a * dRho a) * Z)
        ≤ K_eta * Real.exp (L a + err a) := by simpa [L, err] using hb.2
      _ = Real.exp (err a) * (K_eta * Real.exp (L a)) := by rw [Real.exp_add]; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_err
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

/-- Fixed-`ν` specialization of `tendsto_sensorSublimitC_inner_s58` (`D_η = ν D_ρ`, fixed
`0 < ν` and `0 ≤ κ`) as `D_ρ / χ_ρ → 0` (`apssamp.tex:832-843`). -/
theorem tendsto_sensorSublimitC_inner_fixedNu {α : Type*} {l : Filter α}
    {chiRho dRho : α → ℝ} {nu kappa K_eta Z : ℝ}
    (hchi_pos : ∀ᶠ a in l, 0 < chiRho a) (hdRho_pos : ∀ᶠ a in l, 0 < dRho a)
    (hnu : 0 < nu) (hkappa : 0 ≤ kappa) (hK : 0 < K_eta) (hZ : 0 ≤ Z)
    (hratio : Tendsto (fun a ↦ dRho a / chiRho a) l (𝓝 0)) :
    let dEta := fun a ↦ nu * dRho a
    Tendsto (fun a ↦
      sensorSublimitC (chiRho a) (dEta a) kappa K_eta (Real.sqrt (chiRho a * dRho a) * Z) /
        (K_eta * Real.exp (decayRateQ (chiRho a) (dRho a) (dEta a) kappa * Z -
          kappa * Z ^ 2 / (2 * nu)))) l (𝓝 1) := by
  intro dEta
  have hdEta_pos : ∀ᶠ a in l, 0 < dEta a := hdRho_pos.mono fun _ hd ↦ mul_pos hnu hd
  have hnu_eq : ∀ᶠ a in l, diffusivityRatio (dEta a) (dRho a) = nu :=
    hdRho_pos.mono fun a hd ↦ by dsimp only [dEta]; rw [diffusivityRatio_apply,
      mul_div_cancel_right₀ nu hd.ne']
  have herr0 : Tendsto (fun a ↦ kappa / nu * Real.sqrt (dRho a / chiRho a)) l (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto 0).comp hratio)
  have herr : Tendsto
      (fun a ↦ kappa / diffusivityRatio (dEta a) (dRho a) * Real.sqrt (dRho a / chiRho a))
      l (𝓝 0) :=
    herr0.congr' (hnu_eq.mono fun a ha ↦ by dsimp only; rw [ha])
  exact (tendsto_sensorSublimitC_inner_s58 hchi_pos hdRho_pos hdEta_pos
    (Filter.Eventually.of_forall fun _ ↦ hkappa) hK hZ herr).congr'
    (hnu_eq.mono fun a ha ↦ by dsimp only; rw [ha])

/-- Fixed-`Q` (`Q = O(1)`) inner-region `(S58)` limit: with
`D_η = (κ - 1) / Q * √(χ_ρ / D_ρ) * D_ρ` (so `decayRateQ χ_ρ D_ρ D_η κ = Q` and `ν` grows like
`√(χ_ρ / D_ρ)`), `sensorSublimitC` converges to `K_η exp(Q Z)` as `D_ρ / χ_ρ → 0`
(`apssamp.tex:832-845`). -/
theorem tendsto_sensorSublimitC_inner_fixedQ {α : Type*} {l : Filter α}
    {chiRho dRho : α → ℝ} {Q kappa K_eta Z : ℝ}
    (hchi_pos : ∀ᶠ a in l, 0 < chiRho a) (hdRho_pos : ∀ᶠ a in l, 0 < dRho a)
    (hQ : 0 < Q) (hkappa : 1 < kappa) (hK : 0 < K_eta) (hZ : 0 ≤ Z)
    (hratio : Tendsto (fun a ↦ dRho a / chiRho a) l (𝓝 0)) :
    let dEta := fun a ↦ (kappa - 1) / Q * Real.sqrt (chiRho a / dRho a) * dRho a
    Tendsto (fun a ↦
      sensorSublimitC (chiRho a) (dEta a) kappa K_eta (Real.sqrt (chiRho a * dRho a) * Z))
      l (𝓝 (K_eta * Real.exp (Q * Z))) := by
  intro dEta
  have hk_sub : 0 < kappa - 1 := sub_pos.2 hkappa
  have hdEta_pos : ∀ᶠ a in l, 0 < dEta a := by
    filter_upwards [hchi_pos, hdRho_pos] with a hc hd
    exact mul_pos (mul_pos (div_pos hk_sub hQ) (Real.sqrt_pos.2 (div_pos hc hd))) hd
  have hnu_eq : ∀ᶠ a in l,
      diffusivityRatio (dEta a) (dRho a) = (kappa - 1) / Q * Real.sqrt (chiRho a / dRho a) :=
    hdRho_pos.mono fun a hd ↦ by
      dsimp only [dEta]; rw [diffusivityRatio_apply, mul_div_cancel_right₀ _ hd.ne']
  have hQ_eq : ∀ᶠ a in l, decayRateQ (chiRho a) (dRho a) (dEta a) kappa = Q := by
    filter_upwards [hchi_pos, hdRho_pos] with a hc hd
    dsimp only [dEta]
    rw [decayRateQ_apply, mul_div_cancel_right₀ _ hd.ne']
    have hsr_pos : 0 < Real.sqrt (chiRho a / dRho a) := Real.sqrt_pos.2 (div_pos hc hd)
    field_simp [hQ.ne', hk_sub.ne', hsr_pos.ne']
  have herr0 : Tendsto (fun a ↦ kappa * Q / (kappa - 1) * (dRho a / chiRho a)) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := kappa * Q / (kappa - 1))).mul hratio
  have herr : Tendsto
      (fun a ↦ kappa / diffusivityRatio (dEta a) (dRho a) * Real.sqrt (dRho a / chiRho a))
      l (𝓝 0) := by
    refine herr0.congr' ?_
    filter_upwards [hchi_pos, hdRho_pos, hnu_eq] with a hc hd hnu
    rw [hnu, Real.sqrt_div hd.le, Real.sqrt_div hc.le]
    field_simp [hc.ne', hd.ne', hQ.ne', hk_sub.ne',
      (Real.sqrt_pos.2 hc).ne', (Real.sqrt_pos.2 hd).ne']
    rw [Real.sq_sqrt hc.le, Real.sq_sqrt hd.le]; ring
  have hs58 := tendsto_sensorSublimitC_inner_s58 hchi_pos hdRho_pos hdEta_pos
    (Filter.Eventually.of_forall fun _ ↦ by linarith) hK hZ herr
  have hquad0 : Tendsto
      (fun a ↦ kappa * Z ^ 2 / 2 * (Q / (kappa - 1)) * Real.sqrt (dRho a / chiRho a))
      l (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto 0).comp hratio)
  have hquad : Tendsto
      (fun a ↦ kappa * Z ^ 2 / (2 * diffusivityRatio (dEta a) (dRho a))) l (𝓝 0) := by
    refine hquad0.congr' ?_
    filter_upwards [hchi_pos, hdRho_pos, hnu_eq] with a hc hd hnu
    rw [hnu, Real.sqrt_div hd.le, Real.sqrt_div hc.le]
    field_simp [hc.ne', hd.ne', hQ.ne', hk_sub.ne',
      (Real.sqrt_pos.2 hc).ne', (Real.sqrt_pos.2 hd).ne']
  have hden : Tendsto
      (fun a ↦ K_eta * Real.exp (decayRateQ (chiRho a) (dRho a) (dEta a) kappa * Z -
        kappa * Z ^ 2 / (2 * diffusivityRatio (dEta a) (dRho a))))
      l (𝓝 (K_eta * Real.exp (Q * Z))) := by
    have hexp_arg : Tendsto
        (fun a ↦ Q * Z - kappa * Z ^ 2 / (2 * diffusivityRatio (dEta a) (dRho a)))
        l (𝓝 (Q * Z)) := by simpa using tendsto_const_nhds.sub hquad
    have hlim : Tendsto
        (fun a ↦ K_eta * Real.exp
          (Q * Z - kappa * Z ^ 2 / (2 * diffusivityRatio (dEta a) (dRho a))))
        l (𝓝 (K_eta * Real.exp (Q * Z))) :=
      tendsto_const_nhds.mul ((Real.continuous_exp.tendsto (Q * Z)).comp hexp_arg)
    exact hlim.congr' (hQ_eq.mono fun a ha ↦ by dsimp only; rw [ha])
  have hmul : Tendsto (fun a ↦
      (sensorSublimitC (chiRho a) (dEta a) kappa K_eta (Real.sqrt (chiRho a * dRho a) * Z) /
        (K_eta * Real.exp (decayRateQ (chiRho a) (dRho a) (dEta a) kappa * Z -
          kappa * Z ^ 2 / (2 * diffusivityRatio (dEta a) (dRho a))))) *
      (K_eta * Real.exp (decayRateQ (chiRho a) (dRho a) (dEta a) kappa * Z -
        kappa * Z ^ 2 / (2 * diffusivityRatio (dEta a) (dRho a)))))
      l (𝓝 (K_eta * Real.exp (Q * Z))) := by
    simpa using hs58.mul hden
  exact hmul.congr (fun a ↦ div_mul_cancel₀ _ (mul_pos hK (Real.exp_pos _)).ne')

/-- Small-`Z` (`Z ≪ 1`, `Z > 0`) branch of `(S58)`: for fixed positive parameters,
`sensorSublimitC` normalized by `K_η exp(Q Z)` converges to `1` as `Z → 0⁺`
(`apssamp.tex:834-835`). -/
theorem tendsto_sensorSublimitC_inner_nhdsGT_zero {chiRho dRho dEta kappa K_eta : ℝ}
    (hchi : 0 < chiRho) (hdRho : 0 < dRho) (hdEta : 0 < dEta) (hK : K_eta ≠ 0) :
    Tendsto (fun Z ↦
      sensorSublimitC chiRho dEta kappa K_eta (Real.sqrt (chiRho * dRho) * Z) /
        (K_eta * Real.exp (decayRateQ chiRho dRho dEta kappa * Z))) (𝓝[>] 0) (𝓝 1) := by
  let g : ℝ → ℝ := fun Z ↦ Real.exp
    (chiRho * kappa / dEta * (Real.log (1 + Real.sqrt (dRho / chiRho) * Z) -
      Real.sqrt (dRho / chiRho) * Z))
  have hlog : ContinuousAt (fun Z : ℝ ↦ Real.log (1 + Real.sqrt (dRho / chiRho) * Z)) 0 :=
    (Real.continuousAt_log one_ne_zero).comp_of_eq (by fun_prop) (by simp)
  have hg_cont : ContinuousAt g 0 := Real.continuous_exp.continuousAt.comp
    (continuousAt_const.mul (hlog.sub (by fun_prop)))
  have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 1) := tendsto_nhdsGT_zero_of_cont hg_cont (by simp [g])
  refine hg_lim.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun Z (hZ : 0 < Z) ↦ ?_)
  have hx_eq : Real.sqrt (chiRho * dRho) * Z / chiRho = Real.sqrt (dRho / chiRho) * Z := by
    rw [Real.sqrt_mul hchi.le, Real.sqrt_div hdRho.le]
    field_simp [hchi.ne', (Real.sqrt_pos.2 hchi).ne']
    rw [Real.sq_sqrt hchi.le]
  have h1_pos : 0 < 1 + Real.sqrt (chiRho * dRho) * Z / chiRho := by positivity
  dsimp only [g]
  rw [sensorSublimitC_apply, Real.rpow_def_of_pos h1_pos, hx_eq, mul_assoc, ← Real.exp_add,
    mul_div_mul_left _ _ hK, ← Real.exp_sub, ← decayRateQ_mul_inner_eq hchi.le hdRho hdEta]
  congr 2; rw [← hx_eq]; field_simp [hchi.ne', hdEta.ne']; ring

/-- Large-`Z` breakdown of `(S58)` for fixed positive parameters: the Gaussian inner
approximation is `o(sensorSublimitC)` as `Z → +∞` (`apssamp.tex:836`). -/
theorem s58_gaussian_isLittleO_sensorSublimitC {chiRho dRho dEta kappa K_eta : ℝ}
    (hchi : 0 < chiRho) (hdRho : 0 < dRho) (hdEta : 0 < dEta) (hkappa : 0 < kappa)
    (hK : 0 < K_eta) :
    (fun Z ↦ K_eta * Real.exp (decayRateQ chiRho dRho dEta kappa * Z -
        kappa * Z ^ 2 / (2 * diffusivityRatio dEta dRho))) =o[atTop]
      (fun Z ↦ sensorSublimitC chiRho dEta kappa K_eta (Real.sqrt (chiRho * dRho) * Z)) := by
  let nu := diffusivityRatio dEta dRho
  let Q := decayRateQ chiRho dRho dEta kappa
  have hnu : 0 < nu := diffusivityRatio_pos hdEta hdRho
  have hg_pos : ∀ Z ≥ 0, 0 < sensorSublimitC chiRho dEta kappa K_eta
      (Real.sqrt (chiRho * dRho) * Z) := fun Z hZ ↦ by
    rw [sensorSublimitC_apply]
    exact mul_pos (mul_pos hK (Real.exp_pos _))
      (Real.rpow_pos_of_pos (by positivity : 0 < 1 + Real.sqrt (chiRho * dRho) * Z / chiRho) _)
  refine (Asymptotics.isLittleO_iff_tendsto'
    ((eventually_ge_atTop (0 : ℝ)).mono fun Z hZ hg0 ↦ absurd hg0 (hg_pos Z hZ).ne')).2 ?_
  let A : ℝ := Q + Real.sqrt (chiRho * dRho) / dEta
  let B : ℝ := kappa / (2 * nu)
  have hB : 0 < B := by positivity
  have hquad : Tendsto (fun Z : ℝ ↦ A * Z - B * Z ^ 2) atTop atBot := by
    have hlin : Tendsto (fun Z : ℝ ↦ B * Z - A) atTop atTop := by
      simpa [sub_eq_add_neg] using (tendsto_id.const_mul_atTop hB).atTop_add tendsto_const_nhds
    have hprod : Tendsto (fun Z : ℝ ↦ Z * (B * Z - A)) atTop atTop :=
      tendsto_id.atTop_mul_atTop₀ hlin
    exact (tendsto_neg_atBot_iff.2 hprod).congr fun Z ↦ by ring
  have hexp : Tendsto (fun Z : ℝ ↦ Real.exp (A * Z - B * Z ^ 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hquad
  have hbounds : ∀ᶠ Z in atTop,
      0 ≤ K_eta * Real.exp (Q * Z - kappa * Z ^ 2 / (2 * nu)) /
          sensorSublimitC chiRho dEta kappa K_eta (Real.sqrt (chiRho * dRho) * Z) ∧
        K_eta * Real.exp (Q * Z - kappa * Z ^ 2 / (2 * nu)) /
          sensorSublimitC chiRho dEta kappa K_eta (Real.sqrt (chiRho * dRho) * Z) ≤
          Real.exp (A * Z - B * Z ^ 2) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with Z hZ
    have h1pow : 1 ≤ (1 + Real.sqrt (chiRho * dRho) * Z / chiRho) ^ (chiRho * kappa / dEta) :=
      Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
    have hlow_g : K_eta * Real.exp (-(Real.sqrt (chiRho * dRho) * Z) / dEta) ≤
        sensorSublimitC chiRho dEta kappa K_eta (Real.sqrt (chiRho * dRho) * Z) := by
      rw [sensorSublimitC_apply]
      exact le_mul_of_one_le_right (mul_pos hK (Real.exp_pos _)).le h1pow
    have hrhs : K_eta * Real.exp (Q * Z - kappa * Z ^ 2 / (2 * nu)) /
          (K_eta * Real.exp (-(Real.sqrt (chiRho * dRho) * Z) / dEta)) =
        Real.exp (A * Z - B * Z ^ 2) := by
      rw [mul_div_mul_left _ _ hK.ne', ← Real.exp_sub]
      congr 1; dsimp only [A, B]; ring
    refine ⟨div_nonneg (mul_pos hK (Real.exp_pos _)).le (hg_pos Z hZ).le, ?_⟩
    exact (div_le_div_of_nonneg_left (mul_pos hK (Real.exp_pos _)).le
      (mul_pos hK (Real.exp_pos _)) hlow_g).trans_eq hrhs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

end Papers.arxiv_2606_17891
