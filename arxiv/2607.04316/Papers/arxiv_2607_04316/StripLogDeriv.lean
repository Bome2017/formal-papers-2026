module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "A Gaussian-Perron
   Prime-Side Defect and Local Profiles Near Critical-Line Zeros of the Riemann Zeta Function",
   arXiv:2607.04316, https://arxiv.org/abs/2607.04316. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserZetaLog
public import PaperLib.NumberTheory.LSeries.RiemannXi.Basic
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.Meromorphic.Conj
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.NumberTheory.LSeries.CompletedRiemannZeta

/-!
# Vertical-Strip Logarithmic Derivative Bounds, Admissible Heights, and Zeta Singularity Orders

This module formalizes the Section 3 analytic preliminaries (`lem:log-derivative-away` and
`lem:admissible-heights`), the Appendix A1 zero-counting input (`lem:zero-counting-input`), and the
zero/pole meromorphic-order classification of `riemannZeta` for Netzer Moriya, *"A Gaussian–Perron
Prime-Side Defect and Local Profiles Near Critical-Line Zeros of the Riemann Zeta Function"*
(`arXiv:2607.04316`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_04316.IsNontrivialZero`,
  `Papers.arxiv_2607_04316.zeroMult`,
  `Papers.arxiv_2607_04316.IsSimpleNontrivialZero`: non-trivial zeros, multiplicities, and
  simplicity for `riemannZeta`, with equivalences to `TauCeti.LFunctions.zetaEntireCompletion`,
  `riemannXi`, and `Complex.ZetaZeroIdx`.
- `Papers.arxiv_2607_04316.meromorphicOrderAt_riemannZeta_eq_zeroMult`,
  `Papers.arxiv_2607_04316.meromorphicOrderAt_riemannZeta_one`,
  `Papers.arxiv_2607_04316.meromorphicOrderAt_riemannZeta_neg_two_mul_succ`,
  `Papers.arxiv_2607_04316.riemannZeta_eq_zero_iff_nontrivial_or_trivial`: complete
  singularity and meromorphic-order classification of `riemannZeta`.
- `Papers.arxiv_2607_04316.exists_zeroCount_Icc_le`,
  `Papers.arxiv_2607_04316.exists_sum_zeroMult_abs_sub_le`,
  `Papers.arxiv_2607_04316.exists_card_nontrivialZeros_abs_sub_le`: Appendix A1 zero-counting
  bounds in horizontal bands $|\gamma' - T| \le U$.
- `Papers.arxiv_2607_04316.norm_logDeriv_riemannZeta_le_of_separated`: uniform vertical-strip
  bound $\lVert(\zeta'/\zeta)(w)\rVert \le C \log^2(3 + |\mathrm{Im}\, w|)$ away from all zeros
  and the pole of $\zeta$.
- `Papers.arxiv_2607_04316.IsAdmissibleHeightSeq`,
  `Papers.arxiv_2607_04316.exists_admissibleHeightSeq`,
  `Papers.arxiv_2607_04316.canonicalAdmissibleSeq`: existence and canonical choice of admissible
  horizontal heights $T_j \to \infty$ avoiding zeros and the pole of $\zeta$.

## Source correspondence

- `nRHD_8.tex`:
  - Section 3, `\label{lem:log-derivative-away}`: `norm_logDeriv_riemannZeta_le_of_separated`
  - Section 3, `\label{lem:admissible-heights}`: `IsAdmissibleHeightSeq`,
    `exists_admissibleHeightSeq`, `canonicalAdmissibleSeq`, `canonicalAdmissibleSeq_spec`
  - Appendix A1, `\label{lem:zero-counting-input}`: `exists_zeroCount_Icc_le`,
    `exists_zeroCount_Icc_le_of_nonneg`, `exists_sum_zeroMult_abs_sub_le`,
    `exists_card_nontrivialZeros_abs_sub_le`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_04316

open Complex Real Filter Topology Set
open scoped ComplexConjugate

/-! ### 1. Non-trivial zeros, multiplicities, and singularity orders of `riemannZeta` -/

/-- A non-trivial zero of the Riemann zeta function: a zero lying in the open critical strip
$0 < \mathrm{Re}(\rho) < 1$. -/
def IsNontrivialZero (ρ : ℂ) : Prop :=
  riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1

/-- Unfolding characterization of `IsNontrivialZero`. -/
@[simp]
theorem isNontrivialZero_iff (ρ : ℂ) :
    IsNontrivialZero ρ ↔ riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 :=
  Iff.rfl

/-- Non-trivial zeros of `riemannZeta` coincide with the zeros of the entire completion
`TauCeti.LFunctions.zetaEntireCompletion`. -/
theorem isNontrivialZero_iff_zetaEntireCompletion_eq_zero (ρ : ℂ) :
    IsNontrivialZero ρ ↔ TauCeti.LFunctions.zetaEntireCompletion ρ = 0 := by
  constructor
  · rintro ⟨hζ, h0, h1⟩
    have hne1 : ρ ≠ 1 := fun h ↦ by simp [h] at h1
    exact (Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero h0 hne1).mpr hζ
  · intro hξ
    have h0 : 0 < ρ.re := by
      by_contra hle
      exact Complex.zetaEntireCompletion_ne_zero_of_re_le_zero (not_lt.mp hle) hξ
    have h1 : ρ.re < 1 := by
      by_contra hge
      exact Complex.zetaEntireCompletion_ne_zero_of_one_le_re (not_lt.mp hge) hξ
    have hne1 : ρ ≠ 1 := fun h ↦ by simp [h] at h1
    exact ⟨(Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero h0 hne1).mp hξ, h0, h1⟩

/-- Non-trivial zeros of `riemannZeta` coincide with the zeros of `riemannXi`. -/
theorem isNontrivialZero_iff_riemannXi_eq_zero (ρ : ℂ) :
    IsNontrivialZero ρ ↔ riemannXi ρ = 0 := by
  rw [isNontrivialZero_iff_zetaEntireCompletion_eq_zero, riemannXi_def]
  simp

/-- Non-trivial zeros of `riemannZeta` coincide with the values of `Complex.zetaZeroVal`. -/
theorem isNontrivialZero_iff_exists_zetaZeroIdx (ρ : ℂ) :
    IsNontrivialZero ρ ↔ ∃ i : Complex.ZetaZeroIdx, Complex.zetaZeroVal i = ρ := by
  rw [isNontrivialZero_iff_zetaEntireCompletion_eq_zero]
  constructor
  · intro hξ
    have hdiv :
        MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ ≠ 0 :=
      (Complex.divisor_zetaEntireCompletion_ne_zero_iff ρ).mpr hξ
    let s : Complex.ZetaZeroSupport := ⟨ρ, hdiv⟩
    exact ⟨⟨s, ⟨0, Complex.zetaZeroMult_pos s⟩⟩, Complex.zetaZeroVal_def _⟩
  · rintro ⟨i, rfl⟩
    exact Complex.zetaEntireCompletion_zetaZeroVal i

/-- Every non-trivial zero has nonzero imaginary part. -/
theorem IsNontrivialZero.im_ne_zero {ρ : ℂ} (hρ : IsNontrivialZero ρ) : ρ.im ≠ 0 := by
  obtain ⟨i, rfl⟩ := (isNontrivialZero_iff_exists_zetaZeroIdx ρ).mp hρ
  exact (Complex.zetaZeroVal_mem_criticalStrip i).2.2

/-- Every non-trivial zero is nonzero. -/
theorem IsNontrivialZero.ne_zero {ρ : ℂ} (hρ : IsNontrivialZero ρ) : ρ ≠ 0 := by
  intro h
  have := hρ.2.1
  simp [h] at this

/-- Every non-trivial zero is distinct from `1`. -/
theorem IsNontrivialZero.ne_one {ρ : ℂ} (hρ : IsNontrivialZero ρ) : ρ ≠ 1 := by
  intro h
  have := hρ.2.2
  simp [h] at this

/-- Non-trivial zeros are invariant under reflection $\rho \mapsto 1 - \rho$. -/
theorem IsNontrivialZero.one_sub {ρ : ℂ} (hρ : IsNontrivialZero ρ) :
    IsNontrivialZero (1 - ρ) := by
  rw [isNontrivialZero_iff_riemannXi_eq_zero] at hρ ⊢
  rwa [riemannXi_one_sub]

/-- Non-trivial zeros are invariant under complex conjugation. -/
theorem IsNontrivialZero.conj {ρ : ℂ} (hρ : IsNontrivialZero ρ) :
    IsNontrivialZero (conj ρ) := by
  rw [isNontrivialZero_iff_riemannXi_eq_zero] at hρ ⊢
  rw [riemannXi_conj, hρ, map_zero]

/-- The multiplicity of `ρ` as a zero of `riemannZeta`, defined via `analyticOrderNatAt`. -/
noncomputable def zeroMult (ρ : ℂ) : ℕ :=
  analyticOrderNatAt riemannZeta ρ

/-- Definitional unfolding of `zeroMult`. -/
theorem zeroMult_def (ρ : ℂ) : zeroMult ρ = analyticOrderNatAt riemannZeta ρ := by
  rw [zeroMult]

/-- A simple non-trivial zero of `riemannZeta`: a non-trivial zero of multiplicity one. -/
def IsSimpleNontrivialZero (ρ : ℂ) : Prop :=
  IsNontrivialZero ρ ∧ zeroMult ρ = 1

/-- Unfolding characterization of `IsSimpleNontrivialZero`. -/
@[simp]
theorem isSimpleNontrivialZero_iff (ρ : ℂ) :
    IsSimpleNontrivialZero ρ ↔ IsNontrivialZero ρ ∧ zeroMult ρ = 1 :=
  Iff.rfl

private lemma meromorphicOrderAt_eq_zero_of_analyticAt {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hnez : f z ≠ 0) :
    meromorphicOrderAt f z = (0 : WithTop ℤ) := by
  rw [hf.meromorphicOrderAt_eq, hf.analyticOrderAt_eq_zero.mpr hnez]
  rfl

/-- `riemannZeta` is not identically zero near any point of `ℂ`, so its meromorphic order is
never `⊤`. -/
theorem meromorphicOrderAt_riemannZeta_ne_top (s : ℂ) :
    meromorphicOrderAt riemannZeta s ≠ ⊤ := by
  have h0_an : AnalyticAt ℂ riemannZeta 0 := analyticOn_riemannZeta 0 zero_ne_one
  have h0_ne : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
  have h0_ord : meromorphicOrderAt riemannZeta 0 ≠ ⊤ := by
    rw [meromorphicOrderAt_eq_zero_of_analyticAt h0_an h0_ne]
    exact WithTop.coe_ne_top
  have hm : MeromorphicOn riemannZeta Set.univ := fun z _ ↦ TauCeti.meromorphic_riemannZeta z
  exact hm.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ 0) (mem_univ s) h0_ord

/-- Away from the pole `1`, the analytic order of `riemannZeta` is finite. -/
theorem analyticOrderAt_riemannZeta_ne_top {ρ : ℂ} (hρ : ρ ≠ 1) :
    analyticOrderAt riemannZeta ρ ≠ ⊤ := by
  intro htop
  have hm := (analyticOn_riemannZeta ρ hρ).meromorphicOrderAt_eq
  rw [htop] at hm
  exact meromorphicOrderAt_riemannZeta_ne_top ρ hm

/-- Away from `1`, the meromorphic order of `riemannZeta` equals its natural zero multiplicity. -/
theorem meromorphicOrderAt_riemannZeta_eq_zeroMult {ρ : ℂ} (hρ : ρ ≠ 1) :
    meromorphicOrderAt riemannZeta ρ = (zeroMult ρ : WithTop ℤ) := by
  rw [(analyticOn_riemannZeta ρ hρ).meromorphicOrderAt_eq,
    ← Nat.cast_analyticOrderNatAt (analyticOrderAt_riemannZeta_ne_top hρ), zeroMult_def]
  rfl

/-- Away from `1`, `zeroMult ρ` is strictly positive if and only if `riemannZeta ρ = 0`. -/
theorem zeroMult_pos_iff {ρ : ℂ} (hρ : ρ ≠ 1) :
    0 < zeroMult ρ ↔ riemannZeta ρ = 0 := by
  have han := analyticOn_riemannZeta ρ hρ
  have hne := analyticOrderAt_riemannZeta_ne_top hρ
  rw [zeroMult_def, Nat.pos_iff_ne_zero, ← han.analyticOrderAt_ne_zero]
  constructor
  · intro h h0
    apply h
    have hc : (analyticOrderNatAt riemannZeta ρ : ℕ∞) = 0 := by
      rw [Nat.cast_analyticOrderNatAt hne, h0]
    exact Nat.cast_eq_zero.mp hc
  · intro h h0
    apply h
    rw [← Nat.cast_analyticOrderNatAt hne, h0]
    rfl

private lemma analyticAt_Gammaℝ_of_ne_zero {z : ℂ} (hz : Complex.Gammaℝ z ≠ 0) :
    AnalyticAt ℂ Complex.Gammaℝ z := by
  have hinv := (Complex.differentiable_Gammaℝ_inv.analyticAt z).inv (inv_ne_zero hz)
  have heq : (fun w ↦ (Complex.Gammaℝ w)⁻¹)⁻¹ = Complex.Gammaℝ := funext fun _ ↦ inv_inv _
  rwa [heq] at hinv

/-- Inside the open critical strip `0 < Re ρ < 1`, the meromorphic order of `riemannZeta` agrees
with that of `TauCeti.LFunctions.zetaEntireCompletion`. -/
theorem meromorphicOrderAt_riemannZeta_eq_zetaEntireCompletion {ρ : ℂ}
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    meromorphicOrderAt riemannZeta ρ =
      meromorphicOrderAt TauCeti.LFunctions.zetaEntireCompletion ρ := by
  set ξ := TauCeti.LFunctions.zetaEntireCompletion
  set P : ℂ → ℂ := fun z ↦ z * (z - 1) * Complex.Gammaℝ z
  have hρ0 : ρ ≠ 0 := fun h ↦ by simp [h] at h0
  have hρ1 : ρ ≠ 1 := fun h ↦ by simp [h] at h1
  have hGρ : Complex.Gammaℝ ρ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos h0
  have hP_an : AnalyticAt ℂ P ρ :=
    (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul
      (analyticAt_Gammaℝ_of_ne_zero hGρ)
  have hP_ne : P ρ ≠ 0 := mul_ne_zero (mul_ne_zero hρ0 (sub_ne_zero.mpr hρ1)) hGρ
  have hU : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hgerm : ξ =ᶠ[𝓝[≠] ρ] P * riemannZeta := by
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds ⟨h0, h1⟩)] with z ⟨hz0, hz1⟩
    have hz0' : z ≠ 0 := fun h ↦ by simp [h] at hz0
    have hz1' : z ≠ 1 := fun h ↦ by simp [h] at hz1
    have hGz := Complex.Gammaℝ_ne_zero_of_re_pos hz0
    simp only [ξ, P, Pi.mul_apply, TauCeti.LFunctions.zetaEntireCompletion_eq_mul hz0' hz1',
      riemannZeta_def_of_ne_zero hz0']
    field_simp [hGz]
  rw [meromorphicOrderAt_congr hgerm, meromorphicOrderAt_mul_of_ne_zero hP_an hP_ne]

/-- On the divisor support of the entire completion `ξ`, `zeroMult` coincides with
`Complex.zetaZeroMult`. -/
theorem zeroMult_eq_zetaZeroMult (ρ : Complex.ZetaZeroSupport) :
    zeroMult (ρ : ℂ) = Complex.zetaZeroMult ρ := by
  let i : Complex.ZetaZeroIdx := ⟨ρ, ⟨0, Complex.zetaZeroMult_pos ρ⟩⟩
  have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
  have hval : Complex.zetaZeroVal i = (ρ : ℂ) := Complex.zetaZeroVal_def i
  rw [hval] at hstrip
  have hne1 : (ρ : ℂ) ≠ 1 := fun h ↦ by simp [h] at hstrip
  have hord : meromorphicOrderAt TauCeti.LFunctions.zetaEntireCompletion (ρ : ℂ) =
      ((zeroMult (ρ : ℂ) : ℤ) : WithTop ℤ) := by
    rw [← meromorphicOrderAt_riemannZeta_eq_zetaEntireCompletion hstrip.1 hstrip.2.1,
      meromorphicOrderAt_riemannZeta_eq_zeroMult hne1]
    rfl
  have han : AnalyticOnNhd ℂ TauCeti.LFunctions.zetaEntireCompletion Set.univ :=
    fun z _ ↦ TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt z
  have hdiv :
      MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ (ρ : ℂ) =
        (zeroMult (ρ : ℂ) : ℤ) := by
    rw [han.meromorphicOn.divisor_apply (mem_univ _), hord]
    rfl
  have hint : (zeroMult (ρ : ℂ) : ℤ) = (Complex.zetaZeroMult ρ : ℤ) := by
    rw [Complex.intCast_zetaZeroMult ρ, hdiv]
  exact Int.ofNat.inj hint

/-- Zero multiplicity is preserved under reflection $\rho \mapsto 1 - \rho$ for non-trivial
zeros. -/
theorem zeroMult_one_sub {ρ : ℂ} (hρ : IsNontrivialZero ρ) :
    zeroMult (1 - ρ) = zeroMult ρ := by
  have h1ρ := hρ.one_sub
  have hord1 : meromorphicOrderAt TauCeti.LFunctions.zetaEntireCompletion (1 - ρ) =
      meromorphicOrderAt TauCeti.LFunctions.zetaEntireCompletion ρ := by
    have hcomp := meromorphicOrderAt_comp_of_deriv_ne_zero
      (f := TauCeti.LFunctions.zetaEntireCompletion) (g := fun z : ℂ ↦ 1 - z) (x := ρ)
      (by fun_prop) (by simp)
    have hfun : TauCeti.LFunctions.zetaEntireCompletion ∘ (fun z : ℂ ↦ 1 - z) =
        TauCeti.LFunctions.zetaEntireCompletion :=
      funext TauCeti.LFunctions.zetaEntireCompletion_one_sub
    rw [hfun] at hcomp
    exact hcomp.symm
  have heq : meromorphicOrderAt riemannZeta (1 - ρ) = meromorphicOrderAt riemannZeta ρ := by
    rw [meromorphicOrderAt_riemannZeta_eq_zetaEntireCompletion h1ρ.2.1 h1ρ.2.2, hord1,
      ← meromorphicOrderAt_riemannZeta_eq_zetaEntireCompletion hρ.2.1 hρ.2.2]
  rw [meromorphicOrderAt_riemannZeta_eq_zeroMult h1ρ.ne_one,
    meromorphicOrderAt_riemannZeta_eq_zeroMult hρ.ne_one] at heq
  exact Nat.cast_injective (WithTop.coe_eq_coe.mp heq)

/-- Zero multiplicity is preserved under complex conjugation for non-trivial zeros. -/
theorem zeroMult_conj {ρ : ℂ} (hρ : IsNontrivialZero ρ) :
    zeroMult (conj ρ) = zeroMult ρ := by
  have hcρ := hρ.conj
  have hordc : meromorphicOrderAt TauCeti.LFunctions.zetaEntireCompletion (conj ρ) =
      meromorphicOrderAt TauCeti.LFunctions.zetaEntireCompletion ρ := by
    have hfun : conj ∘ TauCeti.LFunctions.zetaEntireCompletion ∘ conj =
        TauCeti.LFunctions.zetaEntireCompletion := by
      ext z; simp
    have hord := TauCeti.meromorphicOrderAt_conj_conj
      (f := TauCeti.LFunctions.zetaEntireCompletion) (x := ρ)
    rw [hfun] at hord
    exact hord.symm
  have heq : meromorphicOrderAt riemannZeta (conj ρ) = meromorphicOrderAt riemannZeta ρ := by
    rw [meromorphicOrderAt_riemannZeta_eq_zetaEntireCompletion hcρ.2.1 hcρ.2.2, hordc,
      ← meromorphicOrderAt_riemannZeta_eq_zetaEntireCompletion hρ.2.1 hρ.2.2]
  rw [meromorphicOrderAt_riemannZeta_eq_zeroMult hcρ.ne_one,
    meromorphicOrderAt_riemannZeta_eq_zeroMult hρ.ne_one] at heq
  exact Nat.cast_injective (WithTop.coe_eq_coe.mp heq)

/-- `riemannZeta` has a simple pole at `s = 1`. -/
theorem meromorphicOrderAt_riemannZeta_one :
    meromorphicOrderAt riemannZeta 1 = ((-1 : ℤ) : WithTop ℤ) := by
  have hgerm : riemannZeta =ᶠ[𝓝[≠] (1 : ℂ)]
      completedRiemannZeta * (fun z : ℂ ↦ (Complex.Gammaℝ z)⁻¹) := by
    filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0))] with z hz
    simp only [Pi.mul_apply, riemannZeta_def_of_ne_zero hz, div_eq_mul_inv]
  have hGinv_an : AnalyticAt ℂ (fun z : ℂ ↦ (Complex.Gammaℝ z)⁻¹) 1 :=
    Complex.differentiable_Gammaℝ_inv.analyticAt 1
  have hGinv_ne : (Complex.Gammaℝ 1)⁻¹ ≠ 0 := by rw [Complex.Gammaℝ_one]; simp
  rw [meromorphicOrderAt_congr hgerm,
    meromorphicOrderAt_mul (TauCeti.meromorphic_completedRiemannZeta 1) hGinv_an.meromorphicAt,
    TauCeti.meromorphicOrderAt_completedRiemannZeta_one,
    meromorphicOrderAt_eq_zero_of_analyticAt hGinv_an hGinv_ne, add_zero]

private lemma meromorphicAt_Gammaℝ (s : ℂ) : MeromorphicAt Complex.Gammaℝ s := by
  have h := (Complex.differentiable_Gammaℝ_inv.analyticAt s).meromorphicAt.inv
  have heq : (fun z ↦ (Complex.Gammaℝ z)⁻¹)⁻¹ = Complex.Gammaℝ := funext fun _ ↦ inv_inv _
  rwa [heq] at h

private lemma meromorphicOrderAt_Gammaℝ_zero :
    meromorphicOrderAt Complex.Gammaℝ 0 = ((-1 : ℤ) : WithTop ℤ) := by
  let g : ℂ → ℂ := fun z ↦ (Complex.Gammaℝ z)⁻¹
  have hg_an : AnalyticAt ℂ g 0 := Complex.differentiable_Gammaℝ_inv.analyticAt 0
  have hg0 : g 0 = 0 := by
    have h0 : Complex.Gammaℝ 0 = 0 := Complex.Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩
    simp [g, h0]
  have hderiv : HasDerivAt g (2 : ℂ)⁻¹ 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine (Complex.Gammaℝ_residue_zero.inv₀ two_ne_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z _
    simp only [slope_def_field, g, hg0, sub_zero, div_eq_inv_mul, mul_inv]
  have hord_g : analyticOrderAt g 0 = 1 :=
    hg_an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hg0 (by rw [hderiv.deriv]; norm_num)
  have hm_g : meromorphicOrderAt g 0 = (1 : WithTop ℤ) := by
    rw [hg_an.meromorphicOrderAt_eq, hord_g]; rfl
  have heq : Complex.Gammaℝ = g⁻¹ := funext fun _ ↦ (inv_inv _).symm
  rw [heq, meromorphicOrderAt_inv, hm_g]; rfl

private lemma meromorphicOrderAt_Gammaℝ_neg_two_mul :
    ∀ n : ℕ, meromorphicOrderAt Complex.Gammaℝ (-(2 * (n : ℂ))) = ((-1 : ℤ) : WithTop ℤ)
  | 0 => by simpa using meromorphicOrderAt_Gammaℝ_zero
  | n + 1 => by
    let s : ℂ := -(2 * ((n + 1 : ℕ) : ℂ))
    have hs0 : s ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h
      simp only [s, Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, Complex.zero_re] at hre
      linarith [(by positivity : (0 : ℝ) < (n + 1 : ℕ))]
    let h : ℂ → ℂ := fun z ↦ 2 * (Real.pi : ℂ) / z
    have hh_an : AnalyticAt ℂ h s := analyticAt_const.div analyticAt_id hs0
    have hh_ne : h s ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) hs0
    have hgerm : Complex.Gammaℝ =ᶠ[𝓝[≠] s] h * (Complex.Gammaℝ ∘ (· + 2)) := by
      filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hs0)] with z hz
      simp only [Pi.mul_apply, Function.comp_apply, h]
      rw [Complex.Gammaℝ_add_two hz]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      field_simp [hz, hpi]
    change meromorphicOrderAt Complex.Gammaℝ s = ((-1 : ℤ) : WithTop ℤ)
    rw [meromorphicOrderAt_congr hgerm, meromorphicOrderAt_mul_of_ne_zero hh_an hh_ne,
      meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt,
      show s + 2 = -(2 * (n : ℂ)) by simp only [s, Nat.cast_add, Nat.cast_one]; ring]
    exact meromorphicOrderAt_Gammaℝ_neg_two_mul n

/-- Every trivial zero `-2(m + 1)` (`m : ℕ`) of `riemannZeta` is a simple zero. -/
theorem meromorphicOrderAt_riemannZeta_neg_two_mul_succ (m : ℕ) :
    meromorphicOrderAt riemannZeta (-(2 * (m + 1) : ℂ)) = (1 : WithTop ℤ) := by
  let s : ℂ := -(2 * (m + 1) : ℂ)
  have hs_re : s.re = -(2 * ((m : ℝ) + 1)) := by simp [s]
  have hs0 : s ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp only [hs_re, Complex.zero_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hs1 : s ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp only [hs_re, Complex.one_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hgerm : riemannZeta =ᶠ[𝓝[≠] s] completedRiemannZeta / Complex.Gammaℝ := by
    filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hs0)] with z hz
    simp only [Pi.div_apply, riemannZeta_def_of_ne_zero hz]
  have hcomp_an : AnalyticAt ℂ completedRiemannZeta s :=
    TauCeti.analyticAt_completedRiemannZeta hs0 hs1
  have hcomp_ne : completedRiemannZeta s ≠ 0 := by
    rw [← completedRiemannZeta_one_sub]
    have h1s_re : 1 < (1 - s).re := by
      simp only [Complex.sub_re, Complex.one_re, hs_re]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have h1s0 : 1 - s ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp only [Complex.zero_re] at this; linarith
    have hG := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
    have hmul := mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re h1s_re) hG
    rwa [riemannZeta_def_of_ne_zero h1s0, div_mul_cancel₀ _ hG] at hmul
  have hG_ord : meromorphicOrderAt Complex.Gammaℝ s = ((-1 : ℤ) : WithTop ℤ) := by
    rw [show s = -(2 * ((m + 1 : ℕ) : ℂ)) by simp [s]]
    exact meromorphicOrderAt_Gammaℝ_neg_two_mul (m + 1)
  change meromorphicOrderAt riemannZeta s = (1 : WithTop ℤ)
  rw [meromorphicOrderAt_congr hgerm,
    meromorphicOrderAt_div hcomp_an.meromorphicAt (meromorphicAt_Gammaℝ s),
    meromorphicOrderAt_eq_zero_of_analyticAt hcomp_an hcomp_ne, hG_ord]
  rfl

/-- Every trivial zero `-2(m + 1)` has natural multiplicity `1`. -/
theorem zeroMult_neg_two_mul_succ (m : ℕ) :
    zeroMult (-(2 * (m + 1) : ℂ)) = 1 := by
  have hs1 : (-(2 * (m + 1) : ℂ)) ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.add_im, Complex.natCast_im,
      Complex.one_im, add_zero, mul_zero, sub_zero] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h := meromorphicOrderAt_riemannZeta_neg_two_mul_succ m
  rw [meromorphicOrderAt_riemannZeta_eq_zeroMult hs1] at h
  exact Int.ofNat.inj (WithTop.coe_eq_coe.mp h)

/-- Complete classification of the zeros of `riemannZeta` away from the pole `1`: every zero is
either a non-trivial zero in the open critical strip or a negative even integer `-2m` (`m ≥ 1`). -/
theorem riemannZeta_eq_zero_iff_nontrivial_or_trivial {s : ℂ} (hs1 : s ≠ 1) :
    riemannZeta s = 0 ↔ IsNontrivialZero s ∨ ∃ m : ℕ, 1 ≤ m ∧ s = -(2 * (m : ℂ)) := by
  constructor
  · intro hζ
    by_cases hre1 : 1 ≤ s.re
    · exact absurd ((Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero
        (by linarith) hs1).mpr hζ) (Complex.zetaEntireCompletion_ne_zero_of_one_le_re hre1)
    · by_cases hre0 : 0 < s.re
      · exact Or.inl ⟨hζ, hre0, lt_of_not_ge hre1⟩
      · right
        obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos (not_lt.mp hre0)).mp hζ
        refine ⟨n + 1, Nat.succ_pos n, ?_⟩
        rw [hn]; push_cast; ring
  · rintro (h | ⟨m, hm, rfl⟩)
    · exact h.1
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [show -(2 * ((k + 1 : ℕ) : ℂ)) = -2 * ((k : ℂ) + 1) by push_cast; ring]
      exact riemannZeta_neg_two_mul_nat_add_one k

/-- Only finitely many distinct non-trivial zeros have imaginary part in a compact interval
`[a, b]`. -/
theorem finite_nontrivialZeros_im_mem_Icc (a b : ℝ) :
    {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.im ∈ Set.Icc a b}.Finite := by
  refine ((Complex.finite_zetaZeroIdx_im_mem_Icc a b).image Complex.zetaZeroVal).subset ?_
  rintro ρ ⟨hρ, him⟩
  obtain ⟨i, rfl⟩ := (isNontrivialZero_iff_exists_zetaZeroIdx ρ).mp hρ
  exact ⟨i, him, rfl⟩

/-- Only finitely many distinct non-trivial zeros satisfy `|ρ.im - T| ≤ U`. -/
theorem finite_nontrivialZeros_abs_im_sub_le (T U : ℝ) :
    {ρ : ℂ | IsNontrivialZero ρ ∧ |ρ.im - T| ≤ U}.Finite := by
  have heq : {ρ : ℂ | IsNontrivialZero ρ ∧ |ρ.im - T| ≤ U} =
      {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.im ∈ Set.Icc (T - U) (T + U)} := by
    ext ρ
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_sub_le_iff]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  rw [heq]
  exact finite_nontrivialZeros_im_mem_Icc (T - U) (T + U)

/-- Converting a sum over multiplicity-expanded `Complex.ZetaZeroIdx` in an imaginary-part band
`[a, b]` into a `zeroMult`-weighted sum over the distinct non-trivial zeros in that band. -/
theorem sum_zetaZeroVal_Icc_eq_sum_zeroMult {E : Type*} [AddCommMonoid E] (a b : ℝ) (f : ℂ → E) :
    ∑ i ∈ (Complex.finite_zetaZeroIdx_im_mem_Icc a b).toFinset, f (Complex.zetaZeroVal i) =
      ∑ ρ ∈ (finite_nontrivialZeros_im_mem_Icc a b).toFinset, zeroMult ρ • f ρ := by
  classical
  let S_idx := (Complex.finite_zetaZeroIdx_im_mem_Icc a b).toFinset
  let S_zero := (finite_nontrivialZeros_im_mem_Icc a b).toFinset
  have hmaps : ∀ i ∈ S_idx, Complex.zetaZeroVal i ∈ S_zero := by
    intro i hi
    simp only [S_idx, Finite.mem_toFinset, Set.mem_ofPred_eq] at hi
    simp only [S_zero, Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨(isNontrivialZero_iff_exists_zetaZeroIdx _).mpr ⟨i, rfl⟩, hi⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  have hρ_mem : IsNontrivialZero ρ ∧ ρ.im ∈ Set.Icc a b := by
    simpa only [Finite.mem_toFinset, Set.mem_ofPred_eq] using hρ
  have hdiv : MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ ≠ 0 :=
    (Complex.divisor_zetaEntireCompletion_ne_zero_iff ρ).mpr
      ((isNontrivialZero_iff_zetaEntireCompletion_eq_zero ρ).mp hρ_mem.1)
  let s : Complex.ZetaZeroSupport := ⟨ρ, hdiv⟩
  let emb : Fin (Complex.zetaZeroMult s) ↪ Complex.ZetaZeroIdx :=
    ⟨fun k ↦ ⟨s, k⟩, fun _ _ h ↦ by cases h; rfl⟩
  have hfib : S_idx.filter (fun i ↦ Complex.zetaZeroVal i = ρ) = Finset.univ.map emb := by
    ext ⟨s', k⟩
    simp only [Finset.mem_filter, S_idx, Finite.mem_toFinset, Set.mem_ofPred_eq,
      Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hval⟩
      rw [Complex.zetaZeroVal_def] at hval
      have hss' : s' = s := Subtype.ext hval
      subst hss'
      exact ⟨k, rfl⟩
    · rintro ⟨k', hk'⟩
      cases hk'
      exact ⟨by simpa [Complex.zetaZeroVal_def] using hρ_mem.2, Complex.zetaZeroVal_def _⟩
  rw [hfib, Finset.sum_map]
  have hconst : ∀ k : Fin (Complex.zetaZeroMult s),
      f (Complex.zetaZeroVal (emb k)) = f ρ := fun k ↦ by
    rw [Complex.zetaZeroVal_def]
    rfl
  simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← zeroMult_eq_zetaZeroMult s]

/-- The multiplicity-weighted count of distinct non-trivial zeros in `Im ρ ∈ [a, b]` equals the
cardinality of the corresponding `Complex.ZetaZeroIdx` finset. -/
theorem sum_zeroMult_Icc_eq_card_zetaZeroIdx (a b : ℝ) :
    ∑ ρ ∈ (finite_nontrivialZeros_im_mem_Icc a b).toFinset, zeroMult ρ =
      (Complex.finite_zetaZeroIdx_im_mem_Icc a b).toFinset.card := by
  simpa using (sum_zetaZeroVal_Icc_eq_sum_zeroMult a b (fun _ : ℂ ↦ (1 : ℕ))).symm

/-! ### 2. Appendix A1 zero-counting bound in horizontal bands -/

/-- Uniform zero-counting bound in horizontal bands `Im ρ ∈ [T - U, T + U]` for arbitrary
`T ∈ ℝ` and `U ≥ 0`. -/
theorem exists_zeroCount_Icc_le_of_nonneg :
    ∃ C > 0, ∀ T U : ℝ, 0 ≤ U →
      ((Complex.finite_zetaZeroIdx_im_mem_Icc (T - U) (T + U)).toFinset.card : ℝ) ≤
        C * (U + 1) * Real.log (|T| + U + 2) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := Complex.exists_zeroCount_strip_unit_le
  refine ⟨6 * C₀, by positivity, fun T U hU ↦ ?_⟩
  let N : ℕ := ⌊2 * U⌋₊ + 1
  have hsub : (Complex.finite_zetaZeroIdx_im_mem_Icc (T - U) (T + U)).toFinset ⊆
      (Finset.range N).biUnion fun k ↦
        (Complex.finite_zetaZeroIdx_im_mem_Icc (T - U + (k : ℝ))
          (T - U + (k : ℝ) + 1)).toFinset := by
    intro i hi
    simp only [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc] at hi
    let k : ℕ := ⌊(Complex.zetaZeroVal i).im - (T - U)⌋₊
    have hk_lt : k < N := by
      have hle : k ≤ ⌊2 * U⌋₊ := Nat.floor_mono (by linarith [hi.2])
      omega
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
    simp only [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc]
    have hfl := Nat.floor_le (by linarith [hi.1] : 0 ≤ (Complex.zetaZeroVal i).im - (T - U))
    exact ⟨by linarith, by linarith [Nat.lt_floor_add_one ((Complex.zetaZeroVal i).im - (T - U))]⟩
  have hcard :
      ((Complex.finite_zetaZeroIdx_im_mem_Icc (T - U) (T + U)).toFinset.card : ℝ) ≤
        ∑ k ∈ Finset.range N,
          ((Complex.finite_zetaZeroIdx_im_mem_Icc (T - U + (k : ℝ))
            (T - U + (k : ℝ) + 1)).toFinset.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hlog_bd : ∀ k ∈ Finset.range N,
      Real.log (|T - U + (k : ℝ)| + 6) ≤ 3 * Real.log (|T| + U + 2) := by
    intro k hk
    have hk_le : (k : ℝ) ≤ 2 * U := by
      have hk_nat : k ≤ ⌊2 * U⌋₊ := by have := Finset.mem_range.mp hk; omega
      exact (Nat.cast_le.mpr hk_nat).trans (Nat.floor_le (by linarith))
    have habs : |T - U + (k : ℝ)| ≤ |T| + U := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le T, le_abs_self T, Nat.cast_nonneg (α := ℝ) k]
    have hpow : |T - U + (k : ℝ)| + 6 ≤ (|T| + U + 2) ^ 3 := by
      nlinarith [abs_nonneg T, sq_nonneg (|T| + U)]
    calc Real.log (|T - U + (k : ℝ)| + 6) ≤ Real.log ((|T| + U + 2) ^ 3) :=
          Real.log_le_log (by positivity) hpow
      _ = 3 * Real.log (|T| + U + 2) := by rw [Real.log_pow]; norm_num
  have hsum_le :
      ∑ k ∈ Finset.range N,
          ((Complex.finite_zetaZeroIdx_im_mem_Icc (T - U + (k : ℝ))
            (T - U + (k : ℝ) + 1)).toFinset.card : ℝ) ≤
        (N : ℝ) * (3 * C₀ * Real.log (|T| + U + 2)) := by
    calc _ ≤ ∑ k ∈ Finset.range N, C₀ * Real.log (|T - U + (k : ℝ)| + 6) :=
          Finset.sum_le_sum fun k _ ↦ hC₀ (T - U + (k : ℝ))
      _ ≤ ∑ _k ∈ Finset.range N, (3 * C₀ * Real.log (|T| + U + 2)) :=
          Finset.sum_le_sum fun k hk ↦ by
            have := mul_le_mul_of_nonneg_left (hlog_bd k hk) hC₀_pos.le; linarith
      _ = (N : ℝ) * (3 * C₀ * Real.log (|T| + U + 2)) := by simp
  have hN_le : (N : ℝ) ≤ 2 * (U + 1) := by
    have hfl := Nat.floor_le (by linarith : 0 ≤ 2 * U)
    simp only [N, Nat.cast_add, Nat.cast_one]; linarith
  have hlog_nn : 0 ≤ Real.log (|T| + U + 2) := Real.log_nonneg (by linarith [abs_nonneg T])
  calc _ ≤ (N : ℝ) * (3 * C₀ * Real.log (|T| + U + 2)) := hcard.trans hsum_le
    _ ≤ (2 * (U + 1)) * (3 * C₀ * Real.log (|T| + U + 2)) :=
        mul_le_mul_of_nonneg_right hN_le (by positivity)
    _ = 6 * C₀ * (U + 1) * Real.log (|T| + U + 2) := by ring

/-- Zero-counting bound in horizontal bands `|γ' - T| ≤ U` for `T ≥ 2` and `U ≥ 1`
(counted with multiplicity via `Complex.ZetaZeroIdx`). -/
theorem exists_zeroCount_Icc_le :
    ∃ C > 0, ∀ T U : ℝ, 2 ≤ T → 1 ≤ U →
      ((Complex.finite_zetaZeroIdx_im_mem_Icc (T - U) (T + U)).toFinset.card : ℝ) ≤
        C * (U + 1) * Real.log (T + U + 2) := by
  obtain ⟨C, hC, hbd⟩ := exists_zeroCount_Icc_le_of_nonneg
  exact ⟨C, hC, fun T U hT hU ↦ by
    simpa [abs_of_nonneg (by linarith : 0 ≤ T)] using hbd T U (by linarith)⟩

/-- Multiplicity-weighted zero-counting bound over distinct non-trivial zeros with
`|ρ.im - T| ≤ U` for arbitrary `T ∈ ℝ` and `U ≥ 0`. -/
theorem exists_sum_zeroMult_abs_sub_le_of_nonneg :
    ∃ C > 0, ∀ T U : ℝ, 0 ≤ U →
      ((∑ ρ ∈ (finite_nontrivialZeros_abs_im_sub_le T U).toFinset, zeroMult ρ : ℕ) : ℝ) ≤
        C * (U + 1) * Real.log (|T| + U + 2) := by
  obtain ⟨C, hC, hbd⟩ := exists_zeroCount_Icc_le_of_nonneg
  refine ⟨C, hC, fun T U hU ↦ ?_⟩
  have hfin_eq : (finite_nontrivialZeros_abs_im_sub_le T U).toFinset =
      (finite_nontrivialZeros_im_mem_Icc (T - U) (T + U)).toFinset := by
    ext ρ; simp only [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc, abs_sub_le_iff]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  rw [hfin_eq, sum_zeroMult_Icc_eq_card_zetaZeroIdx]
  exact hbd T U hU

/-- Multiplicity-weighted zero-counting bound over distinct non-trivial zeros with
`|ρ.im - T| ≤ U` for `T ≥ 2` and `U ≥ 1`. -/
theorem exists_sum_zeroMult_abs_sub_le :
    ∃ C > 0, ∀ T U : ℝ, 2 ≤ T → 1 ≤ U →
      ((∑ ρ ∈ (finite_nontrivialZeros_abs_im_sub_le T U).toFinset, zeroMult ρ : ℕ) : ℝ) ≤
        C * (U + 1) * Real.log (T + U + 2) := by
  obtain ⟨C, hC, hbd⟩ := exists_sum_zeroMult_abs_sub_le_of_nonneg
  exact ⟨C, hC, fun T U hT hU ↦ by
    simpa [abs_of_nonneg (by linarith : 0 ≤ T)] using hbd T U (by linarith)⟩

/-- Distinct non-trivial zero count bound in `|ρ.im - T| ≤ U` for `T ≥ 2` and `U ≥ 1`. -/
theorem exists_card_nontrivialZeros_abs_sub_le :
    ∃ C > 0, ∀ T U : ℝ, 2 ≤ T → 1 ≤ U →
      (((finite_nontrivialZeros_abs_im_sub_le T U).toFinset.card : ℕ) : ℝ) ≤
        C * (U + 1) * Real.log (T + U + 2) := by
  obtain ⟨C, hC, hbd⟩ := exists_sum_zeroMult_abs_sub_le
  refine ⟨C, hC, fun T U hT hU ↦ ?_⟩
  have hle : (finite_nontrivialZeros_abs_im_sub_le T U).toFinset.card ≤
      ∑ ρ ∈ (finite_nontrivialZeros_abs_im_sub_le T U).toFinset, zeroMult ρ := by
    calc _ = ∑ _ρ ∈ (finite_nontrivialZeros_abs_im_sub_le T U).toFinset, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun ρ hρ ↦ by
          simp only [Finite.mem_toFinset, Set.mem_ofPred_eq] at hρ
          exact Nat.succ_le_of_lt ((zeroMult_pos_iff hρ.1.ne_one).mpr hρ.1.1)
  exact (Nat.cast_le.mpr hle).trans (hbd T U hT hU)

/-! ### 3. Vertical-strip bound for `ζ'/ζ` away from zeros and the pole -/

private lemma one_le_log_three_add_abs (t : ℝ) : 1 ≤ Real.log (3 + |t|) := by
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (3 + |t|) :=
        Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, abs_nonneg t])

private lemma norm_digamma_le_of_re_mem_Icc {z : ℂ} {R t : ℝ}
    (h1 : 1 ≤ z.re) (hR : z.re ≤ R) (him : |z.im| ≤ |t|) :
    ‖Complex.digamma z‖ ≤ (5 + Real.log R + Real.pi + 1) * Real.log (3 + |t|) := by
  have hR1 : 1 ≤ R := h1.trans hR
  have hL1 := one_le_log_three_add_abs t
  have hz_ge : 1 ≤ ‖z‖ := h1.trans (Complex.re_le_norm z)
  have harg : |z.arg| ≤ Real.pi - Real.pi / 2 := by
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Complex.abs_arg_le_pi_div_two_iff]
    linarith
  have hsec := Complex.norm_digamma_sub_log_le_of_abs_arg_le
    (s := z) (δ := Real.pi / 2) (by positivity) (by linarith [Real.pi_pos]) harg
  rw [Real.cos_pi_div_two] at hsec
  have hsec' : ‖Complex.digamma z - Complex.log z‖ ≤ 5 := by
    refine hsec.trans ?_
    rw [show (1 + 4 / (1 - (0 : ℝ)) ^ 2) / ‖z‖ = 5 / ‖z‖ by norm_num, div_le_iff₀ (by linarith)]
    linarith
  have hz_le : ‖z‖ ≤ R * (3 + |t|) := by
    have h1' := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg (by linarith)] at h1'
    nlinarith [abs_nonneg t]
  have hlog_norm : Real.log ‖z‖ ≤ Real.log R + Real.log (3 + |t|) :=
    (Real.log_le_log (by linarith) hz_le).trans_eq
      (Real.log_mul (by linarith) (by linarith [abs_nonneg t]))
  have hlogz : ‖Complex.log z‖ ≤ Real.log R + Real.log (3 + |t|) + Real.pi := by
    have htri := Complex.norm_le_abs_re_add_abs_im (Complex.log z)
    rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg hz_ge)] at htri
    linarith [Complex.abs_arg_le_pi z]
  have hlogR_nn := Real.log_nonneg hR1
  have hpi_nn := Real.pi_pos.le
  calc ‖Complex.digamma z‖ = ‖(Complex.digamma z - Complex.log z) + Complex.log z‖ := by ring_nf
    _ ≤ ‖Complex.digamma z - Complex.log z‖ + ‖Complex.log z‖ := norm_add_le _ _
    _ ≤ (5 + Real.log R + Real.pi) + Real.log (3 + |t|) := by linarith
    _ ≤ (5 + Real.log R + Real.pi) * Real.log (3 + |t|) + 1 * Real.log (3 + |t|) := by nlinarith
    _ = (5 + Real.log R + Real.pi + 1) * Real.log (3 + |t|) := by ring

private lemma neg_logDeriv_riemannZeta_eq_hadamard_shift {s : ℂ}
    (hs : ∀ n : ℕ, s ≠ -(2 * (n : ℂ))) (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    -logDeriv riemannZeta s =
      (s - 1)⁻¹ - (Real.log Real.pi : ℂ) / 2 + Complex.digamma (s / 2 + 1) / 2 -
        (1 / 2 : ℂ) * ∑' i : Complex.ZetaZeroIdx,
          ((s - Complex.zetaZeroVal i)⁻¹ + (s - (1 - Complex.zetaZeroVal i))⁻¹) := by
  have hs_half : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := fun m hm ↦ hs m (by linear_combination 2 * hm)
  have hs0 : s ≠ 0 := by simpa using hs 0
  have hcancel : s⁻¹ + Complex.digamma (s / 2) / 2 = Complex.digamma (s / 2 + 1) / 2 := by
    rw [Complex.digamma_apply_add_one (s / 2) hs_half, add_div,
      show (s / 2)⁻¹ / 2 = s⁻¹ by field_simp [hs0], add_comm]
  rw [Complex.neg_logDeriv_riemannZeta_eq_hadamard hs hs1 hζ]
  linear_combination hcancel

private lemma sum_far_zero_diff_le {C₀ : ℝ} (hC₀_pos : 0 < C₀)
    (hC₀ : ∀ t : ℝ, ((Complex.finite_zetaZeroIdx_im_mem_Icc t (t + 1)).toFinset.card : ℝ) ≤
      C₀ * Real.log (|t| + 6))
    {w w₀ : ℂ} {D t : ℝ} (hD_pos : 0 < D) (hw_im : w.im = t) (hw₀_im : w₀.im = t)
    (hw0w : ‖w₀ - w‖ ≤ D) (G : Finset Complex.ZetaZeroIdx)
    (hG : ∀ i ∈ G, 1 ≤ |t - (Complex.zetaZeroVal i).im|) :
    ∑ i ∈ G, ‖(w - Complex.zetaZeroVal i)⁻¹ - (w₀ - Complex.zetaZeroVal i)⁻¹‖ ≤
      2 * C₀ * D *
        (3 * (∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹) +
          2 * (∑' n : ℕ, ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹)) *
        Real.log (3 + |t|) := by
  let L : ℝ := Real.log (3 + |t|)
  have hL1 := one_le_log_three_add_abs t
  have hsum2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hsum32 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  let S₂ : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹
  let S₃₂ : ℝ := ∑' n : ℕ, ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹
  let key : Complex.ZetaZeroIdx → ℕ := fun i ↦ ⌊|t - (Complex.zetaZeroVal i).im|⌋₊
  let M : ℕ := (G.image key).sup id
  have hmaps : ∀ i ∈ G, key i ∈ Finset.Icc 1 M := fun i hi ↦
    Finset.mem_Icc.mpr ⟨(Nat.le_floor_iff (abs_nonneg _)).mpr (by simpa using hG i hi),
      Finset.le_sup (f := id) (Finset.mem_image_of_mem key hi)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber (n : ℕ) (hn : n ∈ Finset.Icc 1 M) :
      ∑ i ∈ G.filter (fun i ↦ key i = n),
          ‖(w - Complex.zetaZeroVal i)⁻¹ - (w₀ - Complex.zetaZeroVal i)⁻¹‖ ≤
        2 * C₀ * D * ((L + 2) * ((n : ℝ) ^ (2 : ℝ))⁻¹ + 2 * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) := by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hterm_n : ∀ i ∈ G.filter (fun i ↦ key i = n),
        ‖(w - Complex.zetaZeroVal i)⁻¹ - (w₀ - Complex.zetaZeroVal i)⁻¹‖ ≤ D / (n : ℝ) ^ 2 := by
      intro i hi
      have hdist_ge : (n : ℝ) ≤ |t - (Complex.zetaZeroVal i).im| := by
        rw [← (Finset.mem_filter.mp hi).2]; exact Nat.floor_le (abs_nonneg _)
      have hw_ge : (n : ℝ) ≤ ‖w - Complex.zetaZeroVal i‖ :=
        hdist_ge.trans (by simpa [Complex.sub_im, hw_im] using
          Complex.abs_im_le_norm (w - Complex.zetaZeroVal i))
      have hw₀_ge : (n : ℝ) ≤ ‖w₀ - Complex.zetaZeroVal i‖ :=
        hdist_ge.trans (by simpa [Complex.sub_im, hw₀_im] using
          Complex.abs_im_le_norm (w₀ - Complex.zetaZeroVal i))
      have hw_ne : w - Complex.zetaZeroVal i ≠ 0 := norm_pos_iff.mp (by linarith)
      have hw₀_ne : w₀ - Complex.zetaZeroVal i ≠ 0 := norm_pos_iff.mp (by linarith)
      have hdiff_eq : (w - Complex.zetaZeroVal i)⁻¹ - (w₀ - Complex.zetaZeroVal i)⁻¹ =
          (w₀ - w) / ((w - Complex.zetaZeroVal i) * (w₀ - Complex.zetaZeroVal i)) := by
        field_simp [hw_ne, hw₀_ne]; ring
      rw [hdiff_eq, norm_div, norm_mul]
      calc _ ≤ D / ((n : ℝ) * (n : ℝ)) :=
            div_le_div₀ hD_pos.le hw0w (by positivity)
              (mul_le_mul hw_ge hw₀_ge (by positivity) (by linarith))
        _ = D / (n : ℝ) ^ 2 := by ring
    let F_hi := (Complex.finite_zetaZeroIdx_im_mem_Icc (t + n) (t + n + 1)).toFinset
    let F_lo := (Complex.finite_zetaZeroIdx_im_mem_Icc (t - n - 1) (t - n - 1 + 1)).toFinset
    have hsub_n : G.filter (fun i ↦ key i = n) ⊆ F_hi ∪ F_lo := by
      intro i hi
      have hki : key i = n := (Finset.mem_filter.mp hi).2
      have hlo : (n : ℝ) ≤ |t - (Complex.zetaZeroVal i).im| := by
        rw [← hki]; exact Nat.floor_le (abs_nonneg _)
      have hhi : |t - (Complex.zetaZeroVal i).im| < (n : ℝ) + 1 := by
        rw [← hki]; exact Nat.lt_floor_add_one _
      simp only [Finset.mem_union, F_hi, F_lo, Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc]
      rcases le_or_gt (Complex.zetaZeroVal i).im t with hle | hgt
      · rw [abs_of_nonneg (by linarith)] at hlo hhi; exact Or.inr ⟨by linarith, by linarith⟩
      · rw [abs_of_neg (by linarith)] at hlo hhi; exact Or.inl ⟨by linarith, by linarith⟩
    have hcard_n : ((G.filter (fun i ↦ key i = n)).card : ℝ) ≤
        2 * C₀ * Real.log (|t| + (n : ℝ) + 7) := by
      have hc : ((G.filter (fun i ↦ key i = n)).card : ℝ) ≤ (F_hi.card : ℝ) + (F_lo.card : ℝ) :=
        by exact_mod_cast (Finset.card_le_card hsub_n).trans (Finset.card_union_le _ _)
      have hl_hi : Real.log (|t + n| + 6) ≤ Real.log (|t| + (n : ℝ) + 7) :=
        Real.log_le_log (by positivity) (by
          have := abs_add_le t (n : ℝ)
          rw [abs_of_nonneg hn_pos.le] at this; linarith)
      have hl_lo : Real.log (|t - n - 1| + 6) ≤ Real.log (|t| + (n : ℝ) + 7) := by
        have habs : |t - (n : ℝ) - 1| ≤ |t| + (n : ℝ) + 1 := by
          rw [abs_le]; constructor <;> linarith [neg_abs_le t, le_abs_self t]
        exact Real.log_le_log (by positivity) (by linarith)
      have hc1 := (hC₀ (t + n)).trans (mul_le_mul_of_nonneg_left hl_hi hC₀_pos.le)
      have hc2 := (hC₀ (t - n - 1)).trans (mul_le_mul_of_nonneg_left hl_lo hC₀_pos.le)
      linarith
    have hlog_n : Real.log (|t| + (n : ℝ) + 7) ≤ L + 2 + 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hprod : |t| + (n : ℝ) + 7 ≤ (3 + |t|) * (3 * (n : ℝ)) := by nlinarith [abs_nonneg t]
      have hlog3 : Real.log 3 ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hlogn : Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
        have hsq : Real.log ((n : ℝ) ^ ((1 : ℝ) / 2)) = (1 / 2 : ℝ) * Real.log (n : ℝ) :=
          Real.log_rpow hn_pos _
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 2))]
      calc Real.log (|t| + (n : ℝ) + 7)
          ≤ Real.log ((3 + |t|) * (3 * (n : ℝ))) := Real.log_le_log (by positivity) hprod
        _ = L + (Real.log 3 + Real.log (n : ℝ)) := by
            rw [Real.log_mul (by linarith [abs_nonneg t]) (by positivity),
              Real.log_mul (by norm_num) hn_pos.ne']
        _ ≤ L + 2 + 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by linarith
    have hpow_simp : (n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) ^ 2 = ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hn_pos.le,
        ← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
      congr 1; norm_num
    have hpow2 : (1 : ℝ) / (n : ℝ) ^ 2 = ((n : ℝ) ^ (2 : ℝ))⁻¹ := by
      rw [one_div, ← Real.rpow_natCast (n : ℝ) 2]; norm_num
    calc _ ≤ ∑ _i ∈ G.filter (fun i ↦ key i = n), (D / (n : ℝ) ^ 2) := Finset.sum_le_sum hterm_n
      _ = ((G.filter (fun i ↦ key i = n)).card : ℝ) * (D / (n : ℝ) ^ 2) := by simp
      _ ≤ (2 * C₀ * Real.log (|t| + (n : ℝ) + 7)) * (D / (n : ℝ) ^ 2) := by gcongr
      _ ≤ (2 * C₀ * (L + 2 + 2 * (n : ℝ) ^ ((1 : ℝ) / 2))) * (D / (n : ℝ) ^ 2) := by gcongr
      _ = 2 * C₀ * D * ((L + 2) * (1 / (n : ℝ) ^ 2) +
            2 * ((n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) ^ 2)) := by ring
      _ = 2 * C₀ * D * ((L + 2) * ((n : ℝ) ^ (2 : ℝ))⁻¹ +
            2 * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) := by rw [hpow2, hpow_simp]
  have hs1_le : ∑ n ∈ Finset.Icc 1 M, ((n : ℝ) ^ (2 : ℝ))⁻¹ ≤ S₂ :=
    hsum2.sum_le_tsum _ (fun _ _ ↦ by positivity)
  have hs2_le : ∑ n ∈ Finset.Icc 1 M, ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ ≤ S₃₂ :=
    hsum32.sum_le_tsum _ (fun _ _ ↦ by positivity)
  have hS_pos : 0 ≤ 2 * C₀ * D := by positivity
  calc _ ≤ ∑ n ∈ Finset.Icc 1 M, 2 * C₀ * D * ((L + 2) * ((n : ℝ) ^ (2 : ℝ))⁻¹ +
          2 * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) := Finset.sum_le_sum hfiber
    _ = 2 * C₀ * D * ((L + 2) * (∑ n ∈ Finset.Icc 1 M, ((n : ℝ) ^ (2 : ℝ))⁻¹) +
          2 * (∑ n ∈ Finset.Icc 1 M, ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * C₀ * D * ((L + 2) * S₂ + 2 * S₃₂) := by gcongr
    _ ≤ 2 * C₀ * D * (3 * S₂ + 2 * S₃₂) * L := by
        have hS2_nn : 0 ≤ S₂ := tsum_nonneg fun _ ↦ by positivity
        have hS32_nn : 0 ≤ S₃₂ := tsum_nonneg fun _ ↦ by positivity
        have h1 : (L + 2) * S₂ + 2 * S₃₂ ≤ (3 * S₂ + 2 * S₃₂) * L := by nlinarith
        linarith [mul_le_mul_of_nonneg_left h1 hS_pos]

private lemma norm_digamma_half_add_one_le_of_separated {A B c₀ : ℝ} (hc₀ : 0 < c₀)
    {w : ℂ} (hAw : A ≤ w.re) (hwB : w.re ≤ B)
    (hw_np : ∀ n : ℕ, w ≠ -(2 * (n : ℂ)))
    (hsep0 : ∀ ρ : ℂ, riemannZeta ρ = 0 → c₀ / Real.log (3 + |w.im|) ≤ ‖w - ρ‖) :
    let N : ℕ := Nat.ceil (max 0 (-A / 2))
    let R₁ : ℝ := B / 2 + 1 + (N : ℝ)
    ‖Complex.digamma (w / 2 + 1)‖ ≤
      ((5 + Real.log R₁ + Real.pi + 1) + 2 * (N : ℝ) / c₀) * Real.log (3 + |w.im|) := by
  intro N R₁
  set t : ℝ := w.im
  set L : ℝ := Real.log (3 + |t|)
  have hL1 : 1 ≤ L := one_le_log_three_add_abs t
  have hL_pos : 0 < L := by linarith
  have hN_ge : -A / 2 ≤ (N : ℝ) := (le_max_right 0 (-A / 2)).trans (Nat.le_ceil _)
  have hw_shift_np : ∀ m : ℕ, w / 2 + 1 ≠ -(m : ℂ) := fun m hm ↦
    hw_np (m + 1) (by push_cast; linear_combination 2 * hm)
  have hrew : Complex.digamma (w / 2 + 1) =
      Complex.digamma (w / 2 + 1 + (N : ℂ)) -
        ∑ k ∈ Finset.range N, (w / 2 + 1 + (k : ℂ))⁻¹ := by
    linear_combination -(Complex.digamma_apply_add_nat hw_shift_np N)
  have hre_lo : 1 ≤ (w / 2 + 1 + (N : ℂ)).re := by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.natCast_re]
    linarith
  have hre_hi : (w / 2 + 1 + (N : ℂ)).re ≤ R₁ := by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.natCast_re]
    dsimp only [R₁]; linarith
  have him_eq : (w / 2 + 1 + (N : ℂ)).im = t / 2 := by
    simp only [Complex.add_im, Complex.div_ofNat_im, Complex.one_im, Complex.natCast_im,
      add_zero, t]
  have him_le : |(w / 2 + 1 + (N : ℂ)).im| ≤ |t| := by
    rw [him_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg t]
  have hd1 := norm_digamma_le_of_re_mem_Icc hre_lo hre_hi him_le
  have hsep_pos : 0 < c₀ / L := div_pos hc₀ hL_pos
  have hsum_pole : ‖∑ k ∈ Finset.range N, (w / 2 + 1 + (k : ℂ))⁻¹‖ ≤ (2 * (N : ℝ) / c₀) * L := by
    calc _ ≤ ∑ k ∈ Finset.range N, ‖(w / 2 + 1 + (k : ℂ))⁻¹‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range N, (2 * L / c₀) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hsep_k := hsep0 _ (riemannZeta_neg_two_mul_nat_add_one k)
          have heq_k : w / 2 + 1 + (k : ℂ) = (w - (-2 * ((k : ℂ) + 1))) / 2 := by ring
          rw [heq_k, norm_inv, norm_div, Complex.norm_two]
          calc (‖w - (-2 * ((k : ℂ) + 1))‖ / 2)⁻¹
              = 2 * ‖w - (-2 * ((k : ℂ) + 1))‖⁻¹ := by field_simp
            _ ≤ 2 * (c₀ / L)⁻¹ := by gcongr
            _ = 2 * L / c₀ := by field_simp
      _ = (2 * (N : ℝ) / c₀) * L := by simp; ring
  have hsub_dig : ‖Complex.digamma (w / 2 + 1 + (N : ℂ)) -
        ∑ k ∈ Finset.range N, (w / 2 + 1 + (k : ℂ))⁻¹‖ ≤
      ‖Complex.digamma (w / 2 + 1 + (N : ℂ))‖ +
        ‖∑ k ∈ Finset.range N, (w / 2 + 1 + (k : ℂ))⁻¹‖ := norm_sub_le _ _
  rw [hrew]
  linarith

private lemma norm_digamma_half_add_one_ref_le {σ₀ t : ℝ} (hσ₀ : 0 ≤ σ₀) :
    ‖Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2 + 1)‖ ≤
      (5 + Real.log (σ₀ / 2 + 1) + Real.pi + 1) * Real.log (3 + |t|) := by
  have hre : (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2 + 1).re = σ₀ / 2 + 1 := by
    simp [Complex.add_re, Complex.div_ofNat_re, Complex.mul_re]
  have him : (((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2 + 1).im = t / 2 := by
    simp [Complex.add_im, Complex.div_ofNat_im, Complex.mul_im]
  have him_le : |(((σ₀ : ℂ) + (t : ℂ) * Complex.I) / 2 + 1).im| ≤ |t| := by
    rw [him, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg t]
  exact norm_digamma_le_of_re_mem_Icc (by linarith) hre.le him_le

/-- Uniform logarithmic-derivative bound on a fixed vertical strip `A ≤ Re w ≤ B` at points
separated from the pole `1` and all zeros (trivial and non-trivial) of `riemannZeta` by at least
`c₀ / log (3 + |Im w|)`. -/
theorem norm_logDeriv_riemannZeta_le_of_separated {A B c₀ : ℝ} (hAB : A < B) (hc₀ : 0 < c₀) :
    ∃ C > 0, ∀ w : ℂ, A ≤ w.re → w.re ≤ B →
      c₀ / Real.log (3 + |w.im|) ≤ ‖w - 1‖ →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → c₀ / Real.log (3 + |w.im|) ≤ ‖w - ρ‖) →
      ‖logDeriv riemannZeta w‖ ≤ C * (Real.log (3 + |w.im|)) ^ 2 := by
  classical
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := Complex.exists_zeroCount_strip_unit_le
  set S₂ : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹
  set S₃₂ : ℝ := ∑' n : ℕ, ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun _ ↦ by positivity
  have hS₃₂_nn : 0 ≤ S₃₂ := tsum_nonneg fun _ ↦ by positivity
  set σ₀ : ℝ := max 2 (B + 1)
  have hσ₀_ge2 : 2 ≤ σ₀ := le_max_left _ _
  have hσ₀_geB : B + 1 ≤ σ₀ := le_max_right _ _
  set D : ℝ := σ₀ - A
  have hD_pos : 0 < D := by linarith
  set N : ℕ := Nat.ceil (max 0 (-A / 2))
  have hN_ge : -A / 2 ≤ (N : ℝ) := (le_max_right 0 (-A / 2)).trans (Nat.le_ceil _)
  set R₁ : ℝ := B / 2 + 1 + (N : ℝ)
  have hR₁_ge1 : 1 ≤ R₁ := by dsimp only [R₁]; linarith
  set R₀ : ℝ := σ₀ / 2 + 1
  have hR₀_ge1 : 1 ≤ R₀ := by dsimp only [R₀]; linarith
  set C_2 : ℝ := max 0 (-logDeriv riemannZeta 2).re
  set C_pole : ℝ := 1 / c₀ + 1
  set C_dig : ℝ :=
    ((5 + Real.log R₁ + Real.pi + 1) + 2 * (N : ℝ) / c₀ + (5 + Real.log R₀ + Real.pi + 1)) / 2
  set C_near : ℝ := 4 * C₀ * (1 / c₀ + 1)
  set C_far : ℝ := 2 * C₀ * D * (3 * S₂ + 2 * S₃₂)
  set C_tot : ℝ := C_2 + C_pole + C_dig + C_near + C_far + ‖logDeriv riemannZeta 0‖ + 1
  have hC2_nn : 0 ≤ C_2 := le_max_left _ _
  have hCpole_nn : 0 ≤ C_pole := by positivity
  have hC_dig_nn : 0 ≤ C_dig := by
    have h1 := Real.log_nonneg hR₁_ge1; have h2 := Real.log_nonneg hR₀_ge1
    have h3 := Real.pi_pos.le; dsimp only [C_dig]; positivity
  have hC_near_nn : 0 ≤ C_near := by positivity
  have hC_far_nn : 0 ≤ C_far := by positivity
  have h0_nn : 0 ≤ ‖logDeriv riemannZeta 0‖ := norm_nonneg _
  have hC_tot_pos : 0 < C_tot := by dsimp only [C_tot]; linarith
  refine ⟨C_tot, hC_tot_pos, fun w hAw hwB hsep1 hsep0 ↦ ?_⟩
  set t : ℝ := w.im
  set L : ℝ := Real.log (3 + |t|)
  have hL1 : 1 ≤ L := one_le_log_three_add_abs t
  have hL_pos : 0 < L := by linarith
  have hL_le_sq : L ≤ L ^ 2 := by nlinarith
  have h1_le_sq : 1 ≤ L ^ 2 := by nlinarith
  by_cases hw0 : w = 0
  · rw [hw0]
    calc ‖logDeriv riemannZeta 0‖ ≤ C_tot * 1 := by dsimp only [C_tot]; linarith
      _ ≤ C_tot * L ^ 2 := mul_le_mul_of_nonneg_left h1_le_sq hC_tot_pos.le
  · have hsep_pos : 0 < c₀ / L := div_pos hc₀ hL_pos
    have hw_ne1 : w ≠ 1 := fun h ↦ by
      have h0 : ‖w - 1‖ = 0 := by simp [h]
      linarith
    have hw_ζ : riemannZeta w ≠ 0 := fun h0 ↦ by
      have h := hsep0 w h0; simp only [sub_self, norm_zero] at h; linarith
    have hw_np : ∀ n : ℕ, w ≠ -(2 * (n : ℂ)) := fun n hn ↦ by
      cases n with
      | zero => exact hw0 (by simpa using hn)
      | succ m =>
        have h := hsep0 _ (riemannZeta_neg_two_mul_nat_add_one m)
        have hwn : w = -2 * ((m : ℂ) + 1) := by rw [hn]; push_cast; ring
        rw [hwn, sub_self, norm_zero] at h
        have hpos : 0 < c₀ / Real.log (3 + |(-2 * ((m : ℂ) + 1)).im|) :=
          div_pos hc₀ (by linarith [one_le_log_three_add_abs (-2 * ((m : ℂ) + 1)).im])
        linarith
    set w₀ : ℂ := (σ₀ : ℂ) + (t : ℂ) * Complex.I
    have hw₀_re : w₀.re = σ₀ := by simp [w₀]
    have hw₀_im : w₀.im = t := by simp [w₀]
    have hw₀_np : ∀ n : ℕ, w₀ ≠ -(2 * (n : ℂ)) := fun n hn ↦ by
      have hre := congrArg Complex.re hn
      simp only [hw₀_re, Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw₀_ne1 : w₀ ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp only [hw₀_re, Complex.one_re] at this; linarith
    have hw₀_ζ : riemannZeta w₀ ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith)
    have hξ_w : TauCeti.LFunctions.zetaEntireCompletion w ≠ 0 := by
      rw [Complex.zetaEntireCompletion_eq_mul_riemannZeta hw_np hw_ne1]
      have hG : Complex.Gammaℝ w ≠ 0 := fun hG0 ↦ by
        obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hG0; exact hw_np n hn
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hw0 (sub_ne_zero.mpr hw_ne1)) hG) hw_ζ
    have hξ_w₀ : TauCeti.LFunctions.zetaEntireCompletion w₀ ≠ 0 :=
      Complex.zetaEntireCompletion_ne_zero_of_one_le_re (by linarith)
    let term : Complex.ZetaZeroIdx → ℂ :=
      fun i ↦ (w - Complex.zetaZeroVal i)⁻¹ - (w₀ - Complex.zetaZeroVal i)⁻¹
    let F_near := (Complex.finite_zetaZeroIdx_im_mem_Icc (t - 1) (t + 1)).toFinset
    have hFnear_card : (F_near.card : ℝ) ≤ 4 * C₀ * L := by
      have hsub : F_near ⊆
          (Complex.finite_zetaZeroIdx_im_mem_Icc (t - 1) (t - 1 + 1)).toFinset ∪
            (Complex.finite_zetaZeroIdx_im_mem_Icc t (t + 1)).toFinset := by
        intro i hi
        simp only [F_near, Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc,
          Finset.mem_union] at hi ⊢
        rcases le_or_gt (Complex.zetaZeroVal i).im t with hle | hgt
        · exact Or.inl ⟨hi.1, by linarith⟩
        · exact Or.inr ⟨hgt.le, hi.2⟩
      have hc : (F_near.card : ℝ) ≤
          ((Complex.finite_zetaZeroIdx_im_mem_Icc (t - 1) (t - 1 + 1)).toFinset.card : ℝ) +
            ((Complex.finite_zetaZeroIdx_im_mem_Icc t (t + 1)).toFinset.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hl1 : Real.log (|t - 1| + 6) ≤ 2 * L := by
        have h1 : |t - 1| + 6 ≤ (3 + |t|) ^ 2 := by
          have := abs_add_le t (-1)
          rw [show t + -1 = t - 1 by ring, abs_neg, abs_one] at this
          nlinarith [abs_nonneg t]
        calc Real.log (|t - 1| + 6) ≤ Real.log ((3 + |t|) ^ 2) :=
              Real.log_le_log (by positivity) h1
          _ = 2 * L := by rw [Real.log_pow]; simp [L]
      have hl2 : Real.log (|t| + 6) ≤ 2 * L := by
        calc Real.log (|t| + 6) ≤ Real.log ((3 + |t|) ^ 2) :=
              Real.log_le_log (by positivity) (by nlinarith [abs_nonneg t])
          _ = 2 * L := by rw [Real.log_pow]; simp [L]
      nlinarith [hC₀ (t - 1), hC₀ t]
    have hfin_bd : ∀ G : Finset Complex.ZetaZeroIdx,
        ∑ i ∈ G, ‖term i‖ ≤ (C_near + C_far) * L ^ 2 := by
      intro G
      let G_near := G.filter (· ∈ F_near)
      let G_far := G.filter (· ∉ F_near)
      have hsplit : ∑ i ∈ G, ‖term i‖ = ∑ i ∈ G_near, ‖term i‖ + ∑ i ∈ G_far, ‖term i‖ :=
        (Finset.sum_filter_add_sum_filter_not G (· ∈ F_near) _).symm
      have hnear_bd : ∑ i ∈ G_near, ‖term i‖ ≤ C_near * L ^ 2 := by
        have hterm_near : ∀ i ∈ G_near, ‖term i‖ ≤ (1 / c₀ + 1) * L := by
          intro i _
          have hζi : riemannZeta (Complex.zetaZeroVal i) = 0 :=
            ((isNontrivialZero_iff_exists_zetaZeroIdx _).mpr ⟨i, rfl⟩).1
          have h1 : ‖(w - Complex.zetaZeroVal i)⁻¹‖ ≤ L / c₀ := by
            rw [norm_inv]
            calc _ ≤ (c₀ / L)⁻¹ := inv_anti₀ hsep_pos (hsep0 _ hζi)
              _ = L / c₀ := by field_simp
          have h2 : ‖(w₀ - Complex.zetaZeroVal i)⁻¹‖ ≤ 1 := by
            rw [norm_inv]
            have h := Complex.re_le_norm (w₀ - Complex.zetaZeroVal i)
            have hsub : (w₀ - Complex.zetaZeroVal i).re = σ₀ - (Complex.zetaZeroVal i).re := by
              simp [w₀]
            exact inv_le_one_of_one_le₀
              (by linarith [(Complex.zetaZeroVal_mem_criticalStrip i).2.1])
          calc ‖term i‖ ≤ ‖(w - Complex.zetaZeroVal i)⁻¹‖ + ‖(w₀ - Complex.zetaZeroVal i)⁻¹‖ :=
                norm_sub_le _ _
            _ ≤ L / c₀ + L := by linarith
            _ = (1 / c₀ + 1) * L := by ring
        have hG_le : (G_near.card : ℝ) ≤ (F_near.card : ℝ) := by
          exact_mod_cast Finset.card_le_card (fun i hi ↦ (Finset.mem_filter.mp hi).2)
        calc ∑ i ∈ G_near, ‖term i‖
            ≤ ∑ _i ∈ G_near, ((1 / c₀ + 1) * L) := Finset.sum_le_sum hterm_near
          _ = (G_near.card : ℝ) * ((1 / c₀ + 1) * L) := by simp
          _ ≤ (F_near.card : ℝ) * ((1 / c₀ + 1) * L) := by gcongr
          _ ≤ (4 * C₀ * L) * ((1 / c₀ + 1) * L) := by gcongr
          _ = C_near * L ^ 2 := by dsimp only [C_near]; ring
      have hw0w : ‖w₀ - w‖ ≤ D := by
        have heq : w₀ - w = ((σ₀ - w.re : ℝ) : ℂ) :=
          Complex.ext (by simp [w₀]) (by simp [w₀, hw₀_im, t])
        rw [heq, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith : 0 ≤ σ₀ - w.re)]
        dsimp only [D]; linarith
      have hfar_le : ∀ i ∈ G_far, 1 ≤ |t - (Complex.zetaZeroVal i).im| := by
        intro i hi
        have hi_not := (Finset.mem_filter.mp hi).2
        simp only [F_near, Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc,
          not_and_or, not_le] at hi_not
        rcases hi_not with hlt | hgt
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      have hfar_bd : ∑ i ∈ G_far, ‖term i‖ ≤ C_far * L ^ 2 := by
        have hfar_L := sum_far_zero_diff_le hC₀_pos hC₀ hD_pos rfl hw₀_im hw0w G_far hfar_le
        change ∑ i ∈ G_far, ‖term i‖ ≤ C_far * L at hfar_L
        exact hfar_L.trans (mul_le_mul_of_nonneg_left hL_le_sq hC_far_nn)
      rw [hsplit]; linarith
    have hsum_norm : Summable (fun i : Complex.ZetaZeroIdx ↦ ‖term i‖) :=
      summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin_bd
    have htsum_norm : ∑' i : Complex.ZetaZeroIdx, ‖term i‖ ≤ (C_near + C_far) * L ^ 2 :=
      Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) hfin_bd
    have hsum_term : Summable term := hsum_norm.of_norm
    have hsum_term1 : Summable (fun i : Complex.ZetaZeroIdx ↦
        (w - (1 - Complex.zetaZeroVal i))⁻¹ - (w₀ - (1 - Complex.zetaZeroVal i))⁻¹) :=
      (hsum_term.comp_injective Complex.zetaZeroOneSub.injective).congr fun i ↦ by
        simp [term, Complex.zetaZeroVal_zetaZeroOneSub]
    have hsum_norm1 : ∑' i : Complex.ZetaZeroIdx,
        ‖(w - (1 - Complex.zetaZeroVal i))⁻¹ - (w₀ - (1 - Complex.zetaZeroVal i))⁻¹‖ =
        ∑' i : Complex.ZetaZeroIdx, ‖term i‖ := by
      rw [← Complex.zetaZeroOneSub.tsum_eq (fun i ↦ ‖term i‖)]
      congr 1; ext i; simp [term, Complex.zetaZeroVal_zetaZeroOneSub]
    have hdiff : (-logDeriv riemannZeta w) - (-logDeriv riemannZeta w₀) =
        ((w - 1)⁻¹ - (w₀ - 1)⁻¹) +
          (Complex.digamma (w / 2 + 1) - Complex.digamma (w₀ / 2 + 1)) / 2 -
          (1 / 2 : ℂ) * ((∑' i : Complex.ZetaZeroIdx, term i) +
            ∑' i : Complex.ZetaZeroIdx,
              ((w - (1 - Complex.zetaZeroVal i))⁻¹ - (w₀ - (1 - Complex.zetaZeroVal i))⁻¹)) := by
      rw [neg_logDeriv_riemannZeta_eq_hadamard_shift hw_np hw_ne1 hw_ζ,
        neg_logDeriv_riemannZeta_eq_hadamard_shift hw₀_np hw₀_ne1 hw₀_ζ]
      have hsub_tsum :
          (∑' i : Complex.ZetaZeroIdx,
              ((w - Complex.zetaZeroVal i)⁻¹ + (w - (1 - Complex.zetaZeroVal i))⁻¹)) -
            (∑' i : Complex.ZetaZeroIdx,
              ((w₀ - Complex.zetaZeroVal i)⁻¹ + (w₀ - (1 - Complex.zetaZeroVal i))⁻¹)) =
          (∑' i : Complex.ZetaZeroIdx, term i) +
            ∑' i : Complex.ZetaZeroIdx,
              ((w - (1 - Complex.zetaZeroVal i))⁻¹ - (w₀ - (1 - Complex.zetaZeroVal i))⁻¹) := by
        rw [← (Complex.summable_zetaZero_pair hξ_w).tsum_sub
            (Complex.summable_zetaZero_pair hξ_w₀),
          ← hsum_term.tsum_add hsum_term1]
        congr 1; ext i; dsimp only [term]; ring
      linear_combination -(1 / 2 : ℂ) * hsub_tsum
    have hzero_bd : ‖(1 / 2 : ℂ) * ((∑' i : Complex.ZetaZeroIdx, term i) +
          ∑' i : Complex.ZetaZeroIdx,
            ((w - (1 - Complex.zetaZeroVal i))⁻¹ - (w₀ - (1 - Complex.zetaZeroVal i))⁻¹))‖ ≤
        (C_near + C_far) * L ^ 2 := by
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      have h1 := norm_tsum_le_tsum_norm hsum_norm
      have h2 : ‖∑' i : Complex.ZetaZeroIdx,
            ((w - (1 - Complex.zetaZeroVal i))⁻¹ - (w₀ - (1 - Complex.zetaZeroVal i))⁻¹)‖ ≤
          ∑' i : Complex.ZetaZeroIdx, ‖term i‖ := by
        rw [← hsum_norm1]
        exact norm_tsum_le_tsum_norm
          (hsum_norm.comp_injective Complex.zetaZeroOneSub.injective |>.congr fun i ↦ by
            simp [term, Complex.zetaZeroVal_zetaZeroOneSub])
      have hadd := norm_add_le (∑' i : Complex.ZetaZeroIdx, term i)
        (∑' i : Complex.ZetaZeroIdx,
          ((w - (1 - Complex.zetaZeroVal i))⁻¹ - (w₀ - (1 - Complex.zetaZeroVal i))⁻¹))
      linarith
    have hpole_bd : ‖(w - 1)⁻¹ - (w₀ - 1)⁻¹‖ ≤ C_pole * L := by
      have h1 : ‖(w - 1)⁻¹‖ ≤ L / c₀ := by
        rw [norm_inv]
        calc _ ≤ (c₀ / L)⁻¹ := inv_anti₀ hsep_pos hsep1
          _ = L / c₀ := by field_simp
      have h2 : ‖(w₀ - 1)⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        have h := Complex.re_le_norm (w₀ - 1)
        have : (w₀ - 1).re = σ₀ - 1 := by simp [w₀]
        exact inv_le_one_of_one_le₀ (by linarith)
      calc _ ≤ ‖(w - 1)⁻¹‖ + ‖(w₀ - 1)⁻¹‖ := norm_sub_le _ _
        _ ≤ L / c₀ + L := by linarith
        _ = C_pole * L := by dsimp only [C_pole]; ring
    have hdig_w : ‖Complex.digamma (w / 2 + 1)‖ ≤
        ((5 + Real.log R₁ + Real.pi + 1) + 2 * (N : ℝ) / c₀) * L :=
      norm_digamma_half_add_one_le_of_separated hc₀ hAw hwB hw_np hsep0
    have hdig_w₀ : ‖Complex.digamma (w₀ / 2 + 1)‖ ≤
        (5 + Real.log R₀ + Real.pi + 1) * L :=
      norm_digamma_half_add_one_ref_le (by linarith)
    have hdig_bd : ‖(Complex.digamma (w / 2 + 1) - Complex.digamma (w₀ / 2 + 1)) / 2‖ ≤
        C_dig * L := by
      rw [norm_div, Complex.norm_two]
      have hle := (norm_sub_le (Complex.digamma (w / 2 + 1))
        (Complex.digamma (w₀ / 2 + 1))).trans (add_le_add hdig_w hdig_w₀)
      dsimp only [C_dig]; linarith
    have hw₀_bd : ‖-logDeriv riemannZeta w₀‖ ≤ C_2 :=
      (Complex.norm_neg_logDeriv_riemannZeta_le_of_two_le_re (hw₀_re ▸ hσ₀_ge2)).trans
        (le_max_right _ _)
    have hdecomp : -logDeriv riemannZeta w =
        (-logDeriv riemannZeta w₀) + ((w - 1)⁻¹ - (w₀ - 1)⁻¹) +
          (Complex.digamma (w / 2 + 1) - Complex.digamma (w₀ / 2 + 1)) / 2 -
          (1 / 2 : ℂ) * ((∑' i : Complex.ZetaZeroIdx, term i) +
            ∑' i : Complex.ZetaZeroIdx,
              ((w - (1 - Complex.zetaZeroVal i))⁻¹ - (w₀ - (1 - Complex.zetaZeroVal i))⁻¹)) := by
      linear_combination hdiff
    rw [← norm_neg, hdecomp]
    have htri : ‖(-logDeriv riemannZeta w₀) + ((w - 1)⁻¹ - (w₀ - 1)⁻¹) +
          (Complex.digamma (w / 2 + 1) - Complex.digamma (w₀ / 2 + 1)) / 2 -
          (1 / 2 : ℂ) * ((∑' i : Complex.ZetaZeroIdx, term i) +
            ∑' i : Complex.ZetaZeroIdx,
              ((w - (1 - Complex.zetaZeroVal i))⁻¹ - (w₀ - (1 - Complex.zetaZeroVal i))⁻¹))‖ ≤
        C_2 + C_pole * L + C_dig * L + (C_near + C_far) * L ^ 2 := by
      have hs1 := norm_sub_le ((-logDeriv riemannZeta w₀) + ((w - 1)⁻¹ - (w₀ - 1)⁻¹) +
        (Complex.digamma (w / 2 + 1) - Complex.digamma (w₀ / 2 + 1)) / 2)
        ((1 / 2 : ℂ) * ((∑' i : Complex.ZetaZeroIdx, term i) +
          ∑' i : Complex.ZetaZeroIdx,
            ((w - (1 - Complex.zetaZeroVal i))⁻¹ - (w₀ - (1 - Complex.zetaZeroVal i))⁻¹)))
      have ha1 := norm_add_le ((-logDeriv riemannZeta w₀) + ((w - 1)⁻¹ - (w₀ - 1)⁻¹))
        ((Complex.digamma (w / 2 + 1) - Complex.digamma (w₀ / 2 + 1)) / 2)
      have ha2 := norm_add_le (-logDeriv riemannZeta w₀) ((w - 1)⁻¹ - (w₀ - 1)⁻¹)
      linarith
    have h2 : C_2 ≤ C_2 * L ^ 2 := le_mul_of_one_le_right hC2_nn h1_le_sq
    have hp : C_pole * L ≤ C_pole * L ^ 2 := mul_le_mul_of_nonneg_left hL_le_sq hCpole_nn
    have hd : C_dig * L ≤ C_dig * L ^ 2 := mul_le_mul_of_nonneg_left hL_le_sq hC_dig_nn
    have hnf : (C_near + C_far) * L ^ 2 ≤ (C_tot - C_2 - C_pole - C_dig) * L ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg L)
      dsimp only [C_tot]; linarith
    calc _ ≤ C_2 + C_pole * L + C_dig * L + (C_near + C_far) * L ^ 2 := htri
      _ ≤ C_2 * L ^ 2 + C_pole * L ^ 2 + C_dig * L ^ 2 +
            (C_tot - C_2 - C_pole - C_dig) * L ^ 2 := by linarith
      _ = C_tot * L ^ 2 := by ring

/-! ### 4. Admissible horizontal heights (`lem:admissible-heights`) -/

/-- A sequence of heights `T : ℕ → ℝ` is admissible for `[A, B]` and vertical center `τ` if
`T j → ∞`, `2 ≤ T j` for all `j`, both horizontal segments `{u + i(τ ± T j) : u ∈ [A, B]}` avoid
the pole `1` and all zeros of `riemannZeta`, `‖logDeriv riemannZeta‖ ≪ (log (T j))^2` uniformly
on both segments, and both heights stay at distance `≫ 1 / log (T j)` from every non-trivial zero
ordinate. -/
def IsAdmissibleHeightSeq (A B τ : ℝ) (T : ℕ → ℝ) : Prop :=
  Filter.Tendsto T Filter.atTop Filter.atTop ∧
  (∀ j : ℕ, 2 ≤ T j) ∧
  (∀ j : ℕ, ∀ u ∈ Set.Icc A B,
    (u : ℂ) + ((τ + T j : ℝ) : ℂ) * Complex.I ≠ 1 ∧
    (u : ℂ) + ((τ - T j : ℝ) : ℂ) * Complex.I ≠ 1 ∧
    riemannZeta ((u : ℂ) + ((τ + T j : ℝ) : ℂ) * Complex.I) ≠ 0 ∧
    riemannZeta ((u : ℂ) + ((τ - T j : ℝ) : ℂ) * Complex.I) ≠ 0) ∧
  (∃ C > 0, ∀ j : ℕ, ∀ u ∈ Set.Icc A B,
    ‖logDeriv riemannZeta ((u : ℂ) + ((τ + T j : ℝ) : ℂ) * Complex.I)‖ ≤
      C * (Real.log (T j)) ^ 2 ∧
    ‖logDeriv riemannZeta ((u : ℂ) + ((τ - T j : ℝ) : ℂ) * Complex.I)‖ ≤
      C * (Real.log (T j)) ^ 2) ∧
  (∃ c₀ > 0, ∀ j : ℕ, ∀ ρ : ℂ, IsNontrivialZero ρ →
    c₀ / Real.log (T j) ≤ |τ + T j - ρ.im| ∧
    c₀ / Real.log (T j) ≤ |τ - T j - ρ.im|)

/-- Definitional unfolding of `IsAdmissibleHeightSeq`. -/
theorem isAdmissibleHeightSeq_def (A B τ : ℝ) (T : ℕ → ℝ) :
    IsAdmissibleHeightSeq A B τ T ↔
      Filter.Tendsto T Filter.atTop Filter.atTop ∧
      (∀ j : ℕ, 2 ≤ T j) ∧
      (∀ j : ℕ, ∀ u ∈ Set.Icc A B,
        (u : ℂ) + ((τ + T j : ℝ) : ℂ) * Complex.I ≠ 1 ∧
        (u : ℂ) + ((τ - T j : ℝ) : ℂ) * Complex.I ≠ 1 ∧
        riemannZeta ((u : ℂ) + ((τ + T j : ℝ) : ℂ) * Complex.I) ≠ 0 ∧
        riemannZeta ((u : ℂ) + ((τ - T j : ℝ) : ℂ) * Complex.I) ≠ 0) ∧
      (∃ C > 0, ∀ j : ℕ, ∀ u ∈ Set.Icc A B,
        ‖logDeriv riemannZeta ((u : ℂ) + ((τ + T j : ℝ) : ℂ) * Complex.I)‖ ≤
          C * (Real.log (T j)) ^ 2 ∧
        ‖logDeriv riemannZeta ((u : ℂ) + ((τ - T j : ℝ) : ℂ) * Complex.I)‖ ≤
          C * (Real.log (T j)) ^ 2) ∧
      (∃ c₀ > 0, ∀ j : ℕ, ∀ ρ : ℂ, IsNontrivialZero ρ →
        c₀ / Real.log (T j) ≤ |τ + T j - ρ.im| ∧
        c₀ / Real.log (T j) ≤ |τ - T j - ρ.im|) :=
  Iff.rfl

/-- An admissible height sequence diverges to `+∞`. -/
theorem IsAdmissibleHeightSeq.tendsto {A B τ : ℝ} {T : ℕ → ℝ}
    (h : IsAdmissibleHeightSeq A B τ T) :
    Filter.Tendsto T Filter.atTop Filter.atTop :=
  h.1

/-- Every term of an admissible height sequence satisfies `2 ≤ T j`. -/
theorem IsAdmissibleHeightSeq.two_le {A B τ : ℝ} {T : ℕ → ℝ}
    (h : IsAdmissibleHeightSeq A B τ T) (j : ℕ) : 2 ≤ T j :=
  h.2.1 j

/-- The horizontal segments of an admissible height sequence avoid `1` and all zeros of
`riemannZeta`. -/
theorem IsAdmissibleHeightSeq.avoids {A B τ : ℝ} {T : ℕ → ℝ}
    (h : IsAdmissibleHeightSeq A B τ T) (j : ℕ) {u : ℝ} (hu : u ∈ Set.Icc A B) :
    (u : ℂ) + ((τ + T j : ℝ) : ℂ) * Complex.I ≠ 1 ∧
    (u : ℂ) + ((τ - T j : ℝ) : ℂ) * Complex.I ≠ 1 ∧
    riemannZeta ((u : ℂ) + ((τ + T j : ℝ) : ℂ) * Complex.I) ≠ 0 ∧
    riemannZeta ((u : ℂ) + ((τ - T j : ℝ) : ℂ) * Complex.I) ≠ 0 :=
  h.2.2.1 j u hu

/-- Uniform `(log T j)^2` bound on `logDeriv riemannZeta` along both horizontal segments of an
admissible height sequence. -/
theorem IsAdmissibleHeightSeq.logDeriv_bound {A B τ : ℝ} {T : ℕ → ℝ}
    (h : IsAdmissibleHeightSeq A B τ T) :
    ∃ C > 0, ∀ j : ℕ, ∀ u ∈ Set.Icc A B,
      ‖logDeriv riemannZeta ((u : ℂ) + ((τ + T j : ℝ) : ℂ) * Complex.I)‖ ≤
        C * (Real.log (T j)) ^ 2 ∧
      ‖logDeriv riemannZeta ((u : ℂ) + ((τ - T j : ℝ) : ℂ) * Complex.I)‖ ≤
        C * (Real.log (T j)) ^ 2 :=
  h.2.2.2.1

/-- Uniform `1 / log (T j)` separation of the horizontal heights `τ ± T j` from all non-trivial
zero ordinates. -/
theorem IsAdmissibleHeightSeq.zero_separation {A B τ : ℝ} {T : ℕ → ℝ}
    (h : IsAdmissibleHeightSeq A B τ T) :
    ∃ c₀ > 0, ∀ j : ℕ, ∀ ρ : ℂ, IsNontrivialZero ρ →
      c₀ / Real.log (T j) ≤ |τ + T j - ρ.im| ∧
      c₀ / Real.log (T j) ≤ |τ - T j - ρ.im| :=
  h.2.2.2.2

/-- Existence of an admissible horizontal height sequence `T_j → ∞` for any fixed strip `[A, B]`
with `A < B` and any center `τ ∈ ℝ`. -/
theorem exists_admissibleHeightSeq {A B : ℝ} (hAB : A < B) (τ : ℝ) :
    ∃ T : ℕ → ℝ, IsAdmissibleHeightSeq A B τ T := by
  classical
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := Complex.exists_zeroCount_strip_unit_le
  let c₁ : ℝ := 1 / (24 * C₀ + 2)
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₁_le : c₁ ≤ 1 := by dsimp [c₁]; rw [div_le_one (by positivity)]; linarith
  have hstep : ∀ j : ℕ, ∃ r ∈ Set.Icc ((j : ℝ) + 2 * |τ| + 10) ((j : ℝ) + 2 * |τ| + 11),
      ∀ ρ : ℂ, IsNontrivialZero ρ →
        c₁ / Real.log r ≤ |τ + r - ρ.im| ∧ c₁ / Real.log r ≤ |τ - r - ρ.im| := by
    intro j
    let a : ℝ := (j : ℝ) + 2 * |τ| + 10
    have ha_ge10 : 10 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) j, abs_nonneg τ]
    have hτ_le : |τ| ≤ a / 2 - 5 := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) j]
    let F_pos := (Complex.finite_zetaZeroIdx_im_mem_Icc (τ + a - 1) (τ + a + 2)).toFinset
    let F_neg := (Complex.finite_zetaZeroIdx_im_mem_Icc (τ - a - 2) (τ - a + 1)).toFinset
    let F := F_pos.disjSum F_neg
    let f : Complex.ZetaZeroIdx ⊕ Complex.ZetaZeroIdx → ℝ :=
      Sum.elim (fun i ↦ (Complex.zetaZeroVal i).im - τ) (fun i ↦ τ - (Complex.zetaZeroVal i).im)
    obtain ⟨r, hr_mem, hr_sep⟩ :=
      Complex.exists_mem_Icc_abs_sub_ge F f (a := a) (b := a + 1) (by linarith)
    have hr_ge10 : 10 ≤ r := by linarith [hr_mem.1]
    have hlogr_ge1 : 1 ≤ Real.log r :=
      (Real.log_exp 1).symm.trans_le
        (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
    have hcard_three : ∀ t₁ : ℝ, |t₁| ≤ |τ| + a + 2 → |t₁ + 1| ≤ |τ| + a + 2 →
        |t₁ + 2| ≤ |τ| + a + 2 →
        ((Complex.finite_zetaZeroIdx_im_mem_Icc t₁ (t₁ + 3)).toFinset.card : ℝ) ≤
          6 * C₀ * Real.log r := by
      intro t₁ h1 h2 h3
      have hlog_u : ∀ t₀ : ℝ, |t₀| ≤ |τ| + a + 2 → Real.log (|t₀| + 6) ≤ 2 * Real.log r := by
        intro t₀ ht₀
        calc Real.log (|t₀| + 6) ≤ Real.log (a ^ 2) :=
              Real.log_le_log (by positivity) (by nlinarith)
          _ = 2 * Real.log a := by rw [Real.log_pow]; norm_num
          _ ≤ 2 * Real.log r := by gcongr; exact hr_mem.1
      have hsub : (Complex.finite_zetaZeroIdx_im_mem_Icc t₁ (t₁ + 3)).toFinset ⊆
          ((Complex.finite_zetaZeroIdx_im_mem_Icc t₁ (t₁ + 1)).toFinset ∪
            (Complex.finite_zetaZeroIdx_im_mem_Icc (t₁ + 1) (t₁ + 1 + 1)).toFinset) ∪
            (Complex.finite_zetaZeroIdx_im_mem_Icc (t₁ + 2) (t₁ + 2 + 1)).toFinset := by
        intro i hi
        simp only [Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc, Finset.mem_union] at hi ⊢
        rcases le_or_gt (Complex.zetaZeroVal i).im (t₁ + 1) with ha1 | ha1
        · exact Or.inl (Or.inl ⟨hi.1, ha1⟩)
        · rcases le_or_gt (Complex.zetaZeroVal i).im (t₁ + 2) with ha2 | ha2
          · exact Or.inl (Or.inr ⟨ha1.le, by linarith⟩)
          · exact Or.inr ⟨ha2.le, by linarith [hi.2]⟩
      have hc : ((Complex.finite_zetaZeroIdx_im_mem_Icc t₁ (t₁ + 3)).toFinset.card : ℝ) ≤
          ((Complex.finite_zetaZeroIdx_im_mem_Icc t₁ (t₁ + 1)).toFinset.card : ℝ) +
            ((Complex.finite_zetaZeroIdx_im_mem_Icc (t₁ + 1) (t₁ + 1 + 1)).toFinset.card : ℝ) +
            ((Complex.finite_zetaZeroIdx_im_mem_Icc (t₁ + 2) (t₁ + 2 + 1)).toFinset.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hb1 := (hC₀ t₁).trans (mul_le_mul_of_nonneg_left (hlog_u t₁ h1) hC₀_pos.le)
      have hb2 := (hC₀ (t₁ + 1)).trans (mul_le_mul_of_nonneg_left (hlog_u (t₁ + 1) h2) hC₀_pos.le)
      have hb3 := (hC₀ (t₁ + 2)).trans (mul_le_mul_of_nonneg_left (hlog_u (t₁ + 2) h3) hC₀_pos.le)
      linarith
    have hFpos : (F_pos.card : ℝ) ≤ 6 * C₀ * Real.log r := by
      change ((Complex.finite_zetaZeroIdx_im_mem_Icc (τ + a - 1) (τ + a + 2)).toFinset.card : ℝ) ≤ _
      rw [show τ + a + 2 = (τ + a - 1) + 3 by ring]
      refine hcard_three (τ + a - 1) ?_ ?_ ?_ <;>
        (rw [abs_le]; constructor <;> linarith [neg_abs_le τ, le_abs_self τ])
    have hFneg : (F_neg.card : ℝ) ≤ 6 * C₀ * Real.log r := by
      change ((Complex.finite_zetaZeroIdx_im_mem_Icc (τ - a - 2) (τ - a + 1)).toFinset.card : ℝ) ≤ _
      rw [show τ - a + 1 = (τ - a - 2) + 3 by ring]
      refine hcard_three (τ - a - 2) ?_ ?_ ?_ <;>
        (rw [abs_le]; constructor <;> linarith [neg_abs_le τ, le_abs_self τ])
    have hFcard : (F.card : ℝ) ≤ 12 * C₀ * Real.log r := by
      rw [Finset.card_disjSum F_pos F_neg, Nat.cast_add]; linarith
    have hgap : c₁ / Real.log r ≤ (a + 1 - a) / (2 * ((F.card : ℝ) + 1)) := by
      rw [show a + 1 - a = 1 by ring]
      dsimp [c₁]; rw [div_div, one_div, one_div]
      exact inv_anti₀ (by positivity : (0 : ℝ) < 2 * ((F.card : ℝ) + 1)) (by nlinarith)
    refine ⟨r, ⟨hr_mem.1, by linarith [hr_mem.2]⟩, fun ρ hρ ↦ ?_⟩
    obtain ⟨i, rfl⟩ := (isNontrivialZero_iff_exists_zetaZeroIdx ρ).mp hρ
    have hcle : c₁ / Real.log r ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    constructor
    · by_cases hi : i ∈ F_pos
      · have h := hr_sep (Sum.inl i) (Finset.inl_mem_disjSum.mpr hi)
        rw [show |r - f (Sum.inl i)| = |τ + r - (Complex.zetaZeroVal i).im| by
          dsimp [f]; congr 1; ring] at h
        exact hgap.trans h
      · simp only [F_pos, Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc,
          not_and_or, not_le] at hi
        refine hcle.trans ?_
        rcases hi with hlt | hgt
        · rw [abs_of_pos (by linarith [hr_mem.1])]; linarith [hr_mem.1]
        · rw [abs_of_neg (by linarith [hr_mem.2])]; linarith [hr_mem.2]
    · by_cases hi : i ∈ F_neg
      · have h := hr_sep (Sum.inr i) (Finset.inr_mem_disjSum.mpr hi)
        rw [show |r - f (Sum.inr i)| = |τ - r - (Complex.zetaZeroVal i).im| by
          dsimp [f]; rw [show r - (τ - (Complex.zetaZeroVal i).im) =
            -(τ - r - (Complex.zetaZeroVal i).im) by ring, abs_neg]] at h
        exact hgap.trans h
      · simp only [F_neg, Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc,
          not_and_or, not_le] at hi
        refine hcle.trans ?_
        rcases hi with hlt | hgt
        · rw [abs_of_pos (by linarith [hr_mem.2])]; linarith [hr_mem.2]
        · rw [abs_of_neg (by linarith [hr_mem.1])]; linarith [hr_mem.1]
  choose T hT_mem hT_sep using hstep
  have hT_ge : ∀ j : ℕ, (j : ℝ) + (2 * |τ| + 10) ≤ T j := fun j ↦ by linarith [(hT_mem j).1]
  have hT_ge10 : ∀ j : ℕ, 10 ≤ T j := fun j ↦ by
    linarith [hT_ge j, Nat.cast_nonneg (α := ℝ) j, abs_nonneg τ]
  have hT_tendsto : Filter.Tendsto T Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono hT_ge
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := 2 * |τ| + 10)))
  let c_sep : ℝ := c₁ / 2
  have hc_sep_pos : 0 < c_sep := by positivity
  obtain ⟨C_sep, hC_sep_pos, hC_sep⟩ := norm_logDeriv_riemannZeta_le_of_separated hAB hc_sep_pos
  have hseg_bound : ∀ j : ℕ, ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) → ∀ u ∈ Set.Icc A B,
      let w : ℂ := (u : ℂ) + ((τ + sgn * T j : ℝ) : ℂ) * Complex.I
      w ≠ 1 ∧ riemannZeta w ≠ 0 ∧
        ‖logDeriv riemannZeta w‖ ≤ (4 * C_sep) * (Real.log (T j)) ^ 2 := by
    intro j sgn hsgn u hu
    let y : ℝ := τ + sgn * T j
    let w : ℂ := (u : ℂ) + (y : ℂ) * Complex.I
    have hw_re : w.re = u := by simp [w]
    have hw_im : w.im = y := by simp [w]
    have hTj10 := hT_ge10 j
    have hτ_half : |τ| ≤ T j / 2 - 5 := by linarith [hT_ge j, Nat.cast_nonneg (α := ℝ) j]
    have hy_ge : T j / 2 + 5 ≤ |y| := by
      rcases hsgn with rfl | rfl
      · rw [show y = τ + 1 * T j from rfl, abs_of_pos (by linarith [neg_abs_le τ])]
        linarith [neg_abs_le τ]
      · rw [show y = τ + (-1) * T j from rfl, abs_of_neg (by linarith [le_abs_self τ])]
        linarith [le_abs_self τ]
    have hy_le : |y| ≤ (3 / 2 : ℝ) * T j := by
      rcases hsgn with rfl | rfl
      · rw [show y = τ + 1 * T j from rfl, abs_le]
        constructor <;> linarith [neg_abs_le τ, le_abs_self τ]
      · rw [show y = τ + (-1) * T j from rfl, abs_le]
        constructor <;> linarith [neg_abs_le τ, le_abs_self τ]
    have hlogTj_ge1 : 1 ≤ Real.log (T j) :=
      (Real.log_exp 1).symm.trans_le
        (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
    have hlogw_ge1 := one_le_log_three_add_abs w.im
    have hlog_cmp_lo : Real.log (T j) ≤ 2 * Real.log (3 + |w.im|) := by
      calc Real.log (T j) ≤ Real.log ((3 + |w.im|) ^ 2) :=
            Real.log_le_log (by linarith) (by rw [hw_im]; nlinarith)
        _ = 2 * Real.log (3 + |w.im|) := by rw [Real.log_pow]; norm_num
    have hlog_cmp_hi : Real.log (3 + |w.im|) ≤ 2 * Real.log (T j) := by
      calc Real.log (3 + |w.im|) ≤ Real.log ((T j) ^ 2) :=
            Real.log_le_log (by linarith [abs_nonneg w.im]) (by rw [hw_im]; nlinarith)
        _ = 2 * Real.log (T j) := by rw [Real.log_pow]; norm_num
    have hcsep_le1 : c_sep / Real.log (3 + |w.im|) ≤ 1 := by
      rw [div_le_one (by linarith)]; dsimp [c_sep]; linarith
    have hsep1 : c_sep / Real.log (3 + |w.im|) ≤ ‖w - 1‖ := by
      have him1 : |y| ≤ ‖w - 1‖ := by
        simpa [Complex.sub_im, hw_im] using Complex.abs_im_le_norm (w - 1)
      linarith
    have hsep0 : ∀ ρ : ℂ, riemannZeta ρ = 0 → c_sep / Real.log (3 + |w.im|) ≤ ‖w - ρ‖ := by
      intro ρ hρ
      by_cases hρ1 : ρ = 1
      · rwa [hρ1]
      · rcases (riemannZeta_eq_zero_iff_nontrivial_or_trivial hρ1).mp hρ with hnt | ⟨m, _, rfl⟩
        · have him_ρ : |y - ρ.im| ≤ ‖w - ρ‖ := by
            simpa [Complex.sub_im, hw_im] using Complex.abs_im_le_norm (w - ρ)
          have hsep_y : c₁ / Real.log (T j) ≤ |y - ρ.im| := by
            rcases hsgn with rfl | rfl
            · simpa [y] using (hT_sep j ρ hnt).1
            · simpa [y, sub_eq_add_neg] using (hT_sep j ρ hnt).2
          have hcmp : c_sep / Real.log (3 + |w.im|) ≤ c₁ / Real.log (T j) := by
            dsimp [c_sep]
            rw [div_div, div_le_div_iff₀ (by positivity) (by linarith)]
            nlinarith
          exact (hcmp.trans hsep_y).trans him_ρ
        · have him_m : |y| ≤ ‖w - (-(2 * (m : ℂ)))‖ := by
            have h := Complex.abs_im_le_norm (w - (-(2 * (m : ℂ))))
            rwa [show (w - (-(2 * (m : ℂ)))).im = y by simp [w]] at h
          linarith
    have hsep_pos : 0 < c_sep / Real.log (3 + |w.im|) := div_pos hc_sep_pos (by linarith)
    have hne1 : w ≠ 1 := by
      intro h
      have h0 : ‖w - 1‖ = 0 := by simp [h]
      linarith
    have hζne : riemannZeta w ≠ 0 := by
      intro h0
      have h := hsep0 w h0
      simp only [sub_self, norm_zero] at h
      linarith
    have hbd := hC_sep w (by rw [hw_re]; exact hu.1) (by rw [hw_re]; exact hu.2) hsep1 hsep0
    refine ⟨hne1, hζne, hbd.trans ?_⟩
    have hsq : (Real.log (3 + |w.im|)) ^ 2 ≤ 4 * (Real.log (T j)) ^ 2 := by nlinarith
    calc C_sep * (Real.log (3 + |w.im|)) ^ 2
        ≤ C_sep * (4 * (Real.log (T j)) ^ 2) := mul_le_mul_of_nonneg_left hsq hC_sep_pos.le
      _ = (4 * C_sep) * (Real.log (T j)) ^ 2 := by ring
  refine ⟨T, hT_tendsto, fun j ↦ by linarith [hT_ge10 j], ?_, ?_, ⟨c₁, hc₁_pos, hT_sep⟩⟩
  · intro j u hu
    have hpos := hseg_bound j 1 (Or.inl rfl) u hu
    have hneg := hseg_bound j (-1) (Or.inr rfl) u hu
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at hpos hneg
    exact ⟨hpos.1, hneg.1, hpos.2.1, hneg.2.1⟩
  · refine ⟨4 * C_sep, by positivity, fun j u hu ↦ ?_⟩
    have hpos := hseg_bound j 1 (Or.inl rfl) u hu
    have hneg := hseg_bound j (-1) (Or.inr rfl) u hu
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at hpos hneg
    exact ⟨hpos.2.2, hneg.2.2⟩

/-- Canonical choice of an admissible horizontal height sequence for `[A, B]` and `τ`. -/
noncomputable def canonicalAdmissibleSeq (A B τ : ℝ) (hAB : A < B) : ℕ → ℝ :=
  (exists_admissibleHeightSeq hAB τ).choose

/-- The canonical height sequence `canonicalAdmissibleSeq` satisfies `IsAdmissibleHeightSeq`. -/
theorem canonicalAdmissibleSeq_spec {A B : ℝ} (hAB : A < B) (τ : ℝ) :
    IsAdmissibleHeightSeq A B τ (canonicalAdmissibleSeq A B τ hAB) :=
  (exists_admissibleHeightSeq hAB τ).choose_spec

end Papers.arxiv_2607_04316
