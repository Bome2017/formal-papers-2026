module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Boscaggin, Walter Dambrosio,
   "Reparametrizing the relativistic Kepler equation: a bridge to Levi-Civita-type models",
   arXiv:2604.11500, https://arxiv.org/abs/2604.11500. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.ProjIcc

/-!
# Integral Time Reparametrizations on Compact Intervals

This module formalizes the analytic foundation for integral time changes on compact real
intervals, used in the reparametrization between the special-relativistic Kepler problem and
Levi-Civita-type equations in Boscaggin and Dambrosio (`arXiv:2604.11500`).

## Main declarations

- `Papers.arxiv_2604_11500.IsTimeChange`: predicate characterizing a strictly increasing,
  differentiable time reparametrization `chi : ℝ → ℝ` mapping `[0, S]` onto `[0, T]` with
  positive within-interval derivative and fixing `0`.
- `Papers.arxiv_2604_11500.exists_integral_reparametrization`: given a positive continuous
  integrand `g` on `[a, b]` with `a < b`, constructs `S > 0`, the integral map
  `phi t = ∫ ξ in a..t, g ξ`, and its inverse `psi` on `[0, S]` together with strict
  monotonicity, interval mapping, mutual inverse, and `HasDerivAt` identities at every point
  (including endpoints).
- `Papers.arxiv_2604_11500.isTimeChange_of_integral_reparametrization`: specializes the
  construction to `[0, T]` (`0 < T`), showing that the inverse reparametrization `chi` satisfies
  `IsTimeChange T S chi` and `derivWithin chi (Set.Icc 0 S) s = (g (chi s))⁻¹`.

## Source correspondence

Corresponds to the integral time-change construction `ζ(t) = ∫₀ᵗ g(ξ) dξ` and its inverse
`χ : [0, S] → [0, T]` in Section 2 of Boscaggin and Dambrosio (`arXiv:2604.11500`).
-/

@[expose] public section

namespace Papers.arxiv_2604_11500

/-- Predicate expressing that `chi : ℝ → ℝ` is a strictly increasing, differentiable time
reparametrization mapping `[0, S]` onto `[0, T]` with positive within-interval derivative and
fixing the initial endpoint `0`. -/
def IsTimeChange (T S : ℝ) (chi : ℝ → ℝ) : Prop :=
  0 < T ∧ 0 < S ∧ StrictMonoOn chi (Set.Icc 0 S) ∧
    Set.MapsTo chi (Set.Icc 0 S) (Set.Icc 0 T) ∧
    Set.SurjOn chi (Set.Icc 0 S) (Set.Icc 0 T) ∧
    chi 0 = 0 ∧ chi S = T ∧
    ∀ s ∈ Set.Icc 0 S,
      DifferentiableWithinAt ℝ chi (Set.Icc 0 S) s ∧ 0 < derivWithin chi (Set.Icc 0 S) s

/-- Given `a < b` and a continuous strictly positive function `g` on `[a, b]`, constructs
`S > 0`, the forward integral map `phi t = ∫ ξ in a..t, g ξ`, and its inverse `psi` on `[0, S]`,
establishing interval mapping, mutual inverse, strict monotonicity, and full `HasDerivAt`
formulas on `[a, b]` and `[0, S]` respectively. -/
theorem exists_integral_reparametrization {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hgCont : ContinuousOn g (Set.Icc a b)) (hgPos : ∀ t ∈ Set.Icc a b, 0 < g t) :
    ∃ (S : ℝ) (phi psi : ℝ → ℝ),
      0 < S ∧
      phi a = 0 ∧
      phi b = S ∧
      psi 0 = a ∧
      psi S = b ∧
      Set.MapsTo phi (Set.Icc a b) (Set.Icc 0 S) ∧
      Set.MapsTo psi (Set.Icc 0 S) (Set.Icc a b) ∧
      Set.LeftInvOn psi phi (Set.Icc a b) ∧
      Set.RightInvOn psi phi (Set.Icc 0 S) ∧
      StrictMonoOn phi (Set.Icc a b) ∧
      StrictMonoOn psi (Set.Icc 0 S) ∧
      (∀ t ∈ Set.Icc a b, phi t = ∫ ξ in a..t, g ξ) ∧
      (∀ t ∈ Set.Icc a b, HasDerivAt phi (g t) t) ∧
      (∀ s ∈ Set.Icc 0 S, HasDerivAt psi (g (psi s))⁻¹ s) := by
  obtain ⟨t₀, ht₀, hMin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨a, Set.left_mem_Icc.2 hab.le⟩ hgCont
  set c₀ : ℝ := g t₀
  have hc₀Pos : 0 < c₀ := hgPos t₀ ht₀
  let gExt : ℝ → ℝ := fun ξ ↦ g (Set.projIcc a b hab.le ξ)
  have hgExtCont : Continuous gExt :=
    (continuousOn_iff_continuous_domRestrict.1 hgCont).comp continuous_projIcc
  have hgExtMin : ∀ ξ : ℝ, c₀ ≤ gExt ξ := fun ξ ↦ hMin (Set.projIcc a b hab.le ξ).2
  have hgExtPos : ∀ ξ : ℝ, 0 < gExt ξ := fun ξ ↦ lt_of_lt_of_le hc₀Pos (hgExtMin ξ)
  have hgExtEq : ∀ ξ ∈ Set.Icc a b, gExt ξ = g ξ := fun ξ hξ ↦ by
    simp only [gExt, Set.projIcc_of_mem hab.le hξ]
  let phi : ℝ → ℝ := fun t ↦ ∫ ξ in a..t, gExt ξ
  have hPhiA : phi a = 0 := intervalIntegral.integral_same
  have hPhiStrictDeriv : ∀ t : ℝ, HasStrictDerivAt phi (gExt t) t :=
    fun t ↦ hgExtCont.integral_hasStrictDerivAt a t
  have hPhiCont : Continuous phi :=
    continuous_iff_continuousAt.2 fun t ↦ (hPhiStrictDeriv t).hasDerivAt.continuousAt
  have hPhiDiff : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → c₀ * (t₂ - t₁) ≤ phi t₂ - phi t₁ := by
    intro t₁ t₂ ht₁₂
    have hInt : (∫ ξ in a..t₁, gExt ξ) + (∫ ξ in t₁..t₂, gExt ξ) = ∫ ξ in a..t₂, gExt ξ :=
      intervalIntegral.integral_add_adjacent_intervals
        (hgExtCont.intervalIntegrable a t₁) (hgExtCont.intervalIntegrable t₁ t₂)
    have hSub : phi t₂ - phi t₁ = ∫ ξ in t₁..t₂, gExt ξ := by
      dsimp [phi]
      linarith
    rw [hSub]
    have hMono : ∫ ξ in t₁..t₂, c₀ ≤ ∫ ξ in t₁..t₂, gExt ξ :=
      intervalIntegral.integral_mono_on ht₁₂ intervalIntegrable_const
        (hgExtCont.intervalIntegrable t₁ t₂) fun ξ _ ↦ hgExtMin ξ
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hMono
  have hPhiStrictMono : StrictMono phi := by
    intro t₁ t₂ ht₁₂
    have hPos : 0 < c₀ * (t₂ - t₁) := mul_pos hc₀Pos (sub_pos.2 ht₁₂)
    linarith [hPhiDiff t₁ t₂ ht₁₂.le]
  have hPhiSurj : Function.Surjective phi := by
    intro s
    let u : ℝ := a - max 0 (-s / c₀)
    let v : ℝ := a + max 0 (s / c₀)
    have hua : u ≤ a := sub_le_self a (le_max_left 0 _)
    have hav : a ≤ v := le_add_of_nonneg_right (le_max_left 0 _)
    have huv : u ≤ v := hua.trans hav
    have hLow : phi u ≤ s := by
      have h1 : c₀ * (a - u) ≤ phi a - phi u := hPhiDiff u a hua
      have h2 : -s ≤ c₀ * (a - u) := by
        have hMax : -s / c₀ ≤ a - u := by
          dsimp [u]
          linarith [le_max_right (0 : ℝ) (-s / c₀)]
        calc
          -s = c₀ * (-s / c₀) := by field_simp
          _ ≤ c₀ * (a - u) := mul_le_mul_of_nonneg_left hMax hc₀Pos.le
      linarith
    have hHigh : s ≤ phi v := by
      have h1 : c₀ * (v - a) ≤ phi v - phi a := hPhiDiff a v hav
      have h2 : s ≤ c₀ * (v - a) := by
        have hMax : s / c₀ ≤ v - a := by
          dsimp [v]
          linarith [le_max_right (0 : ℝ) (s / c₀)]
        calc
          s = c₀ * (s / c₀) := by field_simp
          _ ≤ c₀ * (v - a) := mul_le_mul_of_nonneg_left hMax hc₀Pos.le
      linarith
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc huv hPhiCont.continuousOn ⟨hLow, hHigh⟩
    exact ⟨t, ht⟩
  let e : ℝ ≃o ℝ := hPhiStrictMono.orderIsoOfSurjective phi hPhiSurj
  let psi : ℝ → ℝ := e.symm
  have hPsiCont : Continuous psi := e.symm.continuous
  have hPsiStrictMono : StrictMono psi := e.symm.strictMono
  have hPsiPhi : ∀ t : ℝ, psi (phi t) = t := fun t ↦ e.symm_apply_apply t
  have hPhiPsi : ∀ s : ℝ, phi (psi s) = s := fun s ↦ e.apply_symm_apply s
  let S : ℝ := phi b
  have hSPos : 0 < S := by
    calc
      0 = phi a := hPhiA.symm
      _ < phi b := hPhiStrictMono hab
  have hPsiZero : psi 0 = a := by
    rw [← hPhiA, hPsiPhi]
  have hPsiS : psi S = b := hPsiPhi b
  have hMapsPhi : Set.MapsTo phi (Set.Icc a b) (Set.Icc 0 S) := fun t ht ↦
    ⟨hPhiA ▸ hPhiStrictMono.monotone ht.1, hPhiStrictMono.monotone ht.2⟩
  have hMapsPsi : Set.MapsTo psi (Set.Icc 0 S) (Set.Icc a b) := fun s hs ↦
    ⟨hPsiZero ▸ hPsiStrictMono.monotone hs.1, hPsiS ▸ hPsiStrictMono.monotone hs.2⟩
  refine ⟨S, phi, psi, hSPos, hPhiA, rfl, hPsiZero, hPsiS, hMapsPhi, hMapsPsi,
    fun t _ ↦ hPsiPhi t, fun s _ ↦ hPhiPsi s, hPhiStrictMono.strictMonoOn _,
    hPsiStrictMono.strictMonoOn _, ?_, ?_, ?_⟩
  · intro t ht
    refine intervalIntegral.integral_congr fun ξ hξ ↦ hgExtEq ξ ?_
    rw [Set.uIcc_of_le ht.1] at hξ
    exact ⟨hξ.1, hξ.2.trans ht.2⟩
  · intro t ht
    simpa only [hgExtEq t ht] using (hPhiStrictDeriv t).hasDerivAt
  · intro s hs
    have hStrict : HasStrictDerivAt psi (gExt (psi s))⁻¹ s :=
      (hPhiStrictDeriv (psi s)).of_local_left_inverse hPsiCont.continuousAt
        (hgExtPos (psi s)).ne' (Filter.Eventually.of_forall hPhiPsi)
    rw [hgExtEq (psi s) (hMapsPsi hs)] at hStrict
    exact hStrict.hasDerivAt

/-- Specializes `exists_integral_reparametrization` to `[0, T]` with `0 < T`, showing that the
inverse integral reparametrization `chi` satisfies `IsTimeChange T S chi` and has within-interval
derivative `(g (chi s))⁻¹` on `[0, S]`. -/
theorem isTimeChange_of_integral_reparametrization {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hgCont : ContinuousOn g (Set.Icc 0 T)) (hgPos : ∀ t ∈ Set.Icc 0 T, 0 < g t) :
    ∃ (S : ℝ) (zeta chi : ℝ → ℝ),
      0 < S ∧
      IsTimeChange T S chi ∧
      Set.MapsTo zeta (Set.Icc 0 T) (Set.Icc 0 S) ∧
      Set.LeftInvOn chi zeta (Set.Icc 0 T) ∧
      Set.RightInvOn chi zeta (Set.Icc 0 S) ∧
      (∀ t ∈ Set.Icc 0 T, zeta t = ∫ ξ in 0..t, g ξ) ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivAt zeta (g t) t) ∧
      (∀ s ∈ Set.Icc 0 S, HasDerivAt chi (g (chi s))⁻¹ s) ∧
      (∀ s ∈ Set.Icc 0 S, derivWithin chi (Set.Icc 0 S) s = (g (chi s))⁻¹) := by
  obtain ⟨S, zeta, chi, hSPos, _, _, hChiZero, hChiS, hMapsZeta, hMapsChi,
    hLeftInv, hRightInv, _, hStrictChi, hZetaInt, hZetaDeriv, hChiDeriv⟩ :=
    exists_integral_reparametrization hT hgCont hgPos
  have hSurjChi : Set.SurjOn chi (Set.Icc 0 S) (Set.Icc 0 T) :=
    fun t ht ↦ ⟨zeta t, hMapsZeta ht, hLeftInv ht⟩
  have hDerivWithin : ∀ s ∈ Set.Icc 0 S, derivWithin chi (Set.Icc 0 S) s = (g (chi s))⁻¹ :=
    fun s hs ↦ (hChiDeriv s hs).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hSPos s hs)
  have hTimeChange : IsTimeChange T S chi :=
    ⟨hT, hSPos, hStrictChi, hMapsChi, hSurjChi, hChiZero, hChiS, fun s hs ↦
      ⟨(hChiDeriv s hs).differentiableAt.differentiableWithinAt,
        by rw [hDerivWithin s hs]; exact inv_pos.2 (hgPos (chi s) (hMapsChi hs))⟩⟩
  exact ⟨S, zeta, chi, hSPos, hTimeChange, hMapsZeta, hLeftInv, hRightInv,
    hZetaInt, hZetaDeriv, hChiDeriv, hDerivWithin⟩

end Papers.arxiv_2604_11500
