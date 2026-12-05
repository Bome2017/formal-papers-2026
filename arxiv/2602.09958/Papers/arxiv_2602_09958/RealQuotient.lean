module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Albert Chern and Sadashige Ishida, "l'Hôpital rules for complex-valued functions in higher
dimensions", arXiv:2602.09958 (v1), https://arxiv.org/abs/2602.09958v1. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2602_09958.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2602_09958.TaylorFactorization
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Smooth Quotients of Real-Valued Functions with Common Simple Zeros

This module formalizes the real-valued l'Hôpital regularity theorems of Albert Chern and
Sadashige Ishida, *l'Hôpital rules for complex-valued functions in higher dimensions*
(`arXiv:2602.09958v1`):

- Theorem 1 (`thm:RealQuotient1D`) and Appendix B (`app:ProofOfRealQuotient1D`): existence of a
  nowhere-vanishing `C^{k-1}` quotient `φ` of two `C^k` real-valued functions on an open real set
  sharing simple zeros, agreeing with `f' / g'` on the common zero set, together with the `C^∞`
  specialization;
- Equation (4) (`eq:WhitneyTowardsMultidiemsion`): the first-coordinate multivariable Whitney
  slice factorization on open sets star-shaped in the first variable;
- Theorem 2 (`thm:RealQuotientnD`) and Appendix C (`app:ProofOfRealQuotientnD`): existence of a
  nowhere-vanishing `C^{k-1}` quotient `φ` of two `C^k` real-valued functions on an open subset of
  a real Banach space sharing simple zeros, satisfying `Df = φ • Dg` on the common zero set,
  together with the `C^∞` specialization on `EuclideanSpace ℝ (Fin n)`.

All results are established at full `C^k → C^{k-1}` (`k : ℕ∞`, `1 ≤ k`, including `k = ∞`)
generality as noted in Section 5 (`sec:Generalizations`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_09958.real_quotient_oneD_contDiff`,
  `Papers.arxiv_2602_09958.real_quotient_oneD_smooth`
- `Papers.arxiv_2602_09958.whitney_slice_factorization`
- `Papers.arxiv_2602_09958.real_quotient_nD_contDiff`,
  `Papers.arxiv_2602_09958.real_quotient_nD_smooth`

## Source correspondence

- Section 1, Theorem 1 (`thm:RealQuotient1D`), Appendix B (`app:ProofOfRealQuotient1D`), and
  Section 5 (`sec:Generalizations`): `real_quotient_oneD_contDiff`, `real_quotient_oneD_smooth`.
- Appendix A, Equation (4) (`eq:WhitneyTowardsMultidiemsion`): `whitney_slice_factorization`.
- Section 1, Theorem 2 (`thm:RealQuotientnD`), Appendix C (`app:ProofOfRealQuotientnD`), and
  Section 5 (`sec:Generalizations`): `real_quotient_nD_contDiff`, `real_quotient_nD_smooth`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2602_09958

/-! ### Auxiliary regularity and linear-algebra lemmas -/

private lemma enat_sub_one_le (k : ℕ∞) : ((k - 1 : ℕ∞) : ℕ∞ω) ≤ (k : ℕ∞ω) := by
  cases k with
  | top => simp
  | coe n =>
    norm_cast
    exact Nat.sub_le n 1

private lemma enat_sub_one_add_one_le {k : ℕ∞} (hk : 1 ≤ k) :
    ((k - 1 : ℕ∞) : ℕ∞ω) + 1 ≤ (k : ℕ∞ω) := by
  cases k with
  | top => simp
  | coe n =>
    have hn : 1 ≤ n := by exact_mod_cast hk
    have h : n - 1 + 1 = n := Nat.sub_add_cancel hn
    norm_cast
    simp [h]

private lemma enat_coe_ne_zero {k : ℕ∞} (hk : 1 ≤ k) : ((k : ℕ∞) : ℕ∞ω) ≠ 0 := by
  intro h0
  have hk0 : k = 0 := by exact_mod_cast h0
  rw [hk0] at hk
  exact absurd hk (by decide)

private lemma existsUnique_real_smul_of_ker_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Df Dg : E →L[ℝ] ℝ} (hsurj : Function.Surjective Dg) (hker : Dg.ker ≤ Df.ker) :
    ∃! c : ℝ, Df = c • Dg := by
  obtain ⟨v, hv⟩ := hsurj 1
  refine ⟨Df v, ?_, ?_⟩
  · ext x
    have hmem : x - Dg x • v ∈ Dg.ker := by
      change Dg (x - Dg x • v) = 0
      rw [map_sub, map_smul, hv, smul_eq_mul, mul_one, sub_self]
    have hf0 : Df (x - Dg x • v) = 0 := hker hmem
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hf0
    simp only [smul_apply, smul_eq_mul]
    rw [hf0, mul_comm]
  · intro c hc
    have hval := DFunLike.congr_fun hc v
    simpa [hv] using hval.symm

private lemma real_smul_eq_of_surjective {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Dg : E →L[ℝ] ℝ} (hsurj : Function.Surjective Dg)
    {c₁ c₂ : ℝ} (h : c₁ • Dg = c₂ • Dg) : c₁ = c₂ := by
  obtain ⟨v, hv⟩ := hsurj 1
  have hval := DFunLike.congr_fun h v
  simpa [hv] using hval

/-! ### One-dimensional smooth quotient of real functions -/

/-- For `C^k` (`1 ≤ k`) real-valued functions `f` and `g` on an open set `I ⊆ ℝ` with simple zeros
and identical zero sets, there exists a nowhere-vanishing `C^{k - 1}` function `φ : ℝ → ℝ` on `I`
such that `f x = g x * φ x` on `I` and `φ x = deriv f x / deriv g x` at every common zero. -/
theorem real_quotient_oneD_contDiff
    {I : Set ℝ} (hI : IsOpen I) {k : ℕ∞} (hk : 1 ≤ k)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ k f I) (hg : ContDiffOn ℝ k g I)
    (hfs : HasRealSimpleZeros1D f I) (hgs : HasRealSimpleZeros1D g I)
    (hzero : zeroSet f I = zeroSet g I) :
    ∃ φ : ℝ → ℝ,
      ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω) φ I ∧
        (∀ x ∈ I, φ x ≠ 0) ∧
        (∀ x ∈ I, f x = g x * φ x) ∧
        (∀ x ∈ I, f x = 0 → φ x = deriv f x / deriv g x) := by
  classical
  let φ : ℝ → ℝ := fun x ↦ if g x = 0 then deriv f x / deriv g x else f x / g x
  have hzero_iff : ∀ x ∈ I, f x = 0 ↔ g x = 0 := zeroSet_eq_iff.mp hzero
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · intro a ha
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hga : g a = 0
    · have hfa : f a = 0 := (hzero_iff a ha).mpr hga
      have hdg_ne : deriv g a ≠ 0 := hasRealSimpleZeros1D_iff.mp hgs a ha hga
      obtain ⟨r, hr, hrI⟩ := Metric.isOpen_iff.mp hI a ha
      have haB : a ∈ Metric.ball a r := Metric.mem_ball_self hr
      obtain ⟨p, hp_cd, hp_fac, hp_der⟩ := whitney_oneD_factorization_at
        Metric.isOpen_ball (convex_ball a r) haB hk (hf.mono hrI)
      obtain ⟨q, hq_cd, hq_fac, hq_der⟩ := whitney_oneD_factorization_at
        Metric.isOpen_ball (convex_ball a r) haB hk (hg.mono hrI)
      have hpa : p a = deriv f a := by
        simpa [iteratedDeriv_zero, iteratedDeriv_one] using hp_der 0 (by simpa using hk)
      have hqa : q a = deriv g a := by
        simpa [iteratedDeriv_zero, iteratedDeriv_one] using hq_der 0 (by simpa using hk)
      have hqa_ne : q a ≠ 0 := hqa.symm ▸ hdg_ne
      have hp_at : ContDiffAt ℝ ((k - 1 : ℕ∞) : ℕ∞ω) p a :=
        hp_cd.contDiffAt (Metric.isOpen_ball.mem_nhds haB)
      have hq_at : ContDiffAt ℝ ((k - 1 : ℕ∞) : ℕ∞ω) q a :=
        hq_cd.contDiffAt (Metric.isOpen_ball.mem_nhds haB)
      have hq_ne_ev : ∀ᶠ x in 𝓝 a, q x ≠ 0 :=
        hq_at.continuousAt.eventually_ne hqa_ne
      have hev : φ =ᶠ[𝓝 a] fun x ↦ p x / q x := by
        filter_upwards [Metric.isOpen_ball.mem_nhds haB, hq_ne_ev] with x hxB hqx
        by_cases hxa : x = a
        · subst hxa
          dsimp only [φ]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hga h), hpa, hqa]
        · have hfx : f x = (x - a) * p x := by simpa [hfa] using hp_fac x hxB
          have hgx : g x = (x - a) * q x := by simpa [hga] using hq_fac x hxB
          have hgx_ne : g x ≠ 0 := by
            rw [hgx]
            exact mul_ne_zero (sub_ne_zero.mpr hxa) hqx
          dsimp only [φ]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgx_ne), hfx, hgx,
            mul_div_mul_left _ _ (sub_ne_zero.mpr hxa)]
      exact (hp_at.div hq_at hqa_ne).congr_of_eventuallyEq hev
    · have hf_at : ContDiffAt ℝ ((k - 1 : ℕ∞) : ℕ∞ω) f a :=
        (hf.contDiffAt (hI.mem_nhds ha)).of_le (enat_sub_one_le k)
      have hg_at : ContDiffAt ℝ ((k - 1 : ℕ∞) : ℕ∞ω) g a :=
        (hg.contDiffAt (hI.mem_nhds ha)).of_le (enat_sub_one_le k)
      have hg_ne_ev : ∀ᶠ x in 𝓝 a, g x ≠ 0 := hg_at.continuousAt.eventually_ne hga
      have hev : φ =ᶠ[𝓝 a] fun x ↦ f x / g x := by
        filter_upwards [hg_ne_ev] with x hgx
        dsimp only [φ]
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h hgx)
      exact (hf_at.div hg_at hga).congr_of_eventuallyEq hev
  · intro x hx
    dsimp only [φ]
    split_ifs with hgx
    · have hfx : f x = 0 := (hzero_iff x hx).mpr hgx
      exact div_ne_zero (hasRealSimpleZeros1D_iff.mp hfs x hx hfx)
        (hasRealSimpleZeros1D_iff.mp hgs x hx hgx)
    · have hfx : f x ≠ 0 := fun h ↦ hgx ((hzero_iff x hx).mp h)
      exact div_ne_zero hfx hgx
  · intro x hx
    dsimp only [φ]
    split_ifs with hgx
    · have hfx : f x = 0 := (hzero_iff x hx).mpr hgx
      rw [hfx, hgx, zero_mul]
    · exact (mul_div_cancel₀ (f x) hgx).symm
  · intro x hx hfx
    have hgx : g x = 0 := (hzero_iff x hx).mp hfx
    dsimp only [φ]
    exact ite_eq_left_iff.mpr (fun h ↦ absurd hgx h)

/-- Smooth (`C^∞`) specialization of `real_quotient_oneD_contDiff`: smooth real-valued functions
with identical simple zero sets on an open real set admit a nowhere-vanishing smooth quotient
agreeing with `deriv f / deriv g` on the common zero set. -/
theorem real_quotient_oneD_smooth
    {I : Set ℝ} (hI : IsOpen I)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f I) (hg : ContDiffOn ℝ ∞ g I)
    (hfs : HasRealSimpleZeros1D f I) (hgs : HasRealSimpleZeros1D g I)
    (hzero : zeroSet f I = zeroSet g I) :
    ∃ φ : ℝ → ℝ,
      ContDiffOn ℝ ∞ φ I ∧
        (∀ x ∈ I, φ x ≠ 0) ∧
        (∀ x ∈ I, f x = g x * φ x) ∧
        (∀ x ∈ I, f x = 0 → φ x = deriv f x / deriv g x) := by
  simpa using real_quotient_oneD_contDiff hI (k := (⊤ : ℕ∞)) le_top hf hg hfs hgs hzero

/-! ### Multivariable Whitney slice factorization -/

/-- First-coordinate Whitney slice factorization on an open subset of `ℝ × G` star-shaped in the
first variable: every `C^k` (`1 ≤ k`) map `f : ℝ × G → F` into a real Banach space factors as
`f (x₁, x') = f (0, x') + x₁ • p (x₁, x')` with `p ∈ C^{k - 1}(U; F)` satisfying
`p (0, x') = fderiv ℝ f (0, x') (1, 0)`. -/
theorem whitney_slice_factorization
    {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set (ℝ × G)} (hU : IsOpen U)
    (hstar : ∀ p ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1, (t * p.1, p.2) ∈ U)
    {k : ℕ∞} (hk : 1 ≤ k) {f : ℝ × G → F} (hf : ContDiffOn ℝ k f U) :
    ∃ p : ℝ × G → F,
      ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω) p U ∧
        (∀ x ∈ U, f x = f (0, x.2) + x.1 • p x) ∧
        (∀ x ∈ U, x.1 = 0 → p x = fderiv ℝ f x (1, 0)) := by
  let p : ℝ × G → F := fun x ↦ ∫ t in (0 : ℝ)..1, fderiv ℝ f (t * x.1, x.2) (1, 0)
  refine ⟨p, ?_, ?_, ?_⟩
  · have hf' : ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω) (fderiv ℝ f) U :=
      hf.fderiv_of_isOpen hU (enat_sub_one_add_one_le hk)
    have hdir : ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω)
        (fun z : ℝ × G ↦ fderiv ℝ f z ((1 : ℝ), (0 : G))) U :=
      (ContinuousLinearMap.apply ℝ F ((1 : ℝ), (0 : G))).contDiff.comp_contDiffOn hf'
    have hcomp : ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω)
        (Function.uncurry fun (x : ℝ × G) (t : ℝ) ↦ fderiv ℝ f (t * x.1, x.2) ((1 : ℝ), (0 : G)))
        (U ×ˢ [[(0 : ℝ), 1]]) := by
      refine hdir.comp (by fun_prop) fun q hq ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hq
      exact hstar q.1 hq.1 q.2 hq.2
    exact hcomp.parametric_intervalIntegral hU
  · intro x hx
    have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (t * x.1, x.2) ∈ U := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact hstar x hx t ht
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ f (s * x.1, x.2))
          (x.1 • fderiv ℝ f (t * x.1, x.2) ((1 : ℝ), (0 : G))) t := by
      intro t ht
      have hfdiff : DifferentiableAt ℝ f (t * x.1, x.2) :=
        (hf.contDiffAt (hU.mem_nhds (hseg t ht))).differentiableAt (enat_coe_ne_zero hk)
      have h1 : HasDerivAt (fun s : ℝ ↦ s * x.1) x.1 t := by
        simpa using (hasDerivAt_id t).mul_const x.1
      have hpath : HasDerivAt (fun s : ℝ ↦ (s * x.1, x.2)) (x.1, (0 : G)) t := by
        simpa using (h1.hasFDerivAt.prodMk (hasDerivAt_const t x.2).hasFDerivAt).hasDerivAt
      have hcomp := hfdiff.hasFDerivAt.comp_hasDerivAt t hpath
      have hvec : (x.1, (0 : G)) = x.1 • ((1 : ℝ), (0 : G)) := by
        ext <;> simp
      rw [hvec, map_smul] at hcomp
      exact hcomp
    have hcont : ContinuousOn
        (fun t : ℝ ↦ x.1 • fderiv ℝ f (t * x.1, x.2) ((1 : ℝ), (0 : G))) (Set.uIcc 0 1) := by
      have hfc : ContinuousOn (fderiv ℝ f) U :=
        hf.continuousOn_fderiv_of_isOpen hU (by exact_mod_cast hk)
      have hdir_c : ContinuousOn (fun z : ℝ × G ↦ fderiv ℝ f z ((1 : ℝ), (0 : G))) U :=
        (ContinuousLinearMap.apply ℝ F ((1 : ℝ), (0 : G))).continuous.comp_continuousOn hfc
      exact continuousOn_const.smul (hdir_c.comp (by fun_prop) hseg)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    rw [one_mul, zero_mul, intervalIntegral.integral_smul] at hint
    exact sub_eq_iff_eq_add'.mp hint.symm
  · rintro ⟨x₁, x₂⟩ _ hx₁
    dsimp only at hx₁
    subst hx₁
    simp [p]

/-! ### Multivariable smooth quotient of real functions -/

private lemma ball_prod_star_fst {G : Type*} [NormedAddCommGroup G] {r : ℝ} :
    ∀ y ∈ Metric.ball (0 : ℝ × G) r, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (t * y.1, y.2) ∈ Metric.ball 0 r := by
  intro y hy t ht
  rw [mem_ball_zero_iff] at hy ⊢
  rw [Prod.norm_def, max_lt_iff] at hy ⊢
  refine ⟨?_, hy.2⟩
  calc
    ‖t * y.1‖ = |t| * ‖y.1‖ := by rw [norm_mul, Real.norm_eq_abs]
    _ = t * ‖y.1‖ := by rw [abs_of_nonneg ht.1]
    _ ≤ 1 * ‖y.1‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
    _ = ‖y.1‖ := one_mul _
    _ < r := hy.1

private lemma fderiv_comp_inr_eq_zero_of_zero_slice
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {B : Set (ℝ × G)} (hB : IsOpen B) {fTilde : ℝ × G → ℝ}
    {y₂ : G} (hy : ((0 : ℝ), y₂) ∈ B)
    (hfTilde_diff : DifferentiableAt ℝ fTilde ((0 : ℝ), y₂))
    (hslice : ∀ z ∈ B, z.1 = 0 → fTilde z = 0) :
    (fderiv ℝ fTilde ((0 : ℝ), y₂)).comp (ContinuousLinearMap.inr ℝ ℝ G) = 0 := by
  let inrL : G →L[ℝ] ℝ × G := ContinuousLinearMap.inr ℝ ℝ G
  have hmem : ∀ᶠ z : G in 𝓝 y₂, inrL z ∈ B :=
    inrL.continuous.continuousAt.preimage_mem_nhds (hB.mem_nhds hy)
  have hev : (fTilde ∘ inrL) =ᶠ[𝓝 y₂] fun _ : G ↦ (0 : ℝ) := by
    filter_upwards [hmem] with z hz
    exact hslice (inrL z) hz rfl
  have h1 : HasFDerivAt (fTilde ∘ inrL) ((fderiv ℝ fTilde ((0 : ℝ), y₂)).comp inrL) y₂ :=
    hfTilde_diff.hasFDerivAt.comp y₂ inrL.hasFDerivAt
  have h2 : HasFDerivAt (fTilde ∘ inrL) (0 : G →L[ℝ] ℝ) y₂ :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y₂).congr_of_eventuallyEq hev
  exact h1.unique h2

private lemma real_quotient_nD_contDiffAt_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {k : ℕ∞} (hk : 1 ≤ k)
    {f g : E → ℝ} (hf : ContDiffOn ℝ k f Ω) (hg : ContDiffOn ℝ k g Ω)
    (hgs : HasRealSimpleZeros g Ω) (hzero : zeroSet f Ω = zeroSet g Ω)
    {φ : E → ℝ}
    (hφ_ne : ∀ x ∈ Ω, g x ≠ 0 → φ x = f x / g x)
    (hφ_zero : ∀ x ∈ Ω, g x = 0 → ∀ c : ℝ, fderiv ℝ f x = c • fderiv ℝ g x → φ x = c)
    {a : E} (ha : a ∈ Ω) (hga : g a = 0) :
    ContDiffAt ℝ ((k - 1 : ℕ∞) : ℕ∞ω) φ a := by
  have hg1 : ContDiffOn ℝ 1 g Ω := hg.of_le (by exact_mod_cast hk)
  have hgs_strict : HasStrictFDerivAt g (fderiv ℝ g a) a :=
    (hg1.contDiffAt (hΩ.mem_nhds ha)).hasStrictFDerivAt_fderiv one_ne_zero
  have hsurj_g : Function.Surjective (fderiv ℝ g a) := hgs.surjective_fderiv ha hga
  have hrange : (fderiv ℝ g a).range = ⊤ := LinearMap.range_eq_top.mpr hsurj_g
  have hker : (fderiv ℝ g a).ker.ClosedComplemented :=
    closedComplemented_ker_of_surjective_finDim hsurj_g
  let Φ := hgs_strict.implicitToOpenPartialHomeomorphOfComplemented g (fderiv ℝ g a) hrange hker
  have ha_src : a ∈ Φ.source :=
    hgs_strict.mem_implicitToOpenPartialHomeomorphOfComplemented_source hrange hker
  have hΦa : Φ a = (0, 0) := by simp [Φ, hga]
  have hΦ_fst : ∀ x : E, (Φ x).1 = g x := fun x ↦
    congrArg Prod.fst
      (hgs_strict.implicitToOpenPartialHomeomorphOfComplemented_apply hrange hker x)
  let W : Set E := Ω ∩ hgs_strict.implicitCoordSource hrange hker ∩ Φ.source
  have hW_open : IsOpen W :=
    (hΩ.inter (hgs_strict.isOpen_implicitCoordSource hrange hker)).inter Φ.open_source
  have haW : a ∈ W := ⟨⟨ha, hgs_strict.mem_implicitCoordSource hrange hker⟩, ha_src⟩
  let V : Set (ℝ × (fderiv ℝ g a).ker) := Φ.target ∩ Φ.symm ⁻¹' W
  have hV_open : IsOpen V := Φ.continuousOn_symm.isOpen_inter_preimage Φ.open_target hW_open
  have h0_tgt : ((0 : ℝ), (0 : (fderiv ℝ g a).ker)) ∈ Φ.target := hΦa ▸ Φ.map_source ha_src
  have hΦsymm0 : Φ.symm (0, 0) = a := hΦa ▸ Φ.left_inv ha_src
  have h0V : ((0 : ℝ), (0 : (fderiv ℝ g a).ker)) ∈ V := ⟨h0_tgt, by simpa [hΦsymm0] using haW⟩
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV_open (0, 0) h0V
  let B : Set (ℝ × (fderiv ℝ g a).ker) := Metric.ball 0 r
  have hΦsymm_cd : ContDiffOn ℝ k Φ.symm B := fun y hy ↦
    (hgs_strict.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm_of_mem hrange hker
      (hrV hy).1 (hrV hy).2.1.2 (hg.contDiffAt (hΩ.mem_nhds (hrV hy).2.1.1))).contDiffWithinAt
  let fTilde : ℝ × (fderiv ℝ g a).ker → ℝ := f ∘ Φ.symm
  have hfTilde_cd : ContDiffOn ℝ k fTilde B := hf.comp hΦsymm_cd fun y hy ↦ (hrV hy).2.1.1
  have hg_symm : ∀ y ∈ B, g (Φ.symm y) = y.1 := fun y hy ↦ by
    rw [← hΦ_fst (Φ.symm y), Φ.right_inv (hrV hy).1]
  have hfTilde_zero : ∀ y ∈ B, y.1 = 0 → fTilde y = 0 := fun y hy hy1 ↦
    ((zeroSet_eq_iff.mp hzero) (Φ.symm y) (hrV hy).2.1.1).mpr ((hg_symm y hy).trans hy1)
  obtain ⟨p, hp_cd, hp_fac, hp_zero⟩ :=
    whitney_slice_factorization Metric.isOpen_ball (ball_prod_star_fst (r := r)) hk hfTilde_cd
  have hΦ_at : ContDiffAt ℝ k Φ a :=
    hgs_strict.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented
      (hg.contDiffAt (hΩ.mem_nhds ha)) hrange hker
  have hΦaB : Φ a ∈ B := by rw [hΦa]; exact Metric.mem_ball_self hr
  have hΦ_preB : Φ ⁻¹' B ∈ 𝓝 a :=
    hΦ_at.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hΦaB)
  have hev : φ =ᶠ[𝓝 a] p ∘ Φ := by
    filter_upwards [Φ.open_source.mem_nhds ha_src, hΩ.mem_nhds ha, hΦ_preB] with x hx_src hxΩ hΦxB
    have h0xB : ((0 : ℝ), (Φ x).2) ∈ B := by
      have h := ball_prod_star_fst (r := r) (Φ x) hΦxB 0 ⟨le_rfl, zero_le_one⟩
      rwa [zero_mul] at h
    have hfTildex : fTilde (Φ x) = f x := by
      simp only [fTilde, Function.comp_apply, Φ.left_inv hx_src]
    have hfx_fac : f x = g x * p (Φ x) := by
      have hfac := hp_fac (Φ x) hΦxB
      rwa [hfTildex, hfTilde_zero (0, (Φ x).2) h0xB rfl, zero_add, hΦ_fst x, smul_eq_mul] at hfac
    by_cases hgx : g x = 0
    · refine hφ_zero x hxΩ hgx (p (Φ x)) ?_
      have hΦx1 : (Φ x).1 = 0 := (hΦ_fst x).trans hgx
      have hΦx_eq : Φ x = ((0 : ℝ), (Φ x).2) := Prod.ext hΦx1 rfl
      have hΦ_diffx : DifferentiableAt ℝ Φ x :=
        (hgs_strict.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented
          (hg.contDiffAt (hΩ.mem_nhds hxΩ)) hrange hker).differentiableAt (enat_coe_ne_zero hk)
      have hfTilde_diffx : DifferentiableAt ℝ fTilde (Φ x) :=
        (hfTilde_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hΦxB)).differentiableAt
          (enat_coe_ne_zero hk)
      have hcomp_f : fderiv ℝ f x = (fderiv ℝ fTilde (Φ x)).comp (fderiv ℝ Φ x) := by
        have hev_f : f =ᶠ[𝓝 x] fTilde ∘ Φ := by
          filter_upwards [Φ.open_source.mem_nhds hx_src] with z hz
          simp only [fTilde, Function.comp_apply, Φ.left_inv hz]
        exact ((hfTilde_diffx.hasFDerivAt.comp x hΦ_diffx.hasFDerivAt).congr_of_eventuallyEq
          hev_f).fderiv
      have hcomp_g : fderiv ℝ g x =
          (ContinuousLinearMap.fst ℝ ℝ (fderiv ℝ g a).ker).comp (fderiv ℝ Φ x) := by
        have hev_g : g =ᶠ[𝓝 x] (ContinuousLinearMap.fst ℝ ℝ (fderiv ℝ g a).ker) ∘ Φ :=
          Filter.Eventually.of_forall fun z ↦ (hΦ_fst z).symm
        exact (((ContinuousLinearMap.fst ℝ ℝ (fderiv ℝ g a).ker).hasFDerivAt.comp x
          hΦ_diffx.hasFDerivAt).congr_of_eventuallyEq hev_g).fderiv
      have hinr0 :
          (fderiv ℝ fTilde (Φ x)).comp (ContinuousLinearMap.inr ℝ ℝ (fderiv ℝ g a).ker) = 0 := by
        have h0 := fderiv_comp_inr_eq_zero_of_zero_slice Metric.isOpen_ball
          (hΦx_eq ▸ hΦxB) (hΦx_eq ▸ hfTilde_diffx) hfTilde_zero
        rwa [← hΦx_eq] at h0
      have hfd_fTilde : fderiv ℝ fTilde (Φ x) =
          p (Φ x) • ContinuousLinearMap.fst ℝ ℝ (fderiv ℝ g a).ker := by
        apply ContinuousLinearMap.ext
        rintro ⟨u, w⟩
        have hdecomp : (u, w) = u • ((1 : ℝ), (0 : (fderiv ℝ g a).ker)) +
            ContinuousLinearMap.inr ℝ ℝ (fderiv ℝ g a).ker w := by ext <;> simp
        have hw0 :
            fderiv ℝ fTilde (Φ x) (ContinuousLinearMap.inr ℝ ℝ (fderiv ℝ g a).ker w) = 0 := by
          simpa using DFunLike.congr_fun hinr0 w
        calc
          fderiv ℝ fTilde (Φ x) (u, w)
              = fderiv ℝ fTilde (Φ x) (u • ((1 : ℝ), (0 : (fderiv ℝ g a).ker)) +
                  ContinuousLinearMap.inr ℝ ℝ (fderiv ℝ g a).ker w) := by rw [hdecomp]
          _ = u * p (Φ x) := by
                rw [map_add, map_smul, hw0, add_zero, hp_zero (Φ x) hΦxB hΦx1, smul_eq_mul]
          _ = (p (Φ x) • ContinuousLinearMap.fst ℝ ℝ (fderiv ℝ g a).ker) (u, w) := by
                simp [mul_comm]
      rw [hcomp_f, hfd_fTilde, ContinuousLinearMap.smul_comp, ← hcomp_g]
    · simp only [Function.comp_apply]
      rw [hφ_ne x hxΩ hgx, hfx_fac, mul_div_cancel_left₀ _ hgx]
  have hp_at : ContDiffAt ℝ ((k - 1 : ℕ∞) : ℕ∞ω) p (Φ a) :=
    hp_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hΦaB)
  exact (hp_at.comp a (hΦ_at.of_le (enat_sub_one_le k))).congr_of_eventuallyEq hev

/-- Multivariable smooth quotient of real functions at full `C^k` (`1 ≤ k`) generality on any real
Banach space `E`: if `f, g ∈ C^k(Ω; ℝ)` have simple zeros and identical zero sets on an open set
`Ω ⊆ E`, then there exists a nowhere-vanishing `φ ∈ C^{k - 1}(Ω; ℝ)` such that `f x = g x * φ x`
on `Ω` and `fderiv ℝ f a = φ a • fderiv ℝ g a` at every common zero `a ∈ Ω`. -/
theorem real_quotient_nD_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {k : ℕ∞} (hk : 1 ≤ k)
    {f g : E → ℝ} (hf : ContDiffOn ℝ k f Ω) (hg : ContDiffOn ℝ k g Ω)
    (hfs : HasRealSimpleZeros f Ω) (hgs : HasRealSimpleZeros g Ω)
    (hzero : zeroSet f Ω = zeroSet g Ω) :
    ∃ φ : E → ℝ,
      ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω) φ Ω ∧
        (∀ x ∈ Ω, φ x ≠ 0) ∧
        (∀ x ∈ Ω, f x = g x * φ x) ∧
        (∀ a ∈ Ω, f a = 0 → fderiv ℝ f a = φ a • fderiv ℝ g a) := by
  classical
  have hf1 : ContDiffOn ℝ 1 f Ω := hf.of_le (by exact_mod_cast hk)
  have hg1 : ContDiffOn ℝ 1 g Ω := hg.of_le (by exact_mod_cast hk)
  have hzero_iff : ∀ x ∈ Ω, f x = 0 ↔ g x = 0 := zeroSet_eq_iff.mp hzero
  let lam : E → ℝ := fun x ↦
    if h : ∃ c : ℝ, fderiv ℝ f x = c • fderiv ℝ g x then h.choose else 0
  let φ : E → ℝ := fun x ↦ if g x = 0 then lam x else f x / g x
  have hlam_spec : ∀ x ∈ Ω, g x = 0 → fderiv ℝ f x = lam x • fderiv ℝ g x := by
    intro x hx hgx
    have hfx : f x = 0 := (hzero_iff x hx).mpr hgx
    have hker := ker_fderiv_eq_of_common_zeroSet hΩ hf1 hg1 hzero hx hfx
      (hfs.surjective_fderiv hx hfx) (hgs.surjective_fderiv hx hgx)
    have hex : ∃ c : ℝ, fderiv ℝ f x = c • fderiv ℝ g x :=
      (existsUnique_real_smul_of_ker_le (hgs.surjective_fderiv hx hgx) hker.ge).exists
    dsimp only [lam]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact hex.choose_spec
  have hφ_ne : ∀ x ∈ Ω, g x ≠ 0 → φ x = f x / g x := fun x _ hgx ↦ by
    dsimp only [φ]
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h hgx)
  have hφ_zero : ∀ x ∈ Ω, g x = 0 → ∀ c : ℝ, fderiv ℝ f x = c • fderiv ℝ g x → φ x = c := by
    intro x hx hgx c hc
    have hlam : fderiv ℝ f x = lam x • fderiv ℝ g x := hlam_spec x hx hgx
    have heq : lam x = c :=
      real_smul_eq_of_surjective (hgs.surjective_fderiv hx hgx) (hlam.symm.trans hc)
    dsimp only [φ]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hgx h), heq]
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · intro a ha
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hga : g a = 0
    · exact real_quotient_nD_contDiffAt_zero hΩ hk hf hg hgs hzero hφ_ne hφ_zero ha hga
    · have hf_at : ContDiffAt ℝ ((k - 1 : ℕ∞) : ℕ∞ω) f a :=
        (hf.contDiffAt (hΩ.mem_nhds ha)).of_le (enat_sub_one_le k)
      have hg_at : ContDiffAt ℝ ((k - 1 : ℕ∞) : ℕ∞ω) g a :=
        (hg.contDiffAt (hΩ.mem_nhds ha)).of_le (enat_sub_one_le k)
      have hg_ne_ev : ∀ᶠ x in 𝓝 a, g x ≠ 0 := hg_at.continuousAt.eventually_ne hga
      have hev : φ =ᶠ[𝓝 a] fun x ↦ f x / g x := by
        filter_upwards [hΩ.mem_nhds ha, hg_ne_ev] with x hxΩ hgx
        exact hφ_ne x hxΩ hgx
      exact (hf_at.div hg_at hga).congr_of_eventuallyEq hev
  · intro x hx
    by_cases hgx : g x = 0
    · have hfx : f x = 0 := (hzero_iff x hx).mpr hgx
      have hlam := hlam_spec x hx hgx
      have hφx : φ x = lam x := by
        dsimp only [φ]
        exact ite_eq_left_iff.mpr (fun h ↦ absurd hgx h)
      rw [hφx]
      intro h0
      rw [h0, zero_smul] at hlam
      exact hasRealSimpleZeros_iff.mp hfs x hx hfx hlam
    · rw [hφ_ne x hx hgx]
      exact div_ne_zero (fun h ↦ hgx ((hzero_iff x hx).mp h)) hgx
  · intro x hx
    by_cases hgx : g x = 0
    · have hfx : f x = 0 := (hzero_iff x hx).mpr hgx
      rw [hfx, hgx, zero_mul]
    · rw [hφ_ne x hx hgx, mul_div_cancel₀ _ hgx]
  · intro a ha hfa
    have hga : g a = 0 := (hzero_iff a ha).mp hfa
    have hφa : φ a = lam a := by
      dsimp only [φ]
      exact ite_eq_left_iff.mpr (fun h ↦ absurd hga h)
    rw [hφa]
    exact hlam_spec a ha hga

/-- Smooth (`C^∞`) specialization of `real_quotient_nD_contDiff` on `EuclideanSpace ℝ (Fin n)`:
smooth real-valued functions on an open set `Ω ⊆ ℝ^n` with simple zeros and a common zero set
admit a nowhere-vanishing smooth quotient `φ ∈ C^∞(Ω)` such that `f = g * φ`. -/
theorem real_quotient_nD_smooth
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (hfs : HasRealSimpleZeros f Ω) (hgs : HasRealSimpleZeros g Ω)
    (hzero : zeroSet f Ω = zeroSet g Ω) :
    ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ ∞ φ Ω ∧
        (∀ x ∈ Ω, φ x ≠ 0) ∧
        ∀ x ∈ Ω, f x = g x * φ x := by
  obtain ⟨φ, hφ_cd, hφ_ne, hφ_fac, _⟩ :=
    real_quotient_nD_contDiff hΩ (k := (⊤ : ℕ∞)) le_top hf hg hfs hgs hzero
  exact ⟨φ, by simpa using hφ_cd, hφ_ne, hφ_fac⟩

end Papers.arxiv_2602_09958
