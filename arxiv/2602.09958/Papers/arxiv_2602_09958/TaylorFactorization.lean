module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Albert Chern and Sadashige Ishida, "l'Hôpital rules for complex-valued functions in higher
dimensions", arXiv:2602.09958 (v1), https://arxiv.org/abs/2602.09958v1. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# First-order Whitney and Taylor factorizations

This module formalizes Appendix A (`lemma:Whitney`, `lemma:Taylor`) and Appendix D
(`lemma:ComplexWhitney`) of Chern and Ishida (`arXiv:2602.09958v1`) at full `C^k` (`k : ℕ∞`,
`1 ≤ k`, including `k = ∞`) generality (Section 5, `sec:Generalizations`).

## Main declarations

* `Papers.arxiv_2602_09958.whitneyFactor`, `Papers.arxiv_2602_09958.whitneyFactor_def`,
  `Papers.arxiv_2602_09958.whitneyFactor_zero`: the integral averaged derivative
  `x ↦ ∫ t in (0 : ℝ)..1, deriv f (t * x)` and its defining and zero-evaluation identities.
* `Papers.arxiv_2602_09958.sub_eq_smul_whitneyFactor`,
  `Papers.arxiv_2602_09958.eq_add_smul_whitneyFactor`:
  first-order factorization `f x = f 0 + x • whitneyFactor f x` on an open convex set `I ∋ 0`.
* `Papers.arxiv_2602_09958.contDiffOn_whitneyFactor`: `C^{k - 1}` regularity of
  `whitneyFactor f` on `I` when `f` is `C^k` on `I` (`1 ≤ k`).
* `Papers.arxiv_2602_09958.iteratedDeriv_whitneyFactor`,
  `Papers.arxiv_2602_09958.iteratedDeriv_whitneyFactor_zero`: integral formula for iterated
  derivatives of `whitneyFactor f` and its value `((j + 1 : ℝ)⁻¹) • iteratedDeriv (j + 1) f 0`
  at `0`.
* `Papers.arxiv_2602_09958.whitney_oneD_factorization`,
  `Papers.arxiv_2602_09958.whitney_oneD_factorization_at`:
  1D real `C^k` Whitney factorization (`lemma:Whitney`) at `0` and at arbitrary `a ∈ I`.
* `Papers.arxiv_2602_09958.complex_whitney_oneD_factorization`,
  `Papers.arxiv_2602_09958.complex_whitney_oneD_factorization_at`: 1D complex-valued `C^k`
  Whitney factorization (`lemma:ComplexWhitney`) at `0` and at arbitrary `a ∈ I`.
* `Papers.arxiv_2602_09958.taylor_firstOrder_factorization`: multivariable `C^k` first-order
  Taylor factorization (`lemma:Taylor`) on an arbitrary open set `U` in a finite-dimensional real
  normed space, yielding `H ∈ C^{k - 1}(U; E →L[ℝ] F)` with `H a = 0`.
* `Papers.arxiv_2602_09958.taylor_firstOrder_matrix_factorization`: Euclidean matrix
  specialization yielding `H : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ` of class
  `C^{k - 1}` on `U` with `H a = 0` and action `(Matrix.toEuclideanLin (H x)) (x - a)`.

## Source correspondence

* `lemma:Whitney` (Appendix A): `Papers.arxiv_2602_09958.whitney_oneD_factorization`.
* `lemma:Taylor` (Appendix A): `Papers.arxiv_2602_09958.taylor_firstOrder_factorization`,
  `Papers.arxiv_2602_09958.taylor_firstOrder_matrix_factorization`.
* `lemma:ComplexWhitney` (Appendix D):
  `Papers.arxiv_2602_09958.complex_whitney_oneD_factorization`.
* `sec:Generalizations`: full `C^k` (`k : ℕ∞`, `1 ≤ k`) regularity throughout.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology Interval RealInnerProductSpace

namespace Papers.arxiv_2602_09958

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

private lemma mem_of_convex_zero_mem {I : Set ℝ} (hIc : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    {x : ℝ} (hx : x ∈ I) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t * x ∈ I := by
  simpa using hIc h0 hx (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

/-- The Whitney divided-difference factor of `f` at `x` relative to the origin, defined by the
averaged derivative `∫ t in (0 : ℝ)..1, deriv f (t * x)`. -/
noncomputable def whitneyFactor {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (x : ℝ) : F :=
  ∫ t in (0 : ℝ)..1, deriv f (t * x)

/-- Defining equation for `whitneyFactor`. -/
theorem whitneyFactor_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (x : ℝ) :
    whitneyFactor f x = ∫ t in (0 : ℝ)..1, deriv f (t * x) := by
  rw [whitneyFactor]

/-- Evaluation of `whitneyFactor` at the origin equals the derivative at `0`. -/
@[simp]
theorem whitneyFactor_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : ℝ → F) :
    whitneyFactor f 0 = deriv f 0 := by
  simp [whitneyFactor_def]

/-- First-order difference factorization `f x - f 0 = x • whitneyFactor f x` on an open convex
real domain containing `0`. -/
theorem sub_eq_smul_whitneyFactor {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {I : Set ℝ} (hIo : IsOpen I) (hIc : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    {f : ℝ → F} (hf : ContDiffOn ℝ 1 f I) {x : ℝ} (hx : x ∈ I) :
    f x - f 0 = x • whitneyFactor f x := by
  have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, t * x ∈ I := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact mem_of_convex_zero_mem hIc h0 hx ht
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f (s * x)) (x • deriv f (t * x)) t := by
    intro t ht
    have hfdiff : DifferentiableAt ℝ f (t * x) :=
      (hf.contDiffAt (hIo.mem_nhds (hseg t ht))).differentiableAt one_ne_zero
    have hmul : HasDerivAt (fun s : ℝ ↦ s * x) x t := by
      simpa using (hasDerivAt_id t).mul_const x
    exact hfdiff.hasDerivAt.scomp t hmul
  have hcont : ContinuousOn (fun t : ℝ ↦ x • deriv f (t * x)) (Set.uIcc 0 1) :=
    continuousOn_const.smul ((hf.continuousOn_deriv_of_isOpen hIo le_rfl).comp
      (continuous_id.mul continuous_const).continuousOn hseg)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [one_mul, zero_mul, intervalIntegral.integral_smul] at hint
  exact hint.symm

/-- Additive form `f x = f 0 + x • whitneyFactor f x` of the first-order Whitney factorization
on an open convex real domain containing `0`. -/
theorem eq_add_smul_whitneyFactor {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {I : Set ℝ} (hIo : IsOpen I) (hIc : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    {f : ℝ → F} (hf : ContDiffOn ℝ 1 f I) {x : ℝ} (hx : x ∈ I) :
    f x = f 0 + x • whitneyFactor f x :=
  sub_eq_iff_eq_add'.mp (sub_eq_smul_whitneyFactor hIo hIc h0 hf hx)

/-- If `f` is `C^k` (`k : ℕ∞`, `1 ≤ k`) on an open convex set `I ∋ 0`, then `whitneyFactor f` is
`C^{k - 1}` on `I`. -/
theorem contDiffOn_whitneyFactor {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I : Set ℝ} (hIo : IsOpen I) (hIc : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    {k : ℕ∞} (hk : 1 ≤ k) {f : ℝ → F} (hf : ContDiffOn ℝ k f I) :
    ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω) (whitneyFactor f) I := by
  have hd : ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω) (deriv f) I :=
    hf.deriv_of_isOpen hIo (enat_sub_one_add_one_le hk)
  have hcomp : ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω)
      (Function.uncurry fun (x t : ℝ) ↦ deriv f (t * x)) (I ×ˢ [[(0 : ℝ), 1]]) := by
    refine hd.comp (by fun_prop) fun p hp ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hp
    exact mem_of_convex_zero_mem hIc h0 hp.1 hp.2
  exact (hcomp.parametric_intervalIntegral hIo).congr fun x _ ↦ (whitneyFactor_def f x).symm

private lemma contDiffOn_iteratedDeriv_of_isOpen {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {I : Set ℝ} (hIo : IsOpen I) {k : ℕ∞} {f : ℝ → F}
    (hf : ContDiffOn ℝ k f I) :
    ∀ m r : ℕ, (m : ℕ∞) + r ≤ k → ContDiffOn ℝ (r : ℕ∞ω) (iteratedDeriv m f) I := by
  intro m
  induction m with
  | zero =>
    intro r hr
    simp only [iteratedDeriv_zero]
    exact hf.of_le (by exact_mod_cast (by simpa using hr))
  | succ m ih =>
    intro r hr
    have hmr : (m : ℕ∞) + ((r + 1 : ℕ) : ℕ∞) ≤ k := by
      simpa [Nat.cast_add, add_assoc, add_comm (1 : ℕ∞)] using hr
    have hm : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞ω) (iteratedDeriv m f) I := ih (r + 1) hmr
    rw [iteratedDeriv_succ]
    exact hm.deriv_of_isOpen hIo (by norm_cast)

/-- Integral formula for the `j`-th iterated derivative of `whitneyFactor f` on `I` when
`(j : ℕ∞) + 1 ≤ k`. -/
theorem iteratedDeriv_whitneyFactor {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I : Set ℝ} (hIo : IsOpen I) (hIc : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    {k : ℕ∞} {f : ℝ → F} (hf : ContDiffOn ℝ k f I)
    {j : ℕ} (hj : (j : ℕ∞) + 1 ≤ k) {x : ℝ} (hx : x ∈ I) :
    iteratedDeriv j (whitneyFactor f) x =
      ∫ t in (0 : ℝ)..1, t ^ j • iteratedDeriv (j + 1) f (t * x) := by
  induction j generalizing x with
  | zero =>
    simp [whitneyFactor_def]
  | succ j ih =>
    have hj_prev : (j : ℕ∞) + 1 ≤ k := le_trans (by
      norm_cast
      omega) hj
    have hev : iteratedDeriv j (whitneyFactor f) =ᶠ[𝓝 x]
        fun y ↦ ∫ t in (0 : ℝ)..1, t ^ j • iteratedDeriv (j + 1) f (t * y) := by
      filter_upwards [hIo.mem_nhds hx] with y hy
      exact ih hj_prev hy
    let U : Set (ℝ × ℝ) := (fun p : ℝ × ℝ ↦ p.2 * p.1) ⁻¹' I
    let G : ℝ × ℝ → F := fun p ↦ p.2 ^ j • iteratedDeriv (j + 1) f (p.2 * p.1)
    have hU : IsOpen U := hIo.preimage (continuous_snd.mul continuous_fst)
    have hsub : {x} ×ˢ Set.uIcc (0 : ℝ) 1 ⊆ U := by
      rintro ⟨y, t⟩ ⟨hy, ht⟩
      rw [Set.mem_singleton_iff] at hy
      subst hy
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact mem_of_convex_zero_mem hIc h0 hx ht
    have hf1 : ContDiffOn ℝ 1 (iteratedDeriv (j + 1) f) I :=
      contDiffOn_iteratedDeriv_of_isOpen hIo hf (j + 1) 1 (by
        simpa [Nat.cast_add, add_assoc] using hj)
    have hG : ContDiffOn ℝ 1 G U :=
      (contDiff_snd.pow j).contDiffOn.smul (hf1.comp (by fun_prop) fun _ hp ↦ hp)
    have hInt := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hU hG hsub).2
    have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        fderiv ℝ G (x, t) (1, 0) = t ^ (j + 1) • iteratedDeriv (j + 2) f (t * x) := by
      intro t ht
      have hxtU : (x, t) ∈ U := hsub ⟨rfl, ht⟩
      have hG_diff : HasDerivAt (fun y : ℝ ↦ G (y, t)) (fderiv ℝ G (x, t) (1, 0)) x := by
        have hGd : DifferentiableAt ℝ G (x, t) :=
          (hG.contDiffAt (hU.mem_nhds hxtU)).differentiableAt one_ne_zero
        have hpt : HasDerivAt (fun y : ℝ ↦ (y, t)) ((1 : ℝ), (0 : ℝ)) x :=
          (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
        exact hGd.hasFDerivAt.comp_hasDerivAt x hpt
      have hG_direct : HasDerivAt (fun y : ℝ ↦ G (y, t))
          (t ^ (j + 1) • iteratedDeriv (j + 2) f (t * x)) x := by
        have hf_diff : DifferentiableAt ℝ (iteratedDeriv (j + 1) f) (t * x) :=
          (hf1.contDiffAt (hIo.mem_nhds hxtU)).differentiableAt one_ne_zero
        have hmul : HasDerivAt (fun y : ℝ ↦ t * y) t x := by
          simpa using (hasDerivAt_id x).const_mul t
        have hcomp : HasDerivAt (fun y : ℝ ↦ t ^ j • iteratedDeriv (j + 1) f (t * y))
            ((t ^ j * t) • iteratedDeriv (j + 2) f (t * x)) x := by
          have hd : HasDerivAt (fun y : ℝ ↦ t ^ j • iteratedDeriv (j + 1) f (t * y))
              (t ^ j • (t • deriv (iteratedDeriv (j + 1) f) (t * x))) x :=
            (hf_diff.hasDerivAt.scomp x hmul).const_smul (t ^ j)
          rw [← iteratedDeriv_succ] at hd
          simpa only [smul_smul, show j + 1 + 1 = j + 2 from rfl] using hd
        simpa only [G, pow_succ] using hcomp
      exact hG_diff.unique hG_direct
    rw [iteratedDeriv_succ, hev.deriv_eq, hInt.deriv]
    exact intervalIntegral.integral_congr hcongr

/-- At the origin, the `j`-th derivative of `whitneyFactor f` equals
`((j + 1 : ℝ)⁻¹) • iteratedDeriv (j + 1) f 0` whenever `(j : ℕ∞) + 1 ≤ k`. -/
theorem iteratedDeriv_whitneyFactor_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {I : Set ℝ} (hIo : IsOpen I) (hIc : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    {k : ℕ∞} {f : ℝ → F} (hf : ContDiffOn ℝ k f I)
    {j : ℕ} (hj : (j : ℕ∞) + 1 ≤ k) :
    iteratedDeriv j (whitneyFactor f) 0 = ((j + 1 : ℝ)⁻¹) • iteratedDeriv (j + 1) f 0 := by
  rw [iteratedDeriv_whitneyFactor hIo hIc h0 hf hj h0]
  simp only [mul_zero]
  rw [intervalIntegral.integral_smul_const]
  simp [integral_pow]

private lemma whitney_oneD_factorization_at_aux {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {I : Set ℝ} (hIo : IsOpen I) (hIc : Convex ℝ I)
    {a : ℝ} (ha : a ∈ I) {k : ℕ∞} (hk : 1 ≤ k) {f : ℝ → F} (hf : ContDiffOn ℝ k f I) :
    ∃ g : ℝ → F,
      ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω) g I ∧
        (∀ x ∈ I, f x = f a + (x - a) • g x) ∧
        ∀ j : ℕ, (j : ℕ∞) + 1 ≤ k →
          iteratedDeriv j g a = ((j + 1 : ℝ)⁻¹) • iteratedDeriv (j + 1) f a := by
  let I' : Set ℝ := (fun y : ℝ ↦ a + y) ⁻¹' I
  have hIo' : IsOpen I' := hIo.preimage (continuous_const.add continuous_id)
  have hIc' : Convex ℝ I' := by
    intro x hx y hy u v hu hv huv
    have hmem := hIc hx hy hu hv huv
    have hid : a + (u • x + v • y) = u • (a + x) + v • (a + y) := by
      simp only [smul_eq_mul]
      calc
        a + (u * x + v * y) = (u + v) * a + (u * x + v * y) := by rw [huv, one_mul]
        _ = u * (a + x) + v * (a + y) := by ring
    change a + (u • x + v • y) ∈ I
    rw [hid]
    exact hmem
  have h0' : (0 : ℝ) ∈ I' := by simpa [I'] using ha
  let f₀ : ℝ → F := fun y ↦ f (a + y)
  have hf₀ : ContDiffOn ℝ k f₀ I' :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn fun _ hy ↦ hy
  let g : ℝ → F := fun x ↦ whitneyFactor f₀ (x - a)
  refine ⟨g, ?_, ?_, ?_⟩
  · exact (contDiffOn_whitneyFactor hIo' hIc' h0' hk hf₀).comp
      (contDiff_id.sub contDiff_const).contDiffOn fun x hx ↦ by
        simpa [I', add_sub_cancel] using hx
  · intro x hx
    have hx' : x - a ∈ I' := by simpa [I', add_sub_cancel] using hx
    have h1 := eq_add_smul_whitneyFactor hIo' hIc' h0' (hf₀.of_le (by exact_mod_cast hk)) hx'
    simpa [f₀, g, add_sub_cancel, add_zero] using h1
  · intro j hj
    have hg_eq : iteratedDeriv j g a = iteratedDeriv j (whitneyFactor f₀) 0 := by
      simpa [g, sub_self] using
        congrFun (iteratedDeriv_comp_sub_const j (whitneyFactor f₀) a) a
    have hf_eq : iteratedDeriv (j + 1) f₀ 0 = iteratedDeriv (j + 1) f a := by
      simpa [f₀, add_zero] using
        congrFun (iteratedDeriv_comp_const_add (j + 1) f a) 0
    rw [hg_eq, iteratedDeriv_whitneyFactor_zero hIo' hIc' h0' hf₀ hj, hf_eq]

/-- **Whitney 1D factorization at an arbitrary basepoint**:
for `f : ℝ → ℝ` of class `C^k` (`1 ≤ k`) on an open convex set `I` containing `a`, there exists
`g ∈ C^{k - 1}(I)` such that `f x = f a + (x - a) * g x` on `I` and
`iteratedDeriv j g a = (j + 1 : ℝ)⁻¹ * iteratedDeriv (j + 1) f a` whenever `(j : ℕ∞) + 1 ≤ k`. -/
theorem whitney_oneD_factorization_at {I : Set ℝ} (hIo : IsOpen I) (hIc : Convex ℝ I)
    {a : ℝ} (ha : a ∈ I) {k : ℕ∞} (hk : 1 ≤ k) {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f I) :
    ∃ g : ℝ → ℝ,
      ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω) g I ∧
        (∀ x ∈ I, f x = f a + (x - a) * g x) ∧
        ∀ j : ℕ, (j : ℕ∞) + 1 ≤ k →
          iteratedDeriv j g a = (j + 1 : ℝ)⁻¹ * iteratedDeriv (j + 1) f a := by
  simpa only [smul_eq_mul] using whitney_oneD_factorization_at_aux hIo hIc ha hk hf

/-- **Whitney 1D factorization**: for `f : ℝ → ℝ` of class `C^k` (`1 ≤ k`) on
an open convex set `I` containing `0`, there exists `g ∈ C^{k - 1}(I)` such that
`f x = f 0 + x * g x` on `I` and
`iteratedDeriv j g 0 = (j + 1 : ℝ)⁻¹ * iteratedDeriv (j + 1) f 0` whenever `(j : ℕ∞) + 1 ≤ k`. -/
theorem whitney_oneD_factorization {I : Set ℝ} (hIo : IsOpen I) (hIc : Convex ℝ I)
    (h0 : (0 : ℝ) ∈ I) {k : ℕ∞} (hk : 1 ≤ k) {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f I) :
    ∃ g : ℝ → ℝ,
      ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω) g I ∧
        (∀ x ∈ I, f x = f 0 + x * g x) ∧
        ∀ j : ℕ, (j : ℕ∞) + 1 ≤ k →
          iteratedDeriv j g 0 = (j + 1 : ℝ)⁻¹ * iteratedDeriv (j + 1) f 0 := by
  simpa only [sub_zero] using whitney_oneD_factorization_at hIo hIc h0 hk hf

/-- **Complex-valued Whitney 1D factorization at an arbitrary basepoint**:
for `f : ℝ → ℂ` of class `C^k` (`1 ≤ k`) on an open convex set `I` containing `a`, there exists
`g ∈ C^{k - 1}(I; ℂ)` such that `f x = f a + (x - a : ℂ) * g x` on `I` and
`iteratedDeriv j g a = (j + 1 : ℂ)⁻¹ * iteratedDeriv (j + 1) f a` whenever `(j : ℕ∞) + 1 ≤ k`. -/
theorem complex_whitney_oneD_factorization_at {I : Set ℝ} (hIo : IsOpen I) (hIc : Convex ℝ I)
    {a : ℝ} (ha : a ∈ I) {k : ℕ∞} (hk : 1 ≤ k) {f : ℝ → ℂ} (hf : ContDiffOn ℝ k f I) :
    ∃ g : ℝ → ℂ,
      ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω) g I ∧
        (∀ x ∈ I, f x = f a + (x - a : ℂ) * g x) ∧
        ∀ j : ℕ, (j : ℕ∞) + 1 ≤ k →
          iteratedDeriv j g a = (j + 1 : ℂ)⁻¹ * iteratedDeriv (j + 1) f a := by
  obtain ⟨g, hg, hfx, hjd⟩ := whitney_oneD_factorization_at_aux hIo hIc ha hk hf
  refine ⟨g, hg, ?_, ?_⟩
  · intro x hx
    simpa [Complex.real_smul] using hfx x hx
  · intro j hj
    simpa [Complex.real_smul] using hjd j hj

/-- **Complex-valued Whitney 1D factorization**: for `f : ℝ → ℂ` of class
`C^k` (`1 ≤ k`) on an open convex set `I` containing `0`, there exists `g ∈ C^{k - 1}(I; ℂ)` such
that `f x = f 0 + (x : ℂ) * g x` on `I` and
`iteratedDeriv j g 0 = (j + 1 : ℂ)⁻¹ * iteratedDeriv (j + 1) f 0` whenever `(j : ℕ∞) + 1 ≤ k`. -/
theorem complex_whitney_oneD_factorization {I : Set ℝ} (hIo : IsOpen I) (hIc : Convex ℝ I)
    (h0 : (0 : ℝ) ∈ I) {k : ℕ∞} (hk : 1 ≤ k) {f : ℝ → ℂ} (hf : ContDiffOn ℝ k f I) :
    ∃ g : ℝ → ℂ,
      ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω) g I ∧
        (∀ x ∈ I, f x = f 0 + (x : ℂ) * g x) ∧
        ∀ j : ℕ, (j : ℕ∞) + 1 ≤ k →
          iteratedDeriv j g 0 = (j + 1 : ℂ)⁻¹ * iteratedDeriv (j + 1) f 0 := by
  simpa only [Complex.ofReal_zero, sub_zero] using
    complex_whitney_oneD_factorization_at hIo hIc h0 hk hf

private lemma taylor_local_hadamard_ball
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set E} (hU : IsOpen U) {a : E} {r : ℝ} (hr : 0 < r) (hrU : Metric.ball a r ⊆ U)
    {k : ℕ∞} (hk : 1 ≤ k) {f : E → F} (hf : ContDiffOn ℝ k f U) :
    let Hloc : E → (E →L[ℝ] F) :=
      fun x ↦ (∫ t in (0 : ℝ)..1, fderiv ℝ f (a + t • (x - a))) - fderiv ℝ f a
    ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω) Hloc (Metric.ball a r) ∧ Hloc a = 0 ∧
      ∀ x ∈ Metric.ball a r, f x = f a + fderiv ℝ f a (x - a) + Hloc x (x - a) := by
  intro Hloc
  have hseg : ∀ x ∈ Metric.ball a r, ∀ t ∈ Icc (0 : ℝ) 1, a + t • (x - a) ∈ Metric.ball a r :=
    fun x hx t ht ↦ (convex_ball a r).add_smul_sub_mem (Metric.mem_ball_self hr) hx ht
  refine ⟨?_, ?_, ?_⟩
  · have hf' : ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω) (fderiv ℝ f) U :=
      hf.fderiv_of_isOpen hU (enat_sub_one_add_one_le hk)
    have hcomp : ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω)
        (Function.uncurry fun (x : E) (t : ℝ) ↦ fderiv ℝ f (a + t • (x - a)))
        (Metric.ball a r ×ˢ [[(0 : ℝ), 1]]) := by
      refine hf'.comp (by fun_prop) fun p hp ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hp
      exact hrU (hseg p.1 hp.1 p.2 hp.2)
    exact (hcomp.parametric_intervalIntegral Metric.isOpen_ball).sub contDiffOn_const
  · simp [Hloc]
  · intro x hx
    have hf_seg : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (1 : ℕ) f (a + t • (x - a)) :=
      fun t ht ↦ (hf.of_le (by exact_mod_cast hk)).contDiffAt
        (hU.mem_nhds (hrU (hseg x hx t ht)))
    have hT := map_add_eq_sum_add_integral_iteratedFDeriv (n := 0) hf_seg
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
      Nat.cast_one, inv_one, iteratedFDeriv_zero_apply, one_smul, pow_zero, add_sub_cancel] at hT
    have hT' : f x = f a + ∫ t in (0 : ℝ)..1, fderiv ℝ f (a + t • (x - a)) (x - a) := by
      rw [Nat.zero_add] at hT
      simpa only [iteratedFDeriv_one_apply] using hT
    have hint : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ f (a + t • (x - a))) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (hf.continuousOn_fderiv_of_isOpen hU (by exact_mod_cast hk)).comp (by fun_prop) ?_
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact hrU (hseg x hx t ht)
    have hI :
        (∫ t in (0 : ℝ)..1, fderiv ℝ f (a + t • (x - a))) (x - a) =
          ∫ t in (0 : ℝ)..1, fderiv ℝ f (a + t • (x - a)) (x - a) :=
      ContinuousLinearMap.intervalIntegral_apply hint (x - a)
    dsimp only [Hloc]
    rw [sub_apply, hI]
    calc
      f x = f a + ∫ t in (0 : ℝ)..1, fderiv ℝ f (a + t • (x - a)) (x - a) := hT'
      _ = f a + fderiv ℝ f a (x - a) +
          ((∫ t in (0 : ℝ)..1, fderiv ℝ f (a + t • (x - a)) (x - a)) - fderiv ℝ f a (x - a)) := by
        abel

private lemma taylor_outer_rankOne
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {a : E} {k : ℕ∞}
    {f : E → F} (hf : ContDiffOn ℝ k f U) :
    let e := toEuclidean (E := E)
    let Hout : E → (E →L[ℝ] F) := fun x ↦
      ((‖e (x - a)‖ ^ 2)⁻¹ •
        ((innerSL ℝ (e (x - a))).comp e.toContinuousLinearMap)).smulRight
          (f x - f a - fderiv ℝ f a (x - a))
    ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω) Hout (U \ {a}) ∧
      ∀ x : E, x ≠ a → f x = f a + fderiv ℝ f a (x - a) + Hout x (x - a) := by
  intro e Hout
  refine ⟨?_, ?_⟩
  · have hv : ContDiff ℝ ∞ (fun x : E ↦ e (x - a)) :=
      e.contDiff.comp (contDiff_id.sub contDiff_const)
    have hnsq : ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω)
        (fun x : E ↦ (‖e (x - a)‖ ^ 2)⁻¹) (U \ {a}) := by
      refine ((hv.norm_sq ℝ).of_le (by simp)).contDiffOn.inv fun x hx ↦ ?_
      have hne : e (x - a) ≠ 0 := by simpa using e.injective.ne (sub_ne_zero.2 hx.2)
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 hne)
    let P : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] (E →L[ℝ] ℝ) :=
      (ContinuousLinearMap.precomp ℝ e.toContinuousLinearMap).comp (innerSL ℝ)
    have hlin : ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω)
        (fun x : E ↦ (innerSL ℝ (e (x - a))).comp e.toContinuousLinearMap) (U \ {a}) :=
      ((P.contDiff.comp hv).of_le (by simp)).contDiffOn
    have hR : ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω)
        (fun x : E ↦ f x - f a - fderiv ℝ f a (x - a)) (U \ {a}) := by
      refine (((hf.mono Set.sdiff_subset).of_le (enat_sub_one_le k)).sub contDiffOn_const).sub ?_
      exact ((fderiv ℝ f a).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
    exact (ContinuousLinearMap.smulRightL ℝ E F).isBoundedBilinearMap.contDiff.comp_contDiffOn
      ((hnsq.smul hlin).prodMk hR)
  · intro x hx
    have hne : e (x - a) ≠ 0 := by simpa using e.injective.ne (sub_ne_zero.2 hx)
    have hsq : ‖e (x - a)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hne)
    have heval : Hout x (x - a) = f x - f a - fderiv ℝ f a (x - a) := by
      dsimp only [Hout]
      rw [ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, innerSL_apply_apply, real_inner_self_eq_norm_sq,
        smul_eq_mul, inv_mul_cancel₀ hsq, one_smul]
    rw [heval]
    abel

/-- **First-order Taylor factorization with `C^{k - 1}` remainder**:
for a `C^k` map `f : E → F` (`k : ℕ∞`, `1 ≤ k`) on an open set `U` around `a ∈ U`, where `E` is
finite-dimensional and `F` is complete, there exists `H : E → (E →L[ℝ] F)` of class `C^{k - 1}`
on `U` with `H a = 0` and `f x = f a + fderiv ℝ f a (x - a) + H x (x - a)` for all `x ∈ U`. -/
theorem taylor_firstOrder_factorization
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set E} (hU : IsOpen U) {a : E} (ha : a ∈ U) {k : ℕ∞} (hk : 1 ≤ k)
    {f : E → F} (hf : ContDiffOn ℝ k f U) :
    ∃ H : E → (E →L[ℝ] F),
      ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω) H U ∧ H a = 0 ∧
        ∀ x ∈ U, f x = f a + fderiv ℝ f a (x - a) + H x (x - a) := by
  cases subsingleton_or_nontrivial E with
  | inl _ =>
    refine ⟨0, contDiffOn_const, rfl, fun x _ ↦ ?_⟩
    have hxa : x = a := Subsingleton.elim x a
    simp [hxa]
  | inr _ =>
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU a ha
    let Hloc : E → (E →L[ℝ] F) :=
      fun x ↦ (∫ t in (0 : ℝ)..1, fderiv ℝ f (a + t • (x - a))) - fderiv ℝ f a
    obtain ⟨hHloc_cd, hHloc_a, hHloc_eq⟩ := taylor_local_hadamard_ball hU hr hrU hk hf
    let e := toEuclidean (E := E)
    let Hout : E → (E →L[ℝ] F) := fun x ↦
      ((‖e (x - a)‖ ^ 2)⁻¹ •
        ((innerSL ℝ (e (x - a))).comp e.toContinuousLinearMap)).smulRight
          (f x - f a - fderiv ℝ f a (x - a))
    obtain ⟨hHout_cd, hHout_eq⟩ := taylor_outer_rankOne (a := a) hf
    let b : ContDiffBump a := ⟨r / 3, r / 2, by positivity, by linarith⟩
    let H : E → (E →L[ℝ] F) := fun x ↦ b x • Hloc x + (1 - b x) • Hout x
    have hba : b a = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    have hHa : H a = 0 := by
      change b a • Hloc a + (1 - b a) • Hout a = 0
      rw [hba, one_smul, sub_self, zero_smul, add_zero]
      exact hHloc_a
    refine ⟨H, ?_, hHa, ?_⟩
    · have h1 : ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω) (fun x ↦ b x • Hloc x) U := by
        refine TauCeti.contDiffOn_smul_of_eventuallyEq_zero Metric.isOpen_ball
          (fun z _ ↦ (b.contDiff (n := k - 1)).contDiffAt) hHloc_cd fun z _ hz ↦ ?_
        refine notMem_tsupport_iff_eventuallyEq.mp fun hts ↦ hz ?_
        rw [b.tsupport_eq] at hts
        exact Metric.closedBall_subset_ball (by dsimp only [b]; linarith) hts
      have h2 : ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω) (fun x ↦ (1 - b x) • Hout x) U := by
        refine TauCeti.contDiffOn_smul_of_eventuallyEq_zero (hU.sdiff isClosed_singleton)
          (fun z _ ↦ contDiffAt_const.sub (b.contDiff (n := k - 1)).contDiffAt)
          hHout_cd fun z hzU hzs ↦ ?_
        have hza : z = a := by
          by_contra hne
          exact hzs ⟨hzU, hne⟩
        rw [hza]
        filter_upwards [b.eventuallyEq_one] with y hy
        simp [hy]
      exact h1.add h2
    · intro x hx
      by_cases hxa : x = a
      · rw [hxa]
        simp [hHa]
      · by_cases hxB : x ∈ Metric.ball a r
        · have hl : Hloc x (x - a) = f x - f a - fderiv ℝ f a (x - a) := by
            rw [hHloc_eq x hxB]
            abel
          have hr1 : Hout x (x - a) = f x - f a - fderiv ℝ f a (x - a) := by
            rw [hHout_eq x hxa]
            abel
          have hcomb : H x (x - a) = f x - f a - fderiv ℝ f a (x - a) := by
            simp only [H, add_apply, smul_apply, hl, hr1, ← add_smul, add_sub_cancel, one_smul]
          rw [hcomb]
          abel
        · have hbx0 : b x = 0 := b.zero_of_le_dist (by
            have hle : r ≤ dist x a := not_lt.mp (by simpa [Metric.mem_ball] using hxB)
            dsimp only [b]
            linarith)
          have hr1 : Hout x (x - a) = f x - f a - fderiv ℝ f a (x - a) := by
            rw [hHout_eq x hxa]
            abel
          have hcomb : H x (x - a) = f x - f a - fderiv ℝ f a (x - a) := by
            simp [H, hbx0, hr1]
          rw [hcomb]
          abel

section MatrixFactorization

open scoped Matrix.Norms.Elementwise

/-- Specialization of `taylor_firstOrder_factorization` to maps between finite-dimensional
Euclidean spaces `EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)`, representing the
first-order remainder operator as a `C^{k - 1}` matrix-valued map `H` vanishing at `a`. -/
theorem taylor_firstOrder_matrix_factorization
    {m n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ U) {k : ℕ∞} (hk : 1 ≤ k)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffOn ℝ k f U) :
    ∃ H : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ,
      ContDiffOn ℝ ((k - 1 : ℕ∞) : ℕ∞ω) H U ∧ H a = 0 ∧
        ∀ x ∈ U, f x = f a + fderiv ℝ f a (x - a) + (Matrix.toEuclideanLin (H x)) (x - a) := by
  obtain ⟨L, hL, hLa, hfL⟩ := taylor_firstOrder_factorization hU ha hk hf
  let toMatL :
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) →L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
    { toFun := fun T ↦ Matrix.of fun i j ↦
        ((T (EuclideanSpace.single j (1 : ℝ))).ofLp i)
      map_add' := fun T₁ T₂ ↦ by ext i j; simp [Matrix.add_apply]
      map_smul' := fun c T ↦ by ext i j; simp [Matrix.smul_apply]
      cont := by
        refine continuous_matrix fun i j ↦ ?_
        have happ : Continuous fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) ↦
            T (EuclideanSpace.single j (1 : ℝ)) :=
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m))
            (EuclideanSpace.single j (1 : ℝ))).continuous
        exact (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp happ }
  let H : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ :=
    fun x ↦ Matrix.toEuclideanLin.symm (L x : _ →ₗ[ℝ] _)
  have hH_eq : H = fun x ↦ toMatL (L x) := by
    ext x i j
    simp [H, toMatL, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_apply,
      EuclideanSpace.basisFun_repr]
  refine ⟨H, ?_, ?_, ?_⟩
  · rw [hH_eq]
    exact toMatL.contDiff.comp_contDiffOn hL
  · simp [H, hLa]
  · intro x hx
    have hact : (Matrix.toEuclideanLin (H x)) (x - a) = L x (x - a) := by
      simp [H]
    rw [hact]
    exact hfL x hx

end MatrixFactorization

end Papers.arxiv_2602_09958

