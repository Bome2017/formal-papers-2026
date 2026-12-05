module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Muñoz-Cabello, T. Nishimura, R. Oset
   Sinha, "Recovery problem of parametrizations from Legendre data", arXiv:2602.19924v1,
   https://arxiv.org/abs/2602.19924v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19924.Defs
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Concrete Examples 1 and 2 (`example0` and `example1`)

This module formalizes Example 1 and Example 2(1)–(5) from
C. Muñoz-Cabello, T. Nishimura, and R. Oset Sinha, *Recovery problem of parametrizations from
Legendre data* (`arXiv:2602.19924`):

* **Example 1**: Non-existence of a frontal/envelope with constant Gauss map `(0, 1)` and height
  function `a(x) = x` on `ℝ`;
* **Example 2**: Cusp, cuspidal edge (non-regular frontal) vs. bent cuspidal edge (regular frontal
  diffeomorphic in the target to the cuspidal edge), cuspidal cross-cap, both Section 2 and
  Section 6 normal forms of the swallowtail (frontals but not regular frontals), and the cross-cap
  (not a frontal, regular frontal on `ℝ^2 \ {(0, 0)}`, and a pseudo regular frontal on `ℝ^2`),
  together with the `Reg(ν) = {y ≠ 0}` erratum on `ℝ^2 \ {(0, 0)}`.

Section 6 Examples 1–6 are formalized in `Papers.«arxiv-2602.19924».ExamplesSec6` (1–3),
`Papers.«arxiv-2602.19924».ExamplesSec6Approx` (4–5), and
`Papers.«arxiv-2602.19924».ExamplesHighDim` (6).
-/

public section

noncomputable section

open Set Topology TopologicalSpace Filter
open scoped Matrix Real

namespace Papers.arxiv_2602_19924

section Helpers

private theorem inner_eq_sum {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    inner ℝ u v = ∑ i : Fin m, u i * v i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ => mul_comm (v i) (u i)

private theorem norm_eq_one_of_inner_sq {m : ℕ} {v : EuclideanSpace ℝ (Fin m)}
    (h : ∑ i : Fin m, (v i) ^ 2 = 1) : ‖v‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg v) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq, h]

private theorem an_coord {n : ℕ} (i : Fin n) (s : Set (EuclideanSpace ℝ (Fin n))) :
    AnalyticOnNhd ℝ (fun x : EuclideanSpace ℝ (Fin n) => x i) s :=
  fun x _ => by
    simpa [EuclideanSpace.coe_proj] using (EuclideanSpace.proj (𝕜 := ℝ) i).analyticAt x

private theorem an_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {s : Set E} (hf : AnalyticOnNhd ℝ f s) (hg : AnalyticOnNhd ℝ g s) :
    AnalyticOnNhd ℝ (fun x => f x + g x) s := hf.add hg

private theorem an_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {s : Set E} (hf : AnalyticOnNhd ℝ f s) (hg : AnalyticOnNhd ℝ g s) :
    AnalyticOnNhd ℝ (fun x => f x - g x) s := hf.sub hg

private theorem an_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {s : Set E} (hf : AnalyticOnNhd ℝ f s) (hg : AnalyticOnNhd ℝ g s) :
    AnalyticOnNhd ℝ (fun x => f x * g x) s := hf.mul hg

private theorem an_cmul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {f : E → ℝ} {s : Set E} (hf : AnalyticOnNhd ℝ f s) :
    AnalyticOnNhd ℝ (fun x => c * f x) s := analyticOnNhd_const.mul hf

private theorem an_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : Set E} (hf : AnalyticOnNhd ℝ f s) (k : ℕ) :
    AnalyticOnNhd ℝ (fun x => f x ^ k) s := hf.pow k

private theorem an_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : Set E} (hf : AnalyticOnNhd ℝ f s) :
    AnalyticOnNhd ℝ (fun x => -f x) s := hf.neg

private theorem analyticAt_real_sqrt {y₀ : ℝ} (hy₀ : 0 < y₀) :
    AnalyticAt ℝ Real.sqrt y₀ := by
  let g : ℝ → ℝ := fun t => √y₀ * (1 + (t - y₀) / y₀) ^ (1 / 2 : ℝ)
  have hpow : AnalyticAt ℝ (fun u : ℝ => (1 + u) ^ (1 / 2 : ℝ)) 0 :=
    Real.one_add_rpow_hasFPowerSeriesAt_zero.analyticAt
  have hlin : AnalyticAt ℝ (fun t : ℝ => (t - y₀) / y₀) y₀ :=
    (analyticAt_id.sub analyticAt_const).div analyticAt_const hy₀.ne'
  have hlin0 : (y₀ - y₀) / y₀ = 0 := by simp
  have hcomp : AnalyticAt ℝ (fun t : ℝ => (1 + (t - y₀) / y₀) ^ (1 / 2 : ℝ)) y₀ :=
    AnalyticAt.comp (𝕜 := ℝ) (g := fun u : ℝ => (1 + u) ^ (1 / 2 : ℝ)) (hlin0 ▸ hpow) hlin
  have hg : AnalyticAt ℝ g y₀ := analyticAt_const.mul hcomp
  refine hg.congr ?_
  filter_upwards [Metric.ball_mem_nhds y₀ hy₀] with t ht
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
  have htpos : 0 < t := by linarith
  have h1u : 0 ≤ 1 + (t - y₀) / y₀ := by
    have : 1 + (t - y₀) / y₀ = t / y₀ := by field_simp; ring
    rw [this]; positivity
  have hgnn : 0 ≤ g t := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg h1u _)
  have hsq : g t ^ 2 = t := by
    dsimp [g]
    rw [mul_pow, Real.sq_sqrt hy₀.le, ← Real.rpow_natCast, ← Real.rpow_mul h1u]
    norm_num; field_simp; ring
  conv_rhs => rw [← hsq, Real.sqrt_sq hgnn]

private theorem an_sqrt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hf : AnalyticOnNhd ℝ f s)
    (hpos : ∀ x ∈ s, 0 < f x) :
    AnalyticOnNhd ℝ (fun x => √(f x)) s :=
  fun x hx => AnalyticAt.comp (analyticAt_real_sqrt (hpos x hx)) (hf x hx)

private theorem an_euclid {n m : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hg : ∀ j : Fin m, AnalyticOnNhd ℝ (g j) s) :
    AnalyticOnNhd ℝ
      (fun x => (EuclideanSpace.equiv (Fin m) ℝ).symm (fun j => g j x)) s := by
  have hpi : AnalyticOnNhd ℝ (fun x (j : Fin m) => g j x) s := AnalyticOnNhd.pi hg
  exact fun x hx =>
    AnalyticAt.comp
      ((EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.analyticAt _) (hpi x hx)

private theorem an_vec2 {n : ℕ} {g₀ g₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))}
    (h₀ : AnalyticOnNhd ℝ g₀ s) (h₁ : AnalyticOnNhd ℝ g₁ s) :
    AnalyticOnNhd ℝ (fun x => !₂[g₀ x, g₁ x]) s := by
  have heq : (fun x => !₂[g₀ x, g₁ x]) =
      fun x => (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun j : Fin 2 => ![g₀ x, g₁ x] j) := rfl
  rw [heq]
  exact an_euclid fun j => by fin_cases j <;> simpa using ‹_›

private theorem an_vec3 {n : ℕ} {g₀ g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))}
    (h₀ : AnalyticOnNhd ℝ g₀ s) (h₁ : AnalyticOnNhd ℝ g₁ s) (h₂ : AnalyticOnNhd ℝ g₂ s) :
    AnalyticOnNhd ℝ (fun x => !₂[g₀ x, g₁ x, g₂ x]) s := by
  have heq : (fun x => !₂[g₀ x, g₁ x, g₂ x]) =
      fun x => (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun j : Fin 3 => ![g₀ x, g₁ x, g₂ x] j) :=
    rfl
  rw [heq]
  exact an_euclid fun j => by fin_cases j <;> simpa using ‹_›

private theorem fd_coord {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  simpa [EuclideanSpace.coe_proj] using (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private theorem fd_add {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f' g' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y => f y + g y) (f' + g') x := hf.add hg

private theorem fd_mul {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f' g' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y => f y * g y) (f x • g' + g x • f') x := hf.mul hg

private theorem fd_cmul {n : ℕ} (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y => c * f y) (c • f') x := hf.const_mul c

private theorem fd_pow {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : HasFDerivAt f f' x) (k : ℕ) :
    HasFDerivAt (fun y => f y ^ k) ((k • f x ^ (k - 1)) • f') x := hf.pow k

private theorem hasFDerivAt_euclid {n m : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g' : Fin m → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hg : ∀ j, HasFDerivAt (g j) (g' j) x) :
    HasFDerivAt (fun y => (EuclideanSpace.equiv (Fin m) ℝ).symm (fun j => g j y))
      ((EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi g')) x :=
  ((EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp x
    (hasFDerivAt_pi.mpr hg)

private theorem fderiv_vec2_apply {n : ℕ} {g₀ g₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    {g₀' g₁' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x v : EuclideanSpace ℝ (Fin n)}
    (h₀ : HasFDerivAt g₀ g₀' x) (h₁ : HasFDerivAt g₁ g₁' x) :
    fderiv ℝ (fun y => !₂[g₀ y, g₁ y]) x v = !₂[g₀' v, g₁' v] := by
  have h := hasFDerivAt_euclid (g := fun j y => ![g₀ y, g₁ y] j)
    (g' := fun j => Fin.cases g₀' (fun _ => g₁') j) fun j => by fin_cases j <;> simpa using ‹_›
  have heq : (fun y => !₂[g₀ y, g₁ y]) =
      fun y => (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun j : Fin 2 => ![g₀ y, g₁ y] j) := rfl
  rw [heq, h.fderiv]
  ext j; fin_cases j <;> rfl

private theorem fderiv_vec3_apply {n : ℕ} {g₀ g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {g₀' g₁' g₂' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x v : EuclideanSpace ℝ (Fin n)}
    (h₀ : HasFDerivAt g₀ g₀' x) (h₁ : HasFDerivAt g₁ g₁' x) (h₂ : HasFDerivAt g₂ g₂' x) :
    fderiv ℝ (fun y => !₂[g₀ y, g₁ y, g₂ y]) x v = !₂[g₀' v, g₁' v, g₂' v] := by
  have h := hasFDerivAt_euclid (g := fun j y => ![g₀ y, g₁ y, g₂ y] j)
    (g' := fun j => Fin.cases g₀' (Fin.cases g₁' (fun _ => g₂')) j)
    fun j => by fin_cases j <;> simpa using ‹_›
  have heq : (fun y => !₂[g₀ y, g₁ y, g₂ y]) =
      fun y => (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun j : Fin 3 => ![g₀ y, g₁ y, g₂ y] j) :=
    rfl
  rw [heq, h.fderiv]
  ext j; fin_cases j <;> rfl

private theorem isGaussMap_of_deriv {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {f ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hν_an : AnalyticOnNhd ℝ ν U)
    (hν_unit : ∀ x ∈ U, ∑ k : Fin (n + 1), (ν x k) ^ 2 = 1)
    (horth : ∀ x ∈ U, ∀ i : Fin n,
      inner ℝ (fderiv ℝ f x (EuclideanSpace.single i 1)) (ν x) = 0) :
    IsGaussMap U f ν := by
  rw [isGaussMap_iff]
  refine ⟨hν_an, fun x hx => norm_eq_one_of_inner_sq (hν_unit x hx), fun x hx v => ?_⟩
  have hv : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  rw [hv, map_sum, sum_inner]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, real_inner_smul_left, horth x hx i, mul_zero]

private theorem injective_of_minor2 {n : ℕ}
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin n)) (r₁ r₂ : Fin n)
    (hdet : L (EuclideanSpace.single 0 1) r₁ * L (EuclideanSpace.single 1 1) r₂ -
      L (EuclideanSpace.single 0 1) r₂ * L (EuclideanSpace.single 1 1) r₁ ≠ 0) :
    Function.Injective L := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hvexp : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) +
      v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  have hrow : ∀ r, v 0 * L (EuclideanSpace.single 0 1) r +
      v 1 * L (EuclideanSpace.single 1 1) r = 0 := fun r => by
    have := congr_arg (fun w : EuclideanSpace ℝ (Fin n) => w r) hv
    rw [hvexp] at this
    simpa [map_add, map_smul, smul_eq_mul] using this
  have h1 := hrow r₁; have h2 := hrow r₂
  have hv0 : v 0 = 0 := by
    have hm : (L (EuclideanSpace.single 0 1) r₁ * L (EuclideanSpace.single 1 1) r₂ -
        L (EuclideanSpace.single 0 1) r₂ * L (EuclideanSpace.single 1 1) r₁) * v 0 = 0 := by
      linear_combination L (EuclideanSpace.single 1 1) r₂ * h1 -
        L (EuclideanSpace.single 1 1) r₁ * h2
    exact (mul_eq_zero.mp hm).resolve_left hdet
  have hv1 : v 1 = 0 := by
    have hm : (L (EuclideanSpace.single 0 1) r₁ * L (EuclideanSpace.single 1 1) r₂ -
        L (EuclideanSpace.single 0 1) r₂ * L (EuclideanSpace.single 1 1) r₁) * v 1 = 0 := by
      linear_combination L (EuclideanSpace.single 0 1) r₁ * h2 -
        L (EuclideanSpace.single 0 1) r₂ * h1
    exact (mul_eq_zero.mp hm).resolve_left hdet
  ext i; fin_cases i <;> assumption

private theorem not_injective_of_partial_zero {n m : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (i : Fin n)
    (h0 : L (EuclideanSpace.single i 1) = 0) :
    ¬ Function.Injective L := by
  intro hinj
  have hne : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    intro h; have := congr_arg (fun v : EuclideanSpace ℝ (Fin n) => v i) h; simp at this
  exact hne (hinj (h0.trans L.map_zero.symm))

private theorem injective_of_partial1_ne_zero {m : ℕ}
    (L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hne : L (EuclideanSpace.single 0 1) ≠ 0) :
    Function.Injective L := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hvexp : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) := by ext i; fin_cases i; simp
  rw [hvexp, map_smul, smul_eq_zero] at hv
  have hv0 : v 0 = 0 := hv.resolve_right hne
  ext i; fin_cases i; exact hv0

private theorem ratio_deriv_zero_of_fderiv_zero {n : ℕ}
    {g r h : EuclideanSpace ℝ (Fin n) → ℝ} {p v : EuclideanSpace ℝ (Fin n)}
    (hr : DifferentiableAt ℝ r p) (hh : DifferentiableAt ℝ h p)
    (hgr : ∀ q, g q = r q * h q)
    (hdg : fderiv ℝ g p v = 0) (hdh : fderiv ℝ h p v = 0) (hp : h p ≠ 0) :
    fderiv ℝ r p v = 0 := by
  have hmul := fd_mul hr.hasFDerivAt hh.hasFDerivAt
  have heq : (fun q => r q * h q) = g := funext fun q => (hgr q).symm
  rw [heq] at hmul
  have hval := congr_arg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L v) hmul.fderiv
  simp only [add_apply, smul_apply, smul_eq_mul] at hval
  rw [hdg, hdh, mul_zero, zero_add] at hval
  exact (mul_eq_zero.mp hval.symm).resolve_left hp

private theorem coord_fderiv_eq_zero_of_fderiv_eq_zero {n m : ℕ}
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {p v : EuclideanSpace ℝ (Fin n)} (hν : DifferentiableAt ℝ ν p)
    (hd : fderiv ℝ ν p v = 0) (k : Fin m) :
    fderiv ℝ (fun q => ν q k) p v = 0 := by
  have hp : HasFDerivAt (fun q => ν q k)
      ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ ν p)) p := by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp p hν.hasFDerivAt
  rw [hp.fderiv]; simp [hd]

private theorem coord_differentiableAt {n m : ℕ}
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {p : EuclideanSpace ℝ (Fin n)} (hν : DifferentiableAt ℝ ν p) (k : Fin m) :
    DifferentiableAt ℝ (fun q => ν q k) p := by
  simpa [Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp p hν

private theorem mem_closure_real_ne (a x : ℝ) : x ∈ closure {t : ℝ | t ≠ a} := by
  let sgn : ℝ := if a ≤ x then 1 else -1
  let seq : ℕ → ℝ := fun k => x + sgn / ((k : ℝ) + 1)
  have hmem : ∀ k : ℕ, seq k ∈ {t : ℝ | t ≠ a} := fun k => by
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    dsimp [seq, sgn]; split_ifs with h
    · linarith
    · rw [neg_div]; linarith
  have ht0 : Tendsto (fun k : ℕ => sgn / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact mem_closure_of_tendsto (by simpa [seq] using tendsto_const_nhds.add ht0)
    (Eventually.of_forall hmem)

private theorem continuous_vec2_fst (y : ℝ) : Continuous fun t : ℝ => !₂[t, y] := by
  have : (fun t : ℝ => !₂[t, y]) =
      fun t : ℝ => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![t, y] := rfl
  rw [this]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i => by
      fin_cases i
      · exact continuous_id
      · exact continuous_const)

private theorem continuous_vec2_snd (x : ℝ) : Continuous fun t : ℝ => !₂[x, t] := by
  have : (fun t : ℝ => !₂[x, t]) =
      fun t : ℝ => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, t] := rfl
  rw [this]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i => by
      fin_cases i
      · exact continuous_const
      · exact continuous_id)

private theorem mem_closure_y_ne_zero (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ closure {q : EuclideanSpace ℝ (Fin 2) | q 1 ≠ 0} := by
  have hpeq : !₂[p 0, p 1] = p := by ext i; fin_cases i <;> rfl
  have himg := image_closure_subset_closure_image (continuous_vec2_snd (p 0))
    (Set.mem_image_of_mem _ (mem_closure_real_ne 0 (p 1)))
  rw [hpeq] at himg
  refine closure_mono (fun _ hx => ?_) himg
  rcases hx with ⟨t, ht, rfl⟩
  exact ht

private theorem mem_closure_x_ne_zero (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ closure {q : EuclideanSpace ℝ (Fin 2) | q ≠ 0} := by
  have hpeq : !₂[p 0, p 1] = p := by ext i; fin_cases i <;> rfl
  have himg := image_closure_subset_closure_image (continuous_vec2_fst (p 1))
    (Set.mem_image_of_mem _ (mem_closure_real_ne 0 (p 0)))
  rw [hpeq] at himg
  refine closure_mono (fun _ hx => ?_) himg
  rcases hx with ⟨t, ht, rfl⟩
  intro h0
  exact ht (by simpa using congr_arg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) h0)

private theorem const_on_line_of_sq_const {g : ℝ → ℝ} {c : ℝ}
    (hg : Continuous g) (hc : c ≠ 0) (hsq : ∀ x : ℝ, g x ^ 2 = c ^ 2) (x : ℝ) :
    g x = g 0 := by
  by_contra hne
  have hx : g x = c ∨ g x = -c := sq_eq_sq_iff_eq_or_eq_neg.mp (hsq x)
  have h0 : g 0 = c ∨ g 0 = -c := sq_eq_sq_iff_eq_or_eq_neg.mp (hsq 0)
  have h0_mem : (0 : ℝ) ∈ uIcc (g 0) (g x) := by
    rcases h0 with h0 | h0 <;> rcases hx with hx | hx
    · exfalso; exact hne (hx.trans h0.symm)
    · rw [h0, hx, Set.mem_uIcc]
      by_cases hcpos : 0 ≤ c
      · exact Or.inr ⟨by linarith, hcpos⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
    · rw [h0, hx, Set.mem_uIcc]
      by_cases hcpos : 0 ≤ c
      · exact Or.inl ⟨by linarith, hcpos⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    · exfalso; exact hne (hx.trans h0.symm)
  obtain ⟨t, _, ht⟩ := intermediate_value_uIcc hg.continuousOn h0_mem
  have h0t := hsq t
  rw [ht, zero_pow two_ne_zero] at h0t
  exact hc (sq_eq_zero_iff.mp h0t.symm)

private theorem partial0_zero_of_const_in_first {p : EuclideanSpace ℝ (Fin 2)}
    {ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hν : DifferentiableAt ℝ ν p)
    (hconst : ∀ x : ℝ, ν !₂[x, p 1] = ν !₂[0, p 1]) :
    fderiv ℝ ν p (EuclideanSpace.single 0 1) = 0 := by
  have hline : HasDerivAt (fun s : ℝ => !₂[s, p 1]) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (p 0) := by
    have heq : (fun s : ℝ => !₂[s, p 1]) =
        fun s : ℝ => s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + !₂[0, p 1] := by
      ext s i; fin_cases i <;> simp
    rw [heq]
    simpa using ((hasDerivAt_id (p 0)).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const !₂[0, p 1]
  have hpeq : !₂[p 0, p 1] = p := by ext i; fin_cases i <;> rfl
  have hν' : HasFDerivAt ν (fderiv ℝ ν p) !₂[p 0, p 1] := hpeq.symm ▸ hν.hasFDerivAt
  have hd : HasDerivAt (fun s : ℝ => ν !₂[s, p 1])
      (fderiv ℝ ν p (EuclideanSpace.single 0 1)) (p 0) := by
    simpa [Function.comp_def] using hν'.comp_hasDerivAt (p 0) hline
  have hc : HasDerivAt (fun s : ℝ => ν !₂[s, p 1]) 0 (p 0) :=
    (hasDerivAt_const (p 0) (ν !₂[0, p 1])).congr_of_eventuallyEq (Eventually.of_forall hconst)
  exact hd.unique hc

private theorem not_isRegularFrontal_of_partial0_zero
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hconst : ∀ ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3),
      IsGaussMap Set.univ f ν → ∀ p : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ ν p (EuclideanSpace.single 0 1) = 0) :
    ¬ IsRegularFrontal Set.univ f := by
  rw [isRegularFrontal_iff]
  rintro ⟨ν, hreg⟩
  rw [isRegularFrontalWith_iff] at hreg
  rcases hreg with ⟨_, hgauss, hdense⟩
  have hreg_empty : regularSet Set.univ ν = ∅ := by
    ext p
    simp only [mem_regularSet_iff, mem_univ, true_and, mem_empty_iff_false, iff_false]
    exact not_injective_of_partial_zero (fderiv ℝ ν p) 0 (hconst ν hgauss p)
  rw [hreg_empty, closure_empty] at hdense
  exact hdense (mem_univ 0)

end Helpers

/-! ## Example 1 (`example0`) -/

section Example1

/-- The constant Gauss mapping `ν(x) = (0, 1) ∈ S^1` on `ℝ` in Example 1. -/
def nuExample0 (_ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]

/-- Coordinate evaluation of `nuExample0`. -/
@[simp]
theorem nuExample0_apply (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 2) :
    nuExample0 x i = (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) i := by rfl

/-- The height function `a(x) = x` on `ℝ` in Example 1. -/
def aExample0 (x : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0

/-- Evaluation of `aExample0`. -/
@[simp]
theorem aExample0_apply (x : EuclideanSpace ℝ (Fin 1)) : aExample0 x = x 0 := by rfl

/-- **Example 1 (envelope form)**: No real-analytic mapping `f : ℝ → ℝ^2` is an envelope created by
the hyperplane family with `ν(x) = (0, 1)` and `a(x) = x`. -/
theorem example0_no_envelope :
    ¬ ∃ f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2),
      IsEnvelope Set.univ nuExample0 aExample0 f := by
  rintro ⟨f, hf⟩
  rw [isEnvelope_iff] at hf
  rcases hf with ⟨hf_an, hha, horth⟩
  have hf_diff : Differentiable ℝ f := differentiableOn_univ.mp hf_an.differentiableOn
  let g : ℝ → ℝ := fun t => inner ℝ (f (EuclideanSpace.single 0 t)) !₂[0, 1]
  have hga : ∀ t : ℝ, g t = t := fun t => by
    simpa [g, nuExample0] using hha (EuclideanSpace.single 0 t) trivial
  have hdg : ∀ t : ℝ, HasDerivAt g 0 t := fun t => by
    have hpt : HasDerivAt (fun s : ℝ => EuclideanSpace.single (0 : Fin 1) s)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) t := by
      have heq : (fun s : ℝ => EuclideanSpace.single (0 : Fin 1) s) =
          fun s : ℝ => s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        ext s i; fin_cases i; simp
      rw [heq]
      simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have hcomp := (hf_diff (EuclideanSpace.single 0 t)).hasFDerivAt.comp_hasDerivAt t hpt
    have hlin : HasFDerivAt (fun X : EuclideanSpace ℝ (Fin 2) => inner ℝ X !₂[0, 1])
        (innerSL ℝ (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) (f (EuclideanSpace.single 0 t)) := by
      have : (fun X : EuclideanSpace ℝ (Fin 2) => inner ℝ X !₂[0, 1]) =
          innerSL ℝ (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by ext X; simp [real_inner_comm]
      rw [this]; exact (innerSL ℝ _).hasFDerivAt
    have hd := hlin.comp_hasDerivAt t hcomp
    have hzero : (innerSL ℝ (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)))
        (fderiv ℝ f (EuclideanSpace.single 0 t) (EuclideanSpace.single 0 1)) = 0 := by
      simpa [real_inner_comm, nuExample0] using
        horth (EuclideanSpace.single 0 t) trivial (EuclideanSpace.single 0 1)
    rwa [hzero] at hd
  have h1 : HasDerivAt g 1 0 :=
    (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall hga)
  have h01 : (0 : ℝ) = 1 := (hdg 0).unique h1
  norm_num at h01

/-- **Example 1**: There is no frontal `f : ℝ → ℝ^2` whose Legendre data is
`{(nuExample0(x), aExample0(x))}_{x ∈ ℝ}`. -/
theorem example0_no_frontal :
    ¬ ∃ f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2),
      IsFrontal Set.univ f ∧ IsGaussMap Set.univ f nuExample0 ∧
        heightFunction f nuExample0 = aExample0 := by
  rintro ⟨f, hfr, hgauss, ha⟩
  rw [isFrontal_iff] at hfr; rw [isGaussMap_iff] at hgauss
  apply example0_no_envelope; refine ⟨f, ?_⟩; rw [isEnvelope_iff]
  exact ⟨hfr.1, fun x _ => by simpa using congr_fun ha x, hgauss.2.2⟩

end Example1

/-! ## Example 2 (`example1`): Plane and Surface Singularities -/

section Example2

/-- Standard normal form of the cusp `f(x) = (x^2, x^3)` (`_23022026_recovery.tex:672`). -/
def cuspMap (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) := !₂[x 0 ^ 2, x 0 ^ 3]

/-- Evaluation of `cuspMap`. -/
@[simp]
theorem cuspMap_apply (x : EuclideanSpace ℝ (Fin 1)) :
    cuspMap x = !₂[x 0 ^ 2, x 0 ^ 3] := by rfl

/-- Gauss map `ν(x) = (-3x, 2) / √(9x^2 + 4)` of `cuspMap`. -/
def cuspNu (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  let s := √(9 * x 0 ^ 2 + 4)
  !₂[(-3 * x 0) / s, 2 / s]

/-- Evaluation of `cuspNu`. -/
@[simp]
theorem cuspNu_apply (x : EuclideanSpace ℝ (Fin 1)) :
    cuspNu x = !₂[(-3 * x 0) / √(9 * x 0 ^ 2 + 4), 2 / √(9 * x 0 ^ 2 + 4)] := by rfl

private theorem cuspMap_analytic : AnalyticOnNhd ℝ cuspMap Set.univ := by
  have hc := an_coord (0 : Fin 1) Set.univ
  rw [show cuspMap = fun x : EuclideanSpace ℝ (Fin 1) => !₂[x 0 ^ 2, x 0 ^ 3] from
    funext cuspMap_apply]
  exact an_vec2 (an_pow hc 2) (an_pow hc 3)

private theorem cuspNu_isGaussMap : IsGaussMap Set.univ cuspMap cuspNu := by
  have hc := an_coord (0 : Fin 1) Set.univ
  have hE_pos : ∀ x : EuclideanSpace ℝ (Fin 1), 0 < 9 * x 0 ^ 2 + 4 := fun x => by positivity
  have hs_an := an_sqrt (an_add (an_cmul 9 (an_pow hc 2)) analyticOnNhd_const) fun x _ => hE_pos x
  have hs_ne : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))), √(9 * x 0 ^ 2 + 4) ≠ 0 :=
    fun x _ => (Real.sqrt_pos.mpr (hE_pos x)).ne'
  have hν_an : AnalyticOnNhd ℝ cuspNu Set.univ := by
    rw [show cuspNu = fun x : EuclideanSpace ℝ (Fin 1) =>
        !₂[(-3 * x 0) / √(9 * x 0 ^ 2 + 4), 2 / √(9 * x 0 ^ 2 + 4)] from funext cuspNu_apply]
    exact an_vec2 ((an_cmul (-3) hc).div hs_an hs_ne) (analyticOnNhd_const.div hs_an hs_ne)
  refine isGaussMap_of_deriv hν_an (fun x _ => ?_) (fun x _ i => ?_)
  · rw [Fin.sum_univ_two]
    simp only [cuspNu_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      div_pow, Real.sq_sqrt (hE_pos x).le]
    field_simp; ring
  · fin_cases i; dsimp
    have hx0 := fd_coord (0 : Fin 1) x
    rw [show cuspMap = fun y : EuclideanSpace ℝ (Fin 1) => !₂[y 0 ^ 2, y 0 ^ 3] from
      funext cuspMap_apply, fderiv_vec2_apply (fd_pow hx0 2) (fd_pow hx0 3),
      inner_eq_sum, Fin.sum_univ_two]
    simp [cuspNu_apply]; ring

/-- **Example 2(1)**: `cuspMap` is a frontal on `ℝ`. -/
theorem cuspMap_isFrontal : IsFrontal Set.univ cuspMap := by
  rw [isFrontal_iff]; exact ⟨cuspMap_analytic, cuspNu, cuspNu_isGaussMap⟩

/-- **Example 2(1)**: `cuspMap` is a regular frontal on `ℝ`. -/
theorem cuspMap_isRegularFrontal : IsRegularFrontal Set.univ cuspMap := by
  rw [isRegularFrontal_iff]; refine ⟨cuspNu, ?_⟩; rw [isRegularFrontalWith_iff]
  refine ⟨cuspMap_analytic, cuspNu_isGaussMap, fun x _ => subset_closure (mem_regularSet_iff.mpr
    ⟨trivial, injective_of_partial1_ne_zero (fderiv ℝ cuspNu x) fun h0 => ?_⟩)⟩
  have hν_an := cuspNu_isGaussMap; rw [isGaussMap_iff] at hν_an
  have hdiff := (hν_an.1 x trivial).differentiableAt
  have hd0 := coord_fderiv_eq_zero_of_fderiv_eq_zero hdiff h0 0
  have hd1 := coord_fderiv_eq_zero_of_fderiv_eq_zero hdiff h0 1
  have hr := fd_cmul (-(3 / 2 : ℝ)) (fd_coord (0 : Fin 1) x)
  have hh_ne : cuspNu x 1 ≠ 0 := by
    simp only [cuspNu_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact div_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  have hdr := ratio_deriv_zero_of_fderiv_zero hr.differentiableAt
    (coord_differentiableAt hdiff 1) (fun y => by simp [cuspNu_apply]; ring) hd0 hd1 hh_ne
  rw [hr.fderiv] at hdr; simp at hdr

/-- Standard normal form of the cuspidal edge `f(x, y) = (x, y^2, y^3)`
(`_23022026_recovery.tex:677`). -/
def cuspidalEdgeMap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1 ^ 2, p 1 ^ 3]

/-- Evaluation of `cuspidalEdgeMap`. -/
@[simp]
theorem cuspidalEdgeMap_apply (p : EuclideanSpace ℝ (Fin 2)) :
    cuspidalEdgeMap p = !₂[p 0, p 1 ^ 2, p 1 ^ 3] := by rfl

/-- Gauss map `ν(x, y) = (0, -3y, 2) / √(9y^2 + 4)` of `cuspidalEdgeMap`. -/
def cuspidalEdgeNu (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  let s := √(9 * p 1 ^ 2 + 4)
  !₂[0, (-3 * p 1) / s, 2 / s]

/-- Evaluation of `cuspidalEdgeNu`. -/
@[simp]
theorem cuspidalEdgeNu_apply (p : EuclideanSpace ℝ (Fin 2)) :
    cuspidalEdgeNu p =
      !₂[0, (-3 * p 1) / √(9 * p 1 ^ 2 + 4), 2 / √(9 * p 1 ^ 2 + 4)] := by rfl

private theorem cuspidalEdgeMap_analytic : AnalyticOnNhd ℝ cuspidalEdgeMap Set.univ := by
  have hx := an_coord (0 : Fin 2) Set.univ; have hy := an_coord (1 : Fin 2) Set.univ
  rw [show cuspidalEdgeMap = fun p : EuclideanSpace ℝ (Fin 2) => !₂[p 0, p 1 ^ 2, p 1 ^ 3] from
    funext cuspidalEdgeMap_apply]
  exact an_vec3 hx (an_pow hy 2) (an_pow hy 3)

private theorem cuspidalEdgeMap_fderiv (p v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ cuspidalEdgeMap p v = !₂[v 0, 2 * p 1 * v 1, 3 * p 1 ^ 2 * v 1] := by
  have hx := fd_coord (0 : Fin 2) p; have hy := fd_coord (1 : Fin 2) p
  rw [show cuspidalEdgeMap = fun q : EuclideanSpace ℝ (Fin 2) => !₂[q 0, q 1 ^ 2, q 1 ^ 3] from
    funext cuspidalEdgeMap_apply, fderiv_vec3_apply hx (fd_pow hy 2) (fd_pow hy 3)]
  ext j; fin_cases j <;> simp

private theorem cuspidalEdgeNu_isGaussMap :
    IsGaussMap Set.univ cuspidalEdgeMap cuspidalEdgeNu := by
  have hy := an_coord (1 : Fin 2) Set.univ
  have hE_pos : ∀ p : EuclideanSpace ℝ (Fin 2), 0 < 9 * p 1 ^ 2 + 4 := fun p => by positivity
  have hs_an := an_sqrt (an_add (an_cmul 9 (an_pow hy 2)) analyticOnNhd_const) fun p _ => hE_pos p
  have hs_ne : ∀ p ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), √(9 * p 1 ^ 2 + 4) ≠ 0 :=
    fun p _ => (Real.sqrt_pos.mpr (hE_pos p)).ne'
  have hν_an : AnalyticOnNhd ℝ cuspidalEdgeNu Set.univ := by
    rw [show cuspidalEdgeNu = fun p : EuclideanSpace ℝ (Fin 2) =>
        !₂[0, (-3 * p 1) / √(9 * p 1 ^ 2 + 4), 2 / √(9 * p 1 ^ 2 + 4)] from
      funext cuspidalEdgeNu_apply]
    exact an_vec3 analyticOnNhd_const ((an_cmul (-3) hy).div hs_an hs_ne)
      (analyticOnNhd_const.div hs_an hs_ne)
  refine isGaussMap_of_deriv hν_an (fun p _ => ?_) (fun p _ i => ?_)
  · rw [Fin.sum_univ_three]
    simp only [cuspidalEdgeNu_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      div_pow, Real.sq_sqrt (hE_pos p).le]
    field_simp; ring
  · rw [cuspidalEdgeMap_fderiv, inner_eq_sum, Fin.sum_univ_three]
    fin_cases i <;> simp [cuspidalEdgeNu_apply]; ring

/-- **Example 2(2)**: `cuspidalEdgeMap` is a frontal on `ℝ^2`. -/
theorem cuspidalEdgeMap_isFrontal : IsFrontal Set.univ cuspidalEdgeMap := by
  rw [isFrontal_iff]; exact ⟨cuspidalEdgeMap_analytic, cuspidalEdgeNu, cuspidalEdgeNu_isGaussMap⟩

/-- **Example 2(2)**: `cuspidalEdgeMap` is NOT a regular frontal on `ℝ^2`. -/
theorem cuspidalEdgeMap_not_isRegularFrontal :
    ¬ IsRegularFrontal Set.univ cuspidalEdgeMap := by
  refine not_isRegularFrontal_of_partial0_zero fun ν hgauss p => ?_
  rw [isGaussMap_iff] at hgauss; rcases hgauss with ⟨hν_an, hν_unit, horth⟩
  have hcont := continuousOn_univ.mp hν_an.continuousOn
  have hdiff := differentiableOn_univ.mp hν_an.differentiableOn
  have hν0 : ∀ q : EuclideanSpace ℝ (Fin 2), ν q 0 = 0 := fun q => by
    have ho := horth q trivial (EuclideanSpace.single 0 1)
    rw [cuspidalEdgeMap_fderiv, inner_eq_sum, Fin.sum_univ_three] at ho; simpa using ho
  have hνy : ∀ q : EuclideanSpace ℝ (Fin 2), 2 * q 1 * ν q 1 + 3 * q 1 ^ 2 * ν q 2 = 0 :=
    fun q => by
      have ho := horth q trivial (EuclideanSpace.single 1 1)
      rw [cuspidalEdgeMap_fderiv, inner_eq_sum, Fin.sum_univ_three] at ho
      simpa [mul_comm] using ho
  have hline : ∀ y : ℝ, y ≠ 0 → ∀ x : ℝ, ν !₂[x, y] = ν !₂[0, y] := fun y hy x => by
    have h1 : ∀ t : ℝ, ν !₂[t, y] 1 = -(3 / 2 : ℝ) * y * ν !₂[t, y] 2 := fun t => by
      have hq := hνy !₂[t, y]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hq
      have hq' : 2 * y * (ν !₂[t, y] 1 + (3 / 2 : ℝ) * y * ν !₂[t, y] 2) = 0 := by linarith
      linarith [(mul_eq_zero.mp hq').resolve_left (mul_ne_zero two_ne_zero hy)]
    have hsq : ∀ t : ℝ, (ν !₂[t, y] 2) ^ 2 = (2 / √(9 * y ^ 2 + 4)) ^ 2 := fun t => by
      have hnorm : ∑ k : Fin 3, (ν !₂[t, y] k) ^ 2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq, hν_unit !₂[t, y] trivial, one_pow]
      rw [Fin.sum_univ_three, hν0 !₂[t, y], h1 t] at hnorm
      have hE : 0 < 9 * y ^ 2 + 4 := by positivity
      have hcomb : (9 * y ^ 2 + 4) * (ν !₂[t, y] 2) ^ 2 = 4 := by linarith
      rw [div_pow, Real.sq_sqrt hE.le]; field_simp; linarith
    have hc2 : Continuous fun t : ℝ => ν !₂[t, y] 2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp (hcont.comp (continuous_vec2_fst y))
    have h2eq := const_on_line_of_sq_const hc2
      (div_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') hsq x
    ext k; fin_cases k
    · simp [hν0]
    · simp [h1 x, h1 0, h2eq]
    · exact h2eq
  have hp0_ne : ∀ q ∈ {r : EuclideanSpace ℝ (Fin 2) | r 1 ≠ 0},
      q ∈ {r : EuclideanSpace ℝ (Fin 2) | fderiv ℝ ν r (EuclideanSpace.single 0 1) = 0} :=
    fun q hq => partial0_zero_of_const_in_first (hdiff q) (hline (q 1) hq)
  have hcont_d : Continuous fun q : EuclideanSpace ℝ (Fin 2) =>
      fderiv ℝ ν q (EuclideanSpace.single 0 1) := by
    have hcd : ContDiff ℝ 1 ν := contDiffOn_univ.mp (hν_an.contDiffOn uniqueDiffOn_univ)
    exact (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.single 0 1)).continuous.comp (hcd.continuous_fderiv one_ne_zero)
  exact (isClosed_singleton.preimage hcont_d).closure_subset
    (closure_mono hp0_ne (mem_closure_y_ne_zero p))

/-- Bent cuspidal edge `f(x, y) = (x, y^2 + x^2, y^3)` (`_23022026_recovery.tex:682`). -/
def bentCuspidalEdgeMap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1 ^ 2 + p 0 ^ 2, p 1 ^ 3]

/-- Evaluation of `bentCuspidalEdgeMap`. -/
@[simp]
theorem bentCuspidalEdgeMap_apply (p : EuclideanSpace ℝ (Fin 2)) :
    bentCuspidalEdgeMap p = !₂[p 0, p 1 ^ 2 + p 0 ^ 2, p 1 ^ 3] := by rfl

/-- Gauss map `ν(x, y) = (6xy, -3y, 2) / √(36 x^2 y^2 + 9 y^2 + 4)` of `bentCuspidalEdgeMap`. -/
def bentCuspidalEdgeNu (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  let s := √(36 * p 0 ^ 2 * p 1 ^ 2 + 9 * p 1 ^ 2 + 4)
  !₂[(6 * p 0 * p 1) / s, (-3 * p 1) / s, 2 / s]

/-- Evaluation of `bentCuspidalEdgeNu`. -/
@[simp]
theorem bentCuspidalEdgeNu_apply (p : EuclideanSpace ℝ (Fin 2)) :
    bentCuspidalEdgeNu p =
      !₂[(6 * p 0 * p 1) / √(36 * p 0 ^ 2 * p 1 ^ 2 + 9 * p 1 ^ 2 + 4),
         (-3 * p 1) / √(36 * p 0 ^ 2 * p 1 ^ 2 + 9 * p 1 ^ 2 + 4),
         2 / √(36 * p 0 ^ 2 * p 1 ^ 2 + 9 * p 1 ^ 2 + 4)] := by rfl

private theorem bentCuspidalEdgeMap_analytic :
    AnalyticOnNhd ℝ bentCuspidalEdgeMap Set.univ := by
  have hx := an_coord (0 : Fin 2) Set.univ; have hy := an_coord (1 : Fin 2) Set.univ
  rw [show bentCuspidalEdgeMap = fun p : EuclideanSpace ℝ (Fin 2) =>
      !₂[p 0, p 1 ^ 2 + p 0 ^ 2, p 1 ^ 3] from funext bentCuspidalEdgeMap_apply]
  exact an_vec3 hx (an_add (an_pow hy 2) (an_pow hx 2)) (an_pow hy 3)

private theorem bentCuspidalEdgeNu_isGaussMap :
    IsGaussMap Set.univ bentCuspidalEdgeMap bentCuspidalEdgeNu := by
  have hx := an_coord (0 : Fin 2) Set.univ; have hy := an_coord (1 : Fin 2) Set.univ
  have hE_an := an_add (an_add (an_mul (an_cmul 36 (an_pow hx 2)) (an_pow hy 2))
    (an_cmul 9 (an_pow hy 2))) (analyticOnNhd_const (v := (4 : ℝ)))
  have hE_pos : ∀ p : EuclideanSpace ℝ (Fin 2),
      0 < 36 * p 0 ^ 2 * p 1 ^ 2 + 9 * p 1 ^ 2 + 4 := fun p => by positivity
  have hs_an := an_sqrt hE_an fun p _ => hE_pos p
  have hs_ne : ∀ p ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      √(36 * p 0 ^ 2 * p 1 ^ 2 + 9 * p 1 ^ 2 + 4) ≠ 0 :=
    fun p _ => (Real.sqrt_pos.mpr (hE_pos p)).ne'
  have hν_an : AnalyticOnNhd ℝ bentCuspidalEdgeNu Set.univ := by
    rw [show bentCuspidalEdgeNu = fun p : EuclideanSpace ℝ (Fin 2) =>
        !₂[(6 * p 0 * p 1) / √(36 * p 0 ^ 2 * p 1 ^ 2 + 9 * p 1 ^ 2 + 4),
           (-3 * p 1) / √(36 * p 0 ^ 2 * p 1 ^ 2 + 9 * p 1 ^ 2 + 4),
           2 / √(36 * p 0 ^ 2 * p 1 ^ 2 + 9 * p 1 ^ 2 + 4)] from
      funext bentCuspidalEdgeNu_apply]
    exact an_vec3 ((an_mul (an_cmul 6 hx) hy).div hs_an hs_ne)
      ((an_cmul (-3) hy).div hs_an hs_ne) (analyticOnNhd_const.div hs_an hs_ne)
  refine isGaussMap_of_deriv hν_an (fun p _ => ?_) (fun p _ i => ?_)
  · rw [Fin.sum_univ_three]
    simp only [bentCuspidalEdgeNu_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      div_pow, Real.sq_sqrt (hE_pos p).le]
    field_simp; ring
  · have hx0 := fd_coord (0 : Fin 2) p; have hy0 := fd_coord (1 : Fin 2) p
    rw [show bentCuspidalEdgeMap = fun q : EuclideanSpace ℝ (Fin 2) =>
        !₂[q 0, q 1 ^ 2 + q 0 ^ 2, q 1 ^ 3] from funext bentCuspidalEdgeMap_apply,
      fderiv_vec3_apply hx0 (fd_add (fd_pow hy0 2) (fd_pow hx0 2)) (fd_pow hy0 3),
      inner_eq_sum, Fin.sum_univ_three]
    fin_cases i <;> simp [bentCuspidalEdgeNu_apply] <;> ring

/-- **Example 2(2)**: `bentCuspidalEdgeMap` is a frontal on `ℝ^2`. -/
theorem bentCuspidalEdgeMap_isFrontal : IsFrontal Set.univ bentCuspidalEdgeMap := by
  rw [isFrontal_iff]
  exact ⟨bentCuspidalEdgeMap_analytic, bentCuspidalEdgeNu, bentCuspidalEdgeNu_isGaussMap⟩

/-- **Example 2(2)**: `bentCuspidalEdgeMap` is a regular frontal on `ℝ^2`. -/
theorem bentCuspidalEdgeMap_isRegularFrontal :
    IsRegularFrontal Set.univ bentCuspidalEdgeMap := by
  rw [isRegularFrontal_iff]; refine ⟨bentCuspidalEdgeNu, ?_⟩; rw [isRegularFrontalWith_iff]
  refine ⟨bentCuspidalEdgeMap_analytic, bentCuspidalEdgeNu_isGaussMap, fun p _ => ?_⟩
  refine closure_mono (fun q hq => mem_regularSet_iff.mpr ⟨trivial, ?_⟩)
    (mem_closure_y_ne_zero p)
  rw [injective_iff_map_eq_zero]; intro v hv
  have hν_an := bentCuspidalEdgeNu_isGaussMap; rw [isGaussMap_iff] at hν_an
  have hdiff := (hν_an.1 q trivial).differentiableAt
  have hd0 := coord_fderiv_eq_zero_of_fderiv_eq_zero hdiff hv 0
  have hd1 := coord_fderiv_eq_zero_of_fderiv_eq_zero hdiff hv 1
  have hd2 := coord_fderiv_eq_zero_of_fderiv_eq_zero hdiff hv 2
  have h2_ne : bentCuspidalEdgeNu q 2 ≠ 0 := by
    simp only [bentCuspidalEdgeNu_apply, Matrix.cons_val]
    exact div_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  have h2_diff := coord_differentiableAt hdiff 2
  have hqx := fd_coord (0 : Fin 2) q; have hqy := fd_coord (1 : Fin 2) q
  have hr1 := fd_cmul (-(3 / 2 : ℝ)) hqy
  have hdr1 := ratio_deriv_zero_of_fderiv_zero hr1.differentiableAt h2_diff
    (fun r => by simp [bentCuspidalEdgeNu_apply]; ring) hd1 hd2 h2_ne
  rw [hr1.fderiv] at hdr1
  have hv1 : v 1 = 0 := by
    simp only [smul_apply, smul_eq_mul, EuclideanSpace.coe_proj] at hdr1; linarith
  have hr0 := fd_cmul 3 (fd_mul hqx hqy)
  have hdr0 := ratio_deriv_zero_of_fderiv_zero hr0.differentiableAt h2_diff
    (fun r => by simp [bentCuspidalEdgeNu_apply]; ring) hd0 hd2 h2_ne
  rw [hr0.fderiv] at hdr0
  have hv0 : v 0 = 0 := by
    simp only [smul_apply, add_apply, smul_eq_mul, EuclideanSpace.coe_proj, hv1, mul_zero,
      zero_add] at hdr0
    exact (mul_eq_zero.mp (by linarith)).resolve_left (mul_ne_zero three_ne_zero hq)
  ext i; fin_cases i <;> assumption

/-- Target diffeomorphism `ψ(X, Y, Z) = (X, Y - X^2, Z)` sending the bent cuspidal edge to the
standard cuspidal edge (`_23022026_recovery.tex:680-683`). -/
def bentCuspidalEdgeTargetMap (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0, q 1 - q 0 ^ 2, q 2]

/-- Evaluation of `bentCuspidalEdgeTargetMap`. -/
@[simp]
theorem bentCuspidalEdgeTargetMap_apply (q : EuclideanSpace ℝ (Fin 3)) :
    bentCuspidalEdgeTargetMap q = !₂[q 0, q 1 - q 0 ^ 2, q 2] := by rfl

/-- Inverse target diffeomorphism `ψ⁻¹(X, Y, Z) = (X, Y + X^2, Z)`. -/
def bentCuspidalEdgeTargetMapInv (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0, q 1 + q 0 ^ 2, q 2]

/-- Evaluation of `bentCuspidalEdgeTargetMapInv`. -/
@[simp]
theorem bentCuspidalEdgeTargetMapInv_apply (q : EuclideanSpace ℝ (Fin 3)) :
    bentCuspidalEdgeTargetMapInv q = !₂[q 0, q 1 + q 0 ^ 2, q 2] := by rfl

/-- **Example 2(2)**: `bentCuspidalEdgeTargetMap` is a global real-analytic diffeomorphism of
`ℝ^3` transforming `bentCuspidalEdgeMap` into `cuspidalEdgeMap`. -/
theorem bentCuspidalEdgeMap_diffeo_equiv :
    AnalyticOnNhd ℝ bentCuspidalEdgeTargetMap Set.univ ∧
      AnalyticOnNhd ℝ bentCuspidalEdgeTargetMapInv Set.univ ∧
      Function.LeftInverse bentCuspidalEdgeTargetMapInv bentCuspidalEdgeTargetMap ∧
      Function.RightInverse bentCuspidalEdgeTargetMapInv bentCuspidalEdgeTargetMap ∧
      bentCuspidalEdgeTargetMap ∘ bentCuspidalEdgeMap = cuspidalEdgeMap := by
  have h0 := an_coord (0 : Fin 3) Set.univ; have h1 := an_coord (1 : Fin 3) Set.univ
  have h2 := an_coord (2 : Fin 3) Set.univ
  refine ⟨?_, ?_, fun q => ?_, fun q => ?_, ?_⟩
  · rw [show bentCuspidalEdgeTargetMap = fun q : EuclideanSpace ℝ (Fin 3) =>
        !₂[q 0, q 1 - q 0 ^ 2, q 2] from funext bentCuspidalEdgeTargetMap_apply]
    exact an_vec3 h0 (an_sub h1 (an_pow h0 2)) h2
  · rw [show bentCuspidalEdgeTargetMapInv = fun q : EuclideanSpace ℝ (Fin 3) =>
        !₂[q 0, q 1 + q 0 ^ 2, q 2] from funext bentCuspidalEdgeTargetMapInv_apply]
    exact an_vec3 h0 (an_add h1 (an_pow h0 2)) h2
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · ext p i; fin_cases i <;> simp

/-- Standard normal form of the cuspidal cross-cap `f(x, y) = (x, y^2, x y^3)`
(`_23022026_recovery.tex:687, 1984`). -/
def cuspidalCrosscapMap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1 ^ 2, p 0 * p 1 ^ 3]

/-- Evaluation of `cuspidalCrosscapMap`. -/
@[simp]
theorem cuspidalCrosscapMap_apply (p : EuclideanSpace ℝ (Fin 2)) :
    cuspidalCrosscapMap p = !₂[p 0, p 1 ^ 2, p 0 * p 1 ^ 3] := by rfl

/-- Gauss map `ν(x, y) = (-2 y^3, -3 x y, 2) / √(9 x^2 y^2 + 4 y^6 + 4)` of
`cuspidalCrosscapMap` (`_23022026_recovery.tex:1988`). -/
def cuspidalCrosscapNu (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  let s := √(9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 4)
  !₂[(-2 * p 1 ^ 3) / s, (-3 * p 0 * p 1) / s, 2 / s]

/-- Evaluation of `cuspidalCrosscapNu`. -/
@[simp]
theorem cuspidalCrosscapNu_apply (p : EuclideanSpace ℝ (Fin 2)) :
    cuspidalCrosscapNu p =
      !₂[(-2 * p 1 ^ 3) / √(9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 4),
         (-3 * p 0 * p 1) / √(9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 4),
         2 / √(9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 4)] := by rfl

private theorem cuspidalCrosscapMap_analytic :
    AnalyticOnNhd ℝ cuspidalCrosscapMap Set.univ := by
  have hx := an_coord (0 : Fin 2) Set.univ; have hy := an_coord (1 : Fin 2) Set.univ
  rw [show cuspidalCrosscapMap = fun p : EuclideanSpace ℝ (Fin 2) =>
      !₂[p 0, p 1 ^ 2, p 0 * p 1 ^ 3] from funext cuspidalCrosscapMap_apply]
  exact an_vec3 hx (an_pow hy 2) (an_mul hx (an_pow hy 3))

private theorem cuspidalCrosscapMap_fderiv (p v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ cuspidalCrosscapMap p v =
      !₂[v 0, 2 * p 1 * v 1, p 1 ^ 3 * v 0 + 3 * p 0 * p 1 ^ 2 * v 1] := by
  have hx := fd_coord (0 : Fin 2) p; have hy := fd_coord (1 : Fin 2) p
  rw [show cuspidalCrosscapMap = fun q : EuclideanSpace ℝ (Fin 2) =>
      !₂[q 0, q 1 ^ 2, q 0 * q 1 ^ 3] from funext cuspidalCrosscapMap_apply,
    fderiv_vec3_apply hx (fd_pow hy 2) (fd_mul hx (fd_pow hy 3))]
  ext j
  fin_cases j
  · simp
  · simp
  · simp; ring

/-- `cuspidalCrosscapNu` is a Gauss map of `cuspidalCrosscapMap` on `ℝ^2`. -/
theorem cuspidalCrosscapNu_isGaussMap :
    IsGaussMap Set.univ cuspidalCrosscapMap cuspidalCrosscapNu := by
  have hx := an_coord (0 : Fin 2) Set.univ; have hy := an_coord (1 : Fin 2) Set.univ
  have hE_an := an_add (an_add (an_mul (an_cmul 9 (an_pow hx 2)) (an_pow hy 2))
    (an_cmul 4 (an_pow hy 6))) (analyticOnNhd_const (v := (4 : ℝ)))
  have hE_pos : ∀ p : EuclideanSpace ℝ (Fin 2),
      0 < 9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 4 := fun p => by positivity
  have hs_an := an_sqrt hE_an fun p _ => hE_pos p
  have hs_ne : ∀ p ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      √(9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 4) ≠ 0 :=
    fun p _ => (Real.sqrt_pos.mpr (hE_pos p)).ne'
  have hν_an : AnalyticOnNhd ℝ cuspidalCrosscapNu Set.univ := by
    rw [show cuspidalCrosscapNu = fun p : EuclideanSpace ℝ (Fin 2) =>
        !₂[(-2 * p 1 ^ 3) / √(9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 4),
           (-3 * p 0 * p 1) / √(9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 4),
           2 / √(9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 4)] from
      funext cuspidalCrosscapNu_apply]
    exact an_vec3 ((an_cmul (-2) (an_pow hy 3)).div hs_an hs_ne)
      ((an_mul (an_cmul (-3) hx) hy).div hs_an hs_ne) (analyticOnNhd_const.div hs_an hs_ne)
  refine isGaussMap_of_deriv hν_an (fun p _ => ?_) (fun p _ i => ?_)
  · rw [Fin.sum_univ_three]
    simp only [cuspidalCrosscapNu_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      div_pow, Real.sq_sqrt (hE_pos p).le]
    field_simp; ring
  · rw [cuspidalCrosscapMap_fderiv, inner_eq_sum, Fin.sum_univ_three]
    fin_cases i <;> simp [cuspidalCrosscapNu_apply] <;> ring

/-- **Example 2(3)**: `cuspidalCrosscapMap` is a frontal on `ℝ^2`. -/
theorem cuspidalCrosscapMap_isFrontal : IsFrontal Set.univ cuspidalCrosscapMap := by
  rw [isFrontal_iff]
  exact ⟨cuspidalCrosscapMap_analytic, cuspidalCrosscapNu, cuspidalCrosscapNu_isGaussMap⟩

private theorem cuspidalCrosscapNu_inj_of_y_ne_zero {q : EuclideanSpace ℝ (Fin 2)} (hq : q 1 ≠ 0) :
    Function.Injective (fderiv ℝ cuspidalCrosscapNu q) := by
  rw [injective_iff_map_eq_zero]; intro v hv
  have hν_an := cuspidalCrosscapNu_isGaussMap; rw [isGaussMap_iff] at hν_an
  have hdiff := (hν_an.1 q trivial).differentiableAt
  have hd0 := coord_fderiv_eq_zero_of_fderiv_eq_zero hdiff hv 0
  have hd1 := coord_fderiv_eq_zero_of_fderiv_eq_zero hdiff hv 1
  have hd2 := coord_fderiv_eq_zero_of_fderiv_eq_zero hdiff hv 2
  have h2_ne : cuspidalCrosscapNu q 2 ≠ 0 := by
    simp only [cuspidalCrosscapNu_apply, Matrix.cons_val]
    exact div_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  have h2_diff := coord_differentiableAt hdiff 2
  have hqx := fd_coord (0 : Fin 2) q; have hqy := fd_coord (1 : Fin 2) q
  have hr0 := (fd_pow hqy 3).neg
  have hdr0 := ratio_deriv_zero_of_fderiv_zero hr0.differentiableAt h2_diff
    (fun r => by simp [cuspidalCrosscapNu_apply]; ring) hd0 hd2 h2_ne
  rw [hr0.fderiv] at hdr0
  have hv1 : v 1 = 0 := by
    simp only [neg_apply, smul_apply, smul_eq_mul, nsmul_eq_mul,
      EuclideanSpace.coe_proj] at hdr0
    norm_num at hdr0
    exact hdr0.resolve_left hq
  have hr1 := fd_cmul (-(3 / 2 : ℝ)) (fd_mul hqx hqy)
  have hdr1 := ratio_deriv_zero_of_fderiv_zero hr1.differentiableAt h2_diff
    (fun r => by simp [cuspidalCrosscapNu_apply]; ring) hd1 hd2 h2_ne
  rw [hr1.fderiv] at hdr1
  have hv0 : v 0 = 0 := by
    simp only [smul_apply, add_apply, smul_eq_mul, EuclideanSpace.coe_proj, hv1, mul_zero,
      zero_add] at hdr1
    have hzero : q 1 * v 0 = 0 := by linarith
    exact (mul_eq_zero.mp hzero).resolve_left hq
  ext i; fin_cases i <;> assumption

/-- **Example 2(3)**: `cuspidalCrosscapMap` is a regular frontal on `ℝ^2`. -/
theorem cuspidalCrosscapMap_isRegularFrontal :
    IsRegularFrontal Set.univ cuspidalCrosscapMap := by
  rw [isRegularFrontal_iff]; refine ⟨cuspidalCrosscapNu, ?_⟩; rw [isRegularFrontalWith_iff]
  refine ⟨cuspidalCrosscapMap_analytic, cuspidalCrosscapNu_isGaussMap, fun p _ => ?_⟩
  exact closure_mono (fun q hq => mem_regularSet_iff.mpr
    ⟨trivial, cuspidalCrosscapNu_inj_of_y_ne_zero hq⟩) (mem_closure_y_ne_zero p)

private theorem swallowtail_not_isRegularFrontal_aux2 {c₁ c₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hf0 : ∀ q : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ f q (EuclideanSpace.single 0 1) = !₂[1, c₁ * q 1, q 1 ^ 2])
    (hf1 : ∀ q : EuclideanSpace ℝ (Fin 2), ∃ k : ℝ, k ≠ 0 ∧
      fderiv ℝ f q (EuclideanSpace.single 1 1) =
        (k * (q 0 + 6 * q 1 ^ 2)) • !₂[0, 1, c₂ * q 1]) :
    ¬ IsRegularFrontal Set.univ f := by
  refine not_isRegularFrontal_of_partial0_zero fun ν hgauss p => ?_
  rw [isGaussMap_iff] at hgauss; rcases hgauss with ⟨hν_an, hν_unit, horth⟩
  have hcont := continuousOn_univ.mp hν_an.continuousOn
  have hdiff := differentiableOn_univ.mp hν_an.differentiableOn
  have h0_eq : ∀ q : EuclideanSpace ℝ (Fin 2),
      ν q 0 + c₁ * q 1 * ν q 1 + q 1 ^ 2 * ν q 2 = 0 := fun q => by
    have ho := horth q trivial (EuclideanSpace.single 0 1)
    rw [hf0, inner_eq_sum, Fin.sum_univ_three] at ho
    simpa [mul_assoc] using ho
  have h1_eq : ∀ q : EuclideanSpace ℝ (Fin 2),
      (q 0 + 6 * q 1 ^ 2) * (ν q 1 + c₂ * q 1 * ν q 2) = 0 := fun q => by
    have ho := horth q trivial (EuclideanSpace.single 1 1)
    rcases hf1 q with ⟨k, hk, hfd⟩
    rw [hfd, real_inner_smul_left, inner_eq_sum, Fin.sum_univ_three] at ho
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, one_mul,
      zero_add] at ho
    have hfac : k * ((q 0 + 6 * q 1 ^ 2) * (ν q 1 + c₂ * q 1 * ν q 2)) = 0 := by linarith
    exact (mul_eq_zero.mp hfac).resolve_left hk
  have hline_c : ∀ y : ℝ, Continuous fun t : ℝ => ν !₂[t, y] :=
    fun y => hcont.comp (continuous_vec2_fst y)
  have hline : ∀ y t : ℝ, ν !₂[t, y] = ν !₂[0, y] := fun y t => by
    have h1_dense : ∀ s ∈ {u : ℝ | u ≠ -6 * y ^ 2},
        s ∈ {u : ℝ | ν !₂[u, y] 1 = -(c₂ * y) * ν !₂[u, y] 2} := fun s hs => by
      have hne : s + 6 * y ^ 2 ≠ 0 := fun heq => hs (by linarith)
      have hq := h1_eq !₂[s, y]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hq
      have hv1 := (mul_eq_zero.mp hq).resolve_left hne
      dsimp; calc ν !₂[s, y] 1 = -(c₂ * y * ν !₂[s, y] 2) := eq_neg_of_add_eq_zero_left hv1
        _ = -(c₂ * y) * ν !₂[s, y] 2 := by ring
    have h1_all : ∀ s : ℝ, ν !₂[s, y] 1 = -(c₂ * y) * ν !₂[s, y] 2 := fun s =>
      (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp (hline_c y))
        (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp
          (hline_c y)))).closure_subset (closure_mono h1_dense (mem_closure_real_ne (-6 * y ^ 2) s))
    have h0_all : ∀ s : ℝ, ν !₂[s, y] 0 = (c₁ * c₂ - 1) * y ^ 2 * ν !₂[s, y] 2 := fun s => by
      have hq := h0_eq !₂[s, y]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hq
      rw [h1_all s] at hq; linarith
    have hE : 0 < ((c₁ * c₂ - 1) * y ^ 2) ^ 2 + (c₂ * y) ^ 2 + 1 := by positivity
    have hsq : ∀ s : ℝ,
        (ν !₂[s, y] 2) ^ 2 = (1 / √(((c₁ * c₂ - 1) * y ^ 2) ^ 2 + (c₂ * y) ^ 2 + 1)) ^ 2 :=
      fun s => by
        have hnorm : ∑ k : Fin 3, (ν !₂[s, y] k) ^ 2 = 1 := by
          rw [← EuclideanSpace.real_norm_sq_eq, hν_unit !₂[s, y] trivial, one_pow]
        rw [Fin.sum_univ_three, h0_all s, h1_all s] at hnorm
        have hcomb : (((c₁ * c₂ - 1) * y ^ 2) ^ 2 + (c₂ * y) ^ 2 + 1) *
            (ν !₂[s, y] 2) ^ 2 = 1 := by linarith
        rw [div_pow, one_pow, Real.sq_sqrt hE.le]; field_simp; linarith
    have h2eq := const_on_line_of_sq_const
      ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp (hline_c y))
      (div_ne_zero one_ne_zero (Real.sqrt_pos.mpr hE).ne') hsq t
    dsimp only [Function.comp_def, EuclideanSpace.coe_proj] at h2eq
    ext k; fin_cases k
    · simp [h0_all, h2eq]
    · simp [h1_all, h2eq]
    · exact h2eq
  exact partial0_zero_of_const_in_first (hdiff p) (hline (p 1))

/-- Standard normal form of the swallowtail (Section 2 form, `_23022026_recovery.tex:694`):
`f(x, y) = (x, 4 y^3 + 2 x y, 3 y^4 + x y^2)`. -/
def swallowtailMap₂ (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, 4 * p 1 ^ 3 + 2 * p 0 * p 1, 3 * p 1 ^ 4 + p 0 * p 1 ^ 2]

/-- Evaluation of `swallowtailMap₂`. -/
@[simp]
theorem swallowtailMap₂_apply (p : EuclideanSpace ℝ (Fin 2)) :
    swallowtailMap₂ p =
      !₂[p 0, 4 * p 1 ^ 3 + 2 * p 0 * p 1, 3 * p 1 ^ 4 + p 0 * p 1 ^ 2] := by rfl

/-- Gauss map `ν(x, y) = (y^2, -y, 1) / √(y^4 + y^2 + 1)` of `swallowtailMap₂`. -/
def swallowtail₂Nu (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  let s := √(p 1 ^ 4 + p 1 ^ 2 + 1)
  !₂[p 1 ^ 2 / s, -p 1 / s, 1 / s]

/-- Evaluation of `swallowtail₂Nu`. -/
@[simp]
theorem swallowtail₂Nu_apply (p : EuclideanSpace ℝ (Fin 2)) :
    swallowtail₂Nu p =
      !₂[p 1 ^ 2 / √(p 1 ^ 4 + p 1 ^ 2 + 1), -p 1 / √(p 1 ^ 4 + p 1 ^ 2 + 1),
         1 / √(p 1 ^ 4 + p 1 ^ 2 + 1)] := by rfl

private theorem swallowtailMap₂_fderiv (p v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ swallowtailMap₂ p v =
      !₂[v 0, 2 * p 1 * v 0 + (12 * p 1 ^ 2 + 2 * p 0) * v 1,
         p 1 ^ 2 * v 0 + (12 * p 1 ^ 3 + 2 * p 0 * p 1) * v 1] := by
  have hx := fd_coord (0 : Fin 2) p; have hy := fd_coord (1 : Fin 2) p
  have h1 := fd_add (fd_cmul 4 (fd_pow hy 3)) (fd_mul (fd_cmul 2 hx) hy)
  have h2 := fd_add (fd_cmul 3 (fd_pow hy 4)) (fd_mul hx (fd_pow hy 2))
  rw [show swallowtailMap₂ = fun q : EuclideanSpace ℝ (Fin 2) =>
      !₂[q 0, 4 * q 1 ^ 3 + 2 * q 0 * q 1, 3 * q 1 ^ 4 + q 0 * q 1 ^ 2] from
    funext swallowtailMap₂_apply, fderiv_vec3_apply hx h1 h2]
  ext j
  fin_cases j
  · simp
  · simp; ring
  · simp; ring

/-- **Example 2(4)**: `swallowtailMap₂` is a frontal on `ℝ^2`. -/
theorem swallowtailMap₂_isFrontal : IsFrontal Set.univ swallowtailMap₂ := by
  have hx := an_coord (0 : Fin 2) Set.univ; have hy := an_coord (1 : Fin 2) Set.univ
  have hf_an : AnalyticOnNhd ℝ swallowtailMap₂ Set.univ := by
    rw [show swallowtailMap₂ = fun p : EuclideanSpace ℝ (Fin 2) =>
        !₂[p 0, 4 * p 1 ^ 3 + 2 * p 0 * p 1, 3 * p 1 ^ 4 + p 0 * p 1 ^ 2] from
      funext swallowtailMap₂_apply]
    exact an_vec3 hx (an_add (an_cmul 4 (an_pow hy 3)) (an_mul (an_cmul 2 hx) hy))
      (an_add (an_cmul 3 (an_pow hy 4)) (an_mul hx (an_pow hy 2)))
  have hE_pos : ∀ p : EuclideanSpace ℝ (Fin 2), 0 < p 1 ^ 4 + p 1 ^ 2 + 1 := fun p => by positivity
  have hs_an := an_sqrt (an_add (an_add (an_pow hy 4) (an_pow hy 2)) analyticOnNhd_const)
    fun p _ => hE_pos p
  have hs_ne : ∀ p ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), √(p 1 ^ 4 + p 1 ^ 2 + 1) ≠ 0 :=
    fun p _ => (Real.sqrt_pos.mpr (hE_pos p)).ne'
  have hν_an : AnalyticOnNhd ℝ swallowtail₂Nu Set.univ := by
    rw [show swallowtail₂Nu = fun p : EuclideanSpace ℝ (Fin 2) =>
        !₂[p 1 ^ 2 / √(p 1 ^ 4 + p 1 ^ 2 + 1), -p 1 / √(p 1 ^ 4 + p 1 ^ 2 + 1),
           1 / √(p 1 ^ 4 + p 1 ^ 2 + 1)] from funext swallowtail₂Nu_apply]
    exact an_vec3 ((an_pow hy 2).div hs_an hs_ne) (hy.neg.div hs_an hs_ne)
      (analyticOnNhd_const.div hs_an hs_ne)
  rw [isFrontal_iff]; refine ⟨hf_an, swallowtail₂Nu, isGaussMap_of_deriv hν_an (fun p _ => ?_)
    (fun p _ i => ?_)⟩
  · rw [Fin.sum_univ_three]
    simp only [swallowtail₂Nu_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      div_pow, Real.sq_sqrt (hE_pos p).le]
    field_simp
  · rw [swallowtailMap₂_fderiv, inner_eq_sum, Fin.sum_univ_three]
    fin_cases i <;> simp [swallowtail₂Nu_apply] <;> ring

/-- **Example 2(4)**: `swallowtailMap₂` is NOT a regular frontal on `ℝ^2`. -/
theorem swallowtailMap₂_not_isRegularFrontal :
    ¬ IsRegularFrontal Set.univ swallowtailMap₂ :=
  swallowtail_not_isRegularFrontal_aux2 (c₁ := 2) (c₂ := 1)
    (fun q => by rw [swallowtailMap₂_fderiv]; ext i; fin_cases i <;> simp)
    (fun q => ⟨2, two_ne_zero, by
      rw [swallowtailMap₂_fderiv]; ext i; fin_cases i
      · simp
      · simp; ring
      · simp; ring⟩)

/-- Swallowtail (Section 6 form, `_23022026_recovery.tex:2102`):
`f(x, y) = (x, 2 y^3 + x y, 3 y^4 + x y^2)`. -/
def swallowtailMap₆ (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, 2 * p 1 ^ 3 + p 0 * p 1, 3 * p 1 ^ 4 + p 0 * p 1 ^ 2]

/-- Evaluation of `swallowtailMap₆`. -/
@[simp]
theorem swallowtailMap₆_apply (p : EuclideanSpace ℝ (Fin 2)) :
    swallowtailMap₆ p =
      !₂[p 0, 2 * p 1 ^ 3 + p 0 * p 1, 3 * p 1 ^ 4 + p 0 * p 1 ^ 2] := by rfl

/-- Gauss map `ν(x, y) = (y^2, -2y, 1) / √(y^4 + 4 y^2 + 1)` of `swallowtailMap₆`. -/
def swallowtail₆Nu (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  let s := √(p 1 ^ 4 + 4 * p 1 ^ 2 + 1)
  !₂[p 1 ^ 2 / s, (-2 * p 1) / s, 1 / s]

/-- Evaluation of `swallowtail₆Nu`. -/
@[simp]
theorem swallowtail₆Nu_apply (p : EuclideanSpace ℝ (Fin 2)) :
    swallowtail₆Nu p =
      !₂[p 1 ^ 2 / √(p 1 ^ 4 + 4 * p 1 ^ 2 + 1), (-2 * p 1) / √(p 1 ^ 4 + 4 * p 1 ^ 2 + 1),
         1 / √(p 1 ^ 4 + 4 * p 1 ^ 2 + 1)] := by rfl

private theorem swallowtailMap₆_fderiv (p v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ swallowtailMap₆ p v =
      !₂[v 0, p 1 * v 0 + (6 * p 1 ^ 2 + p 0) * v 1,
         p 1 ^ 2 * v 0 + (12 * p 1 ^ 3 + 2 * p 0 * p 1) * v 1] := by
  have hx := fd_coord (0 : Fin 2) p; have hy := fd_coord (1 : Fin 2) p
  have h1 := fd_add (fd_cmul 2 (fd_pow hy 3)) (fd_mul hx hy)
  have h2 := fd_add (fd_cmul 3 (fd_pow hy 4)) (fd_mul hx (fd_pow hy 2))
  rw [show swallowtailMap₆ = fun q : EuclideanSpace ℝ (Fin 2) =>
      !₂[q 0, 2 * q 1 ^ 3 + q 0 * q 1, 3 * q 1 ^ 4 + q 0 * q 1 ^ 2] from
    funext swallowtailMap₆_apply, fderiv_vec3_apply hx h1 h2]
  ext j
  fin_cases j
  · simp
  · simp; ring
  · simp; ring

/-- **Example 2(4) / Section 6.5**: `swallowtailMap₆` is a frontal on `ℝ^2`. -/
theorem swallowtailMap₆_isFrontal : IsFrontal Set.univ swallowtailMap₆ := by
  have hx := an_coord (0 : Fin 2) Set.univ; have hy := an_coord (1 : Fin 2) Set.univ
  have hf_an : AnalyticOnNhd ℝ swallowtailMap₆ Set.univ := by
    rw [show swallowtailMap₆ = fun p : EuclideanSpace ℝ (Fin 2) =>
        !₂[p 0, 2 * p 1 ^ 3 + p 0 * p 1, 3 * p 1 ^ 4 + p 0 * p 1 ^ 2] from
      funext swallowtailMap₆_apply]
    exact an_vec3 hx (an_add (an_cmul 2 (an_pow hy 3)) (an_mul hx hy))
      (an_add (an_cmul 3 (an_pow hy 4)) (an_mul hx (an_pow hy 2)))
  have hE_pos : ∀ p : EuclideanSpace ℝ (Fin 2), 0 < p 1 ^ 4 + 4 * p 1 ^ 2 + 1 :=
    fun p => by positivity
  have hs_an := an_sqrt (an_add (an_add (an_pow hy 4) (an_cmul 4 (an_pow hy 2)))
    analyticOnNhd_const) fun p _ => hE_pos p
  have hs_ne : ∀ p ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      √(p 1 ^ 4 + 4 * p 1 ^ 2 + 1) ≠ 0 := fun p _ => (Real.sqrt_pos.mpr (hE_pos p)).ne'
  have hν_an : AnalyticOnNhd ℝ swallowtail₆Nu Set.univ := by
    rw [show swallowtail₆Nu = fun p : EuclideanSpace ℝ (Fin 2) =>
        !₂[p 1 ^ 2 / √(p 1 ^ 4 + 4 * p 1 ^ 2 + 1), (-2 * p 1) / √(p 1 ^ 4 + 4 * p 1 ^ 2 + 1),
           1 / √(p 1 ^ 4 + 4 * p 1 ^ 2 + 1)] from funext swallowtail₆Nu_apply]
    exact an_vec3 ((an_pow hy 2).div hs_an hs_ne) ((an_cmul (-2) hy).div hs_an hs_ne)
      (analyticOnNhd_const.div hs_an hs_ne)
  rw [isFrontal_iff]; refine ⟨hf_an, swallowtail₆Nu, isGaussMap_of_deriv hν_an (fun p _ => ?_)
    (fun p _ i => ?_)⟩
  · rw [Fin.sum_univ_three]
    simp only [swallowtail₆Nu_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      div_pow, Real.sq_sqrt (hE_pos p).le]
    field_simp; ring
  · rw [swallowtailMap₆_fderiv, inner_eq_sum, Fin.sum_univ_three]
    fin_cases i <;> simp [swallowtail₆Nu_apply] <;> ring

/-- **Example 2(4) / Section 6.5**: `swallowtailMap₆` is NOT a regular frontal on `ℝ^2`. -/
theorem swallowtailMap₆_not_isRegularFrontal :
    ¬ IsRegularFrontal Set.univ swallowtailMap₆ :=
  swallowtail_not_isRegularFrontal_aux2 (c₁ := 1) (c₂ := 2)
    (fun q => by rw [swallowtailMap₆_fderiv]; ext i; fin_cases i <;> simp)
    (fun q => ⟨1, one_ne_zero, by
      rw [swallowtailMap₆_fderiv]; ext i; fin_cases i
      · simp
      · simp; ring
      · simp; ring⟩)

/-- Standard normal form of the cross-cap `f(x, y) = (x, y^2, x y)`
(`_23022026_recovery.tex:701, 2021`). -/
def crosscapMap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1 ^ 2, p 0 * p 1]

/-- Evaluation of `crosscapMap`. -/
@[simp]
theorem crosscapMap_apply (p : EuclideanSpace ℝ (Fin 2)) :
    crosscapMap p = !₂[p 0, p 1 ^ 2, p 0 * p 1] := by rfl

/-- Gauss map `ν(x, y) = (-2 y^2, -x, 2 y) / √(x^2 + 4 y^4 + 4 y^2)` of `crosscapMap` on
`ℝ^2 \ {(0, 0)}` (`_23022026_recovery.tex:2025`). -/
def crosscapNu (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  let s := √(p 0 ^ 2 + 4 * p 1 ^ 4 + 4 * p 1 ^ 2)
  !₂[(-2 * p 1 ^ 2) / s, -p 0 / s, (2 * p 1) / s]

/-- Evaluation of `crosscapNu`. -/
@[simp]
theorem crosscapNu_apply (p : EuclideanSpace ℝ (Fin 2)) :
    crosscapNu p =
      !₂[(-2 * p 1 ^ 2) / √(p 0 ^ 2 + 4 * p 1 ^ 4 + 4 * p 1 ^ 2),
         -p 0 / √(p 0 ^ 2 + 4 * p 1 ^ 4 + 4 * p 1 ^ 2),
         (2 * p 1) / √(p 0 ^ 2 + 4 * p 1 ^ 4 + 4 * p 1 ^ 2)] := by rfl

private theorem crosscapMap_analytic : AnalyticOnNhd ℝ crosscapMap Set.univ := by
  have hx := an_coord (0 : Fin 2) Set.univ; have hy := an_coord (1 : Fin 2) Set.univ
  rw [show crosscapMap = fun p : EuclideanSpace ℝ (Fin 2) =>
      !₂[p 0, p 1 ^ 2, p 0 * p 1] from funext crosscapMap_apply]
  exact an_vec3 hx (an_pow hy 2) (an_mul hx hy)

private theorem crosscapMap_fderiv (p v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ crosscapMap p v = !₂[v 0, 2 * p 1 * v 1, p 1 * v 0 + p 0 * v 1] := by
  have hx := fd_coord (0 : Fin 2) p; have hy := fd_coord (1 : Fin 2) p
  rw [show crosscapMap = fun q : EuclideanSpace ℝ (Fin 2) =>
      !₂[q 0, q 1 ^ 2, q 0 * q 1] from funext crosscapMap_apply,
    fderiv_vec3_apply hx (fd_pow hy 2) (fd_mul hx hy)]
  ext j
  fin_cases j
  · simp
  · simp
  · simp; ring

/-- **Example 2(5)**: `crosscapMap` is NOT a frontal on `ℝ^2`. -/
theorem crosscapMap_not_isFrontal : ¬ IsFrontal Set.univ crosscapMap := by
  rw [isFrontal_iff]; rintro ⟨_, ν, hgauss⟩; rw [isGaussMap_iff] at hgauss
  rcases hgauss with ⟨hν_an, hν_unit, horth⟩
  have hcont := continuousOn_univ.mp hν_an.continuousOn
  have h0_eq : ∀ q : EuclideanSpace ℝ (Fin 2), ν q 0 + q 1 * ν q 2 = 0 := fun q => by
    have ho := horth q trivial (EuclideanSpace.single 0 1)
    rw [crosscapMap_fderiv, inner_eq_sum, Fin.sum_univ_three] at ho; simpa [mul_comm] using ho
  have h1_eq : ∀ q : EuclideanSpace ℝ (Fin 2), 2 * q 1 * ν q 1 + q 0 * ν q 2 = 0 := fun q => by
    have ho := horth q trivial (EuclideanSpace.single 1 1)
    rw [crosscapMap_fderiv, inner_eq_sum, Fin.sum_univ_three] at ho; simpa [mul_comm] using ho
  have h0eq : !₂[(0 : ℝ), 0] = (0 : EuclideanSpace ℝ (Fin 2)) := by
    ext i; fin_cases i <;> rfl
  let seqX : ℕ → EuclideanSpace ℝ (Fin 2) := fun k => !₂[1 / ((k : ℝ) + 1), 0]
  have htendX : Tendsto seqX atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) :=
    h0eq ▸ (continuous_vec2_fst 0).continuousAt.tendsto.comp
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hsqX : ∀ k : ℕ, (ν (seqX k) 1) ^ 2 = 1 := fun k => by
    have hk : (1 : ℝ) / ((k : ℝ) + 1) ≠ 0 := by positivity
    have hν0 : ν (seqX k) 0 = 0 := by simpa [seqX] using h0_eq (seqX k)
    have hν2 : ν (seqX k) 2 = 0 := by
      have h := h1_eq (seqX k)
      simp only [seqX, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul,
        zero_add] at h
      exact (mul_eq_zero.mp h).resolve_left hk
    have hnorm : ∑ i : Fin 3, (ν (seqX k) i) ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hν_unit (seqX k) trivial, one_pow]
    rw [Fin.sum_univ_three, hν0, hν2] at hnorm; linarith
  have hlim1 : (ν 0 1) ^ 2 = 1 := tendsto_nhds_unique
    ((((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp hcont).pow 2).continuousAt.tendsto.comp
      htendX) (tendsto_const_nhds.congr' (Eventually.of_forall fun k => (hsqX k).symm))
  let seqY : ℕ → EuclideanSpace ℝ (Fin 2) := fun k => !₂[0, 1 / ((k : ℝ) + 1)]
  have htendY : Tendsto seqY atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) :=
    h0eq ▸ (continuous_vec2_snd 0).continuousAt.tendsto.comp
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hvalY : ∀ k : ℕ, ν (seqY k) 1 = 0 := fun k => by
    have hk : 2 * ((1 : ℝ) / ((k : ℝ) + 1)) ≠ 0 := by positivity
    have h := h1_eq (seqY k)
    simp only [seqY, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hk
  have hlim0 : ν 0 1 = 0 := tendsto_nhds_unique
    (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp hcont).continuousAt.tendsto.comp htendY)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun k => (hvalY k).symm))
  rw [hlim0] at hlim1; norm_num at hlim1

/-- **Example 2(5)**: `Reg(crosscapMap) = ℝ^2 \ {(0, 0)}`. -/
theorem crosscapMap_regularSet :
    regularSet Set.univ crosscapMap = {p : EuclideanSpace ℝ (Fin 2) | p ≠ 0} := by
  ext p; rw [mem_regularSet_iff]; simp only [mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · intro hinj h0; subst h0
    refine not_injective_of_partial_zero (fderiv ℝ crosscapMap 0) 1 ?_ hinj
    rw [crosscapMap_fderiv]; ext i; fin_cases i <;> simp
  · intro hp
    have hne : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
      by_contra h; push Not at h; apply hp; ext i; fin_cases i <;> simp [h.1, h.2]
    rcases hne with hx | hy
    · exact injective_of_minor2 (fderiv ℝ crosscapMap p) 0 2
        (by rw [crosscapMap_fderiv, crosscapMap_fderiv]; simpa using hx)
    · exact injective_of_minor2 (fderiv ℝ crosscapMap p) 0 1
        (by rw [crosscapMap_fderiv, crosscapMap_fderiv]; simpa using mul_ne_zero two_ne_zero hy)

private theorem crosscapNu_isGaussMap :
    IsGaussMap {p : EuclideanSpace ℝ (Fin 2) | p ≠ 0} crosscapMap crosscapNu := by
  have hx := an_coord (0 : Fin 2) {p : EuclideanSpace ℝ (Fin 2) | p ≠ 0}
  have hy := an_coord (1 : Fin 2) {p : EuclideanSpace ℝ (Fin 2) | p ≠ 0}
  have hE_an := an_add (an_add (an_pow hx 2) (an_cmul 4 (an_pow hy 4))) (an_cmul 4 (an_pow hy 2))
  have hE_pos : ∀ p ∈ {q : EuclideanSpace ℝ (Fin 2) | q ≠ 0},
      0 < p 0 ^ 2 + 4 * p 1 ^ 4 + 4 * p 1 ^ 2 := fun p hp => by
    have hne : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
      by_contra h; push Not at h; apply hp; ext i; fin_cases i <;> simp [h.1, h.2]
    rcases hne with h0 | h1
    · have : 0 < p 0 ^ 2 := sq_pos_of_ne_zero h0; positivity
    · have : 0 < p 1 ^ 2 := sq_pos_of_ne_zero h1; positivity
  have hs_an := an_sqrt hE_an hE_pos
  have hs_ne : ∀ p ∈ {q : EuclideanSpace ℝ (Fin 2) | q ≠ 0},
      √(p 0 ^ 2 + 4 * p 1 ^ 4 + 4 * p 1 ^ 2) ≠ 0 :=
    fun p hp => (Real.sqrt_pos.mpr (hE_pos p hp)).ne'
  have hν_an : AnalyticOnNhd ℝ crosscapNu {p : EuclideanSpace ℝ (Fin 2) | p ≠ 0} := by
    rw [show crosscapNu = fun p : EuclideanSpace ℝ (Fin 2) =>
        !₂[(-2 * p 1 ^ 2) / √(p 0 ^ 2 + 4 * p 1 ^ 4 + 4 * p 1 ^ 2),
           -p 0 / √(p 0 ^ 2 + 4 * p 1 ^ 4 + 4 * p 1 ^ 2),
           (2 * p 1) / √(p 0 ^ 2 + 4 * p 1 ^ 4 + 4 * p 1 ^ 2)] from funext crosscapNu_apply]
    exact an_vec3 ((an_cmul (-2) (an_pow hy 2)).div hs_an hs_ne) (hx.neg.div hs_an hs_ne)
      ((an_cmul 2 hy).div hs_an hs_ne)
  refine isGaussMap_of_deriv hν_an (fun p hp => ?_) (fun p _ i => ?_)
  · have hE := hE_pos p hp
    rw [Fin.sum_univ_three]
    simp only [crosscapNu_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      div_pow, Real.sq_sqrt hE.le]
    rw [← add_div, ← add_div, div_eq_one_iff_eq hE.ne']
    ring
  · rw [crosscapMap_fderiv, inner_eq_sum, Fin.sum_univ_three]
    fin_cases i <;> simp [crosscapNu_apply] <;> ring

/-- **Example 2(5) / Section 6.3**: On `Reg(crosscapMap) = ℝ^2 \ {(0, 0)}`, the regular locus of
`crosscapNu` is `{ (x, y) ∈ ℝ^2 | y ≠ 0 }` (dense in `Reg(crosscapMap)`, refuting the claim
`Reg(ν) = ℝ^2 \ {(0, 0)}` at `_23022026_recovery.tex:2022`). -/
theorem crosscapNu_regularSet :
    regularSet {p : EuclideanSpace ℝ (Fin 2) | p ≠ 0} crosscapNu =
      {p : EuclideanSpace ℝ (Fin 2) | p 1 ≠ 0} := by
  ext p; rw [mem_regularSet_iff]; simp only [Set.mem_ofPred_eq]
  have hν_an := crosscapNu_isGaussMap; rw [isGaussMap_iff] at hν_an
  constructor
  · rintro ⟨hp, hinj⟩ hy0
    have hp0 : p 0 ≠ 0 := fun hx0 => hp (by ext i; fin_cases i <;> simp [hx0, hy0])
    refine not_injective_of_partial_zero (fderiv ℝ crosscapNu p) 0 ?_ hinj
    have hconst : ∀ᶠ s in 𝓝 (p 0),
        crosscapNu !₂[s, 0] = !₂[0, -(p 0) / |p 0|, 0] := by
      filter_upwards [Metric.ball_mem_nhds (p 0) (half_pos (abs_pos.mpr hp0))] with s hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      have hpos : s / |s| = p 0 / |p 0| := by
        rcases lt_or_gt_of_ne hp0 with hp_neg | hp_pos
        · have hs_neg : s < 0 := by rw [abs_of_neg hp_neg] at hs; linarith
          rw [abs_of_neg hs_neg, abs_of_neg hp_neg, div_neg, div_neg,
            div_self hs_neg.ne, div_self hp_neg.ne]
        · have hs_pos : 0 < s := by rw [abs_of_pos hp_pos] at hs; linarith
          rw [abs_of_pos hs_pos, abs_of_pos hp_pos, div_self hs_pos.ne', div_self hp_pos.ne']
      ext i; fin_cases i
      · simp [crosscapNu_apply]
      · simp only [crosscapNu_apply, Matrix.cons_val_one, Matrix.cons_val_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
          Real.sqrt_sq_eq_abs, neg_div]
        dsimp; rw [hpos]
      · simp [crosscapNu_apply]
    have hpt : HasDerivAt (fun s : ℝ => !₂[s, 0])
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (p 0) := by
      have heq : (fun s : ℝ => !₂[s, 0]) =
          fun s : ℝ => s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
        ext s i; fin_cases i <;> simp
      rw [heq]; simpa using (hasDerivAt_id (p 0)).smul_const (EuclideanSpace.single (0 : Fin 2) 1)
    have hpeq : !₂[p 0, 0] = p := by ext i; fin_cases i <;> simp [hy0]
    have hν' : HasFDerivAt crosscapNu (fderiv ℝ crosscapNu p) !₂[p 0, 0] :=
      hpeq.symm ▸ (hν_an.1 p hp).differentiableAt.hasFDerivAt
    have hd : HasDerivAt (fun s : ℝ => crosscapNu !₂[s, 0])
        (fderiv ℝ crosscapNu p (EuclideanSpace.single 0 1)) (p 0) := by
      simpa [Function.comp_def] using hν'.comp_hasDerivAt (p 0) hpt
    have hc : HasDerivAt (fun s : ℝ => crosscapNu !₂[s, 0]) 0 (p 0) :=
      (hasDerivAt_const (p 0) !₂[0, -(p 0) / |p 0|, 0]).congr_of_eventuallyEq hconst
    exact hd.unique hc
  · intro hy
    have hp : p ≠ 0 := fun h0 =>
      hy (by simpa using congr_arg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) h0)
    refine ⟨hp, ?_⟩
    rw [injective_iff_map_eq_zero]; intro v hv
    have hdiff := (hν_an.1 p hp).differentiableAt
    have hd0 := coord_fderiv_eq_zero_of_fderiv_eq_zero hdiff hv 0
    have hd1 := coord_fderiv_eq_zero_of_fderiv_eq_zero hdiff hv 1
    have hd2 := coord_fderiv_eq_zero_of_fderiv_eq_zero hdiff hv 2
    have hE_pos : 0 < p 0 ^ 2 + 4 * p 1 ^ 4 + 4 * p 1 ^ 2 := by
      have : 0 < p 1 ^ 2 := sq_pos_of_ne_zero hy; positivity
    have h2_ne : crosscapNu p 2 ≠ 0 := by
      simp only [crosscapNu_apply, Matrix.cons_val]
      exact div_ne_zero (mul_ne_zero two_ne_zero hy) (Real.sqrt_pos.mpr hE_pos).ne'
    have h2_diff := coord_differentiableAt hdiff 2
    have h1_diff := coord_differentiableAt hdiff 1
    have hpx := fd_coord (0 : Fin 2) p; have hpy := fd_coord (1 : Fin 2) p
    have hr0 := hpy.neg
    have hdr0 := ratio_deriv_zero_of_fderiv_zero hr0.differentiableAt h2_diff
      (fun r => by simp [crosscapNu_apply]; ring) hd0 hd2 h2_ne
    rw [hr0.fderiv] at hdr0
    have hv1 : v 1 = 0 := by
      simp only [neg_apply, EuclideanSpace.coe_proj] at hdr0; linarith
    have hmul := fd_mul (fd_cmul 2 hpy) h1_diff.hasFDerivAt
    have heq_mul : (fun r : EuclideanSpace ℝ (Fin 2) => 2 * r 1 * crosscapNu r 1) =
        fun r : EuclideanSpace ℝ (Fin 2) => (-r 0) * crosscapNu r 2 := by
      ext r; simp [crosscapNu_apply]; ring
    have hrhs := fd_mul hpx.neg h2_diff.hasFDerivAt
    rw [heq_mul] at hmul
    have hval := congr_arg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v) (hmul.unique hrhs)
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, EuclideanSpace.coe_proj,
      hd1, hd2, hv1, mul_zero, zero_add] at hval
    have hzero : crosscapNu p 2 * v 0 = 0 := by linarith
    have hv0 : v 0 = 0 := (mul_eq_zero.mp hzero).resolve_left h2_ne
    ext i; fin_cases i <;> assumption

/-- **Example 2(5)**: `crosscapMap` restricted to `ℝ^2 \ {(0, 0)}` is a regular frontal. -/
theorem crosscapMap_isRegularFrontal_on_compl_zero :
    IsRegularFrontal {p : EuclideanSpace ℝ (Fin 2) | p ≠ 0} crosscapMap := by
  rw [isRegularFrontal_iff]; refine ⟨crosscapNu, ?_⟩; rw [isRegularFrontalWith_iff]
  refine ⟨crosscapMap_analytic.mono (subset_univ _), crosscapNu_isGaussMap, fun p _ => ?_⟩
  rw [crosscapNu_regularSet]; exact mem_closure_y_ne_zero p

/-- **Example 2(5)**: `crosscapMap` is a pseudo regular frontal on `ℝ^2`. -/
theorem crosscapMap_isPseudoRegularFrontal :
    IsPseudoRegularFrontal Set.univ crosscapMap := by
  rw [isPseudoRegularFrontal_iff]; refine ⟨crosscapNu, ?_⟩; rw [isPseudoRegularFrontalWith_iff]
  refine ⟨crosscapMap_analytic, fun p _ => ?_, crosscapMap_regularSet.symm ▸ crosscapNu_isGaussMap,
    fun p _ => ?_⟩
  · rw [crosscapMap_regularSet]; exact mem_closure_x_ne_zero p
  · rw [crosscapMap_regularSet, crosscapNu_regularSet]; exact mem_closure_y_ne_zero p

end Example2

end Papers.arxiv_2602_19924

end
end
