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
public import Papers.arxiv_2602_19924.Examples
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 6 Approximating Surface Families (`Examples 4–5`: Cuspidal Edge and Swallowtail)

This module formalizes Section 6 Examples 4–5 from C. Muñoz-Cabello, T. Nishimura, and
R. Oset Sinha, *Recovery problem of parametrizations from Legendre data* (`arXiv:2602.19924`):

* **Section 6.4 (Cuspidal edge)**: Approximating family `f_k(x, y) = (x, x^2/(k+1) + y^2, y^3)`
  converging pointwise to `cuspidalEdgeMap`, `Reg(f_k) = Reg(ν_k) = {y ≠ 0}`, orthonormal frame
  `{ν_k, μ₁, μ₂}`, Eq. (1) recovery `a_k ν_k + b₁ μ₁ + (b₂ / cos θ₁) μ₂ = f_k`, and erratum
  for the printed sign/factor at `_23022026_recovery.tex:2091, 2096`;
* **Section 6.5 (Swallowtail)**: Approximating family
  `f_k(x, y) = (x, xy + 2y^3, x^2/(k+1) + xy^2 + 3y^4)` converging pointwise to `swallowtailMap₆`,
  `Reg(f_k) = {x ≠ -6y^2}`, `Reg(ν_k) = Set.univ` (erratum for `_23022026_recovery.tex:2105`),
  corrected Gauss map `-2(k+1)y` (erratum for `_23022026_recovery.tex:2110`), orthonormal frame
  (with restored `, 0` third coordinate of `μ₂`), and Eq. (1) recovery on `ℝ^2 \ {(0, 0)}`.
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

private theorem injective_of_coord_ratios
    {ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 2)} (hν : DifferentiableAt ℝ ν p)
    (hkill : ∀ v : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fun q => ν q 0) p v = 0 →
      fderiv ℝ (fun q => ν q 1) p v = 0 →
      fderiv ℝ (fun q => ν q 2) p v = 0 → v 0 = 0 ∧ v 1 = 0) :
    Function.Injective (fderiv ℝ ν p) := by
  rw [injective_iff_map_eq_zero]; intro v hv
  obtain ⟨hv0, hv1⟩ := hkill v
    (coord_fderiv_eq_zero_of_fderiv_eq_zero hν hv 0)
    (coord_fderiv_eq_zero_of_fderiv_eq_zero hν hv 1)
    (coord_fderiv_eq_zero_of_fderiv_eq_zero hν hv 2)
  ext i; fin_cases i <;> assumption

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

private theorem mem_closure_y_ne_zero (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ closure {q : EuclideanSpace ℝ (Fin 2) | q 1 ≠ 0} := by
  have hline : Continuous fun t : ℝ => !₂[p 0, t] := by
    have : (fun t : ℝ => !₂[p 0, t]) =
        fun t : ℝ => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p 0, t] := rfl
    rw [this]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i => by
        fin_cases i
        · exact continuous_const
        · exact continuous_id)
  have hpeq : !₂[p 0, p 1] = p := by ext i; fin_cases i <;> rfl
  have himg := image_closure_subset_closure_image hline
    (Set.mem_image_of_mem _ (mem_closure_real_ne 0 (p 1)))
  rw [hpeq] at himg
  refine closure_mono (fun _ hx => ?_) himg
  rcases hx with ⟨t, ht, rfl⟩
  exact ht

private theorem partial0_zero_of_const_in_first_y0 {x : ℝ}
    {ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hν : DifferentiableAt ℝ ν !₂[x, 0])
    (hconst : ∀ s : ℝ, ν !₂[s, 0] = ν !₂[0, 0]) :
    fderiv ℝ ν !₂[x, 0] (EuclideanSpace.single 0 1) = 0 := by
  have hline : HasDerivAt (fun s : ℝ => !₂[s, (0 : ℝ)])
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x := by
    have heq : (fun s : ℝ => !₂[s, (0 : ℝ)]) =
        fun s : ℝ => s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext s i; fin_cases i <;> simp
    rw [heq]; simpa using (hasDerivAt_id x).smul_const (EuclideanSpace.single (0 : Fin 2) 1)
  have hd : HasDerivAt (fun s : ℝ => ν !₂[s, 0])
      (fderiv ℝ ν !₂[x, 0] (EuclideanSpace.single 0 1)) x := by
    simpa [Function.comp_def] using hν.hasFDerivAt.comp_hasDerivAt x hline
  have hc : HasDerivAt (fun s : ℝ => ν !₂[s, 0]) 0 x :=
    (hasDerivAt_const x (ν !₂[0, 0])).congr_of_eventuallyEq (Eventually.of_forall hconst)
  exact hd.unique hc

private theorem orthonormal_scaled_basis3 {v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 3)}
    {sA sE : ℝ} (hsA : 0 < sA) (hsE : 0 < sE)
    (hn0 : inner ℝ v₀ v₀ = sE ^ 2)
    (hn1 : inner ℝ v₁ v₁ = sA ^ 2 * sE ^ 2)
    (hn2 : inner ℝ v₂ v₂ = sA ^ 2)
    (h01 : inner ℝ v₀ v₁ = 0) (h02 : inner ℝ v₀ v₂ = 0) (h12 : inner ℝ v₁ v₂ = 0) :
    Orthonormal ℝ ![(1 / sE) • v₀, (1 / (sA * sE)) • v₁, (1 / sA) • v₂] := by
  have h10 : inner ℝ v₁ v₀ = 0 := by rw [real_inner_comm, h01]
  have h20 : inner ℝ v₂ v₀ = 0 := by rw [real_inner_comm, h02]
  have h21 : inner ℝ v₂ v₁ = 0 := by rw [real_inner_comm, h12]
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp <;>
    rw [real_inner_smul_left, real_inner_smul_right]
  all_goals first
    | (rw [hn0]; field_simp)
    | (rw [hn1]; field_simp)
    | (rw [hn2]; field_simp)
    | (rw [h01]; simp) | (rw [h02]; simp) | (rw [h10]; simp)
    | (rw [h12]; simp) | (rw [h20]; simp) | (rw [h21]; simp)

end Helpers

/-! ## Section 6.4: Cuspidal Edge Approximating Sequence -/

section Sec6_CuspidalEdge

/-- Approximating regular frontals `f_k(x, y) = (x, x^2 / (k + 1) + y^2, y^3)` for the cuspidal
edge (`_23022026_recovery.tex:2059`, with positive integer `m = k + 1`). -/
def cuspidalEdgeApprox (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 0 ^ 2 / ((k : ℝ) + 1) + p 1 ^ 2, p 1 ^ 3]

/-- Evaluation of `cuspidalEdgeApprox`. -/
@[simp]
theorem cuspidalEdgeApprox_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    cuspidalEdgeApprox k p = !₂[p 0, p 0 ^ 2 / ((k : ℝ) + 1) + p 1 ^ 2, p 1 ^ 3] := by rfl

/-- Gauss map `ν_k(x, y) = (6xy, -3my, 2m) / √(9 m^2 y^2 + 4 m^2 + 36 x^2 y^2)` of
`cuspidalEdgeApprox k` (`_23022026_recovery.tex:2065`, `m = k + 1`). -/
def cuspidalEdgeApproxNu (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  let m := (k : ℝ) + 1
  let s := √(9 * m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 + 36 * p 0 ^ 2 * p 1 ^ 2)
  !₂[(6 * p 0 * p 1) / s, (-3 * m * p 1) / s, (2 * m) / s]

/-- Evaluation of `cuspidalEdgeApproxNu`. -/
@[simp]
theorem cuspidalEdgeApproxNu_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    cuspidalEdgeApproxNu k p =
      let m := (k : ℝ) + 1
      let s := √(9 * m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 + 36 * p 0 ^ 2 * p 1 ^ 2)
      !₂[(6 * p 0 * p 1) / s, (-3 * m * p 1) / s, (2 * m) / s] := by rfl

/-- Height function `a_k(x, y) = y (3 x^2 - m y^2) / √E` (`_23022026_recovery.tex:2065`). -/
def cuspidalEdgeApproxHeight (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let m := (k : ℝ) + 1
  (p 1 * (3 * p 0 ^ 2 - m * p 1 ^ 2)) /
    √(9 * m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 + 36 * p 0 ^ 2 * p 1 ^ 2)

/-- Evaluation of `cuspidalEdgeApproxHeight`. -/
@[simp]
theorem cuspidalEdgeApproxHeight_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    cuspidalEdgeApproxHeight k p =
      let m := (k : ℝ) + 1
      (p 1 * (3 * p 0 ^ 2 - m * p 1 ^ 2)) /
        √(9 * m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 + 36 * p 0 ^ 2 * p 1 ^ 2) := by rfl

/-- Corrected first orthonormal tangent vector `μ₁` (`+` sign; `_23022026_recovery.tex:2091`
prints `-`). -/
def cuspidalEdgeApproxMu1 (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  let m := (k : ℝ) + 1
  let s := √(m ^ 2 + 4 * p 0 ^ 2) *
    √(9 * m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 + 36 * p 0 ^ 2 * p 1 ^ 2)
  !₂[(-4 * m * p 0) / s, (2 * m ^ 2) / s, (3 * p 1 * (m ^ 2 + 4 * p 0 ^ 2)) / s]

/-- Evaluation of `cuspidalEdgeApproxMu1`. -/
@[simp]
theorem cuspidalEdgeApproxMu1_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    cuspidalEdgeApproxMu1 k p =
      let m := (k : ℝ) + 1
      let s := √(m ^ 2 + 4 * p 0 ^ 2) *
        √(9 * m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 + 36 * p 0 ^ 2 * p 1 ^ 2)
      !₂[(-4 * m * p 0) / s, (2 * m ^ 2) / s, (3 * p 1 * (m ^ 2 + 4 * p 0 ^ 2)) / s] := by rfl

/-- Literal printed `μ₁` at `_23022026_recovery.tex:2091` with the spurious `-` sign. -/
def cuspidalEdgeApproxMu1Printed (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  -cuspidalEdgeApproxMu1 k p

/-- Second orthonormal tangent vector `μ₂` (`_23022026_recovery.tex:2093`). -/
def cuspidalEdgeApproxMu2 (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  let m := (k : ℝ) + 1
  let s := √(m ^ 2 + 4 * p 0 ^ 2)
  !₂[m / s, (2 * p 0) / s, 0]

/-- Evaluation of `cuspidalEdgeApproxMu2`. -/
@[simp]
theorem cuspidalEdgeApproxMu2_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    cuspidalEdgeApproxMu2 k p =
      let m := (k : ℝ) + 1
      let s := √(m ^ 2 + 4 * p 0 ^ 2)
      !₂[m / s, (2 * p 0) / s, 0] := by rfl

/-- `cos θ₁` for `cuspidalEdgeApproxNu` (`_23022026_recovery.tex:2069`). -/
def cuspidalEdgeApproxCosTheta1 (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let m := (k : ℝ) + 1
  (3 * p 1 * √(m ^ 2 + 4 * p 0 ^ 2)) /
    √(9 * m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 + 36 * p 0 ^ 2 * p 1 ^ 2)

/-- Evaluation of `cuspidalEdgeApproxCosTheta1`. -/
@[simp]
theorem cuspidalEdgeApproxCosTheta1_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    cuspidalEdgeApproxCosTheta1 k p =
      let m := (k : ℝ) + 1
      (3 * p 1 * √(m ^ 2 + 4 * p 0 ^ 2)) /
        √(9 * m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 + 36 * p 0 ^ 2 * p 1 ^ 2) := by rfl

/-- Coefficient `b₁` (`_23022026_recovery.tex:2087`). -/
def cuspidalEdgeApproxB1 (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let m := (k : ℝ) + 1
  (3 * m ^ 2 * p 1 ^ 4 + 2 * m ^ 2 * p 1 ^ 2 - 2 * m * p 0 ^ 2 + 12 * p 0 ^ 2 * p 1 ^ 4) /
    (√(m ^ 2 + 4 * p 0 ^ 2) * √(9 * m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 + 36 * p 0 ^ 2 * p 1 ^ 2))

/-- Evaluation of `cuspidalEdgeApproxB1`. -/
@[simp]
theorem cuspidalEdgeApproxB1_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    cuspidalEdgeApproxB1 k p =
      let m := (k : ℝ) + 1
      (3 * m ^ 2 * p 1 ^ 4 + 2 * m ^ 2 * p 1 ^ 2 - 2 * m * p 0 ^ 2 + 12 * p 0 ^ 2 * p 1 ^ 4) /
        (√(m ^ 2 + 4 * p 0 ^ 2) *
          √(9 * m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 + 36 * p 0 ^ 2 * p 1 ^ 2)) := by rfl

/-- Coefficient `b₂` (`_23022026_recovery.tex:2087`). -/
def cuspidalEdgeApproxB2 (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let m := (k : ℝ) + 1
  (3 * p 0 * p 1 * (m ^ 2 + 2 * m * p 1 ^ 2 + 2 * p 0 ^ 2)) /
    (m * √(9 * m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 + 36 * p 0 ^ 2 * p 1 ^ 2))

/-- Evaluation of `cuspidalEdgeApproxB2`. -/
@[simp]
theorem cuspidalEdgeApproxB2_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    cuspidalEdgeApproxB2 k p =
      let m := (k : ℝ) + 1
      (3 * p 0 * p 1 * (m ^ 2 + 2 * m * p 1 ^ 2 + 2 * p 0 ^ 2)) /
        (m * √(9 * m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 + 36 * p 0 ^ 2 * p 1 ^ 2)) := by rfl

/-- **Section 6.4**: `cuspidalEdgeApprox k` converges pointwise to `cuspidalEdgeMap`. -/
theorem cuspidalEdgeApprox_tendsto (p : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun k : ℕ => cuspidalEdgeApprox k p) atTop (𝓝 (cuspidalEdgeMap p)) := by
  have hfn : Tendsto (fun k : ℕ => ![p 0, p 0 ^ 2 / ((k : ℝ) + 1) + p 1 ^ 2, p 1 ^ 3])
      atTop (𝓝 ![p 0, p 1 ^ 2, p 1 ^ 3]) := by
    rw [tendsto_pi_nhds]
    intro i; fin_cases i
    · exact tendsto_const_nhds
    · have hdiv : Tendsto (fun k : ℕ => p 0 ^ 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [div_eq_mul_inv] using hdiv.add tendsto_const_nhds
    · exact tendsto_const_nhds
  have hcomp := (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.continuousAt.tendsto.comp hfn
  have hfun : (fun k : ℕ => cuspidalEdgeApprox k p) =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ fun k : ℕ =>
        ![p 0, p 0 ^ 2 / ((k : ℝ) + 1) + p 1 ^ 2, p 1 ^ 3] := rfl
  rw [hfun, cuspidalEdgeMap_apply]
  exact hcomp

private theorem cuspidalEdgeApprox_analytic (k : ℕ) :
    AnalyticOnNhd ℝ (cuspidalEdgeApprox k) Set.univ := by
  have hx := an_coord (0 : Fin 2) Set.univ; have hy := an_coord (1 : Fin 2) Set.univ
  rw [show cuspidalEdgeApprox k = fun p : EuclideanSpace ℝ (Fin 2) =>
      !₂[p 0, p 0 ^ 2 / ((k : ℝ) + 1) + p 1 ^ 2, p 1 ^ 3] from
    funext (cuspidalEdgeApprox_apply k)]
  exact an_vec3 hx (an_add ((an_pow hx 2).div analyticOnNhd_const fun _ _ => by positivity)
    (an_pow hy 2)) (an_pow hy 3)

private theorem cuspidalEdgeApprox_fderiv (k : ℕ) (p v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (cuspidalEdgeApprox k) p v =
      !₂[v 0, (2 * p 0 / ((k : ℝ) + 1)) * v 0 + 2 * p 1 * v 1, 3 * p 1 ^ 2 * v 1] := by
  have hx := fd_coord (0 : Fin 2) p; have hy := fd_coord (1 : Fin 2) p
  have h1 := fd_add (fd_cmul (1 / ((k : ℝ) + 1)) (fd_pow hx 2)) (fd_pow hy 2)
  have heq : cuspidalEdgeApprox k = fun q : EuclideanSpace ℝ (Fin 2) =>
      !₂[q 0, 1 / ((k : ℝ) + 1) * q 0 ^ 2 + q 1 ^ 2, q 1 ^ 3] := by
    ext q i; fin_cases i <;> simp [cuspidalEdgeApprox_apply, div_eq_inv_mul, mul_comm]
  rw [heq, fderiv_vec3_apply hx h1 (fd_pow hy 3)]
  ext j; fin_cases j
  · simp
  · simp; ring
  · simp

/-- **Section 6.4**: `cuspidalEdgeApproxNu k` is a Gauss map of `cuspidalEdgeApprox k`. -/
theorem cuspidalEdgeApproxNu_isGaussMap (k : ℕ) :
    IsGaussMap Set.univ (cuspidalEdgeApprox k) (cuspidalEdgeApproxNu k) := by
  set m : ℝ := (k : ℝ) + 1
  have hx := an_coord (0 : Fin 2) Set.univ; have hy := an_coord (1 : Fin 2) Set.univ
  have hE_an := an_add (an_add (an_cmul (9 * m ^ 2) (an_pow hy 2))
    (analyticOnNhd_const (v := 4 * m ^ 2))) (an_mul (an_cmul 36 (an_pow hx 2)) (an_pow hy 2))
  have hE_pos : ∀ p : EuclideanSpace ℝ (Fin 2),
      0 < 9 * m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 + 36 * p 0 ^ 2 * p 1 ^ 2 := fun p => by positivity
  have hs_an := an_sqrt hE_an fun p _ => hE_pos p
  have hs_ne : ∀ p ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      √(9 * m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 + 36 * p 0 ^ 2 * p 1 ^ 2) ≠ 0 :=
    fun p _ => (Real.sqrt_pos.mpr (hE_pos p)).ne'
  have hν_an : AnalyticOnNhd ℝ (cuspidalEdgeApproxNu k) Set.univ := by
    rw [show cuspidalEdgeApproxNu k = fun p : EuclideanSpace ℝ (Fin 2) =>
        !₂[(6 * p 0 * p 1) / √(9 * m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 + 36 * p 0 ^ 2 * p 1 ^ 2),
           (-3 * m * p 1) / √(9 * m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 + 36 * p 0 ^ 2 * p 1 ^ 2),
           (2 * m) / √(9 * m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 + 36 * p 0 ^ 2 * p 1 ^ 2)] from
      funext (cuspidalEdgeApproxNu_apply k)]
    exact an_vec3 ((an_mul (an_cmul 6 hx) hy).div hs_an hs_ne)
      ((an_cmul (-3 * m) hy).div hs_an hs_ne) (analyticOnNhd_const.div hs_an hs_ne)
  refine isGaussMap_of_deriv hν_an (fun p _ => ?_) (fun p _ i => ?_)
  · rw [Fin.sum_univ_three]
    have hsq : √(9 * m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 + 36 * p 0 ^ 2 * p 1 ^ 2) ^ 2 =
        9 * m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 + 36 * p 0 ^ 2 * p 1 ^ 2 := Real.sq_sqrt (hE_pos p).le
    dsimp [m] at hsq
    simp only [cuspidalEdgeApproxNu_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, div_pow]
    rw [hsq]
    field_simp; ring
  · rw [cuspidalEdgeApprox_fderiv, inner_eq_sum, Fin.sum_univ_three]
    have hm0 : (k : ℝ) + 1 ≠ 0 := by positivity
    fin_cases i
    · simp [cuspidalEdgeApproxNu_apply]; field_simp [hm0]; ring
    · simp [cuspidalEdgeApproxNu_apply]; ring

/-- **Section 6.4**: `heightFunction (cuspidalEdgeApprox k) (cuspidalEdgeApproxNu k) =
cuspidalEdgeApproxHeight k`. -/
theorem cuspidalEdgeApproxHeight_eq (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    heightFunction (cuspidalEdgeApprox k) (cuspidalEdgeApproxNu k) p =
      cuspidalEdgeApproxHeight k p := by
  set m : ℝ := (k : ℝ) + 1
  have hm : m ≠ 0 := by positivity
  rw [heightFunction_apply, inner_eq_sum, Fin.sum_univ_three]
  simp only [cuspidalEdgeApprox_apply, cuspidalEdgeApproxNu_apply,
    cuspidalEdgeApproxHeight_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  change _ = _
  dsimp [m] at hm ⊢
  field_simp [hm]
  ring

/-- **Section 6.4**: `Reg(cuspidalEdgeApprox k) = { (x, y) | y ≠ 0 }`
(`_23022026_recovery.tex:2060`). -/
theorem cuspidalEdgeApprox_regularSet (k : ℕ) :
    regularSet Set.univ (cuspidalEdgeApprox k) = {p : EuclideanSpace ℝ (Fin 2) | p 1 ≠ 0} := by
  ext p; rw [mem_regularSet_iff]; simp only [mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · intro hinj hy0
    refine not_injective_of_partial_zero (fderiv ℝ (cuspidalEdgeApprox k) p) 1 ?_ hinj
    rw [cuspidalEdgeApprox_fderiv]; ext j; fin_cases j <;> simp [hy0]
  · intro hy
    refine injective_of_minor2 (fderiv ℝ (cuspidalEdgeApprox k) p) 0 2 ?_
    rw [cuspidalEdgeApprox_fderiv, cuspidalEdgeApprox_fderiv]
    simpa using mul_ne_zero three_ne_zero (pow_ne_zero 2 hy)

/-- **Section 6.4**: `Reg(cuspidalEdgeApproxNu k) = { (x, y) | y ≠ 0 }`
(`_23022026_recovery.tex:2060`). -/
theorem cuspidalEdgeApproxNu_regularSet (k : ℕ) :
    regularSet Set.univ (cuspidalEdgeApproxNu k) = {p : EuclideanSpace ℝ (Fin 2) | p 1 ≠ 0} := by
  set m : ℝ := (k : ℝ) + 1
  have hm : m ≠ 0 := by positivity
  have hν_an := cuspidalEdgeApproxNu_isGaussMap k; rw [isGaussMap_iff] at hν_an
  ext p; rw [mem_regularSet_iff]; simp only [mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · intro hinj hy0
    have hpeq : !₂[p 0, 0] = p := by ext i; fin_cases i <;> simp [hy0]
    have hconst : ∀ s : ℝ, cuspidalEdgeApproxNu k !₂[s, 0] =
        cuspidalEdgeApproxNu k !₂[0, 0] := fun s => by
      ext i; fin_cases i <;> simp [cuspidalEdgeApproxNu_apply]
    refine not_injective_of_partial_zero (fderiv ℝ (cuspidalEdgeApproxNu k) p) 0 ?_ hinj
    rw [← hpeq]
    exact partial0_zero_of_const_in_first_y0
      (hpeq ▸ (hν_an.1 p trivial).differentiableAt) hconst
  · intro hq
    have hdiff := (hν_an.1 p trivial).differentiableAt
    refine injective_of_coord_ratios hdiff fun v hd0 hd1 hd2 => ?_
    have h2_ne : cuspidalEdgeApproxNu k p 2 ≠ 0 := by
      simp only [cuspidalEdgeApproxNu_apply, Matrix.cons_val]
      exact div_ne_zero (mul_ne_zero two_ne_zero hm) (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2_diff := coord_differentiableAt hdiff 2
    have hpx := fd_coord (0 : Fin 2) p; have hpy := fd_coord (1 : Fin 2) p
    have hm0 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hr1 := fd_cmul (-(3 / 2 : ℝ)) hpy
    have hdr1 := ratio_deriv_zero_of_fderiv_zero hr1.differentiableAt h2_diff
      (fun r => by simp [cuspidalEdgeApproxNu_apply]; field_simp [hm0]) hd1 hd2 h2_ne
    rw [hr1.fderiv] at hdr1
    have hv1 : v 1 = 0 := by
      simp only [smul_apply, smul_eq_mul, EuclideanSpace.coe_proj] at hdr1; linarith
    have hr0 := fd_cmul (3 / m) (fd_mul hpx hpy)
    have hdr0 := ratio_deriv_zero_of_fderiv_zero hr0.differentiableAt h2_diff
      (fun r => by simp [cuspidalEdgeApproxNu_apply]; dsimp [m]; field_simp [hm0]; ring)
      hd0 hd2 h2_ne
    rw [hr0.fderiv] at hdr0
    have hv0 : v 0 = 0 := by
      simp only [smul_apply, add_apply, smul_eq_mul, EuclideanSpace.coe_proj, hv1, mul_zero,
        zero_add] at hdr0
      have hzero : p 1 * v 0 = 0 := by
        have h3m : (3 / m) * (p 1 * v 0) = 0 := by linarith
        exact (mul_eq_zero.mp h3m).resolve_left (div_ne_zero three_ne_zero hm)
      exact (mul_eq_zero.mp hzero).resolve_left hq
    exact ⟨hv0, hv1⟩

/-- **Section 6.4**: `cuspidalEdgeApprox k` is a regular frontal on `ℝ^2`
(`_23022026_recovery.tex:2060`). -/
theorem cuspidalEdgeApprox_isRegularFrontal (k : ℕ) :
    IsRegularFrontal Set.univ (cuspidalEdgeApprox k) := by
  rw [isRegularFrontal_iff]; refine ⟨cuspidalEdgeApproxNu k, ?_⟩
  rw [isRegularFrontalWith_iff]
  refine ⟨cuspidalEdgeApprox_analytic k, cuspidalEdgeApproxNu_isGaussMap k, fun p _ => ?_⟩
  rw [cuspidalEdgeApproxNu_regularSet k]
  exact mem_closure_y_ne_zero p

/-- **Section 6.4**: `{ν_k, μ₁, μ₂}` is an orthonormal basis on all of `ℝ^2`. -/
theorem cuspidalEdgeApprox_orthonormal (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    Orthonormal ℝ ![cuspidalEdgeApproxNu k p, cuspidalEdgeApproxMu1 k p,
      cuspidalEdgeApproxMu2 k p] := by
  set m : ℝ := (k : ℝ) + 1
  set C := m ^ 2 + 4 * p 0 ^ 2
  set E := 9 * m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 + 36 * p 0 ^ 2 * p 1 ^ 2
  have hC : 0 < C := by positivity
  have hE : 0 < E := by positivity
  set v₀ : EuclideanSpace ℝ (Fin 3) := !₂[6 * p 0 * p 1, -3 * m * p 1, 2 * m]
  set v₁ : EuclideanSpace ℝ (Fin 3) := !₂[-4 * m * p 0, 2 * m ^ 2, 3 * p 1 * C]
  set v₂ : EuclideanSpace ℝ (Fin 3) := !₂[m, 2 * p 0, 0]
  have horth := orthonormal_scaled_basis3 (v₀ := v₀) (v₁ := v₁) (v₂ := v₂)
    (Real.sqrt_pos.mpr hC) (Real.sqrt_pos.mpr hE)
    (by rw [inner_eq_sum, Fin.sum_univ_three, Real.sq_sqrt hE.le]; simp [v₀, E]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_three, Real.sq_sqrt hC.le, Real.sq_sqrt hE.le]
        simp [v₁, C, E]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_three, Real.sq_sqrt hC.le]; simp [v₂, C]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_three]; simp [v₀, v₁, C]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_three]; simp [v₀, v₂]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_three]; simp [v₁, v₂]; ring)
  have heq : ![cuspidalEdgeApproxNu k p, cuspidalEdgeApproxMu1 k p, cuspidalEdgeApproxMu2 k p] =
      ![(1 / √E) • v₀, (1 / (√C * √E)) • v₁, (1 / √C) • v₂] := by
    ext i k'
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by fin_cases k' <;> simp : k' = 0 ∨ k' = 1 ∨ k' = 2) with rfl | rfl | rfl
    · simp [cuspidalEdgeApproxNu_apply, v₀]; dsimp [m, E]; ring
    · simp [cuspidalEdgeApproxNu_apply, v₀]; dsimp [m, E]; ring
    · simp [cuspidalEdgeApproxNu_apply, v₀]; dsimp [m, E]; ring
    · simp [cuspidalEdgeApproxMu1_apply, v₁]; dsimp [m, C, E]; ring
    · simp [cuspidalEdgeApproxMu1_apply, v₁]; dsimp [m, C, E]; ring
    · simp [cuspidalEdgeApproxMu1_apply, v₁]; dsimp [m, C, E]; ring
    · simp [cuspidalEdgeApproxMu2_apply, v₂]; dsimp [m, C]; ring
    · simp [cuspidalEdgeApproxMu2_apply, v₂]; dsimp [m, C]; ring
    · simp [cuspidalEdgeApproxMu2_apply, v₂]
  rwa [heq]

/-- **Section 6.4 (Eq. (1) recovery)**:
`a_k ν_k + b₁ μ₁ + (b₂ / cos θ₁) μ₂ = f_k` on `{y ≠ 0}`. -/
theorem cuspidalEdgeApprox_recovery_eq1 (k : ℕ) {p : EuclideanSpace ℝ (Fin 2)} (hp : p 1 ≠ 0) :
    cuspidalEdgeApproxHeight k p • cuspidalEdgeApproxNu k p +
      cuspidalEdgeApproxB1 k p • cuspidalEdgeApproxMu1 k p +
      (cuspidalEdgeApproxB2 k p / cuspidalEdgeApproxCosTheta1 k p) •
        cuspidalEdgeApproxMu2 k p =
      cuspidalEdgeApprox k p := by
  set m : ℝ := (k : ℝ) + 1
  set C := m ^ 2 + 4 * p 0 ^ 2
  set E := 9 * m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 + 36 * p 0 ^ 2 * p 1 ^ 2
  have hm : m ≠ 0 := by positivity
  have hC : 0 < C := by positivity
  have hE : 0 < E := by positivity
  have hsC : √C ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
  have hsE : √E ≠ 0 := (Real.sqrt_pos.mpr hE).ne'
  dsimp [m, C, E] at hm hC hE hsC hsE
  ext j
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cuspidalEdgeApproxHeight_apply,
      cuspidalEdgeApproxNu_apply, cuspidalEdgeApproxB1_apply, cuspidalEdgeApproxMu1_apply,
      cuspidalEdgeApproxB2_apply, cuspidalEdgeApproxCosTheta1_apply, cuspidalEdgeApproxMu2_apply,
      cuspidalEdgeApprox_apply, Matrix.cons_val_zero]
    generalize h_sC : √((↑k + 1) ^ 2 + 4 * p 0 ^ 2) = sC at hsC ⊢
    generalize h_sE : √(9 * (↑k + 1) ^ 2 * p 1 ^ 2 + 4 * (↑k + 1) ^ 2 + 36 * p 0 ^ 2 * p 1 ^ 2) =
      sE at hsE ⊢
    have hsqC : sC ^ 2 = (↑k + 1) ^ 2 + 4 * p 0 ^ 2 := h_sC ▸ Real.sq_sqrt hC.le
    have hsqE : sE ^ 2 =
        9 * (↑k + 1) ^ 2 * p 1 ^ 2 + 4 * (↑k + 1) ^ 2 + 36 * p 0 ^ 2 * p 1 ^ 2 :=
      h_sE ▸ Real.sq_sqrt hE.le
    field_simp [hm, hp, hsC, hsE]; rw [hsqC, hsqE]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cuspidalEdgeApproxHeight_apply,
      cuspidalEdgeApproxNu_apply, cuspidalEdgeApproxB1_apply, cuspidalEdgeApproxMu1_apply,
      cuspidalEdgeApproxB2_apply, cuspidalEdgeApproxCosTheta1_apply, cuspidalEdgeApproxMu2_apply,
      cuspidalEdgeApprox_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    generalize h_sC : √((↑k + 1) ^ 2 + 4 * p 0 ^ 2) = sC at hsC ⊢
    generalize h_sE : √(9 * (↑k + 1) ^ 2 * p 1 ^ 2 + 4 * (↑k + 1) ^ 2 + 36 * p 0 ^ 2 * p 1 ^ 2) =
      sE at hsE ⊢
    have hsqC : sC ^ 2 = (↑k + 1) ^ 2 + 4 * p 0 ^ 2 := h_sC ▸ Real.sq_sqrt hC.le
    have hsqE : sE ^ 2 =
        9 * (↑k + 1) ^ 2 * p 1 ^ 2 + 4 * (↑k + 1) ^ 2 + 36 * p 0 ^ 2 * p 1 ^ 2 :=
      h_sE ▸ Real.sq_sqrt hE.le
    field_simp [hm, hp, hsC, hsE]; rw [hsqC, hsqE]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cuspidalEdgeApproxHeight_apply,
      cuspidalEdgeApproxNu_apply, cuspidalEdgeApproxB1_apply, cuspidalEdgeApproxMu1_apply,
      cuspidalEdgeApproxB2_apply, cuspidalEdgeApproxCosTheta1_apply, cuspidalEdgeApproxMu2_apply,
      cuspidalEdgeApprox_apply, Matrix.cons_val]
    generalize h_sC : √((↑k + 1) ^ 2 + 4 * p 0 ^ 2) = sC at hsC ⊢
    generalize h_sE : √(9 * (↑k + 1) ^ 2 * p 1 ^ 2 + 4 * (↑k + 1) ^ 2 + 36 * p 0 ^ 2 * p 1 ^ 2) =
      sE at hsE ⊢
    have hsqC : sC ^ 2 = (↑k + 1) ^ 2 + 4 * p 0 ^ 2 := h_sC ▸ Real.sq_sqrt hC.le
    have hsqE : sE ^ 2 =
        9 * (↑k + 1) ^ 2 * p 1 ^ 2 + 4 * (↑k + 1) ^ 2 + 36 * p 0 ^ 2 * p 1 ^ 2 :=
      h_sE ▸ Real.sq_sqrt hE.le
    field_simp [hm, hp, hsC, hsE]; rw [hsqC, hsqE]; ring

/-- **Section 6.4 erratum**: At `(k = 0, x = 1, y = 1)`, the literal printed formula at
`_23022026_recovery.tex:2091, 2096` fails to recover `f_0(1, 1)`. -/
theorem cuspidalEdgeApprox_erratum_printed_formula :
    let p : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    cuspidalEdgeApproxHeight 0 p • cuspidalEdgeApproxNu 0 p +
      cuspidalEdgeApproxB1 0 p • cuspidalEdgeApproxMu1Printed 0 p +
      cuspidalEdgeApproxB2 0 p • cuspidalEdgeApproxMu2 0 p ≠ cuspidalEdgeApprox 0 p := by
  intro p h
  have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cuspidalEdgeApproxHeight_apply,
    cuspidalEdgeApproxNu_apply, cuspidalEdgeApproxB1_apply, cuspidalEdgeApproxMu1Printed,
    cuspidalEdgeApproxMu1_apply, PiLp.neg_apply, cuspidalEdgeApproxB2_apply,
    cuspidalEdgeApproxMu2_apply, cuspidalEdgeApprox_apply, p, Matrix.cons_val] at h2
  norm_num at h2
  have h49 : √49 = 7 := by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h49] at h2
  have hsub : 0 ≤ 15 / (√5 * 7) * (15 / (√5 * 7)) := by positivity
  linarith

/-- Target diffeomorphism `ψ_k(X, Y, Z) = (X, Y - X^2 / (k + 1), Z)` transforming
`cuspidalEdgeApprox k` into `cuspidalEdgeMap` (`_23022026_recovery.tex:2061`). -/
def cuspidalEdgeApproxTargetMap (k : ℕ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0, q 1 - q 0 ^ 2 / (k + 1 : ℝ), q 2]

/-- Evaluation of `cuspidalEdgeApproxTargetMap`. -/
@[simp]
theorem cuspidalEdgeApproxTargetMap_apply (k : ℕ) (q : EuclideanSpace ℝ (Fin 3)) :
    cuspidalEdgeApproxTargetMap k q = !₂[q 0, q 1 - q 0 ^ 2 / (k + 1 : ℝ), q 2] := by rfl

/-- Inverse target diffeomorphism `ψ_k⁻¹(X, Y, Z) = (X, Y + X^2 / (k + 1), Z)`. -/
def cuspidalEdgeApproxTargetMapInv (k : ℕ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0, q 1 + q 0 ^ 2 / (k + 1 : ℝ), q 2]

/-- Evaluation of `cuspidalEdgeApproxTargetMapInv`. -/
@[simp]
theorem cuspidalEdgeApproxTargetMapInv_apply (k : ℕ) (q : EuclideanSpace ℝ (Fin 3)) :
    cuspidalEdgeApproxTargetMapInv k q = !₂[q 0, q 1 + q 0 ^ 2 / (k + 1 : ℝ), q 2] := by rfl

/-- **Section 6.4 (`_23022026_recovery.tex:2061`)**: For every `k : ℕ`,
`cuspidalEdgeApproxTargetMap k` is a global real-analytic diffeomorphism of `ℝ^3` transforming
`cuspidalEdgeApprox k` into `cuspidalEdgeMap`. -/
theorem cuspidalEdgeApprox_diffeo_equiv (k : ℕ) :
    AnalyticOnNhd ℝ (cuspidalEdgeApproxTargetMap k) Set.univ ∧
      AnalyticOnNhd ℝ (cuspidalEdgeApproxTargetMapInv k) Set.univ ∧
      Function.LeftInverse (cuspidalEdgeApproxTargetMapInv k) (cuspidalEdgeApproxTargetMap k) ∧
      Function.RightInverse (cuspidalEdgeApproxTargetMapInv k) (cuspidalEdgeApproxTargetMap k) ∧
      cuspidalEdgeApproxTargetMap k ∘ cuspidalEdgeApprox k = cuspidalEdgeMap := by
  have h0 := an_coord (0 : Fin 3) Set.univ
  have h1 := an_coord (1 : Fin 3) Set.univ
  have h2 := an_coord (2 : Fin 3) Set.univ
  have hq : AnalyticOnNhd ℝ
      (fun q : EuclideanSpace ℝ (Fin 3) => q 0 ^ 2 / ((k : ℝ) + 1)) Set.univ := by
    simpa only [div_eq_mul_inv, mul_comm (_ ^ 2)] using
      an_cmul ((k : ℝ) + 1)⁻¹ (an_pow h0 2)
  refine ⟨?_, ?_, fun q => ?_, fun q => ?_, ?_⟩
  · rw [show cuspidalEdgeApproxTargetMap k = fun q : EuclideanSpace ℝ (Fin 3) =>
        !₂[q 0, q 1 - q 0 ^ 2 / ((k : ℝ) + 1), q 2] from
      funext (cuspidalEdgeApproxTargetMap_apply k)]
    exact an_vec3 h0 (an_sub h1 hq) h2
  · rw [show cuspidalEdgeApproxTargetMapInv k = fun q : EuclideanSpace ℝ (Fin 3) =>
        !₂[q 0, q 1 + q 0 ^ 2 / ((k : ℝ) + 1), q 2] from
      funext (cuspidalEdgeApproxTargetMapInv_apply k)]
    exact an_vec3 h0 (an_add h1 hq) h2
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · ext p i; fin_cases i <;> simp

end Sec6_CuspidalEdge

/-! ## Section 6.5: Swallowtail Approximating Sequence -/

section Sec6_Swallowtail

/-- Approximating regular frontals `f_k(x, y) = (x, xy + 2y^3, x^2 / (k + 1) + xy^2 + 3y^4)`
for the swallowtail (`_23022026_recovery.tex:2104`, `m = k + 1`). -/
def swallowtailApprox (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 0 * p 1 + 2 * p 1 ^ 3, p 0 ^ 2 / ((k : ℝ) + 1) + p 0 * p 1 ^ 2 + 3 * p 1 ^ 4]

/-- Evaluation of `swallowtailApprox`. -/
@[simp]
theorem swallowtailApprox_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    swallowtailApprox k p =
      !₂[p 0, p 0 * p 1 + 2 * p 1 ^ 3,
        p 0 ^ 2 / ((k : ℝ) + 1) + p 0 * p 1 ^ 2 + 3 * p 1 ^ 4] := by rfl

/-- Corrected Gauss map `ν_k(x, y) = (m y^2 - 2x, -2my, m) / √E` of `swallowtailApprox k`
(`_23022026_recovery.tex:2110` prints `+2ny` in the second coordinate). -/
def swallowtailApproxNu (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  let m := (k : ℝ) + 1
  let s := √(4 * m ^ 2 * p 1 ^ 2 + m ^ 2 + (2 * p 0 - m * p 1 ^ 2) ^ 2)
  !₂[(m * p 1 ^ 2 - 2 * p 0) / s, (-2 * m * p 1) / s, m / s]

/-- Evaluation of `swallowtailApproxNu`. -/
@[simp]
theorem swallowtailApproxNu_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    swallowtailApproxNu k p =
      let m := (k : ℝ) + 1
      let s := √(4 * m ^ 2 * p 1 ^ 2 + m ^ 2 + (2 * p 0 - m * p 1 ^ 2) ^ 2)
      !₂[(m * p 1 ^ 2 - 2 * p 0) / s, (-2 * m * p 1) / s, m / s] := by rfl

/-- Literal printed normal vector at `_23022026_recovery.tex:2110` with wrong `+2ny` sign. -/
def swallowtailApproxNuPrinted (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  let m := (k : ℝ) + 1
  let s := √(4 * m ^ 2 * p 1 ^ 2 + m ^ 2 + (2 * p 0 - m * p 1 ^ 2) ^ 2)
  !₂[(m * p 1 ^ 2 - 2 * p 0) / s, (2 * m * p 1) / s, m / s]

/-- Height function `a_k(x, y) = -(m y^4 + x^2) / √E` (`_23022026_recovery.tex:2110`). -/
def swallowtailApproxHeight (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let m := (k : ℝ) + 1;
  -(m * p 1 ^ 4 + p 0 ^ 2) /
    √(m ^ 2 * p 1 ^ 4 + 4 * m ^ 2 * p 1 ^ 2 + m ^ 2 - 4 * m * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2)

/-- Evaluation of `swallowtailApproxHeight`. -/
@[simp]
theorem swallowtailApproxHeight_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    swallowtailApproxHeight k p =
      let m := (k : ℝ) + 1;
      -(m * p 1 ^ 4 + p 0 ^ 2) /
        √(m ^ 2 * p 1 ^ 4 + 4 * m ^ 2 * p 1 ^ 2 + m ^ 2 -
          4 * m * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2) := by rfl

/-- `cos θ₁` for `swallowtailApproxNu` (`_23022026_recovery.tex:2114`). -/
def swallowtailApproxCosTheta1 (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let m := (k : ℝ) + 1
  let A := m ^ 2 * p 1 ^ 4 + 4 * m ^ 2 * p 1 ^ 2 - 4 * m * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2
  √(A / (A + m ^ 2))

/-- Evaluation of `swallowtailApproxCosTheta1`. -/
@[simp]
theorem swallowtailApproxCosTheta1_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    swallowtailApproxCosTheta1 k p =
      let m := (k : ℝ) + 1
      let A := m ^ 2 * p 1 ^ 4 + 4 * m ^ 2 * p 1 ^ 2 - 4 * m * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2
      √(A / (A + m ^ 2)) := by rfl

/-- First orthonormal tangent vector `μ₁` (`_23022026_recovery.tex:2133`). -/
def swallowtailApproxMu1 (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  let m := (k : ℝ) + 1
  let A := m ^ 2 * p 1 ^ 4 + 4 * m ^ 2 * p 1 ^ 2 - 4 * m * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2
  let s := √A * √(4 * m ^ 2 * p 1 ^ 2 + m ^ 2 + (2 * p 0 - m * p 1 ^ 2) ^ 2)
  !₂[(m * (2 * p 0 - m * p 1 ^ 2)) / s, (2 * m ^ 2 * p 1) / s, A / s]

/-- Evaluation of `swallowtailApproxMu1`. -/
@[simp]
theorem swallowtailApproxMu1_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    swallowtailApproxMu1 k p =
      let m := (k : ℝ) + 1
      let A := m ^ 2 * p 1 ^ 4 + 4 * m ^ 2 * p 1 ^ 2 - 4 * m * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2
      let s := √A * √(4 * m ^ 2 * p 1 ^ 2 + m ^ 2 + (2 * p 0 - m * p 1 ^ 2) ^ 2)
      !₂[(m * (2 * p 0 - m * p 1 ^ 2)) / s, (2 * m ^ 2 * p 1) / s, A / s] := by rfl

/-- Second orthonormal tangent vector `μ₂` restoring the omitted third coordinate `, 0`
(`_23022026_recovery.tex:2135`). -/
def swallowtailApproxMu2 (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  let m := (k : ℝ) + 1
  let sA := √(m ^ 2 * p 1 ^ 4 + 4 * m ^ 2 * p 1 ^ 2 - 4 * m * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2)
  !₂[(2 * m * p 1) / sA, (m * p 1 ^ 2 - 2 * p 0) / sA, 0]

/-- Evaluation of `swallowtailApproxMu2`. -/
@[simp]
theorem swallowtailApproxMu2_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    swallowtailApproxMu2 k p =
      let m := (k : ℝ) + 1
      let sA := √(m ^ 2 * p 1 ^ 4 + 4 * m ^ 2 * p 1 ^ 2 - 4 * m * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2)
      !₂[(2 * m * p 1) / sA, (m * p 1 ^ 2 - 2 * p 0) / sA, 0] := by rfl

/-- Coefficient `b₁` (`_23022026_recovery.tex:2128`). -/
def swallowtailApproxB1 (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let m := (k : ℝ) + 1
  let x := p 0
  let y := p 1
  (m ^ 3 * y ^ 2 * (x * y ^ 4 + 4 * x * y ^ 2 + x + 3 * y ^ 6 + 12 * y ^ 4 + 4 * y ^ 2) +
    m ^ 2 * x * (x * (-3 * y ^ 4 + 4 * y ^ 2 + 2) - 12 * y ^ 6) +
    12 * m * x ^ 2 * y ^ 4 + 4 * x ^ 4) /
    (m * √(m ^ 2 * y ^ 2 * (y ^ 2 + 4) - 4 * m * x * y ^ 2 + 4 * x ^ 2) *
      √(m ^ 2 * (y ^ 4 + 4 * y ^ 2 + 1) - 4 * m * x * y ^ 2 + 4 * x ^ 2))

/-- Evaluation of `swallowtailApproxB1`. -/
@[simp]
theorem swallowtailApproxB1_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    swallowtailApproxB1 k p =
      let m := (k : ℝ) + 1
      let x := p 0
      let y := p 1
      (m ^ 3 * y ^ 2 * (x * y ^ 4 + 4 * x * y ^ 2 + x + 3 * y ^ 6 + 12 * y ^ 4 + 4 * y ^ 2) +
        m ^ 2 * x * (x * (-3 * y ^ 4 + 4 * y ^ 2 + 2) - 12 * y ^ 6) +
        12 * m * x ^ 2 * y ^ 4 + 4 * x ^ 4) /
        (m * √(m ^ 2 * y ^ 2 * (y ^ 2 + 4) - 4 * m * x * y ^ 2 + 4 * x ^ 2) *
          √(m ^ 2 * (y ^ 4 + 4 * y ^ 2 + 1) - 4 * m * x * y ^ 2 + 4 * x ^ 2)) := by rfl

/-- Coefficient `b₂` (`_23022026_recovery.tex:2129`). -/
def swallowtailApproxB2 (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let m := (k : ℝ) + 1
  let x := p 0
  let y := p 1
  (y * (m * x * y ^ 2 + 2 * m * x + 2 * m * y ^ 4 - 2 * x ^ 2 - 4 * x * y ^ 2)) /
    √(m ^ 2 * y ^ 4 + 4 * m ^ 2 * y ^ 2 + m ^ 2 - 4 * m * x * y ^ 2 + 4 * x ^ 2)

/-- Evaluation of `swallowtailApproxB2`. -/
@[simp]
theorem swallowtailApproxB2_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    swallowtailApproxB2 k p =
      let m := (k : ℝ) + 1
      let x := p 0
      let y := p 1
      (y * (m * x * y ^ 2 + 2 * m * x + 2 * m * y ^ 4 - 2 * x ^ 2 - 4 * x * y ^ 2)) /
        √(m ^ 2 * y ^ 4 + 4 * m ^ 2 * y ^ 2 + m ^ 2 -
          4 * m * x * y ^ 2 + 4 * x ^ 2) := by rfl

/-- **Section 6.5**: `swallowtailApprox k` converges pointwise to `swallowtailMap₆`. -/
theorem swallowtailApprox_tendsto (p : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun k : ℕ => swallowtailApprox k p) atTop (𝓝 (swallowtailMap₆ p)) := by
  have hfn : Tendsto (fun k : ℕ =>
      ![p 0, p 0 * p 1 + 2 * p 1 ^ 3,
        p 0 ^ 2 / ((k : ℝ) + 1) + p 0 * p 1 ^ 2 + 3 * p 1 ^ 4])
      atTop (𝓝 ![p 0, 2 * p 1 ^ 3 + p 0 * p 1, 3 * p 1 ^ 4 + p 0 * p 1 ^ 2]) := by
    rw [tendsto_pi_nhds]
    intro i; fin_cases i
    · exact tendsto_const_nhds
    · simp [add_comm]
    · have hdiv : Tendsto (fun k : ℕ => p 0 ^ 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hsum := (hdiv.add (tendsto_const_nhds (x := p 0 * p 1 ^ 2))).add
        (tendsto_const_nhds (x := 3 * p 1 ^ 4))
      simpa [div_eq_mul_inv, add_comm, add_left_comm, add_assoc] using hsum
  have hcomp := (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.continuousAt.tendsto.comp hfn
  have hfun : (fun k : ℕ => swallowtailApprox k p) =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ fun k : ℕ =>
        ![p 0, p 0 * p 1 + 2 * p 1 ^ 3,
          p 0 ^ 2 / ((k : ℝ) + 1) + p 0 * p 1 ^ 2 + 3 * p 1 ^ 4] := rfl
  rw [hfun, swallowtailMap₆_apply]
  exact hcomp

private theorem swallowtailApprox_analytic (k : ℕ) :
    AnalyticOnNhd ℝ (swallowtailApprox k) Set.univ := by
  have hx := an_coord (0 : Fin 2) Set.univ; have hy := an_coord (1 : Fin 2) Set.univ
  rw [show swallowtailApprox k = fun p : EuclideanSpace ℝ (Fin 2) =>
      !₂[p 0, p 0 * p 1 + 2 * p 1 ^ 3,
        p 0 ^ 2 / ((k : ℝ) + 1) + p 0 * p 1 ^ 2 + 3 * p 1 ^ 4] from
    funext (swallowtailApprox_apply k)]
  exact an_vec3 hx (an_add (an_mul hx hy) (an_cmul 2 (an_pow hy 3)))
    (an_add (an_add ((an_pow hx 2).div analyticOnNhd_const fun _ _ => by positivity)
      (an_mul hx (an_pow hy 2))) (an_cmul 3 (an_pow hy 4)))

private theorem swallowtailApprox_fderiv (k : ℕ) (p v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (swallowtailApprox k) p v =
      !₂[v 0, p 1 * v 0 + (p 0 + 6 * p 1 ^ 2) * v 1,
        (2 * p 0 / ((k : ℝ) + 1) + p 1 ^ 2) * v 0 +
          2 * p 1 * (p 0 + 6 * p 1 ^ 2) * v 1] := by
  have hx := fd_coord (0 : Fin 2) p; have hy := fd_coord (1 : Fin 2) p
  have h1 := fd_add (fd_mul hx hy) (fd_cmul 2 (fd_pow hy 3))
  have h2 := fd_add (fd_add (fd_cmul (1 / ((k : ℝ) + 1)) (fd_pow hx 2))
    (fd_mul hx (fd_pow hy 2))) (fd_cmul 3 (fd_pow hy 4))
  have heq : swallowtailApprox k = fun q : EuclideanSpace ℝ (Fin 2) =>
      !₂[q 0, q 0 * q 1 + 2 * q 1 ^ 3,
        1 / ((k : ℝ) + 1) * q 0 ^ 2 + q 0 * q 1 ^ 2 + 3 * q 1 ^ 4] := by
    ext q i; fin_cases i <;> simp [swallowtailApprox_apply, div_eq_inv_mul, mul_comm]
  rw [heq, fderiv_vec3_apply hx h1 h2]
  ext j; fin_cases j
  · simp
  · simp; ring
  · simp; ring

/-- **Section 6.5**: `swallowtailApproxNu k` is a Gauss map of `swallowtailApprox k`. -/
theorem swallowtailApproxNu_isGaussMap (k : ℕ) :
    IsGaussMap Set.univ (swallowtailApprox k) (swallowtailApproxNu k) := by
  set m : ℝ := (k : ℝ) + 1
  have hx := an_coord (0 : Fin 2) Set.univ; have hy := an_coord (1 : Fin 2) Set.univ
  have hE_an := an_add (an_add (an_cmul (4 * m ^ 2) (an_pow hy 2))
    (analyticOnNhd_const (v := m ^ 2)))
    (an_pow (an_sub (an_cmul 2 hx) (an_cmul m (an_pow hy 2))) 2)
  have hE_pos : ∀ p : EuclideanSpace ℝ (Fin 2),
      0 < 4 * m ^ 2 * p 1 ^ 2 + m ^ 2 + (2 * p 0 - m * p 1 ^ 2) ^ 2 := fun p => by positivity
  have hs_an := an_sqrt hE_an fun p _ => hE_pos p
  have hs_ne : ∀ p ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      √(4 * m ^ 2 * p 1 ^ 2 + m ^ 2 + (2 * p 0 - m * p 1 ^ 2) ^ 2) ≠ 0 :=
    fun p _ => (Real.sqrt_pos.mpr (hE_pos p)).ne'
  have hν_an : AnalyticOnNhd ℝ (swallowtailApproxNu k) Set.univ := by
    rw [show swallowtailApproxNu k = fun p : EuclideanSpace ℝ (Fin 2) =>
        !₂[(m * p 1 ^ 2 - 2 * p 0) / √(4 * m ^ 2 * p 1 ^ 2 + m ^ 2 + (2 * p 0 - m * p 1 ^ 2) ^ 2),
           (-2 * m * p 1) / √(4 * m ^ 2 * p 1 ^ 2 + m ^ 2 + (2 * p 0 - m * p 1 ^ 2) ^ 2),
           m / √(4 * m ^ 2 * p 1 ^ 2 + m ^ 2 + (2 * p 0 - m * p 1 ^ 2) ^ 2)] from
      funext (swallowtailApproxNu_apply k)]
    exact an_vec3 ((an_sub (an_cmul m (an_pow hy 2)) (an_cmul 2 hx)).div hs_an hs_ne)
      ((an_cmul (-2 * m) hy).div hs_an hs_ne) (analyticOnNhd_const.div hs_an hs_ne)
  refine isGaussMap_of_deriv hν_an (fun p _ => ?_) (fun p _ i => ?_)
  · rw [Fin.sum_univ_three]
    have hsq : √(4 * m ^ 2 * p 1 ^ 2 + m ^ 2 + (2 * p 0 - m * p 1 ^ 2) ^ 2) ^ 2 =
        4 * m ^ 2 * p 1 ^ 2 + m ^ 2 + (2 * p 0 - m * p 1 ^ 2) ^ 2 := Real.sq_sqrt (hE_pos p).le
    dsimp [m] at hsq
    simp only [swallowtailApproxNu_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, div_pow]
    rw [hsq]
    field_simp; ring
  · rw [swallowtailApprox_fderiv, inner_eq_sum, Fin.sum_univ_three]
    have hm0 : (k : ℝ) + 1 ≠ 0 := by positivity
    fin_cases i
    · simp [swallowtailApproxNu_apply]; field_simp [hm0]; ring
    · simp [swallowtailApproxNu_apply]; ring

/-- **Section 6.5**: `heightFunction (swallowtailApprox k) (swallowtailApproxNu k) =
swallowtailApproxHeight k`. -/
theorem swallowtailApproxHeight_eq (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    heightFunction (swallowtailApprox k) (swallowtailApproxNu k) p =
      swallowtailApproxHeight k p := by
  set m : ℝ := (k : ℝ) + 1
  have hm : m ≠ 0 := by positivity
  have hE : 4 * m ^ 2 * p 1 ^ 2 + m ^ 2 + (2 * p 0 - m * p 1 ^ 2) ^ 2 =
      m ^ 2 * p 1 ^ 4 + 4 * m ^ 2 * p 1 ^ 2 + m ^ 2 - 4 * m * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2 := by
    ring
  rw [heightFunction_apply, inner_eq_sum, Fin.sum_univ_three]
  simp only [swallowtailApprox_apply, swallowtailApproxNu_apply, swallowtailApproxHeight_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  change _ = _
  dsimp [m] at hm hE ⊢
  rw [hE]
  have hs : √(m ^ 2 * p 1 ^ 4 + 4 * m ^ 2 * p 1 ^ 2 + m ^ 2 -
      4 * m * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2) ≠ 0 := by
    rw [← hE]; exact (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hm, hs]
  ring

/-- **Section 6.5**: `Reg(swallowtailApprox k) = { (x, y) | x ≠ -6 y^2 }`
(`_23022026_recovery.tex:2105`). -/
theorem swallowtailApprox_regularSet (k : ℕ) :
    regularSet Set.univ (swallowtailApprox k) =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 + 6 * p 1 ^ 2 ≠ 0} := by
  ext p; rw [mem_regularSet_iff]; simp only [mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · intro hinj h0
    refine not_injective_of_partial_zero (fderiv ℝ (swallowtailApprox k) p) 1 ?_ hinj
    rw [swallowtailApprox_fderiv]; ext j; fin_cases j <;> simp [h0]
  · intro hne
    refine injective_of_minor2 (fderiv ℝ (swallowtailApprox k) p) 0 1 ?_
    rw [swallowtailApprox_fderiv, swallowtailApprox_fderiv]
    simpa using hne

/-- **Section 6.5 (erratum for `L2105`)**: `Reg(swallowtailApproxNu k) = Set.univ` (strictly
larger than `Reg(swallowtailApprox k) = {x ≠ -6 y^2}`). -/
theorem swallowtailApproxNu_regularSet (k : ℕ) :
    regularSet Set.univ (swallowtailApproxNu k) = Set.univ := by
  set m : ℝ := (k : ℝ) + 1
  have hm : m ≠ 0 := by positivity
  have hν_an := swallowtailApproxNu_isGaussMap k; rw [isGaussMap_iff] at hν_an
  ext p; rw [mem_regularSet_iff]; simp only [mem_univ, true_and, iff_true]
  have hdiff := (hν_an.1 p trivial).differentiableAt
  refine injective_of_coord_ratios hdiff fun v hd0 hd1 hd2 => ?_
  have h2_ne : swallowtailApproxNu k p 2 ≠ 0 := by
    simp only [swallowtailApproxNu_apply, Matrix.cons_val]
    exact div_ne_zero hm (Real.sqrt_pos.mpr (by positivity)).ne'
  have h2_diff := coord_differentiableAt hdiff 2
  have hpx := fd_coord (0 : Fin 2) p; have hpy := fd_coord (1 : Fin 2) p
  have hm0 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hr1 := fd_cmul (-2 : ℝ) hpy
  have hdr1 := ratio_deriv_zero_of_fderiv_zero hr1.differentiableAt h2_diff
    (fun r => by simp [swallowtailApproxNu_apply]; field_simp [hm0]) hd1 hd2 h2_ne
  rw [hr1.fderiv] at hdr1
  have hv1 : v 1 = 0 := by
    simp only [smul_apply, smul_eq_mul, EuclideanSpace.coe_proj] at hdr1; linarith
  have hr0 := fd_add (fd_pow hpy 2) (fd_cmul (-(2 / m)) hpx)
  have hdr0 := ratio_deriv_zero_of_fderiv_zero hr0.differentiableAt h2_diff
    (fun r => by simp [swallowtailApproxNu_apply]; dsimp [m]; field_simp [hm0]; ring)
    hd0 hd2 h2_ne
  rw [hr0.fderiv] at hdr0
  have hv0 : v 0 = 0 := by
    simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, hv1, mul_zero,
      zero_add] at hdr0
    have hzero : (2 / m) * v 0 = 0 := by linarith
    exact (mul_eq_zero.mp hzero).resolve_left (div_ne_zero two_ne_zero hm)
  exact ⟨hv0, hv1⟩

/-- **Section 6.5**: `swallowtailApprox k` is a regular frontal on `ℝ^2`
(`_23022026_recovery.tex:2105`). -/
theorem swallowtailApprox_isRegularFrontal (k : ℕ) :
    IsRegularFrontal Set.univ (swallowtailApprox k) := by
  rw [isRegularFrontal_iff]; refine ⟨swallowtailApproxNu k, ?_⟩
  rw [isRegularFrontalWith_iff]
  refine ⟨swallowtailApprox_analytic k, swallowtailApproxNu_isGaussMap k, ?_⟩
  rw [swallowtailApproxNu_regularSet k, closure_univ]

/-- **Section 6.5 erratum (`Reg(ν_k) ≠ Reg(f_k)`)**: The origin `(0, 0)` belongs to
`Reg(swallowtailApproxNu k)` while `(0, 0) ∉ Reg(swallowtailApprox k)`, refuting
`_23022026_recovery.tex:2105`. -/
theorem swallowtailApprox_erratum_regNu (k : ℕ) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ regularSet Set.univ (swallowtailApproxNu k) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ regularSet Set.univ (swallowtailApprox k) := by
  rw [swallowtailApproxNu_regularSet k, swallowtailApprox_regularSet k]
  exact ⟨mem_univ _, by simp⟩

private theorem swallowtailApprox_AE_pos (k : ℕ) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    let m : ℝ := (k : ℝ) + 1
    let A := m ^ 2 * p 1 ^ 4 + 4 * m ^ 2 * p 1 ^ 2 - 4 * m * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2
    0 < A ∧ 0 < A + m ^ 2 := by
  intro m A
  have hA_eq : A = (m * p 1 ^ 2 - 2 * p 0) ^ 2 + 4 * m ^ 2 * p 1 ^ 2 := by dsimp [A]; ring
  have hA : 0 < A := by
    rw [hA_eq]
    have hne : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
      by_contra h; push Not at h; apply hp; ext i; fin_cases i <;> simp [h.1, h.2]
    rcases hne with h0 | h1
    · by_cases hy : p 1 = 0
      · have hpos : 0 < 4 * p 0 ^ 2 := by have := sq_pos_of_ne_zero h0; positivity
        calc 0 < 4 * p 0 ^ 2 := hpos
          _ = (m * p 1 ^ 2 - 2 * p 0) ^ 2 + 4 * m ^ 2 * p 1 ^ 2 := by rw [hy]; ring
      · have : 0 < p 1 ^ 2 := sq_pos_of_ne_zero hy
        positivity
    · have : 0 < p 1 ^ 2 := sq_pos_of_ne_zero h1
      positivity
  exact ⟨hA, by positivity⟩

/-- **Section 6.5**: `{ν_k, μ₁, μ₂}` is an orthonormal basis on `ℝ^2 \ {(0, 0)}`. -/
theorem swallowtailApprox_orthonormal (k : ℕ) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    Orthonormal ℝ ![swallowtailApproxNu k p, swallowtailApproxMu1 k p,
      swallowtailApproxMu2 k p] := by
  set m : ℝ := (k : ℝ) + 1
  set A := m ^ 2 * p 1 ^ 4 + 4 * m ^ 2 * p 1 ^ 2 - 4 * m * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2
  set E := A + m ^ 2
  obtain ⟨hA, hE⟩ := swallowtailApprox_AE_pos k hp
  have hE_eq : 4 * m ^ 2 * p 1 ^ 2 + m ^ 2 + (2 * p 0 - m * p 1 ^ 2) ^ 2 = E := by
    dsimp [E, A]; ring
  set v₀ : EuclideanSpace ℝ (Fin 3) := !₂[m * p 1 ^ 2 - 2 * p 0, -2 * m * p 1, m]
  set v₁ : EuclideanSpace ℝ (Fin 3) := !₂[m * (2 * p 0 - m * p 1 ^ 2), 2 * m ^ 2 * p 1, A]
  set v₂ : EuclideanSpace ℝ (Fin 3) := !₂[2 * m * p 1, m * p 1 ^ 2 - 2 * p 0, 0]
  have horth := orthonormal_scaled_basis3 (v₀ := v₀) (v₁ := v₁) (v₂ := v₂)
    (Real.sqrt_pos.mpr hA) (Real.sqrt_pos.mpr hE)
    (by rw [inner_eq_sum, Fin.sum_univ_three, Real.sq_sqrt hE.le]; simp [v₀]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_three, Real.sq_sqrt hA.le, Real.sq_sqrt hE.le]
        simp [v₁]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_three, Real.sq_sqrt hA.le]; simp [v₂]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_three]; simp [v₀, v₁]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_three]; simp [v₀, v₂]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_three]; simp [v₁, v₂]; ring)
  have hE_eq' : 4 * ((k : ℝ) + 1) ^ 2 * p 1 ^ 2 + ((k : ℝ) + 1) ^ 2 +
      (2 * p 0 - ((k : ℝ) + 1) * p 1 ^ 2) ^ 2 = E := hE_eq
  have heq : ![swallowtailApproxNu k p, swallowtailApproxMu1 k p, swallowtailApproxMu2 k p] =
      ![(1 / √E) • v₀, (1 / (√A * √E)) • v₁, (1 / √A) • v₂] := by
    ext i k'
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by fin_cases k' <;> simp : k' = 0 ∨ k' = 1 ∨ k' = 2) with rfl | rfl | rfl
    · simp [swallowtailApproxNu_apply, v₀, hE_eq']; dsimp [m, E]; ring
    · simp [swallowtailApproxNu_apply, v₀, hE_eq']; dsimp [m, E]; ring
    · simp [swallowtailApproxNu_apply, v₀, hE_eq']; dsimp [m, E]; ring
    · simp [swallowtailApproxMu1_apply, v₁, hE_eq']; dsimp [m, A, E]; ring
    · simp [swallowtailApproxMu1_apply, v₁, hE_eq']; dsimp [m, A, E]; ring
    · simp [swallowtailApproxMu1_apply, v₁, hE_eq']; dsimp [m, A, E]; ring
    · simp [swallowtailApproxMu2_apply, v₂]; dsimp [m, A]; ring
    · simp [swallowtailApproxMu2_apply, v₂]; dsimp [m, A]; ring
    · simp [swallowtailApproxMu2_apply, v₂]
  rwa [heq]

/-- **Section 6.5 (Eq. (1) recovery)**:
`a_k ν_k + b₁ μ₁ + (b₂ / cos θ₁) μ₂ = f_k` on `ℝ^2 \ {(0, 0)}`. -/
theorem swallowtailApprox_recovery_eq1 (k : ℕ) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    swallowtailApproxHeight k p • swallowtailApproxNu k p +
      swallowtailApproxB1 k p • swallowtailApproxMu1 k p +
      (swallowtailApproxB2 k p / swallowtailApproxCosTheta1 k p) •
        swallowtailApproxMu2 k p =
      swallowtailApprox k p := by
  set m : ℝ := (k : ℝ) + 1
  set A := m ^ 2 * p 1 ^ 4 + 4 * m ^ 2 * p 1 ^ 2 - 4 * m * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2
  set E := A + m ^ 2
  have hm : m ≠ 0 := by positivity
  obtain ⟨hA, hE⟩ := swallowtailApprox_AE_pos k hp
  have hsA : √A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have hsE : √E ≠ 0 := (Real.sqrt_pos.mpr hE).ne'
  have hE1 : 4 * m ^ 2 * p 1 ^ 2 + m ^ 2 + (2 * p 0 - m * p 1 ^ 2) ^ 2 = E := by
    dsimp [E, A]; ring
  have hE2 : m ^ 2 * p 1 ^ 4 + 4 * m ^ 2 * p 1 ^ 2 + m ^ 2 -
      4 * m * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2 = E := by
    dsimp [E, A]; ring
  have hE3 : m ^ 2 * (p 1 ^ 4 + 4 * p 1 ^ 2 + 1) - 4 * m * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2 = E := by
    dsimp [E, A]; ring
  have hA1 : m ^ 2 * p 1 ^ 2 * (p 1 ^ 2 + 4) - 4 * m * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2 = A := by
    dsimp [A]; ring
  have hcos : swallowtailApproxCosTheta1 k p = √A / √E := by
    rw [swallowtailApproxCosTheta1_apply]
    change √(A / E) = √A / √E
    exact Real.sqrt_div hA.le E
  dsimp [m, A, E] at hm hA hE hsA hsE hE1 hE2 hE3 hA1 hcos
  ext j
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, swallowtailApproxHeight_apply,
      swallowtailApproxNu_apply, swallowtailApproxB1_apply, swallowtailApproxMu1_apply,
      swallowtailApproxB2_apply, swallowtailApproxMu2_apply, swallowtailApprox_apply, hcos,
      Matrix.cons_val_zero]
    rw [hE1, hE2, hE3, hA1]
    generalize h_sA : √((↑k + 1) ^ 2 * p 1 ^ 4 + 4 * (↑k + 1) ^ 2 * p 1 ^ 2 -
      4 * (↑k + 1) * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2) = sA at hsA ⊢
    generalize h_sE : √((↑k + 1) ^ 2 * p 1 ^ 4 + 4 * (↑k + 1) ^ 2 * p 1 ^ 2 -
      4 * (↑k + 1) * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2 + (↑k + 1) ^ 2) = sE at hsE ⊢
    have hsqA : sA ^ 2 = (↑k + 1) ^ 2 * p 1 ^ 4 + 4 * (↑k + 1) ^ 2 * p 1 ^ 2 -
      4 * (↑k + 1) * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2 := h_sA ▸ Real.sq_sqrt hA.le
    have hsqE : sE ^ 2 = (↑k + 1) ^ 2 * p 1 ^ 4 + 4 * (↑k + 1) ^ 2 * p 1 ^ 2 -
      4 * (↑k + 1) * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2 + (↑k + 1) ^ 2 :=
      h_sE ▸ Real.sq_sqrt hE.le
    field_simp [hm, hsA, hsE]; rw [hsqA, hsqE]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, swallowtailApproxHeight_apply,
      swallowtailApproxNu_apply, swallowtailApproxB1_apply, swallowtailApproxMu1_apply,
      swallowtailApproxB2_apply, swallowtailApproxMu2_apply, swallowtailApprox_apply, hcos,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hE1, hE2, hE3, hA1]
    generalize h_sA : √((↑k + 1) ^ 2 * p 1 ^ 4 + 4 * (↑k + 1) ^ 2 * p 1 ^ 2 -
      4 * (↑k + 1) * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2) = sA at hsA ⊢
    generalize h_sE : √((↑k + 1) ^ 2 * p 1 ^ 4 + 4 * (↑k + 1) ^ 2 * p 1 ^ 2 -
      4 * (↑k + 1) * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2 + (↑k + 1) ^ 2) = sE at hsE ⊢
    have hsqA : sA ^ 2 = (↑k + 1) ^ 2 * p 1 ^ 4 + 4 * (↑k + 1) ^ 2 * p 1 ^ 2 -
      4 * (↑k + 1) * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2 := h_sA ▸ Real.sq_sqrt hA.le
    have hsqE : sE ^ 2 = (↑k + 1) ^ 2 * p 1 ^ 4 + 4 * (↑k + 1) ^ 2 * p 1 ^ 2 -
      4 * (↑k + 1) * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2 + (↑k + 1) ^ 2 :=
      h_sE ▸ Real.sq_sqrt hE.le
    field_simp [hm, hsA, hsE]; rw [hsqA, hsqE]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, swallowtailApproxHeight_apply,
      swallowtailApproxNu_apply, swallowtailApproxB1_apply, swallowtailApproxMu1_apply,
      swallowtailApproxB2_apply, swallowtailApproxMu2_apply, swallowtailApprox_apply, hcos,
      Matrix.cons_val]
    rw [hE1, hE2, hE3, hA1]
    generalize h_sA : √((↑k + 1) ^ 2 * p 1 ^ 4 + 4 * (↑k + 1) ^ 2 * p 1 ^ 2 -
      4 * (↑k + 1) * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2) = sA at hsA ⊢
    generalize h_sE : √((↑k + 1) ^ 2 * p 1 ^ 4 + 4 * (↑k + 1) ^ 2 * p 1 ^ 2 -
      4 * (↑k + 1) * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2 + (↑k + 1) ^ 2) = sE at hsE ⊢
    have hsqA : sA ^ 2 = (↑k + 1) ^ 2 * p 1 ^ 4 + 4 * (↑k + 1) ^ 2 * p 1 ^ 2 -
      4 * (↑k + 1) * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2 := h_sA ▸ Real.sq_sqrt hA.le
    have hsqE : sE ^ 2 = (↑k + 1) ^ 2 * p 1 ^ 4 + 4 * (↑k + 1) ^ 2 * p 1 ^ 2 -
      4 * (↑k + 1) * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2 + (↑k + 1) ^ 2 :=
      h_sE ▸ Real.sq_sqrt hE.le
    field_simp [hm, hsA, hsE]; rw [hsqA, hsqE]; ring

/-- **Section 6.5 erratum (printed `ν_n`)**: At `(k = 0, x = 0, y = 1)`, the literal printed
`ν_printed` with `+2ny` at `_23022026_recovery.tex:2110` is not orthogonal to
`∂f_0/∂y(0, 1) = (0, 6, 12)`. -/
theorem swallowtailApprox_erratum_printed_nu :
    let p : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    inner ℝ (fderiv ℝ (swallowtailApprox 0) p (EuclideanSpace.single 1 1))
      (swallowtailApproxNuPrinted 0 p) ≠ 0 := by
  intro p h
  rw [swallowtailApprox_fderiv, inner_eq_sum, Fin.sum_univ_three] at h
  simp only [swallowtailApproxNuPrinted, p, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, PiLp.single_apply, Fin.isValue, ↓reduceIte, mul_zero,
    zero_add, mul_one] at h
  norm_num at h
  have hpos : 0 < 6 * (2 / √6) + 12 * (√6)⁻¹ := by positivity
  linarith

/-- **Section 6.5 erratum (printed recovery formula)**: At `(k = 0, x = 1, y = 1)`, the literal
printed display `a_n ν_n + b₁ μ₁ + b₂ μ₂ = f_n` at `_23022026_recovery.tex:2138` (omitting the
`1 / cos θ₁` weight from Eq. (1)) fails to recover `f_0(1, 1)`. -/
theorem swallowtailApprox_erratum_printed_recovery :
    let p : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    swallowtailApproxHeight 0 p • swallowtailApproxNu 0 p +
      swallowtailApproxB1 0 p • swallowtailApproxMu1 0 p +
      swallowtailApproxB2 0 p • swallowtailApproxMu2 0 p ≠ swallowtailApprox 0 p := by
  intro p h
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, swallowtailApproxHeight_apply,
    swallowtailApproxNu_apply, swallowtailApproxB1_apply, swallowtailApproxMu1_apply,
    swallowtailApproxB2_apply, swallowtailApproxMu2_apply, swallowtailApprox_apply, p,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0
  norm_num at h0
  have hs5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h5_ne : (√5 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h6_ne : (√6 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h5_ne, h6_ne] at h0
  have hEq : √5 * √6 = 6 := by
    nlinarith [hs5, hs6]
  have hsq : (√5 * √6) ^ 2 = 36 := by rw [hEq]; norm_num
  rw [mul_pow, hs5, hs6] at hsq
  norm_num at hsq

/-- Target diffeomorphism `ψ_k(X, Y, Z) = (X, Y, Z - X^2 / (k + 1))` transforming
`swallowtailApprox k` into `swallowtailMap₆` (`_23022026_recovery.tex:2106`). -/
def swallowtailApproxTargetMap (k : ℕ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0, q 1, q 2 - q 0 ^ 2 / (k + 1 : ℝ)]

/-- Evaluation of `swallowtailApproxTargetMap`. -/
@[simp]
theorem swallowtailApproxTargetMap_apply (k : ℕ) (q : EuclideanSpace ℝ (Fin 3)) :
    swallowtailApproxTargetMap k q = !₂[q 0, q 1, q 2 - q 0 ^ 2 / (k + 1 : ℝ)] := by rfl

/-- Inverse target diffeomorphism `ψ_k⁻¹(X, Y, Z) = (X, Y, Z + X^2 / (k + 1))`. -/
def swallowtailApproxTargetMapInv (k : ℕ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0, q 1, q 2 + q 0 ^ 2 / (k + 1 : ℝ)]

/-- Evaluation of `swallowtailApproxTargetMapInv`. -/
@[simp]
theorem swallowtailApproxTargetMapInv_apply (k : ℕ) (q : EuclideanSpace ℝ (Fin 3)) :
    swallowtailApproxTargetMapInv k q = !₂[q 0, q 1, q 2 + q 0 ^ 2 / (k + 1 : ℝ)] := by rfl

/-- **Section 6.5 (`_23022026_recovery.tex:2106`)**: For every `k : ℕ`,
`swallowtailApproxTargetMap k` is a global real-analytic diffeomorphism of `ℝ^3` transforming
`swallowtailApprox k` into `swallowtailMap₆`. -/
theorem swallowtailApprox_diffeo_equiv (k : ℕ) :
    AnalyticOnNhd ℝ (swallowtailApproxTargetMap k) Set.univ ∧
      AnalyticOnNhd ℝ (swallowtailApproxTargetMapInv k) Set.univ ∧
      Function.LeftInverse (swallowtailApproxTargetMapInv k) (swallowtailApproxTargetMap k) ∧
      Function.RightInverse (swallowtailApproxTargetMapInv k) (swallowtailApproxTargetMap k) ∧
      swallowtailApproxTargetMap k ∘ swallowtailApprox k = swallowtailMap₆ := by
  have h0 := an_coord (0 : Fin 3) Set.univ
  have h1 := an_coord (1 : Fin 3) Set.univ
  have h2 := an_coord (2 : Fin 3) Set.univ
  have hq : AnalyticOnNhd ℝ
      (fun q : EuclideanSpace ℝ (Fin 3) => q 0 ^ 2 / ((k : ℝ) + 1)) Set.univ := by
    simpa only [div_eq_mul_inv, mul_comm (_ ^ 2)] using
      an_cmul ((k : ℝ) + 1)⁻¹ (an_pow h0 2)
  refine ⟨?_, ?_, fun q => ?_, fun q => ?_, ?_⟩
  · rw [show swallowtailApproxTargetMap k = fun q : EuclideanSpace ℝ (Fin 3) =>
        !₂[q 0, q 1, q 2 - q 0 ^ 2 / ((k : ℝ) + 1)] from
      funext (swallowtailApproxTargetMap_apply k)]
    exact an_vec3 h0 h1 (an_sub h2 hq)
  · rw [show swallowtailApproxTargetMapInv k = fun q : EuclideanSpace ℝ (Fin 3) =>
        !₂[q 0, q 1, q 2 + q 0 ^ 2 / ((k : ℝ) + 1)] from
      funext (swallowtailApproxTargetMapInv_apply k)]
    exact an_vec3 h0 h1 (an_add h2 hq)
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · ext p i; fin_cases i <;> simp <;> ring

end Sec6_Swallowtail

end Papers.arxiv_2602_19924

end
end
