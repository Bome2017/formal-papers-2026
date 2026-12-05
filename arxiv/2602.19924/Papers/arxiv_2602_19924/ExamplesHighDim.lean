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
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 6 Example 6: The $D_4^+$ Singularity in $\mathbb{R}^3 \to \mathbb{R}^4$

This module formalizes Section 6 Example 6 (`_23022026_recovery.tex:2147-2210`) from
C. Muñoz-Cabello, T. Nishimura, and R. Oset Sinha, *Recovery problem of parametrizations from
Legendre data* (`arXiv:2602.19924`):

* **The $D_4^+$ singularity** `d4PlusMap`: real-analytic frontal with Gauss map `d4PlusNu`,
  regular locus `{w^2 ≠ u v + 3 v^2}`, and proof that `d4PlusMap` is NOT a regular frontal
  (`∂ν/∂u = 0` everywhere for every Gauss map `ν`);
* **Approximating regular frontals** `d4PlusApprox k`: converging pointwise to `d4PlusMap`,
  target-diffeomorphic to `d4PlusMap` (`d4PlusApprox_diffeo_equiv`), with
  `Reg(f_k) = {w^2 ≠ u v + 3 v^2}` and `Reg(ν_k) = Set.univ` (erratum for
  `_23022026_recovery.tex:2151` at `(0, 0, 0)`);
* **Corrected spherical frame & Eq. (1) recovery**: orthonormal frame `{ν_k, μ₁, μ₂, μ₃}` on
  `{D₃ > 0}`, recovery `a_k ν_k + b₁ μ₁ + (b₂ / cos θ₁) μ₂ + (b₃ / (cos θ₁ cos θ₂)) μ₃ = f_k`,
  and errata for the printed frame signs (`_23022026_recovery.tex:2197, 2199`) and omitted
  cosine factors (`_23022026_recovery.tex:2205`).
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
  exact Finset.sum_congr rfl fun i _ => mul_comm (v i) (u i)

private theorem an_coord {n : ℕ} (i : Fin n) :
    AnalyticOnNhd ℝ (fun x : EuclideanSpace ℝ (Fin n) => x i) Set.univ := fun x _ => by
  simpa [EuclideanSpace.coe_proj] using (EuclideanSpace.proj (𝕜 := ℝ) i).analyticAt x

private theorem an_cmul {n : ℕ} (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hf : AnalyticOnNhd ℝ f s) :
    AnalyticOnNhd ℝ (fun x => c * f x) s := (analyticOnNhd_const (v := c)).mul hf

private theorem analyticAt_real_sqrt {y₀ : ℝ} (hy₀ : 0 < y₀) : AnalyticAt ℝ Real.sqrt y₀ := by
  let g : ℝ → ℝ := fun t => √y₀ * (1 + (t - y₀) / y₀) ^ (1 / 2 : ℝ)
  have hpow : AnalyticAt ℝ (fun u : ℝ => (1 + u) ^ (1 / 2 : ℝ)) 0 :=
    Real.one_add_rpow_hasFPowerSeriesAt_zero.analyticAt
  have hlin : AnalyticAt ℝ (fun t : ℝ => (t - y₀) / y₀) y₀ :=
    (analyticAt_id.sub analyticAt_const).div analyticAt_const hy₀.ne'
  have hlin0 : (y₀ - y₀) / y₀ = 0 := by simp
  have hcomp : AnalyticAt ℝ (fun t : ℝ => (1 + (t - y₀) / y₀) ^ (1 / 2 : ℝ)) y₀ :=
    AnalyticAt.comp (𝕜 := ℝ) (g := fun u : ℝ => (1 + u) ^ (1 / 2 : ℝ)) (hlin0 ▸ hpow) hlin
  have hg : AnalyticAt ℝ g y₀ := (analyticAt_const (v := √y₀)).mul hcomp
  refine hg.congr ?_
  filter_upwards [Metric.ball_mem_nhds y₀ hy₀] with t ht
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
  have htpos : 0 < t := by linarith
  have h1u : 0 ≤ 1 + (t - y₀) / y₀ := by
    rw [show 1 + (t - y₀) / y₀ = t / y₀ by field_simp; ring]; positivity
  have hsq : g t ^ 2 = t := by
    dsimp [g]; rw [mul_pow, Real.sq_sqrt hy₀.le, ← Real.rpow_natCast, ← Real.rpow_mul h1u]
    norm_num; field_simp; ring
  conv_rhs => rw [← hsq, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg h1u _))]

private theorem an_sqrt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hf : AnalyticOnNhd ℝ f s)
    (hpos : ∀ x ∈ s, 0 < f x) : AnalyticOnNhd ℝ (fun x => √(f x)) s :=
  fun x hx => AnalyticAt.comp (analyticAt_real_sqrt (hpos x hx)) (hf x hx)

private theorem an_vec4 {n : ℕ} {g₀ g₁ g₂ g₃ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₀ : AnalyticOnNhd ℝ g₀ Set.univ) (h₁ : AnalyticOnNhd ℝ g₁ Set.univ)
    (h₂ : AnalyticOnNhd ℝ g₂ Set.univ) (h₃ : AnalyticOnNhd ℝ g₃ Set.univ) :
    AnalyticOnNhd ℝ (fun x => !₂[g₀ x, g₁ x, g₂ x, g₃ x]) Set.univ := by
  have hpi : AnalyticOnNhd ℝ (fun x (j : Fin 4) => ![g₀ x, g₁ x, g₂ x, g₃ x] j) Set.univ :=
    AnalyticOnNhd.pi fun j => by fin_cases j <;> simpa using ‹_›
  exact fun x hx => AnalyticAt.comp
    ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.analyticAt _) (hpi x hx)

private theorem fd_coord {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y i) (EuclideanSpace.proj (𝕜 := ℝ) i) x := by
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

private theorem fderiv_vec4_apply {n : ℕ} {g₀ g₁ g₂ g₃ : EuclideanSpace ℝ (Fin n) → ℝ}
    {g₀' g₁' g₂' g₃' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {x v : EuclideanSpace ℝ (Fin n)}
    (h₀ : HasFDerivAt g₀ g₀' x) (h₁ : HasFDerivAt g₁ g₁' x)
    (h₂ : HasFDerivAt g₂ g₂' x) (h₃ : HasFDerivAt g₃ g₃' x) :
    fderiv ℝ (fun y => !₂[g₀ y, g₁ y, g₂ y, g₃ y]) x v = !₂[g₀' v, g₁' v, g₂' v, g₃' v] := by
  have hg : ∀ j : Fin 4, HasFDerivAt (fun y => ![g₀ y, g₁ y, g₂ y, g₃ y] j)
      (Fin.cases g₀' (Fin.cases g₁' (Fin.cases g₂' (fun _ => g₃'))) j) x :=
    fun j => by fin_cases j <;> simpa using ‹_›
  have h : HasFDerivAt (fun y => !₂[g₀ y, g₁ y, g₂ y, g₃ y])
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun j =>
          Fin.cases g₀' (Fin.cases g₁' (Fin.cases g₂' (fun _ => g₃'))) j)) x := by
    simpa [Function.comp_def] using
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp x
        (hasFDerivAt_pi.mpr hg)
  rw [h.fderiv]
  ext j; fin_cases j <;> rfl

private theorem isGaussMap_of_deriv {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hν_an : AnalyticOnNhd ℝ ν U)
    (hν_unit : ∀ x ∈ U, ∑ k : Fin (n + 1), (ν x k) ^ 2 = 1)
    (horth : ∀ x ∈ U, ∀ i : Fin n,
      inner ℝ (fderiv ℝ f x (EuclideanSpace.single i 1)) (ν x) = 0) :
    IsGaussMap U f ν := by
  rw [isGaussMap_iff]
  refine ⟨hν_an, fun x hx => ?_, fun x hx v => ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq]
    exact hν_unit x hx
  · have hv : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    rw [hv, map_sum, sum_inner]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_smul, real_inner_smul_left, horth x hx i, mul_zero]

private theorem not_injective_of_partial_zero {n m : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (i : Fin n)
    (h0 : L (EuclideanSpace.single i 1) = 0) : ¬ Function.Injective L := by
  intro hinj
  have hne : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    intro h; simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin n) => v i) h
  exact hne (hinj (h0.trans L.map_zero.symm))

private theorem ratio_deriv_zero_of_fderiv_zero {n : ℕ}
    {g r h : EuclideanSpace ℝ (Fin n) → ℝ} {p v : EuclideanSpace ℝ (Fin n)}
    (hr : DifferentiableAt ℝ r p) (hh : DifferentiableAt ℝ h p)
    (hgr : ∀ q, g q = r q * h q)
    (hdg : fderiv ℝ g p v = 0) (hdh : fderiv ℝ h p v = 0) (hp : h p ≠ 0) :
    fderiv ℝ r p v = 0 := by
  have hmul : HasFDerivAt (fun q => r q * h q)
      (r p • fderiv ℝ h p + h p • fderiv ℝ r p) p := hr.hasFDerivAt.mul hh.hasFDerivAt
  rw [show (fun q => r q * h q) = g from funext fun q => (hgr q).symm] at hmul
  have hval := congr_arg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L v) hmul.fderiv
  simp only [add_apply, smul_apply, smul_eq_mul] at hval
  rw [hdg, hdh, mul_zero, zero_add] at hval
  exact (mul_eq_zero.mp hval.symm).resolve_left hp

private theorem coord_fderiv_eq_zero {n m : ℕ}
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {p v : EuclideanSpace ℝ (Fin n)} (hν : DifferentiableAt ℝ ν p)
    (hd : fderiv ℝ ν p v = 0) (k : Fin m) :
    fderiv ℝ (fun q => ν q k) p v = 0 := by
  have hp : HasFDerivAt (fun q => ν q k)
      ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ ν p)) p := by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp p hν.hasFDerivAt
  rw [hp.fderiv]; simp [hd]

private theorem mem_closure_real_ne (a x : ℝ) : x ∈ closure {t : ℝ | t ≠ a} := by
  let sgn : ℝ := if a ≤ x then 1 else -1
  have hmem : ∀ k : ℕ, x + sgn / ((k : ℝ) + 1) ∈ {t : ℝ | t ≠ a} := fun k => by
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    dsimp [sgn]; split_ifs with h <;> [linarith; (rw [neg_div]; linarith)]
  have ht0 : Tendsto (fun k : ℕ => sgn / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact mem_closure_of_tendsto (by simpa using tendsto_const_nhds.add ht0)
    (Eventually.of_forall hmem)

private theorem continuous_vec3 {g₀ g₁ g₂ : ℝ → ℝ}
    (h₀ : Continuous g₀) (h₁ : Continuous g₁) (h₂ : Continuous g₂) :
    Continuous (fun t : ℝ => !₂[g₀ t, g₁ t, g₂ t]) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
    (continuous_pi fun i => by fin_cases i <;> assumption)

private theorem const_on_line_of_sq_const {g : ℝ → ℝ} {c : ℝ}
    (hg : Continuous g) (hc : c ≠ 0) (hsq : ∀ x : ℝ, g x ^ 2 = c ^ 2) (x : ℝ) : g x = g 0 := by
  by_contra hne
  have hx := sq_eq_sq_iff_eq_or_eq_neg.mp (hsq x)
  have h0 := sq_eq_sq_iff_eq_or_eq_neg.mp (hsq 0)
  have h0_mem : (0 : ℝ) ∈ uIcc (g 0) (g x) := by
    rcases h0 with h0 | h0 <;> rcases hx with hx | hx
    · exact absurd (hx.trans h0.symm) hne
    · rw [h0, hx, Set.mem_uIcc]; by_cases hcpos : 0 ≤ c <;>
        [exact Or.inr ⟨by linarith, hcpos⟩; exact Or.inl ⟨by linarith, by linarith⟩]
    · rw [h0, hx, Set.mem_uIcc]; by_cases hcpos : 0 ≤ c <;>
        [exact Or.inl ⟨by linarith, hcpos⟩; exact Or.inr ⟨by linarith, by linarith⟩]
    · exact absurd (hx.trans h0.symm) hne
  obtain ⟨t, _, ht⟩ := intermediate_value_uIcc hg.continuousOn h0_mem
  have h0t := hsq t; rw [ht, zero_pow two_ne_zero] at h0t
  exact hc (sq_eq_zero_iff.mp h0t.symm)

private theorem d4Plus_fderiv_injective_of_ne
    {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    {p : EuclideanSpace ℝ (Fin 3)}
    (hL0 : L (EuclideanSpace.single 0 1) 0 = 1 ∧ L (EuclideanSpace.single 0 1) 1 = 0 ∧
      L (EuclideanSpace.single 0 1) 2 = 2 * p 1)
    (hL1 : L (EuclideanSpace.single 1 1) 0 = 0 ∧ L (EuclideanSpace.single 1 1) 1 = p 2 ∧
      L (EuclideanSpace.single 1 1) 2 = 2 * p 0 + 6 * p 1)
    (hL2 : L (EuclideanSpace.single 2 1) 0 = 0 ∧ L (EuclideanSpace.single 2 1) 1 = p 1 ∧
      L (EuclideanSpace.single 2 1) 2 = 2 * p 2)
    (hne : p 2 ^ 2 ≠ p 0 * p 1 + 3 * p 1 ^ 2) : Function.Injective L := by
  rw [injective_iff_map_eq_zero]; intro v hv
  have hvexp : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) +
      v 1 • EuclideanSpace.single 1 (1 : ℝ) + v 2 • EuclideanSpace.single 2 (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  have hrow : ∀ r : Fin 4, v 0 * L (EuclideanSpace.single 0 1) r +
      v 1 * L (EuclideanSpace.single 1 1) r +
      v 2 * L (EuclideanSpace.single 2 1) r = 0 := fun r => by
    have hvr := congr_arg (fun w : EuclideanSpace ℝ (Fin 4) => w r) hv
    rw [hvexp] at hvr
    simpa [map_add, map_smul, smul_eq_mul, add_assoc] using hvr
  have h0 : v 0 = 0 := by have := hrow 0; rw [hL0.1, hL1.1, hL2.1] at this; linarith
  have h1 : p 2 * v 1 + p 1 * v 2 = 0 := by
    have := hrow 1; rw [hL0.2.1, hL1.2.1, hL2.2.1, h0] at this; linarith
  have h2 : (2 * p 0 + 6 * p 1) * v 1 + 2 * p 2 * v 2 = 0 := by
    have := hrow 2; rw [hL0.2.2, hL1.2.2, hL2.2.2, h0] at this; linarith
  have hdet : 2 * (p 2 ^ 2 - (p 0 * p 1 + 3 * p 1 ^ 2)) ≠ 0 :=
    mul_ne_zero two_ne_zero (sub_ne_zero.mpr hne)
  have hv1 : v 1 = 0 := (mul_eq_zero.mp (by
    linear_combination (2 * p 2) * h1 - p 1 * h2 :
      (2 * (p 2 ^ 2 - (p 0 * p 1 + 3 * p 1 ^ 2))) * v 1 = 0)).resolve_left hdet
  have hv2 : v 2 = 0 := (mul_eq_zero.mp (by
    linear_combination p 2 * h2 - (2 * p 0 + 6 * p 1) * h1 :
      (2 * (p 2 ^ 2 - (p 0 * p 1 + 3 * p 1 ^ 2))) * v 2 = 0)).resolve_left hdet
  ext i; fin_cases i <;> assumption

private theorem d4Plus_fderiv_not_injective_of_eq
    {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    {p : EuclideanSpace ℝ (Fin 3)}
    (hL1 : L (EuclideanSpace.single 1 1) =
      !₂[0, p 2, 2 * p 0 + 6 * p 1, 2 * p 0 * p 1 + 6 * p 1 ^ 2 + 2 * p 2 ^ 2])
    (hL2 : L (EuclideanSpace.single 2 1) = !₂[0, p 1, 2 * p 2, 4 * p 1 * p 2])
    (heq : p 2 ^ 2 = p 0 * p 1 + 3 * p 1 ^ 2) : ¬ Function.Injective L := by
  by_cases hvw : p 1 = 0 ∧ p 2 = 0
  · refine not_injective_of_partial_zero L 2 ?_
    rw [hL2]; ext j; fin_cases j <;> simp [hvw.1, hvw.2]
  · intro hinj
    let v : EuclideanSpace ℝ (Fin 3) := !₂[0, p 1, -p 2]
    have hv_ne : v ≠ 0 := fun hv0 => hvw ⟨by
      simpa [v] using congr_arg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) hv0, by
      simpa [v] using congr_arg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) hv0⟩
    have hvexp : v = p 1 • EuclideanSpace.single 1 (1 : ℝ) +
        (-p 2) • EuclideanSpace.single 2 (1 : ℝ) := by ext i; fin_cases i <;> simp [v]
    have hLv : L v = 0 := by
      rw [hvexp, map_add, map_smul, map_smul, hL1, hL2]
      ext j; fin_cases j
      · simp
      · simp; ring
      · simp; linear_combination -2 * heq
      · simp; linear_combination -2 * p 1 * heq
    exact hv_ne (hinj (hLv.trans L.map_zero.symm))

private theorem orthonormal_scaled_basis4 {v₀ v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 4)}
    {s3 s2 s1 : ℝ} (hs3 : 0 < s3) (hs2 : 0 < s2) (hs1 : 0 < s1)
    (hn0 : inner ℝ v₀ v₀ = s1 ^ 2) (hn1 : inner ℝ v₁ v₁ = s2 ^ 2 * s1 ^ 2)
    (hn2 : inner ℝ v₂ v₂ = s3 ^ 2 * s2 ^ 2) (hn3 : inner ℝ v₃ v₃ = s3 ^ 2)
    (h01 : inner ℝ v₀ v₁ = 0) (h02 : inner ℝ v₀ v₂ = 0) (h03 : inner ℝ v₀ v₃ = 0)
    (h12 : inner ℝ v₁ v₂ = 0) (h13 : inner ℝ v₁ v₃ = 0) (h23 : inner ℝ v₂ v₃ = 0) :
    Orthonormal ℝ ![(1 / s1) • v₀, (1 / (s2 * s1)) • v₁,
      (1 / (s3 * s2)) • v₂, (1 / s3) • v₃] := by
  have h10 : inner ℝ v₁ v₀ = 0 := by rw [real_inner_comm, h01]
  have h20 : inner ℝ v₂ v₀ = 0 := by rw [real_inner_comm, h02]
  have h30 : inner ℝ v₃ v₀ = 0 := by rw [real_inner_comm, h03]
  have h21 : inner ℝ v₂ v₁ = 0 := by rw [real_inner_comm, h12]
  have h31 : inner ℝ v₃ v₁ = 0 := by rw [real_inner_comm, h13]
  have h32 : inner ℝ v₃ v₂ = 0 := by rw [real_inner_comm, h23]
  rw [orthonormal_iff_ite]; intro i j
  fin_cases i <;> fin_cases j <;> dsimp <;> rw [real_inner_smul_left, real_inner_smul_right]
  all_goals first
    | (rw [hn0]; field_simp) | (rw [hn1]; field_simp)
    | (rw [hn2]; field_simp) | (rw [hn3]; field_simp)
    | (rw [h01]; simp) | (rw [h02]; simp) | (rw [h03]; simp)
    | (rw [h10]; simp) | (rw [h12]; simp) | (rw [h13]; simp)
    | (rw [h20]; simp) | (rw [h21]; simp) | (rw [h23]; simp)
    | (rw [h30]; simp) | (rw [h31]; simp) | (rw [h32]; simp)

end Helpers

/-! ## Section 6.6: The $D_4^+$ Singularity and Its Approximating Regular Frontals -/

section Sec6_D4Plus

/-- The $D_4^+$ singularity `f(u, v, w) = (u, v w, 2 u v + 3 v^2 + w^2, u v^2 + 2 v^3 + 2 v w^2)`
(`_23022026_recovery.tex:2148`). -/
def d4PlusMap (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[p 0, p 1 * p 2, 2 * p 0 * p 1 + 3 * p 1 ^ 2 + p 2 ^ 2,
    p 0 * p 1 ^ 2 + 2 * p 1 ^ 3 + 2 * p 1 * p 2 ^ 2]

/-- Evaluation of `d4PlusMap`. -/
@[simp]
theorem d4PlusMap_apply (p : EuclideanSpace ℝ (Fin 3)) :
    d4PlusMap p =
      !₂[p 0, p 1 * p 2, 2 * p 0 * p 1 + 3 * p 1 ^ 2 + p 2 ^ 2,
        p 0 * p 1 ^ 2 + 2 * p 1 ^ 3 + 2 * p 1 * p 2 ^ 2] := by rfl

/-- Gauss map `ν(u, v, w) = (v^2, -2 w, -v, 1) / √(v^4 + v^2 + 4 w^2 + 1)` of `d4PlusMap`. -/
def d4PlusNu (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  let s := √(p 1 ^ 4 + p 1 ^ 2 + 4 * p 2 ^ 2 + 1)
  !₂[p 1 ^ 2 / s, (-2 * p 2) / s, -p 1 / s, 1 / s]

/-- Evaluation of `d4PlusNu`. -/
@[simp]
theorem d4PlusNu_apply (p : EuclideanSpace ℝ (Fin 3)) :
    d4PlusNu p =
      let s := √(p 1 ^ 4 + p 1 ^ 2 + 4 * p 2 ^ 2 + 1)
      !₂[p 1 ^ 2 / s, (-2 * p 2) / s, -p 1 / s, 1 / s] := by rfl

private theorem d4PlusMap_analytic : AnalyticOnNhd ℝ d4PlusMap Set.univ := by
  have hu := an_coord (0 : Fin 3); have hv := an_coord (1 : Fin 3); have hw := an_coord (2 : Fin 3)
  rw [show d4PlusMap = fun p : EuclideanSpace ℝ (Fin 3) =>
      !₂[p 0, p 1 * p 2, 2 * p 0 * p 1 + 3 * p 1 ^ 2 + p 2 ^ 2,
        p 0 * p 1 ^ 2 + 2 * p 1 ^ 3 + 2 * p 1 * p 2 ^ 2] from funext d4PlusMap_apply]
  exact an_vec4 hu (hv.mul hw)
    (((an_cmul 2 hu).mul hv).add (an_cmul 3 (hv.pow 2)) |>.add (hw.pow 2))
    (((hu.mul (hv.pow 2)).add (an_cmul 2 (hv.pow 3))).add ((an_cmul 2 hv).mul (hw.pow 2)))

private theorem d4PlusMap_fderiv (p v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ d4PlusMap p v =
      !₂[v 0, p 2 * v 1 + p 1 * v 2,
        2 * p 1 * v 0 + (2 * p 0 + 6 * p 1) * v 1 + 2 * p 2 * v 2,
        p 1 ^ 2 * v 0 + (2 * p 0 * p 1 + 6 * p 1 ^ 2 + 2 * p 2 ^ 2) * v 1 +
          4 * p 1 * p 2 * v 2] := by
  have hu := fd_coord (0 : Fin 3) p
  have hv := fd_coord (1 : Fin 3) p
  have hw := fd_coord (2 : Fin 3) p
  rw [show d4PlusMap = fun q : EuclideanSpace ℝ (Fin 3) =>
      !₂[q 0, q 1 * q 2, 2 * q 0 * q 1 + 3 * q 1 ^ 2 + q 2 ^ 2,
        q 0 * q 1 ^ 2 + 2 * q 1 ^ 3 + 2 * q 1 * q 2 ^ 2] from funext d4PlusMap_apply,
    fderiv_vec4_apply hu (fd_mul hv hw)
      (fd_add (fd_add (fd_mul (fd_cmul 2 hu) hv) (fd_cmul 3 (fd_pow hv 2))) (fd_pow hw 2))
      (fd_add (fd_add (fd_mul hu (fd_pow hv 2)) (fd_cmul 2 (fd_pow hv 3)))
        (fd_mul (fd_cmul 2 hv) (fd_pow hw 2)))]
  ext j; fin_cases j <;> simp <;> ring

/-- **Section 6.6**: `d4PlusNu` is a Gauss map of `d4PlusMap` on `ℝ^3`. -/
theorem d4PlusNu_isGaussMap : IsGaussMap Set.univ d4PlusMap d4PlusNu := by
  have hv := an_coord (1 : Fin 3); have hw := an_coord (2 : Fin 3)
  have hE_an : AnalyticOnNhd ℝ (fun p : EuclideanSpace ℝ (Fin 3) =>
      p 1 ^ 4 + p 1 ^ 2 + 4 * p 2 ^ 2 + 1) Set.univ :=
    (((hv.pow 4).add (hv.pow 2)).add (an_cmul 4 (hw.pow 2))).add
      (analyticOnNhd_const (v := (1 : ℝ)))
  have hE_pos : ∀ p : EuclideanSpace ℝ (Fin 3),
      0 < p 1 ^ 4 + p 1 ^ 2 + 4 * p 2 ^ 2 + 1 := fun p => by positivity
  have hs_an := an_sqrt hE_an fun p _ => hE_pos p
  have hs_ne : ∀ p ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))),
      √(p 1 ^ 4 + p 1 ^ 2 + 4 * p 2 ^ 2 + 1) ≠ 0 :=
    fun p _ => (Real.sqrt_pos.mpr (hE_pos p)).ne'
  have hν_an : AnalyticOnNhd ℝ d4PlusNu Set.univ := by
    rw [show d4PlusNu = fun p : EuclideanSpace ℝ (Fin 3) =>
        !₂[p 1 ^ 2 / √(p 1 ^ 4 + p 1 ^ 2 + 4 * p 2 ^ 2 + 1),
           (-2 * p 2) / √(p 1 ^ 4 + p 1 ^ 2 + 4 * p 2 ^ 2 + 1),
           (-1 * p 1) / √(p 1 ^ 4 + p 1 ^ 2 + 4 * p 2 ^ 2 + 1),
           1 / √(p 1 ^ 4 + p 1 ^ 2 + 4 * p 2 ^ 2 + 1)] from by
      ext p j; fin_cases j <;> simp [d4PlusNu_apply]]
    exact an_vec4 ((hv.pow 2).div hs_an hs_ne) ((an_cmul (-2) hw).div hs_an hs_ne)
      ((an_cmul (-1) hv).div hs_an hs_ne) ((analyticOnNhd_const (v := (1 : ℝ))).div hs_an hs_ne)
  refine isGaussMap_of_deriv hν_an (fun p _ => ?_) (fun p _ i => ?_)
  · rw [Fin.sum_univ_four]
    simp only [d4PlusNu_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      div_pow, Real.sq_sqrt (hE_pos p).le]
    field_simp; ring
  · rw [d4PlusMap_fderiv, inner_eq_sum, Fin.sum_univ_four]
    fin_cases i <;> simp [d4PlusNu_apply] <;> ring

/-- **Section 6.6**: The $D_4^+$ singularity `d4PlusMap` is a frontal on `ℝ^3`
(`_23022026_recovery.tex:2149`). -/
theorem d4PlusMap_isFrontal : IsFrontal Set.univ d4PlusMap := by
  rw [isFrontal_iff]
  exact ⟨d4PlusMap_analytic, d4PlusNu, d4PlusNu_isGaussMap⟩

/-- **Section 6.6**: `Reg(d4PlusMap) = { (u, v, w) | w^2 ≠ u v + 3 v^2 }`. -/
theorem d4PlusMap_regularSet :
    regularSet Set.univ d4PlusMap =
      {p : EuclideanSpace ℝ (Fin 3) | p 2 ^ 2 ≠ p 0 * p 1 + 3 * p 1 ^ 2} := by
  ext p; rw [mem_regularSet_iff]; simp only [mem_univ, true_and, Set.mem_ofPred_eq]
  refine ⟨fun hinj hsq => by
    by_contra hne
    exact d4Plus_fderiv_not_injective_of_eq
      (by rw [d4PlusMap_fderiv]; ext j; fin_cases j <;> simp <;> ring)
      (by rw [d4PlusMap_fderiv]; ext j; fin_cases j <;> simp)
      (by linarith) hinj,
    fun hne => d4Plus_fderiv_injective_of_ne
      ⟨by simp [d4PlusMap_fderiv], by simp [d4PlusMap_fderiv], by simp [d4PlusMap_fderiv]⟩
      ⟨by simp [d4PlusMap_fderiv], by simp [d4PlusMap_fderiv], by simp [d4PlusMap_fderiv]⟩
      ⟨by simp [d4PlusMap_fderiv], by simp [d4PlusMap_fderiv], by simp [d4PlusMap_fderiv]⟩ hne⟩

/-- **Section 6.6**: The $D_4^+$ singularity `d4PlusMap` is NOT a regular frontal on `ℝ^3`
(`_23022026_recovery.tex:2149`). -/
theorem d4PlusMap_not_isRegularFrontal : ¬ IsRegularFrontal Set.univ d4PlusMap := by
  rw [isRegularFrontal_iff]; rintro ⟨ν, hreg⟩; rw [isRegularFrontalWith_iff] at hreg
  rcases hreg with ⟨_, hgauss, hdense⟩; rw [isGaussMap_iff] at hgauss
  rcases hgauss with ⟨hν_an, hν_unit, horth⟩
  have hcont := continuousOn_univ.mp hν_an.continuousOn
  have hdiff := differentiableOn_univ.mp hν_an.differentiableOn
  have h0_eq : ∀ q : EuclideanSpace ℝ (Fin 3),
      ν q 0 + 2 * q 1 * ν q 2 + q 1 ^ 2 * ν q 3 = 0 := fun q => by
    have ho := horth q trivial (EuclideanSpace.single 0 1)
    rw [d4PlusMap_fderiv, inner_eq_sum, Fin.sum_univ_four] at ho; simpa [mul_assoc] using ho
  have h1_eq : ∀ q : EuclideanSpace ℝ (Fin 3),
      q 2 * ν q 1 + (2 * q 0 + 6 * q 1) * ν q 2 +
        (2 * q 0 * q 1 + 6 * q 1 ^ 2 + 2 * q 2 ^ 2) * ν q 3 = 0 := fun q => by
    have ho := horth q trivial (EuclideanSpace.single 1 1)
    rw [d4PlusMap_fderiv, inner_eq_sum, Fin.sum_univ_four] at ho; simpa [mul_assoc] using ho
  have h2_eq : ∀ q : EuclideanSpace ℝ (Fin 3),
      q 1 * ν q 1 + 2 * q 2 * ν q 2 + 4 * q 1 * q 2 * ν q 3 = 0 := fun q => by
    have ho := horth q trivial (EuclideanSpace.single 2 1)
    rw [d4PlusMap_fderiv, inner_eq_sum, Fin.sum_univ_four] at ho; simpa [mul_assoc] using ho
  have hline : ∀ (v w : ℝ), v ≠ 0 → ∀ u : ℝ, ν !₂[u, v, w] = ν !₂[0, v, w] := fun v w hv u => by
    have hc_line : Continuous fun t : ℝ => ν !₂[t, v, w] :=
      hcont.comp (continuous_vec3 continuous_id continuous_const continuous_const)
    have h2_dense : ∀ s ∈ {t : ℝ | t ≠ (w ^ 2 - 3 * v ^ 2) / v},
        s ∈ {t : ℝ | ν !₂[t, v, w] 2 = -v * ν !₂[t, v, w] 3} := fun s hs => by
      have hne : 2 * (s * v + 3 * v ^ 2 - w ^ 2) ≠ 0 := fun hz => hs (by
        have hlin : s * v = w ^ 2 - 3 * v ^ 2 := by linarith
        field_simp [hv]; linarith)
      have ha := h1_eq !₂[s, v, w]; have hb := h2_eq !₂[s, v, w]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ha hb
      have hmul : 2 * (s * v + 3 * v ^ 2 - w ^ 2) * (ν !₂[s, v, w] 2 + v * ν !₂[s, v, w] 3) =
          0 := by linear_combination v * ha - w * hb
      have hsum0 := (mul_eq_zero.mp hmul).resolve_left hne; dsimp; linarith
    have h2_all : ∀ s : ℝ, ν !₂[s, v, w] 2 = -v * ν !₂[s, v, w] 3 := fun s =>
      (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp hc_line)
        (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) 3).continuous.comp
          hc_line))).closure_subset
        (closure_mono h2_dense (mem_closure_real_ne ((w ^ 2 - 3 * v ^ 2) / v) s))
    have h0_all : ∀ s : ℝ, ν !₂[s, v, w] 0 = v ^ 2 * ν !₂[s, v, w] 3 := fun s => by
      have ha := h0_eq !₂[s, v, w]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
      rw [h2_all s] at ha; linarith
    have h1_all : ∀ s : ℝ, ν !₂[s, v, w] 1 = -2 * w * ν !₂[s, v, w] 3 := fun s => by
      have hb := h2_eq !₂[s, v, w]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hb
      rw [h2_all s] at hb
      linarith [(mul_eq_zero.mp (by linarith :
        v * (ν !₂[s, v, w] 1 + 2 * w * ν !₂[s, v, w] 3) = 0)).resolve_left hv]
    have hE : 0 < v ^ 4 + v ^ 2 + 4 * w ^ 2 + 1 := by positivity
    have hsq : ∀ s : ℝ,
        (ν !₂[s, v, w] 3) ^ 2 = (1 / √(v ^ 4 + v ^ 2 + 4 * w ^ 2 + 1)) ^ 2 := fun s => by
      have hnorm : ∑ k : Fin 4, (ν !₂[s, v, w] k) ^ 2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq, hν_unit !₂[s, v, w] trivial, one_pow]
      rw [Fin.sum_univ_four, h0_all s, h1_all s, h2_all s] at hnorm
      have hcomb : (v ^ 4 + v ^ 2 + 4 * w ^ 2 + 1) * (ν !₂[s, v, w] 3) ^ 2 = 1 := by linarith
      rw [div_pow, one_pow, Real.sq_sqrt hE.le]; field_simp; linarith
    have h3eq := const_on_line_of_sq_const
      ((EuclideanSpace.proj (𝕜 := ℝ) 3).continuous.comp hc_line)
      (div_ne_zero one_ne_zero (Real.sqrt_pos.mpr hE).ne') hsq u
    dsimp only [Function.comp_def, EuclideanSpace.coe_proj] at h3eq
    ext k; fin_cases k <;> simp [h0_all, h1_all, h2_all, h3eq]
  have hp0_ne : ∀ q ∈ {r : EuclideanSpace ℝ (Fin 3) | r 1 ≠ 0},
      q ∈ {r : EuclideanSpace ℝ (Fin 3) | fderiv ℝ ν r (EuclideanSpace.single 0 1) = 0} :=
    fun q hq => by
      have hline' : HasDerivAt (fun s : ℝ => !₂[s, q 1, q 2])
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (q 0) := by
        rw [show (fun s : ℝ => !₂[s, q 1, q 2]) =
            fun s : ℝ => s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + !₂[0, q 1, q 2] from by
          ext s i; fin_cases i <;> simp]
        simpa using ((hasDerivAt_id (q 0)).smul_const
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add_const !₂[0, q 1, q 2]
      have hpeq : !₂[q 0, q 1, q 2] = q := by ext i; fin_cases i <;> rfl
      have hν' : HasFDerivAt ν (fderiv ℝ ν q) !₂[q 0, q 1, q 2] := hpeq.symm ▸ (hdiff q).hasFDerivAt
      have hd : HasDerivAt (fun s : ℝ => ν !₂[s, q 1, q 2])
          (fderiv ℝ ν q (EuclideanSpace.single 0 1)) (q 0) := by
        simpa [Function.comp_def] using hν'.comp_hasDerivAt (q 0) hline'
      exact hd.unique ((hasDerivAt_const (q 0) (ν !₂[0, q 1, q 2])).congr_of_eventuallyEq
        (Eventually.of_forall (hline (q 1) (q 2) hq)))
  have hcont_d : Continuous fun q : EuclideanSpace ℝ (Fin 3) =>
      fderiv ℝ ν q (EuclideanSpace.single 0 1) :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace.single 0 1)).continuous.comp
      ((contDiffOn_univ.mp (hν_an.contDiffOn uniqueDiffOn_univ)).continuous_fderiv one_ne_zero)
  have hclosure_v : ∀ p : EuclideanSpace ℝ (Fin 3),
      p ∈ closure {q : EuclideanSpace ℝ (Fin 3) | q 1 ≠ 0} := fun p => by
    have hpeq : !₂[p 0, p 1, p 2] = p := by ext i; fin_cases i <;> rfl
    have himg := image_closure_subset_closure_image
      (continuous_vec3 (g₀ := fun _ => p 0) (g₁ := id) (g₂ := fun _ => p 2)
        continuous_const continuous_id continuous_const)
      (Set.mem_image_of_mem _ (mem_closure_real_ne 0 (p 1)))
    simp only [id_eq] at himg; rw [hpeq] at himg
    exact closure_mono (by rintro _ ⟨t, ht, rfl⟩; exact ht) himg
  have hp0_all : ∀ p : EuclideanSpace ℝ (Fin 3), fderiv ℝ ν p (EuclideanSpace.single 0 1) = 0 :=
    fun p => (isClosed_singleton.preimage hcont_d).closure_subset
      (closure_mono hp0_ne (hclosure_v p))
  have hreg_empty : regularSet Set.univ ν = ∅ := by
    ext p; simp only [mem_regularSet_iff, mem_univ, true_and, mem_empty_iff_false, iff_false]
    exact not_injective_of_partial_zero (fderiv ℝ ν p) 0 (hp0_all p)
  rw [hreg_empty, closure_empty] at hdense; exact hdense (mem_univ 0)

/-- Approximating regular frontals
`f_k(u, v, w) = (u, v w, 2 u v + 3 v^2 + w^2, u^2 / (k + 1) + u v^2 + 2 v^3 + 2 v w^2)`
for the $D_4^+$ singularity (`_23022026_recovery.tex:2150`, with `m = k + 1`). -/
def d4PlusApprox (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[p 0, p 1 * p 2, 2 * p 0 * p 1 + 3 * p 1 ^ 2 + p 2 ^ 2,
    p 0 ^ 2 / ((k : ℝ) + 1) + p 0 * p 1 ^ 2 + 2 * p 1 ^ 3 + 2 * p 1 * p 2 ^ 2]

/-- Evaluation of `d4PlusApprox`. -/
@[simp]
theorem d4PlusApprox_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    d4PlusApprox k p =
      !₂[p 0, p 1 * p 2, 2 * p 0 * p 1 + 3 * p 1 ^ 2 + p 2 ^ 2,
        p 0 ^ 2 / ((k : ℝ) + 1) + p 0 * p 1 ^ 2 + 2 * p 1 ^ 3 + 2 * p 1 * p 2 ^ 2] := by rfl

/-- Target diffeomorphism `ψ_k(X, Y, Z, W) = (X, Y, Z, W - X^2 / (k + 1))`
(`_23022026_recovery.tex:2152`). -/
def d4PlusApproxTargetMap (k : ℕ) (q : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[q 0, q 1, q 2, q 3 - q 0 ^ 2 / ((k : ℝ) + 1)]

/-- Evaluation of `d4PlusApproxTargetMap`. -/
@[simp]
theorem d4PlusApproxTargetMap_apply (k : ℕ) (q : EuclideanSpace ℝ (Fin 4)) :
    d4PlusApproxTargetMap k q = !₂[q 0, q 1, q 2, q 3 - q 0 ^ 2 / ((k : ℝ) + 1)] := by rfl

/-- Inverse target diffeomorphism `ψ_k⁻¹(X, Y, Z, W) = (X, Y, Z, W + X^2 / (k + 1))`. -/
def d4PlusApproxTargetMapInv (k : ℕ) (q : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[q 0, q 1, q 2, q 3 + q 0 ^ 2 / ((k : ℝ) + 1)]

/-- Evaluation of `d4PlusApproxTargetMapInv`. -/
@[simp]
theorem d4PlusApproxTargetMapInv_apply (k : ℕ) (q : EuclideanSpace ℝ (Fin 4)) :
    d4PlusApproxTargetMapInv k q = !₂[q 0, q 1, q 2, q 3 + q 0 ^ 2 / ((k : ℝ) + 1)] := by rfl

/-- **Section 6.6**: `d4PlusApprox k` converges pointwise to `d4PlusMap`
(`_23022026_recovery.tex:2149-2150`). -/
theorem d4PlusApprox_tendsto (p : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun k : ℕ => d4PlusApprox k p) atTop (𝓝 (d4PlusMap p)) := by
  have hfn : Tendsto (fun k : ℕ =>
      ![p 0, p 1 * p 2, 2 * p 0 * p 1 + 3 * p 1 ^ 2 + p 2 ^ 2,
        p 0 ^ 2 / ((k : ℝ) + 1) + p 0 * p 1 ^ 2 + 2 * p 1 ^ 3 + 2 * p 1 * p 2 ^ 2])
      atTop (𝓝 ![p 0, p 1 * p 2, 2 * p 0 * p 1 + 3 * p 1 ^ 2 + p 2 ^ 2,
        p 0 * p 1 ^ 2 + 2 * p 1 ^ 3 + 2 * p 1 * p 2 ^ 2]) := by
    rw [tendsto_pi_nhds]; intro i; fin_cases i
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · have hdiv : Tendsto (fun k : ℕ => p 0 ^ 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [div_eq_mul_inv, add_assoc] using ((hdiv.add tendsto_const_nhds).add
        tendsto_const_nhds).add (tendsto_const_nhds (x := 2 * p 1 * p 2 ^ 2))
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.continuousAt.tendsto.comp hfn

/-- **Section 6.6**: `d4PlusApproxTargetMap k` is a global real-analytic diffeomorphism of `ℝ^4`
transforming `d4PlusApprox k` into `d4PlusMap` (`_23022026_recovery.tex:2152`). -/
theorem d4PlusApprox_diffeo_equiv (k : ℕ) :
    AnalyticOnNhd ℝ (d4PlusApproxTargetMap k) Set.univ ∧
      AnalyticOnNhd ℝ (d4PlusApproxTargetMapInv k) Set.univ ∧
      Function.LeftInverse (d4PlusApproxTargetMapInv k) (d4PlusApproxTargetMap k) ∧
      Function.RightInverse (d4PlusApproxTargetMapInv k) (d4PlusApproxTargetMap k) ∧
      d4PlusApproxTargetMap k ∘ d4PlusApprox k = d4PlusMap := by
  have h0 := an_coord (0 : Fin 4); have h1 := an_coord (1 : Fin 4)
  have h2 := an_coord (2 : Fin 4); have h3 := an_coord (3 : Fin 4)
  have hdiv := (h0.pow 2).div (analyticOnNhd_const (v := (k : ℝ) + 1)) fun _ _ => by positivity
  refine ⟨?_, ?_, fun q => ?_, fun q => ?_, ?_⟩
  · rw [show d4PlusApproxTargetMap k = fun q : EuclideanSpace ℝ (Fin 4) =>
        !₂[q 0, q 1, q 2, q 3 - q 0 ^ 2 / ((k : ℝ) + 1)] from
      funext (d4PlusApproxTargetMap_apply k)]
    exact an_vec4 h0 h1 h2 (h3.sub hdiv)
  · rw [show d4PlusApproxTargetMapInv k = fun q : EuclideanSpace ℝ (Fin 4) =>
        !₂[q 0, q 1, q 2, q 3 + q 0 ^ 2 / ((k : ℝ) + 1)] from
      funext (d4PlusApproxTargetMapInv_apply k)]
    exact an_vec4 h0 h1 h2 (h3.add hdiv)
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · ext p i; fin_cases i <;> simp; ring

/-- Gauss map `ν_k(u, v, w) = (m v^2 - 2 u, -2 m w, -m v, m) / √E` of `d4PlusApprox k`
(`_23022026_recovery.tex:2156`, `m = k + 1`). -/
def d4PlusApproxNu (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  let m := (k : ℝ) + 1
  let s := √(m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 * p 2 ^ 2 + m ^ 2 + (m * p 1 ^ 2 - 2 * p 0) ^ 2)
  !₂[(m * p 1 ^ 2 - 2 * p 0) / s, (-2 * m * p 2) / s, (-m * p 1) / s, m / s]

/-- Evaluation of `d4PlusApproxNu`. -/
@[simp]
theorem d4PlusApproxNu_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    d4PlusApproxNu k p =
      let m := (k : ℝ) + 1
      let s := √(m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 * p 2 ^ 2 + m ^ 2 + (m * p 1 ^ 2 - 2 * p 0) ^ 2)
      !₂[(m * p 1 ^ 2 - 2 * p 0) / s, (-2 * m * p 2) / s, (-m * p 1) / s, m / s] := by rfl

/-- Height function `a_k(u, v, w) = -(u^2 + m v (v^2 + w^2)) / √E` of `d4PlusApprox k`. -/
def d4PlusApproxHeight (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let m := (k : ℝ) + 1
  let s := √(m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 * p 2 ^ 2 + m ^ 2 + (m * p 1 ^ 2 - 2 * p 0) ^ 2)
  (-(p 0 ^ 2 + m * p 1 * (p 1 ^ 2 + p 2 ^ 2))) / s

/-- Evaluation of `d4PlusApproxHeight`. -/
@[simp]
theorem d4PlusApproxHeight_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    d4PlusApproxHeight k p =
      let m := (k : ℝ) + 1
      let s := √(m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 * p 2 ^ 2 + m ^ 2 + (m * p 1 ^ 2 - 2 * p 0) ^ 2)
      (-(p 0 ^ 2 + m * p 1 * (p 1 ^ 2 + p 2 ^ 2))) / s := by rfl

private theorem d4PlusApprox_analytic (k : ℕ) : AnalyticOnNhd ℝ (d4PlusApprox k) Set.univ := by
  have hu := an_coord (0 : Fin 3); have hv := an_coord (1 : Fin 3); have hw := an_coord (2 : Fin 3)
  rw [show d4PlusApprox k = fun p : EuclideanSpace ℝ (Fin 3) =>
      !₂[p 0, p 1 * p 2, 2 * p 0 * p 1 + 3 * p 1 ^ 2 + p 2 ^ 2,
        p 0 ^ 2 / ((k : ℝ) + 1) + p 0 * p 1 ^ 2 + 2 * p 1 ^ 3 + 2 * p 1 * p 2 ^ 2] from
    funext (d4PlusApprox_apply k)]
  exact an_vec4 hu (hv.mul hw)
    ((((an_cmul 2 hu).mul hv).add (an_cmul 3 (hv.pow 2))).add (hw.pow 2))
    ((((((hu.pow 2).div (analyticOnNhd_const (v := (k : ℝ) + 1)) fun _ _ => by positivity).add
      (hu.mul (hv.pow 2))).add (an_cmul 2 (hv.pow 3)))).add ((an_cmul 2 hv).mul (hw.pow 2)))

private theorem d4PlusApprox_fderiv (k : ℕ) (p v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (d4PlusApprox k) p v =
      !₂[v 0, p 2 * v 1 + p 1 * v 2,
        2 * p 1 * v 0 + (2 * p 0 + 6 * p 1) * v 1 + 2 * p 2 * v 2,
        (2 * p 0 / ((k : ℝ) + 1) + p 1 ^ 2) * v 0 +
          (2 * p 0 * p 1 + 6 * p 1 ^ 2 + 2 * p 2 ^ 2) * v 1 + 4 * p 1 * p 2 * v 2] := by
  have hu := fd_coord (0 : Fin 3) p
  have hv := fd_coord (1 : Fin 3) p
  have hw := fd_coord (2 : Fin 3) p
  rw [show d4PlusApprox k = fun q : EuclideanSpace ℝ (Fin 3) =>
      !₂[q 0, q 1 * q 2, 2 * q 0 * q 1 + 3 * q 1 ^ 2 + q 2 ^ 2,
        1 / ((k : ℝ) + 1) * q 0 ^ 2 + q 0 * q 1 ^ 2 + 2 * q 1 ^ 3 + 2 * q 1 * q 2 ^ 2] from by
      ext q i; fin_cases i <;> simp [d4PlusApprox_apply, div_eq_inv_mul, mul_comm],
    fderiv_vec4_apply hu (fd_mul hv hw)
      (fd_add (fd_add (fd_mul (fd_cmul 2 hu) hv) (fd_cmul 3 (fd_pow hv 2))) (fd_pow hw 2))
      (fd_add (fd_add (fd_add (fd_cmul (1 / ((k : ℝ) + 1)) (fd_pow hu 2))
        (fd_mul hu (fd_pow hv 2))) (fd_cmul 2 (fd_pow hv 3)))
        (fd_mul (fd_cmul 2 hv) (fd_pow hw 2)))]
  ext j; fin_cases j <;> simp <;> ring

/-- **Section 6.6**: `d4PlusApproxNu k` is a Gauss map of `d4PlusApprox k` on `ℝ^3`. -/
theorem d4PlusApproxNu_isGaussMap (k : ℕ) :
    IsGaussMap Set.univ (d4PlusApprox k) (d4PlusApproxNu k) := by
  set m : ℝ := (k : ℝ) + 1
  have hu := an_coord (0 : Fin 3); have hv := an_coord (1 : Fin 3); have hw := an_coord (2 : Fin 3)
  have hE_an : AnalyticOnNhd ℝ (fun p : EuclideanSpace ℝ (Fin 3) =>
      m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 * p 2 ^ 2 + m ^ 2 + (m * p 1 ^ 2 - 2 * p 0) ^ 2) Set.univ :=
    (((an_cmul (m ^ 2) (hv.pow 2)).add (an_cmul (4 * m ^ 2) (hw.pow 2))).add
      (analyticOnNhd_const (v := m ^ 2))).add (((an_cmul m (hv.pow 2)).sub (an_cmul 2 hu)).pow 2)
  have hE_pos : ∀ p : EuclideanSpace ℝ (Fin 3),
      0 < m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 * p 2 ^ 2 + m ^ 2 + (m * p 1 ^ 2 - 2 * p 0) ^ 2 :=
    fun p => by positivity
  have hs_an := an_sqrt hE_an fun p _ => hE_pos p
  have hs_ne : ∀ p ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))),
      √(m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 * p 2 ^ 2 + m ^ 2 + (m * p 1 ^ 2 - 2 * p 0) ^ 2) ≠ 0 :=
    fun p _ => (Real.sqrt_pos.mpr (hE_pos p)).ne'
  have hν_an : AnalyticOnNhd ℝ (d4PlusApproxNu k) Set.univ := by
    rw [show d4PlusApproxNu k = fun p : EuclideanSpace ℝ (Fin 3) =>
        !₂[(m * p 1 ^ 2 - 2 * p 0) /
             √(m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 * p 2 ^ 2 + m ^ 2 + (m * p 1 ^ 2 - 2 * p 0) ^ 2),
           (-2 * m * p 2) /
             √(m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 * p 2 ^ 2 + m ^ 2 + (m * p 1 ^ 2 - 2 * p 0) ^ 2),
           (-m * p 1) /
             √(m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 * p 2 ^ 2 + m ^ 2 + (m * p 1 ^ 2 - 2 * p 0) ^ 2),
           m / √(m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 * p 2 ^ 2 + m ^ 2 + (m * p 1 ^ 2 - 2 * p 0) ^ 2)]
        from funext (d4PlusApproxNu_apply k)]
    exact an_vec4
      (((an_cmul m (hv.pow 2)).sub (an_cmul 2 hu)).div hs_an hs_ne)
      ((an_cmul (-2 * m) hw).div hs_an hs_ne)
      ((an_cmul (-m) hv).div hs_an hs_ne)
      ((analyticOnNhd_const (v := m)).div hs_an hs_ne)
  refine isGaussMap_of_deriv hν_an (fun p _ => ?_) (fun p _ i => ?_)
  · have hsq : √(((k : ℝ) + 1) ^ 2 * p 1 ^ 2 + 4 * ((k : ℝ) + 1) ^ 2 * p 2 ^ 2 +
        ((k : ℝ) + 1) ^ 2 + (((k : ℝ) + 1) * p 1 ^ 2 - 2 * p 0) ^ 2) ^ 2 =
        ((k : ℝ) + 1) ^ 2 * p 1 ^ 2 + 4 * ((k : ℝ) + 1) ^ 2 * p 2 ^ 2 +
          ((k : ℝ) + 1) ^ 2 + (((k : ℝ) + 1) * p 1 ^ 2 - 2 * p 0) ^ 2 :=
      Real.sq_sqrt (by positivity)
    rw [Fin.sum_univ_four]
    simp only [d4PlusApproxNu_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      div_pow, hsq]
    field_simp; ring
  · rw [d4PlusApprox_fderiv, inner_eq_sum, Fin.sum_univ_four]
    fin_cases i <;> simp [d4PlusApproxNu_apply] <;>
      field_simp [show (k : ℝ) + 1 ≠ 0 by positivity] <;> ring

/-- **Section 6.6**: `heightFunction (d4PlusApprox k) (d4PlusApproxNu k) =
d4PlusApproxHeight k`. -/
theorem d4PlusApproxHeight_eq (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    heightFunction (d4PlusApprox k) (d4PlusApproxNu k) p = d4PlusApproxHeight k p := by
  have hm : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [heightFunction_apply, inner_eq_sum, Fin.sum_univ_four]
  simp only [d4PlusApprox_apply, d4PlusApproxNu_apply, d4PlusApproxHeight_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hm]; ring

/-- **Section 6.6**: `Reg(d4PlusApprox k) = { (u, v, w) | w^2 ≠ u v + 3 v^2 }`
(`_23022026_recovery.tex:2151`). -/
theorem d4PlusApprox_regularSet (k : ℕ) :
    regularSet Set.univ (d4PlusApprox k) =
      {p : EuclideanSpace ℝ (Fin 3) | p 2 ^ 2 ≠ p 0 * p 1 + 3 * p 1 ^ 2} := by
  ext p; rw [mem_regularSet_iff]; simp only [mem_univ, true_and, Set.mem_ofPred_eq]
  refine ⟨fun hinj hsq => by
    by_contra hne
    exact d4Plus_fderiv_not_injective_of_eq
      (by rw [d4PlusApprox_fderiv]; ext j; fin_cases j <;> simp <;> ring)
      (by rw [d4PlusApprox_fderiv]; ext j; fin_cases j <;> simp)
      (by linarith) hinj,
    fun hne => d4Plus_fderiv_injective_of_ne
      ⟨by simp [d4PlusApprox_fderiv], by simp [d4PlusApprox_fderiv], by simp [d4PlusApprox_fderiv]⟩
      ⟨by simp [d4PlusApprox_fderiv], by simp [d4PlusApprox_fderiv], by simp [d4PlusApprox_fderiv]⟩
      ⟨by simp [d4PlusApprox_fderiv], by simp [d4PlusApprox_fderiv], by simp [d4PlusApprox_fderiv]⟩
      hne⟩

/-- **Section 6.6 (erratum for `L2151`)**: `Reg(d4PlusApproxNu k) = Set.univ` (strictly
larger than `Reg(d4PlusApprox k) = {w^2 ≠ u v + 3 v^2}`). -/
theorem d4PlusApprox_gauss_regularSet (k : ℕ) :
    regularSet Set.univ (d4PlusApproxNu k) = Set.univ := by
  set m : ℝ := (k : ℝ) + 1; have hm : m ≠ 0 := by positivity
  have hν_an := d4PlusApproxNu_isGaussMap k; rw [isGaussMap_iff] at hν_an
  ext p; rw [mem_regularSet_iff]; simp only [mem_univ, true_and, iff_true]
  rw [injective_iff_map_eq_zero]; intro v hv
  have hdiff := (hν_an.1 p trivial).differentiableAt
  have hd0 := coord_fderiv_eq_zero hdiff hv 0; have hd1 := coord_fderiv_eq_zero hdiff hv 1
  have hd2 := coord_fderiv_eq_zero hdiff hv 2; have hd3 := coord_fderiv_eq_zero hdiff hv 3
  have h3_ne : d4PlusApproxNu k p 3 ≠ 0 := by
    simp only [d4PlusApproxNu_apply, Matrix.cons_val]
    exact div_ne_zero hm (Real.sqrt_pos.mpr (by positivity)).ne'
  have h3_diff : DifferentiableAt ℝ (fun q => d4PlusApproxNu k q 3) p := by
    simpa [Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) 3).differentiableAt.comp p hdiff
  have hpu := fd_coord (0 : Fin 3) p
  have hpv := fd_coord (1 : Fin 3) p
  have hpw := fd_coord (2 : Fin 3) p
  have hr2 := hpv.const_mul (-1 : ℝ)
  have hdr2 := ratio_deriv_zero_of_fderiv_zero hr2.differentiableAt h3_diff
    (fun r => by simp [d4PlusApproxNu_apply]; field_simp [hm]; ring) hd2 hd3 h3_ne
  rw [hr2.fderiv] at hdr2
  have hv1 : v 1 = 0 := by
    simp only [smul_apply, smul_eq_mul, EuclideanSpace.coe_proj] at hdr2; linarith
  have hr1 := hpw.const_mul (-2 : ℝ)
  have hdr1 := ratio_deriv_zero_of_fderiv_zero hr1.differentiableAt h3_diff
    (fun r => by simp [d4PlusApproxNu_apply]; field_simp [hm]) hd1 hd3 h3_ne
  rw [hr1.fderiv] at hdr1
  have hv2 : v 2 = 0 := by
    simp only [smul_apply, smul_eq_mul, EuclideanSpace.coe_proj] at hdr1; linarith
  have hr0 := (hpv.pow 2).add (hpu.const_mul (-(2 / m)))
  have hdr0 := ratio_deriv_zero_of_fderiv_zero hr0.differentiableAt h3_diff
    (fun r => by simp [d4PlusApproxNu_apply]; field_simp [hm]; ring) hd0 hd3 h3_ne
  rw [hr0.fderiv] at hdr0
  have hv0 : v 0 = 0 := by
    simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, hv1, mul_zero,
      zero_add] at hdr0
    exact (mul_eq_zero.mp (by linarith)).resolve_left (div_ne_zero two_ne_zero hm)
  ext i; fin_cases i <;> assumption

/-- **Section 6.6**: `d4PlusApprox k` is a regular frontal on `ℝ^3`
(`_23022026_recovery.tex:2151`). -/
theorem d4PlusApprox_isRegularFrontal (k : ℕ) : IsRegularFrontal Set.univ (d4PlusApprox k) := by
  rw [isRegularFrontal_iff]; refine ⟨d4PlusApproxNu k, ?_⟩; rw [isRegularFrontalWith_iff]
  exact ⟨d4PlusApprox_analytic k, d4PlusApproxNu_isGaussMap k, by
    rw [d4PlusApprox_gauss_regularSet k, closure_univ]⟩

/-- **Section 6.6 erratum (`Reg(ν_k) ≠ Reg(f_k)`)**: `(0, 0, 0) ∈ Reg(ν_k) \ Reg(f_k)`, refuting
`_23022026_recovery.tex:2151`. -/
theorem d4PlusApprox_erratum_regNu (k : ℕ) :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ regularSet Set.univ (d4PlusApproxNu k) ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∉ regularSet Set.univ (d4PlusApprox k) := by
  rw [d4PlusApprox_gauss_regularSet k, d4PlusApprox_regularSet k]; exact ⟨mem_univ _, by simp⟩

/-- Inner-radicand polynomial `D₃ = m^2 (v^4 + 4 w^2) - 4 m u v^2 + 4 u^2`
(`_23022026_recovery.tex:2165`). -/
def d4PlusApproxD3 (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let m := (k : ℝ) + 1
  m ^ 2 * (p 1 ^ 4 + 4 * p 2 ^ 2) - 4 * m * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2

/-- Evaluation of `d4PlusApproxD3`. -/
@[simp]
theorem d4PlusApproxD3_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    d4PlusApproxD3 k p =
      let m := (k : ℝ) + 1
      m ^ 2 * (p 1 ^ 4 + 4 * p 2 ^ 2) - 4 * m * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2 := by rfl

/-- Characterization `0 < D₃ ↔ m v^2 - 2 u ≠ 0 ∨ w ≠ 0`. -/
theorem d4PlusApproxD3_pos_iff (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    0 < d4PlusApproxD3 k p ↔ ((k : ℝ) + 1) * p 1 ^ 2 - 2 * p 0 ≠ 0 ∨ p 2 ≠ 0 := by
  set m : ℝ := (k : ℝ) + 1; have hm : m ≠ 0 := by positivity
  rw [show d4PlusApproxD3 k p = (m * p 1 ^ 2 - 2 * p 0) ^ 2 + (2 * m * p 2) ^ 2 by
    simp only [d4PlusApproxD3_apply, m]; ring]
  refine ⟨fun hpos => ?_, ?_⟩
  · by_contra h; push Not at h; rw [h.1, h.2] at hpos; norm_num at hpos
  · rintro (h0 | h2)
    · have : 0 < (m * p 1 ^ 2 - 2 * p 0) ^ 2 := sq_pos_of_ne_zero h0; positivity
    · have : 0 < (2 * m * p 2) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hm) h2)
      positivity

/-- The locus `{p | 0 < d4PlusApproxD3 k p}` is dense in `ℝ^3`. -/
theorem d4PlusApproxD3_pos_dense (k : ℕ) :
    closure {p : EuclideanSpace ℝ (Fin 3) | 0 < d4PlusApproxD3 k p} = Set.univ := by
  rw [eq_univ_iff_forall]; intro p
  have hpeq : !₂[p 0, p 1, p 2] = p := by ext i; fin_cases i <;> rfl
  have himg := image_closure_subset_closure_image
    (continuous_vec3 (g₀ := fun _ => p 0) (g₁ := fun _ => p 1) (g₂ := id)
      continuous_const continuous_const continuous_id)
    (Set.mem_image_of_mem _ (mem_closure_real_ne 0 (p 2)))
  simp only [id_eq] at himg; rw [hpeq] at himg
  exact closure_mono (by
    rintro _ ⟨t, ht, rfl⟩
    exact (d4PlusApproxD3_pos_iff k _).mpr (Or.inr (by simpa using ht))) himg

/-- `cos θ₁` for `d4PlusApproxNu` (`_23022026_recovery.tex:2161`). -/
def d4PlusApproxCosTheta1 (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let m := (k : ℝ) + 1
  let D2 := m ^ 2 * p 1 ^ 4 + m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 * p 2 ^ 2 -
    4 * m * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2
  √(D2 / (D2 + m ^ 2))

/-- Evaluation of `d4PlusApproxCosTheta1`. -/
@[simp]
theorem d4PlusApproxCosTheta1_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    d4PlusApproxCosTheta1 k p =
      let m := (k : ℝ) + 1
      let D2 := m ^ 2 * p 1 ^ 4 + m ^ 2 * p 1 ^ 2 + 4 * m ^ 2 * p 2 ^ 2 -
        4 * m * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2
      √(D2 / (D2 + m ^ 2)) := by rfl

/-- `cos θ₂` for `d4PlusApproxNu` (`_23022026_recovery.tex:2163`). -/
def d4PlusApproxCosTheta2 (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let m := (k : ℝ) + 1
  let D3 := m ^ 2 * p 1 ^ 4 + 4 * m ^ 2 * p 2 ^ 2 - 4 * m * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2
  √D3 / √(D3 + m ^ 2 * p 1 ^ 2)

/-- Evaluation of `d4PlusApproxCosTheta2`. -/
@[simp]
theorem d4PlusApproxCosTheta2_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    d4PlusApproxCosTheta2 k p =
      let m := (k : ℝ) + 1
      let D3 := m ^ 2 * p 1 ^ 4 + 4 * m ^ 2 * p 2 ^ 2 - 4 * m * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2
      √D3 / √(D3 + m ^ 2 * p 1 ^ 2) := by rfl

/-- Coefficient `b₁` (`_23022026_recovery.tex:2189-2190`). -/
def d4PlusApproxB1 (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let m := (k : ℝ) + 1; let u := p 0; let v := p 1; let w := p 2
  let D2 := m ^ 2 * (v ^ 4 + v ^ 2 + 4 * w ^ 2) - 4 * m * u * v ^ 2 + 4 * u ^ 2
  let D1 := m ^ 2 * (v ^ 4 + v ^ 2 + 4 * w ^ 2 + 1) - 4 * m * u * v ^ 2 + 4 * u ^ 2
  (m ^ 3 * v * (u * (v ^ 5 + v ^ 3 + 4 * v * w ^ 2 + v) + 2 * v ^ 6 + 2 * v ^ 4 * (w ^ 2 + 1) +
      v ^ 2 * (10 * w ^ 2 + 3) + w ^ 2 * (8 * w ^ 2 + 3)) +
    m ^ 2 * u * (u * (-3 * v ^ 4 + v ^ 2 + 4 * w ^ 2 + 2) - 8 * v ^ 3 * (v ^ 2 + w ^ 2)) +
    8 * m * u ^ 2 * v * (v ^ 2 + w ^ 2) + 4 * u ^ 4) / (m * √D2 * √D1)

/-- Evaluation of `d4PlusApproxB1`. -/
@[simp]
theorem d4PlusApproxB1_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    d4PlusApproxB1 k p =
      let m := (k : ℝ) + 1; let u := p 0; let v := p 1; let w := p 2
      let D2 := m ^ 2 * (v ^ 4 + v ^ 2 + 4 * w ^ 2) - 4 * m * u * v ^ 2 + 4 * u ^ 2
      let D1 := m ^ 2 * (v ^ 4 + v ^ 2 + 4 * w ^ 2 + 1) - 4 * m * u * v ^ 2 + 4 * u ^ 2
      (m ^ 3 * v * (u * (v ^ 5 + v ^ 3 + 4 * v * w ^ 2 + v) + 2 * v ^ 6 +
          2 * v ^ 4 * (w ^ 2 + 1) + v ^ 2 * (10 * w ^ 2 + 3) + w ^ 2 * (8 * w ^ 2 + 3)) +
        m ^ 2 * u * (u * (-3 * v ^ 4 + v ^ 2 + 4 * w ^ 2 + 2) - 8 * v ^ 3 * (v ^ 2 + w ^ 2)) +
        8 * m * u ^ 2 * v * (v ^ 2 + w ^ 2) + 4 * u ^ 4) / (m * √D2 * √D1) := by rfl

/-- Coefficient `b₂` (`_23022026_recovery.tex:2191-2192`). -/
def d4PlusApproxB2 (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let m := (k : ℝ) + 1; let u := p 0; let v := p 1; let w := p 2
  let D3 := m ^ 2 * (v ^ 4 + 4 * w ^ 2) - 4 * m * u * v ^ 2 + 4 * u ^ 2
  let D1 := m ^ 2 * (v ^ 4 + v ^ 2 + 4 * w ^ 2 + 1) - 4 * m * u * v ^ 2 + 4 * u ^ 2
  (m ^ 2 * (u * (2 * v ^ 5 + v ^ 3 + 8 * v * w ^ 2) + 3 * v ^ 6 + v ^ 4 * w ^ 2 +
      10 * v ^ 2 * w ^ 2 + 4 * w ^ 4) -
    2 * m * u * v * (4 * u * v ^ 2 + u + 6 * v ^ 3 + 2 * v * w ^ 2) +
    4 * u ^ 2 * (2 * u * v + 3 * v ^ 2 + w ^ 2)) / (√D3 * √D1)

/-- Evaluation of `d4PlusApproxB2`. -/
@[simp]
theorem d4PlusApproxB2_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    d4PlusApproxB2 k p =
      let m := (k : ℝ) + 1; let u := p 0; let v := p 1; let w := p 2
      let D3 := m ^ 2 * (v ^ 4 + 4 * w ^ 2) - 4 * m * u * v ^ 2 + 4 * u ^ 2
      let D1 := m ^ 2 * (v ^ 4 + v ^ 2 + 4 * w ^ 2 + 1) - 4 * m * u * v ^ 2 + 4 * u ^ 2
      (m ^ 2 * (u * (2 * v ^ 5 + v ^ 3 + 8 * v * w ^ 2) + 3 * v ^ 6 + v ^ 4 * w ^ 2 +
          10 * v ^ 2 * w ^ 2 + 4 * w ^ 4) -
        2 * m * u * v * (4 * u * v ^ 2 + u + 6 * v ^ 3 + 2 * v * w ^ 2) +
        4 * u ^ 2 * (2 * u * v + 3 * v ^ 2 + w ^ 2)) / (√D3 * √D1) := by rfl

/-- Coefficient `b₃` (`_23022026_recovery.tex:2193`). -/
def d4PlusApproxB3 (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let m := (k : ℝ) + 1; let u := p 0; let v := p 1; let w := p 2
  let D1 := m ^ 2 * (v ^ 4 + v ^ 2 + 4 * w ^ 2 + 1) - 4 * m * u * v ^ 2 + 4 * u ^ 2
  (w * (m * (2 * u + v ^ 3) - 2 * u * v)) / √D1

/-- Evaluation of `d4PlusApproxB3`. -/
@[simp]
theorem d4PlusApproxB3_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    d4PlusApproxB3 k p =
      let m := (k : ℝ) + 1; let u := p 0; let v := p 1; let w := p 2
      let D1 := m ^ 2 * (v ^ 4 + v ^ 2 + 4 * w ^ 2 + 1) - 4 * m * u * v ^ 2 + 4 * u ^ 2
      (w * (m * (2 * u + v ^ 3) - 2 * u * v)) / √D1 := by rfl

/-- Corrected first orthonormal tangent vector `μ₁` (`-m (m v^2 - 2 u)` in coord `0`;
`_23022026_recovery.tex:2197` prints `+`). -/
def d4PlusApproxMu1 (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  let m := (k : ℝ) + 1; let u := p 0; let v := p 1; let w := p 2
  let D2 := m ^ 2 * v ^ 4 + m ^ 2 * v ^ 2 + 4 * m ^ 2 * w ^ 2 - 4 * m * u * v ^ 2 + 4 * u ^ 2
  let D1 := m ^ 2 * v ^ 2 + 4 * m ^ 2 * w ^ 2 + m ^ 2 + (m * v ^ 2 - 2 * u) ^ 2
  let s := √D2 * √D1
  !₂[(-m * (m * v ^ 2 - 2 * u)) / s, (2 * m ^ 2 * w) / s, (m ^ 2 * v) / s, D2 / s]

/-- Evaluation of `d4PlusApproxMu1`. -/
@[simp]
theorem d4PlusApproxMu1_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    d4PlusApproxMu1 k p =
      let m := (k : ℝ) + 1; let u := p 0; let v := p 1; let w := p 2
      let D2 := m ^ 2 * v ^ 4 + m ^ 2 * v ^ 2 + 4 * m ^ 2 * w ^ 2 - 4 * m * u * v ^ 2 + 4 * u ^ 2
      let D1 := m ^ 2 * v ^ 2 + 4 * m ^ 2 * w ^ 2 + m ^ 2 + (m * v ^ 2 - 2 * u) ^ 2
      let s := √D2 * √D1
      !₂[(-m * (m * v ^ 2 - 2 * u)) / s, (2 * m ^ 2 * w) / s, (m ^ 2 * v) / s, D2 / s] := by rfl

/-- Literal printed `μ₁` at `_23022026_recovery.tex:2197` with wrong `+` sign in coord `0`. -/
def d4PlusApproxMu1Printed (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  let m := (k : ℝ) + 1; let u := p 0; let v := p 1; let w := p 2
  let D2 := m ^ 2 * v ^ 4 + m ^ 2 * v ^ 2 + 4 * m ^ 2 * w ^ 2 - 4 * m * u * v ^ 2 + 4 * u ^ 2
  let D1 := m ^ 2 * v ^ 2 + 4 * m ^ 2 * w ^ 2 + m ^ 2 + (m * v ^ 2 - 2 * u) ^ 2
  let s := √D2 * √D1
  !₂[(m * (m * v ^ 2 - 2 * u)) / s, (2 * m ^ 2 * w) / s, (m ^ 2 * v) / s, D2 / s]

/-- Evaluation of `d4PlusApproxMu1Printed`. -/
@[simp]
theorem d4PlusApproxMu1Printed_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    d4PlusApproxMu1Printed k p =
      let m := (k : ℝ) + 1; let u := p 0; let v := p 1; let w := p 2
      let D2 := m ^ 2 * v ^ 4 + m ^ 2 * v ^ 2 + 4 * m ^ 2 * w ^ 2 - 4 * m * u * v ^ 2 + 4 * u ^ 2
      let D1 := m ^ 2 * v ^ 2 + 4 * m ^ 2 * w ^ 2 + m ^ 2 + (m * v ^ 2 - 2 * u) ^ 2
      let s := √D2 * √D1
      !₂[(m * (m * v ^ 2 - 2 * u)) / s, (2 * m ^ 2 * w) / s, (m ^ 2 * v) / s, D2 / s] := by rfl

/-- Corrected second orthonormal tangent vector `μ₂` (`-2 m^2 v w` in coord `1`;
`_23022026_recovery.tex:2199` prints `+`). -/
def d4PlusApproxMu2 (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  let m := (k : ℝ) + 1; let u := p 0; let v := p 1; let w := p 2
  let D3 := m ^ 2 * v ^ 4 + 4 * m ^ 2 * w ^ 2 - 4 * m * u * v ^ 2 + 4 * u ^ 2
  let s := √D3 * √(D3 + m ^ 2 * v ^ 2)
  !₂[(m * v * (m * v ^ 2 - 2 * u)) / s, (-2 * m ^ 2 * v * w) / s, D3 / s, 0]

/-- Evaluation of `d4PlusApproxMu2`. -/
@[simp]
theorem d4PlusApproxMu2_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    d4PlusApproxMu2 k p =
      let m := (k : ℝ) + 1; let u := p 0; let v := p 1; let w := p 2
      let D3 := m ^ 2 * v ^ 4 + 4 * m ^ 2 * w ^ 2 - 4 * m * u * v ^ 2 + 4 * u ^ 2
      let s := √D3 * √(D3 + m ^ 2 * v ^ 2)
      !₂[(m * v * (m * v ^ 2 - 2 * u)) / s, (-2 * m ^ 2 * v * w) / s, D3 / s, 0] := by rfl

/-- Literal printed `μ₂` at `_23022026_recovery.tex:2199` with wrong `+` sign in coord `1`. -/
def d4PlusApproxMu2Printed (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  let m := (k : ℝ) + 1; let u := p 0; let v := p 1; let w := p 2
  let D3 := m ^ 2 * v ^ 4 + 4 * m ^ 2 * w ^ 2 - 4 * m * u * v ^ 2 + 4 * u ^ 2
  let s := √D3 * √(D3 + m ^ 2 * v ^ 2)
  !₂[(m * v * (m * v ^ 2 - 2 * u)) / s, (2 * m ^ 2 * v * w) / s, D3 / s, 0]

/-- Evaluation of `d4PlusApproxMu2Printed`. -/
@[simp]
theorem d4PlusApproxMu2Printed_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    d4PlusApproxMu2Printed k p =
      let m := (k : ℝ) + 1; let u := p 0; let v := p 1; let w := p 2
      let D3 := m ^ 2 * v ^ 4 + 4 * m ^ 2 * w ^ 2 - 4 * m * u * v ^ 2 + 4 * u ^ 2
      let s := √D3 * √(D3 + m ^ 2 * v ^ 2)
      !₂[(m * v * (m * v ^ 2 - 2 * u)) / s, (2 * m ^ 2 * v * w) / s, D3 / s, 0] := by rfl

/-- Third orthonormal tangent vector `μ₃` (`_23022026_recovery.tex:2201`). -/
def d4PlusApproxMu3 (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  let m := (k : ℝ) + 1; let u := p 0; let v := p 1; let w := p 2
  let s3 := √(m ^ 2 * v ^ 4 + 4 * m ^ 2 * w ^ 2 - 4 * m * u * v ^ 2 + 4 * u ^ 2)
  !₂[(2 * m * w) / s3, (m * v ^ 2 - 2 * u) / s3, 0, 0]

/-- Evaluation of `d4PlusApproxMu3`. -/
@[simp]
theorem d4PlusApproxMu3_apply (k : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    d4PlusApproxMu3 k p =
      let m := (k : ℝ) + 1; let u := p 0; let v := p 1; let w := p 2
      let s3 := √(m ^ 2 * v ^ 4 + 4 * m ^ 2 * w ^ 2 - 4 * m * u * v ^ 2 + 4 * u ^ 2)
      !₂[(2 * m * w) / s3, (m * v ^ 2 - 2 * u) / s3, 0, 0] := by rfl

/-- **Section 6.6**: `{ν_k, μ₁, μ₂, μ₃}` is an orthonormal basis of `ℝ^4` whenever `D₃ > 0`. -/
theorem d4PlusApprox_orthonormal (k : ℕ) {p : EuclideanSpace ℝ (Fin 3)}
    (hD3 : 0 < d4PlusApproxD3 k p) :
    Orthonormal ℝ ![d4PlusApproxNu k p, d4PlusApproxMu1 k p,
      d4PlusApproxMu2 k p, d4PlusApproxMu3 k p] := by
  set m : ℝ := (k : ℝ) + 1; set u := p 0; set v := p 1; set w := p 2
  set D3 := m ^ 2 * v ^ 4 + 4 * m ^ 2 * w ^ 2 - 4 * m * u * v ^ 2 + 4 * u ^ 2
  set D2 := D3 + m ^ 2 * v ^ 2; set D1 := D2 + m ^ 2
  have hD3_pos : 0 < D3 := (by simp only [D3, d4PlusApproxD3_apply, m, u, v, w]; ring :
    D3 = d4PlusApproxD3 k p) ▸ hD3
  have hD2_pos : 0 < D2 := by positivity
  have hD1_pos : 0 < D1 := by positivity
  have hD1_alt : ((k : ℝ) + 1) ^ 2 * p 1 ^ 2 + 4 * ((k : ℝ) + 1) ^ 2 * p 2 ^ 2 +
      ((k : ℝ) + 1) ^ 2 + (((k : ℝ) + 1) * p 1 ^ 2 - 2 * p 0) ^ 2 = D1 := by
    dsimp [D1, D2, D3, m, u, v, w]; ring
  have hD2_alt : ((k : ℝ) + 1) ^ 2 * p 1 ^ 4 + ((k : ℝ) + 1) ^ 2 * p 1 ^ 2 +
      4 * ((k : ℝ) + 1) ^ 2 * p 2 ^ 2 - 4 * ((k : ℝ) + 1) * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2 = D2 := by
    dsimp [D2, D3, m, u, v, w]; ring
  have hD3_alt : ((k : ℝ) + 1) ^ 2 * p 1 ^ 4 + 4 * ((k : ℝ) + 1) ^ 2 * p 2 ^ 2 -
      4 * ((k : ℝ) + 1) * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2 = D3 := rfl
  set v₀ : EuclideanSpace ℝ (Fin 4) := !₂[m * v ^ 2 - 2 * u, -2 * m * w, -m * v, m]
  set v₁ : EuclideanSpace ℝ (Fin 4) := !₂[-m * (m * v ^ 2 - 2 * u), 2 * m ^ 2 * w, m ^ 2 * v, D2]
  set v₂ : EuclideanSpace ℝ (Fin 4) := !₂[m * v * (m * v ^ 2 - 2 * u), -2 * m ^ 2 * v * w, D3, 0]
  set v₃ : EuclideanSpace ℝ (Fin 4) := !₂[2 * m * w, m * v ^ 2 - 2 * u, 0, 0]
  have horth := orthonormal_scaled_basis4 (v₀ := v₀) (v₁ := v₁) (v₂ := v₂) (v₃ := v₃)
    (Real.sqrt_pos.mpr hD3_pos) (Real.sqrt_pos.mpr hD2_pos) (Real.sqrt_pos.mpr hD1_pos)
    (by rw [inner_eq_sum, Fin.sum_univ_four, Real.sq_sqrt hD1_pos.le]; simp [v₀, D1, D2, D3]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_four, Real.sq_sqrt hD2_pos.le, Real.sq_sqrt hD1_pos.le]
        simp [v₁, D1, D2, D3]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_four, Real.sq_sqrt hD3_pos.le, Real.sq_sqrt hD2_pos.le]
        simp [v₂, D2, D3]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_four, Real.sq_sqrt hD3_pos.le]; simp [v₃, D3]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_four]; simp [v₀, v₁, D2, D3]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_four]; simp [v₀, v₂, D3]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_four]; simp [v₀, v₃]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_four]; simp [v₁, v₂, D3]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_four]; simp [v₁, v₃]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_four]; simp [v₂, v₃]; ring)
  have hr0 : d4PlusApproxNu k p = (1 / √D1) • v₀ := by
    rw [d4PlusApproxNu_apply]; dsimp only; rw [hD1_alt]
    ext j; fin_cases j <;> simp [v₀, m, u, v, w] <;> ring
  have hr1 : d4PlusApproxMu1 k p = (1 / (√D2 * √D1)) • v₁ := by
    rw [d4PlusApproxMu1_apply]; dsimp only; rw [hD1_alt, hD2_alt]
    ext j; fin_cases j <;> simp [v₁, m, u, v, w] <;> ring
  have hr2 : d4PlusApproxMu2 k p = (1 / (√D3 * √D2)) • v₂ := by
    rw [d4PlusApproxMu2_apply]; dsimp only
    rw [hD3_alt, show D3 + ((k : ℝ) + 1) ^ 2 * p 1 ^ 2 = D2 from rfl]
    ext j; fin_cases j <;> simp [v₂, m, u, v, w] <;> ring
  have hr3 : d4PlusApproxMu3 k p = (1 / √D3) • v₃ := by
    rw [d4PlusApproxMu3_apply]; dsimp only; rw [hD3_alt]
    ext j; fin_cases j <;> simp [v₃, m, u, v, w] <;> ring
  rwa [show ![d4PlusApproxNu k p, d4PlusApproxMu1 k p, d4PlusApproxMu2 k p, d4PlusApproxMu3 k p] =
      ![(1 / √D1) • v₀, (1 / (√D2 * √D1)) • v₁, (1 / (√D3 * √D2)) • v₂, (1 / √D3) • v₃] by
    rw [hr0, hr1, hr2, hr3]]

/-- **Section 6.6 (Eq. (1) recovery)**:
`a_k ν_k + b₁ μ₁ + (b₂ / cos θ₁) μ₂ + (b₃ / (cos θ₁ cos θ₂)) μ₃ = f_k` whenever `D₃ > 0`. -/
theorem d4PlusApprox_recovery_eq1 (k : ℕ) {p : EuclideanSpace ℝ (Fin 3)}
    (hD3 : 0 < d4PlusApproxD3 k p) :
    d4PlusApproxHeight k p • d4PlusApproxNu k p +
      d4PlusApproxB1 k p • d4PlusApproxMu1 k p +
      (d4PlusApproxB2 k p / d4PlusApproxCosTheta1 k p) • d4PlusApproxMu2 k p +
      (d4PlusApproxB3 k p / (d4PlusApproxCosTheta1 k p * d4PlusApproxCosTheta2 k p)) •
        d4PlusApproxMu3 k p = d4PlusApprox k p := by
  set m : ℝ := (k : ℝ) + 1; set u := p 0; set v := p 1; set w := p 2
  set D3 := m ^ 2 * v ^ 4 + 4 * m ^ 2 * w ^ 2 - 4 * m * u * v ^ 2 + 4 * u ^ 2
  set D2 := D3 + m ^ 2 * v ^ 2; set D1 := D2 + m ^ 2
  have hm : m ≠ 0 := by positivity
  have hD3_pos : 0 < D3 := (by simp only [D3, d4PlusApproxD3_apply, m, u, v, w]; ring :
    D3 = d4PlusApproxD3 k p) ▸ hD3
  have hD2_pos : 0 < D2 := by positivity
  have hD1_pos : 0 < D1 := by positivity
  have hs3 : √D3 ≠ 0 := (Real.sqrt_pos.mpr hD3_pos).ne'
  have hs2 : √D2 ≠ 0 := (Real.sqrt_pos.mpr hD2_pos).ne'
  have hs1 : √D1 ≠ 0 := (Real.sqrt_pos.mpr hD1_pos).ne'
  have hD3_1 : ((k : ℝ) + 1) ^ 2 * p 1 ^ 4 + 4 * ((k : ℝ) + 1) ^ 2 * p 2 ^ 2 -
      4 * ((k : ℝ) + 1) * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2 = D3 := rfl
  have hD3_2 : ((k : ℝ) + 1) ^ 2 * (p 1 ^ 4 + 4 * p 2 ^ 2) -
      4 * ((k : ℝ) + 1) * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2 = D3 := by dsimp [D3, m, u, v, w]; ring
  have hD2_1 : ((k : ℝ) + 1) ^ 2 * p 1 ^ 4 + ((k : ℝ) + 1) ^ 2 * p 1 ^ 2 +
      4 * ((k : ℝ) + 1) ^ 2 * p 2 ^ 2 - 4 * ((k : ℝ) + 1) * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2 = D2 := by
    dsimp [D2, D3, m, u, v, w]; ring
  have hD2_2 : ((k : ℝ) + 1) ^ 2 * (p 1 ^ 4 + p 1 ^ 2 + 4 * p 2 ^ 2) -
      4 * ((k : ℝ) + 1) * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2 = D2 := by dsimp [D2, D3, m, u, v, w]; ring
  have hD1_1 : ((k : ℝ) + 1) ^ 2 * p 1 ^ 2 + 4 * ((k : ℝ) + 1) ^ 2 * p 2 ^ 2 +
      ((k : ℝ) + 1) ^ 2 + (((k : ℝ) + 1) * p 1 ^ 2 - 2 * p 0) ^ 2 = D1 := by
    dsimp [D1, D2, D3, m, u, v, w]; ring
  have hD1_2 : ((k : ℝ) + 1) ^ 2 * (p 1 ^ 4 + p 1 ^ 2 + 4 * p 2 ^ 2 + 1) -
      4 * ((k : ℝ) + 1) * p 0 * p 1 ^ 2 + 4 * p 0 ^ 2 = D1 := by
    dsimp [D1, D2, D3, m, u, v, w]; ring
  have hcos1 : d4PlusApproxCosTheta1 k p = √D2 / √D1 := by
    rw [d4PlusApproxCosTheta1_apply]; dsimp only; rw [hD2_1, show D2 + m ^ 2 = D1 from rfl]
    exact Real.sqrt_div hD2_pos.le D1
  have hcos2 : d4PlusApproxCosTheta2 k p = √D3 / √D2 := by rw [d4PlusApproxCosTheta2_apply]
  have hnu : inner ℝ (d4PlusApproxNu k p) (d4PlusApprox k p) = d4PlusApproxHeight k p := by
    rw [real_inner_comm, ← heightFunction_apply, d4PlusApproxHeight_eq]
  have hmu1 : inner ℝ (d4PlusApproxMu1 k p) (d4PlusApprox k p) = d4PlusApproxB1 k p := by
    rw [real_inner_comm, inner_eq_sum, Fin.sum_univ_four]
    simp only [d4PlusApprox_apply, d4PlusApproxMu1_apply, d4PlusApproxB1_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hD2_1, hD2_2, hD1_1, hD1_2]
    dsimp only [m, u, v, w] at hm ⊢
    field_simp [hm, hs2, hs1]; dsimp [D2, D3, m, u, v, w]; ring
  have hmu2 : inner ℝ (d4PlusApproxMu2 k p) (d4PlusApprox k p) =
      d4PlusApproxB2 k p / d4PlusApproxCosTheta1 k p := by
    rw [real_inner_comm, inner_eq_sum, Fin.sum_univ_four, hcos1]
    simp only [d4PlusApprox_apply, d4PlusApproxMu2_apply, d4PlusApproxB2_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hD3_1, hD3_2, show D3 + ((k : ℝ) + 1) ^ 2 * p 1 ^ 2 = D2 from rfl, hD1_2]
    dsimp only [m, u, v, w] at hm ⊢
    field_simp [hm, hs3, hs2, hs1]; dsimp [D3, m, u, v, w]; ring
  have hmu3 : inner ℝ (d4PlusApproxMu3 k p) (d4PlusApprox k p) =
      d4PlusApproxB3 k p / (d4PlusApproxCosTheta1 k p * d4PlusApproxCosTheta2 k p) := by
    rw [real_inner_comm, inner_eq_sum, Fin.sum_univ_four, hcos1, hcos2]
    simp only [d4PlusApprox_apply, d4PlusApproxMu3_apply, d4PlusApproxB3_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hD3_1, hD1_2]
    dsimp only [m, u, v, w] at hm ⊢
    field_simp [hm, hs3, hs2, hs1]; ring
  let frame := ![d4PlusApproxNu k p, d4PlusApproxMu1 k p,
    d4PlusApproxMu2 k p, d4PlusApproxMu3 k p]
  have horth : Orthonormal ℝ frame := d4PlusApprox_orthonormal k hD3
  let B : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
    (basisOfOrthonormalOfCardEqFinrank horth (by simp)).toOrthonormalBasis
      (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact horth)
  have hrep : ∑ i : Fin 4, inner ℝ (B i) (d4PlusApprox k p) • B i = d4PlusApprox k p :=
    B.sum_repr' (d4PlusApprox k p)
  have hB : ⇑B = frame := by
    simp only [B, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  rw [Fin.sum_univ_four] at hrep
  simp only [hB, frame, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hrep
  rw [hnu, hmu1, hmu2, hmu3] at hrep
  exact hrep

/-- **Section 6.6 erratum (printed frame signs)**: At `(k = 0, u = 1, v = 1, w = 1)`
(`m = 1`), printed `μ₁` (`_23022026_recovery.tex:2197`) and `μ₂`
(`_23022026_recovery.tex:2199`) are NOT orthogonal to `ν₀(1, 1, 1)`. -/
theorem d4PlusApprox_erratum_printed_frame :
    let p : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 1]
    inner ℝ (d4PlusApproxNu 0 p) (d4PlusApproxMu1Printed 0 p) ≠ 0 ∧
      inner ℝ (d4PlusApproxNu 0 p) (d4PlusApproxMu2Printed 0 p) ≠ 0 := by
  intro p
  have hs5 : √5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs6 : √6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs7 : √7 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [inner_eq_sum, Fin.sum_univ_four] at h
    simp only [d4PlusApproxNu_apply, d4PlusApproxMu1Printed_apply, p,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    norm_num at h; field_simp [hs6, hs7] at h; norm_num at h
  · rw [inner_eq_sum, Fin.sum_univ_four] at h
    simp only [d4PlusApproxNu_apply, d4PlusApproxMu2Printed_apply, p,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    norm_num at h; field_simp [hs5, hs6, hs7] at h; norm_num at h

/-- **Section 6.6 erratum (printed Eq. at `L2205`)**: At `(k = 0, u = 1, v = 1, w = 1)`, the
literal printed combination with `d4PlusApproxMu1Printed`, `d4PlusApproxMu2Printed`, and omitted
`1 / cos θ₁`, `1 / (cos θ₁ cos θ₂)` factors fails to recover `d4PlusApprox 0 !₂[1, 1, 1]`. -/
theorem d4PlusApprox_erratum_printed_recovery :
    let p : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 1]
    d4PlusApproxHeight 0 p • d4PlusApproxNu 0 p +
      d4PlusApproxB1 0 p • d4PlusApproxMu1Printed 0 p +
      d4PlusApproxB2 0 p • d4PlusApproxMu2Printed 0 p +
      d4PlusApproxB3 0 p • d4PlusApproxMu3 0 p ≠ d4PlusApprox 0 p := by
  intro p h
  have h1 := congr_arg (fun q : EuclideanSpace ℝ (Fin 4) => q 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, d4PlusApproxHeight_apply,
    d4PlusApproxNu_apply, d4PlusApproxB1_apply, d4PlusApproxMu1Printed_apply,
    d4PlusApproxB2_apply, d4PlusApproxMu2Printed_apply, d4PlusApproxB3_apply,
    d4PlusApproxMu3_apply, d4PlusApprox_apply, p,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
  norm_num at h1
  have hs5 : 0 < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hs6 : 0 < √6 := Real.sqrt_pos.mpr (by norm_num)
  have hs7 : 0 < √7 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsq7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hnum : 5 * √6 < 54 * √5 := by
    have : (5 * √6) ^ 2 < (54 * √5) ^ 2 := by nlinarith [hsq5, hsq6]
    nlinarith
  have hlt : 1 / (√5 * √7) < 54 / (5 * √6 * √7) := by
    rw [← sub_pos, show 54 / (5 * √6 * √7) - 1 / (√5 * √7) =
      (54 * √5 - 5 * √6) / (5 * √5 * √6 * √7) by field_simp [hs5.ne', hs6.ne', hs7.ne']]
    exact div_pos (sub_pos.mpr hnum) (by positivity)
  have hfirst : (-3 / √7) * (-2 / √7) + 45 / (√6 * √7) * (2 / (√6 * √7)) = 3 := by
    field_simp [hs6.ne', hs7.ne']; nlinarith [hsq6, hsq7]
  have hsecond : 27 / (√5 * √7) * (2 / (√5 * √6)) = 54 / (5 * √6 * √7) := by
    field_simp [hs5.ne', hs6.ne', hs7.ne']; nlinarith [hsq5]
  have heq : (-3 / √7) * (-2 / √7) + 45 / (√6 * √7) * (2 / (√6 * √7)) +
      27 / (√5 * √7) * (2 / (√5 * √6)) + (√7)⁻¹ * (-1 / √5) = 1 := by
    simpa [div_eq_mul_inv] using h1
  linarith [show (√7)⁻¹ * (-1 / √5) = -(1 / (√5 * √7)) by ring]

end Sec6_D4Plus

end Papers.arxiv_2602_19924

end
end
