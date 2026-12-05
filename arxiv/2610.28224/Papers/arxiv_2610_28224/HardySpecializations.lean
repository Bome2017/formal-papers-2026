module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Dózsa, Andrea Angino, Rolf Krause,
   Matthias Voigt, "Norm-optimal model order reduction in reproducing kernel Hilbert spaces",
   arXiv:2610.28224, https://arxiv.org/abs/2610.28224. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.ModelSpace
public import PaperLib.Analysis.Fourier.TakenakaMalmquist
public import Papers.arxiv_2610_28224.DiskHardy
public import Papers.arxiv_2610_28224.HalfPlaneHardySpecializations

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Hardy Space Specializations (`H_2(ℂ_+)` and `H_2(𝔻)`)

Entrypoint formalization of the continuous-time `H_2(ℂ_+)` and discrete-time `H_2(𝔻)`
optimality theorems from Section 3.2, Section 4 (`thm:specialCases`, `thm:equib`), and
Appendix A.1–A.2 (`app:equivMLc`, `app:specialCases`) of *Norm-optimal model order reduction in
reproducing kernel Hilbert spaces* (`arXiv:2610.28224`).

Re-exports `HalfPlaneHardySpecializations` (`differentiableAt_of_tendsto_inner_slope`,
`HalfPlaneHardy.contDiffOn_kernelSliceExt`, `HalfPlaneHardy.wirtingerDeriv_kernelSliceExt_eq_zero`,
`HalfPlaneHardy.laplace_conjWirtingerSlice_one`, `halfPlaneHardy_mlc`,
`halfPlaneHardy_orthoCondH2`, `halfPlaneHardy_equiv_mlc_ortho`, `halfPlaneHardy_specialCases_equiv`)
and proves the unit-disk `H_2(𝔻)` specializations:

- `DiskHardy.contDiffOn_kernelSliceExt`, `DiskHardy.wirtingerDeriv_kernelSliceExt_eq_zero`,
  `DiskHardy.iteratedWirtingerDeriv_one_eq_deriv`,
  `DiskHardy.conjWirtingerSlice_one_eq_genSzegoKernel`, `DiskHardy.eval_conjWirtingerSlice_one`;
- `diskHardy_mlc`: Meier–Luenberger necessary optimality conditions in `H_2(𝔻)`;
- `diskHardy_equib_eq_zero` (`thm:equib`): equilibrium optimality `F_G(λ̃) = 0` via Toeplitz
  Blaschke partial fractions into `V_r ⊔ D V_r`.
-/

@[expose] public section
noncomputable section

open Complex Filter InnerProductSpace Metric Set Submodule Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2610_28224

section DiskSpecializations

namespace DiskHardy

/-- The Szegő kernel slice map `z ↦ ρ_z` is `ℝ`-smooth (`C^∞`) on `𝔻 = Metric.ball 0 1`. -/
theorem contDiffOn_kernelSliceExt :
    ContDiffOn ℝ (⊤ : WithTop ℕ∞)
      (kernelSliceExt DiskHardy (Metric.ball 0 1)) (Metric.ball 0 1) := by
  let ψ : ℂ → DiskHardy := fun u ↦ kernelSliceExt DiskHardy (Metric.ball 0 1) (star u)
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) := by
    intro u hu
    let d₀ : ℂ := 1 - u * star u
    have hd₀ : d₀ ≠ 0 := by
      simpa [d₀, Complex.star_def, mul_comm u] using
        TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hu hu
    let L : ℂ := (d₀ ^ 2 + star u * (2 * u * d₀)) / d₀ ^ 4
    have hL : Tendsto (fun p : ℂ × ℂ ↦
        (d₀ * (d₀ - star u * p.2) +
          star u * (u * (d₀ - star u * p.2) + (u + p.2) * (d₀ - u * star p.1))) /
        ((1 - (u + p.2) * (star u + star p.1)) * (1 - u * (star u + star p.1)) *
          d₀ * (1 - (u + p.2) * star u)))
        (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 L) := by
      have hcont : ContinuousAt (fun p : ℂ × ℂ ↦
          (d₀ * (d₀ - star u * p.2) +
            star u * (u * (d₀ - star u * p.2) + (u + p.2) * (d₀ - u * star p.1))) /
          ((1 - (u + p.2) * (star u + star p.1)) * (1 - u * (star u + star p.1)) *
            d₀ * (1 - (u + p.2) * star u))) (0, 0) := by
        refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
        simp only [star_zero, add_zero]
        have hdd : (1 - u * star u) = d₀ := rfl
        rw [hdd]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd₀ hd₀) hd₀) hd₀
      have hlim : Tendsto (fun p : ℂ × ℂ ↦
          (d₀ * (d₀ - star u * p.2) +
            star u * (u * (d₀ - star u * p.2) + (u + p.2) * (d₀ - u * star p.1))) /
          ((1 - (u + p.2) * (star u + star p.1)) * (1 - u * (star u + star p.1)) *
            d₀ * (1 - (u + p.2) * star u))) (𝓝 (0, 0)) (𝓝 L) := by
        convert hcont.tendsto using 2
        simp only [star_zero, add_zero]
        have hdd : (1 - u * star u) = d₀ := rfl
        rw [hdd]
        dsimp only [L]
        ring
      have hle : (𝓝[≠] (0 : ℂ) ×ˢ 𝓝[≠] (0 : ℂ)) ≤ 𝓝 (0, 0) := by
        rw [nhds_prod_eq]
        exact Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
      exact hlim.mono_left hle
    have hSlope : Tendsto
        (fun p : ℂ × ℂ ↦ ⟪p.1⁻¹ • (ψ (u + p.1) - ψ u), p.2⁻¹ • (ψ (u + p.2) - ψ u)⟫_ℂ)
        (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 L) := by
      have hnh : ∀ᶠ p : ℂ × ℂ in 𝓝[≠] 0 ×ˢ 𝓝[≠] 0,
          p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
            u + p.1 ∈ Metric.ball (0 : ℂ) 1 ∧ u + p.2 ∈ Metric.ball (0 : ℂ) 1 := by
        have hnh1 : ∀ᶠ x : ℂ in 𝓝[≠] 0, x ≠ 0 ∧ u + x ∈ Metric.ball (0 : ℂ) 1 := by
          refine Filter.Eventually.and self_mem_nhdsWithin ?_
          have hc : ContinuousAt (fun x : ℂ ↦ u + x) 0 := continuousAt_const.add continuousAt_id
          exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually
            (isOpen_ball.mem_nhds (by simpa using hu))
        exact (hnh1.prod_inl _).and (hnh1.prod_inr _) |>.mono fun p ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ ↦
          ⟨h1a, h2a, h1b, h2b⟩
      refine hL.congr' (hnh.mono fun p ⟨hp1, hp2, hup1, hup2⟩ ↦ ?_)
      have hker : ∀ {w₁ w₂ : ℂ}, w₁ ∈ Metric.ball (0 : ℂ) 1 →
          w₂ ∈ Metric.ball (0 : ℂ) 1 → ⟪ψ w₁, ψ w₂⟫_ℂ = (1 - w₂ * star w₁)⁻¹ := by
        intro w₁ w₂ hw₁ hw₂
        have hw₁s : star w₁ ∈ Metric.ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hw₁
        have hw₂s : star w₂ ∈ Metric.ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hw₂
        dsimp only [ψ]
        rw [kernelSliceExt_apply_mem hw₁s, kernelSliceExt_apply_mem hw₂s,
          RKHS.inner_scalarKer_left, scalarKer_diskHardy_apply, star_star]
      dsimp only
      rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
        hker hup1 hup2, hker hup1 hu, hker hu hup2, hker hu hu]
      have hd1 : 1 - (u + p.2) * (star u + star p.1) ≠ 0 := by
        rw [← star_add, mul_comm (u + p.2)]
        simpa [Complex.star_def] using
          TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hup2 hup1
      have hd2 : 1 - u * (star u + star p.1) ≠ 0 := by
        rw [← star_add, mul_comm u]
        simpa [Complex.star_def] using
          TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hu hup1
      have hd3 : 1 - (u + p.2) * star u ≠ 0 := by
        rw [mul_comm (u + p.2)]
        simpa [Complex.star_def] using
          TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hup2 hu
      have hp1s : star p.1 ≠ 0 := fun h ↦ hp1 (star_injective (by simpa using h))
      rw [star_add, map_inv₀, ← Complex.star_def]
      set q1 : ℂ := 1 - (u + p.2) * (star u + star p.1)
      set q2 : ℂ := 1 - u * (star u + star p.1)
      set q3 : ℂ := 1 - (u + p.2) * star u
      set D : ℂ := star p.1 * p.2 * q1 * q2 * d₀ * q3
      have hD : D ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hp1s hp2) hd1) hd2) hd₀) hd3
      refine mul_right_cancel₀ hD ?_
      have hs1 : (star p.1)⁻¹ * star p.1 = 1 := inv_mul_cancel₀ hp1s
      have hs2 : p.2⁻¹ * p.2 = 1 := inv_mul_cancel₀ hp2
      have hq0 : d₀⁻¹ * d₀ = 1 := inv_mul_cancel₀ hd₀
      have hq1 : q1⁻¹ * q1 = 1 := inv_mul_cancel₀ hd1
      have hq2 : q2⁻¹ * q2 = 1 := inv_mul_cancel₀ hd2
      have hq3 : q3⁻¹ * q3 = 1 := inv_mul_cancel₀ hd3
      have huu : 1 - u * star u = d₀ := rfl
      rw [huu]
      have hL :
          (d₀ * (d₀ - star u * p.2) +
              star u * (u * (d₀ - star u * p.2) + (u + p.2) * (d₀ - u * star p.1))) /
            (q1 * q2 * d₀ * q3) * D =
          (d₀ * (d₀ - star u * p.2) +
              star u * (u * (d₀ - star u * p.2) + (u + p.2) * (d₀ - u * star p.1))) *
            (star p.1 * p.2) := by
        calc
          _ = (d₀ * (d₀ - star u * p.2) +
                  star u * (u * (d₀ - star u * p.2) + (u + p.2) * (d₀ - u * star p.1))) *
                (star p.1 * p.2) * (q1⁻¹ * q1) * (q2⁻¹ * q2) * (d₀⁻¹ * d₀) * (q3⁻¹ * q3) := by
              simp only [D, div_eq_mul_inv, mul_inv_rev]; ring
          _ = _ := by rw [hq1, hq2, hq0, hq3]; ring
      have hR :
          (star p.1)⁻¹ * (p.2⁻¹ * (q1⁻¹ - q2⁻¹ - (q3⁻¹ - d₀⁻¹))) * D =
          (q2 * d₀ * q3 - q1 * d₀ * q3 - (q1 * q2 * d₀ - q1 * q2 * q3)) := by
        calc
          _ = q2 * d₀ * q3 * ((star p.1)⁻¹ * star p.1) * (p.2⁻¹ * p.2) * (q1⁻¹ * q1) -
              q1 * d₀ * q3 * ((star p.1)⁻¹ * star p.1) * (p.2⁻¹ * p.2) * (q2⁻¹ * q2) -
              (q1 * q2 * d₀ * ((star p.1)⁻¹ * star p.1) * (p.2⁻¹ * p.2) * (q3⁻¹ * q3) -
               q1 * q2 * q3 * ((star p.1)⁻¹ * star p.1) * (p.2⁻¹ * p.2) * (d₀⁻¹ * d₀)) := by
              simp only [D]; ring
          _ = _ := by rw [hs1, hs2, hq1, hq2, hq3, hq0]; ring
      rw [hL, hR]
      dsimp only [q1, q2, q3, d₀]
      ring
    exact (differentiableAt_of_tendsto_inner_slope ψ u L hSlope).differentiableWithinAt
  have hψ_cd : ContDiffOn ℝ (⊤ : WithTop ℕ∞) ψ (Metric.ball 0 1) :=
    (hψ_diff.contDiffOn isOpen_ball).restrict_scalars ℝ
  have heq : kernelSliceExt DiskHardy (Metric.ball 0 1) = fun z ↦ ψ (Complex.conjCLE z) :=
    funext fun z ↦ by
      dsimp only [ψ]
      rw [Complex.conjCLE_apply, ← Complex.star_def, star_star]
  rw [heq]
  exact hψ_cd.comp Complex.conjCLE.contDiff.contDiffOn fun z hz ↦ by
    simpa [mem_ball_zero_iff] using hz

/-- The Szegő kernel slice map on `𝔻` is antiholomorphic:
`wirtingerDeriv (kernelSliceExt DiskHardy (ball 0 1)) z 1 = 0`. -/
theorem wirtingerDeriv_kernelSliceExt_eq_zero :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      TauCeti.wirtingerDeriv (kernelSliceExt DiskHardy (Metric.ball 0 1)) z 1 = 0 :=
  wirtingerDeriv_kernelSliceExt_eq_zero_of_differentiableOn isOpen_ball
    fun G ↦ G.differentiableOn_eval.congr fun _ hz ↦ evalExt_apply_mem G hz

/-- On `𝔻`, the first Wirtinger derivative `iteratedWirtingerDeriv ... G 1 w` equals
`deriv G.eval w`. -/
theorem iteratedWirtingerDeriv_one_eq_deriv (G : DiskHardy) {w : ℂ} (hw : w ∈ Metric.ball 0 1) :
    iteratedWirtingerDeriv DiskHardy (Metric.ball 0 1) G 1 w = deriv G.eval w := by
  rw [iteratedWirtingerDeriv_succ, show iteratedWirtingerDeriv DiskHardy (Metric.ball 0 1) G 0 =
    evalExt DiskHardy (Metric.ball 0 1) G from rfl]
  have hev : evalExt DiskHardy (Metric.ball 0 1) G =ᶠ[𝓝 w] G.eval :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun z hz ↦ evalExt_apply_mem G hz
  have hdiff : DifferentiableAt ℂ G.eval w :=
    (G.differentiableOn_eval w hw).differentiableAt (isOpen_ball.mem_nhds hw)
  rw [hev.wirtingerDeriv_eq, hdiff.wirtingerDeriv_eq_fderiv, hdiff.hasDerivAt.hasFDerivAt.fderiv]
  simp

/-- Identification of the first conjugate Wirtinger Szegő slice with the generalized Szegő
kernel `TauCeti.HardySpace.genSzegoKernel w 1`. -/
theorem conjWirtingerSlice_one_eq_genSzegoKernel (w : ↥(Metric.ball (0 : ℂ) 1)) :
    conjWirtingerSlice DiskHardy (Metric.ball 0 1) 1 w.1 =
      ⟨TauCeti.HardySpace.genSzegoKernel w 1⟩ := by
  have hcd1 : DifferentiableAt ℝ (kernelSliceExt DiskHardy (Metric.ball 0 1)) w.1 :=
    (contDiffOn_kernelSliceExt.contDiffAt (isOpen_ball.mem_nhds w.2)).differentiableAt (by simp)
  refine ext_inner_right ℂ fun G ↦ ?_
  rw [inner_conjWirtingerSlice_eq isOpen_ball w.2 hcd1 G, iteratedWirtingerDeriv_one_eq_deriv G w.2]
  change _ = ⟪TauCeti.HardySpace.genSzegoKernel w 1, G.val⟫_ℂ
  rw [TauCeti.HardySpace.inner_genSzegoKernel w 1 G.val, Nat.factorial_one, Nat.cast_one, inv_one,
    one_mul, iteratedDeriv_one]
  rfl

/-- Explicit disk evaluation of `conjWirtingerSlice DiskHardy (ball 0 1) 1 w.1`:
`z ↦ z / (1 - conj w * z)^2`. -/
theorem eval_conjWirtingerSlice_one (w : ↥(Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (conjWirtingerSlice DiskHardy (Metric.ball 0 1) 1 w.1).eval z =
      z / (1 - star w.1 * z) ^ 2 := by
  rw [conjWirtingerSlice_one_eq_genSzegoKernel]
  change (TauCeti.HardySpace.genSzegoKernel w 1).diskFunction z = _
  rw [TauCeti.HardySpace.diskFunction_genSzegoKernel w 1 (mem_ball_zero_iff.mp hz), pow_one,
    Complex.star_def]

end DiskHardy

/-- Meier–Luenberger necessary optimality conditions in `H_2(𝔻)`. -/
theorem diskHardy_mlc {r : ℕ} (G Gr : DiskHardy)
    {lam : Fin r → ↥(Metric.ball (0 : ℂ) 1)} (hlam : Function.Injective lam)
    {γ : Fin r → ℂ} (hGr : Gr = ∑ j : Fin r, γ j • szegoKer (lam j))
    (hmin : IsLocalMinOn (morError G) (genModelSpace DiskHardy (Metric.ball 0 1) r) Gr)
    (j : Fin r) :
    Gr.eval (lam j).1 = G.eval (lam j).1 ∧ deriv Gr.eval (lam j).1 = deriv G.eval (lam j).1 := by
  have hGr' : Gr = ∑ l : Fin r, γ l • RKHS.scalarKer DiskHardy (lam l) := by
    rw [hGr]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [scalarKer_diskHardy_eq]
  by_cases hγ : ∀ l : Fin r, γ l ≠ 0
  · have hGr1 : Gr = ∑ l : Fin r, ∑ i ∈ Finset.range 1,
        (fun a _ ↦ γ a) l i •
          conjWirtingerSlice DiskHardy (Metric.ball 0 1) i (lam l).1 := by
      rw [hGr']
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [conjWirtingerSlice_zero, kernelSliceExt_apply_mem (lam l).2]
    have hmin1 : IsLocalMinOn (morError G)
        (genModelSpaceDiff DiskHardy (Metric.ball 0 1) r 1) Gr := by
      rwa [← genModelSpace_eq_genModelSpaceDiff_one]
    have hmlc := mlcRKHS_full (m := 1) (r := r) (k := r) isOpen_ball
      (DiskHardy.contDiffOn_kernelSliceExt.of_le le_top)
      DiskHardy.wirtingerDeriv_kernelSliceExt_eq_zero G Gr hlam
      (fun _ ↦ ⟨le_rfl, le_rfl⟩) (by simp) (fun l ↦ by simpa using hγ l) hGr1 hmin1 j
    have h0 := hmlc 0 (Nat.zero_le 1)
    have h1 := hmlc 1 le_rfl
    rw [iteratedWirtingerDeriv_zero, iteratedWirtingerDeriv_zero,
      evalExt_apply_mem G (lam j).2, evalExt_apply_mem Gr (lam j).2] at h0
    rw [DiskHardy.iteratedWirtingerDeriv_one_eq_deriv G (lam j).2,
      DiskHardy.iteratedWirtingerDeriv_one_eq_deriv Gr (lam j).2] at h1
    exact ⟨h0.symm, h1.symm⟩
  · push Not at hγ
    rcases hγ with ⟨j₀, hj₀⟩
    rw [localMin_eq_of_coeff_zero G Gr hlam hGr' hmin hj₀]
    exact ⟨rfl, rfl⟩

private lemma blaschke_szego_partial_fraction {b c z : ℂ} (hne : star b - star c ≠ 0)
    (hdb : 1 - star b * z ≠ 0) (hdc : 1 - star c * z ≠ 0) :
    ((z - b) / (1 - star b * z)) * (1 - star c * z)⁻¹ =
      ((1 - star b * b) / (star b - star c)) * (1 - star b * z)⁻¹ +
        (-b - (1 - star b * b) / (star b - star c)) * (1 - star c * z)⁻¹ := by
  refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hdb hdc) hne) ?_
  set v : ℂ := 1 - star b * z
  set w : ℂ := 1 - star c * z
  set d : ℂ := star b - star c
  have hv : v⁻¹ * v = 1 := inv_mul_cancel₀ hdb
  have hw : w⁻¹ * w = 1 := inv_mul_cancel₀ hdc
  have hd : d⁻¹ * d = 1 := inv_mul_cancel₀ hne
  have hL : ((z - b) / v) * w⁻¹ * (v * w * d) = (z - b) * d := by
    calc ((z - b) / v) * w⁻¹ * (v * w * d)
        = (z - b) * d * (v⁻¹ * v) * (w⁻¹ * w) := by rw [div_eq_mul_inv]; ring
      _ = (z - b) * d := by rw [hv, hw, mul_one, mul_one]
  have hR1 : ((1 - star b * b) / d) * v⁻¹ * (v * w * d) = (1 - star b * b) * w := by
    calc ((1 - star b * b) / d) * v⁻¹ * (v * w * d)
        = (1 - star b * b) * w * (v⁻¹ * v) * (d⁻¹ * d) := by rw [div_eq_mul_inv]; ring
      _ = (1 - star b * b) * w := by rw [hv, hd, mul_one, mul_one]
  have hR2 : (-b - (1 - star b * b) / d) * w⁻¹ * (v * w * d) =
      -b * v * d - (1 - star b * b) * v := by
    calc (-b - (1 - star b * b) / d) * w⁻¹ * (v * w * d)
        = (-b * v * d) * (w⁻¹ * w) - (1 - star b * b) * v * (w⁻¹ * w) * (d⁻¹ * d) := by
          rw [div_eq_mul_inv]; ring
      _ = -b * v * d - (1 - star b * b) * v := by rw [hw, hd]; ring
  rw [add_mul, hL, hR1, hR2]
  dsimp only [v, w, d]
  ring

private lemma blaschke_genSzego_partial_fraction {a b z : ℂ} (hne : star b - star a ≠ 0)
    (hda : 1 - star a * z ≠ 0) (hdb : 1 - star b * z ≠ 0) :
    ((z - b) / (1 - star b * z)) * (z / (1 - star a * z) ^ 2) =
      ((1 - b * star b) / (star b - star a) ^ 2) * (1 - star b * z)⁻¹ +
        (-((1 - b * star b) / (star b - star a) ^ 2)) * (1 - star a * z)⁻¹ +
        (-b - (1 - b * star b) / (star b - star a)) * (z / (1 - star a * z) ^ 2) := by
  refine mul_right_cancel₀
    (mul_ne_zero (mul_ne_zero hdb (pow_ne_zero 2 hda)) (pow_ne_zero 2 hne)) ?_
  set u : ℂ := 1 - star a * z
  set v : ℂ := 1 - star b * z
  set d : ℂ := star b - star a
  have hu : u⁻¹ * u = 1 := inv_mul_cancel₀ hda
  have hv : v⁻¹ * v = 1 := inv_mul_cancel₀ hdb
  have hd : d⁻¹ * d = 1 := inv_mul_cancel₀ hne
  have hL : ((z - b) / v) * (z / u ^ 2) * (v * u ^ 2 * d ^ 2) = (z - b) * z * d ^ 2 := by
    calc ((z - b) / v) * (z / u ^ 2) * (v * u ^ 2 * d ^ 2)
        = (z - b) * z * d ^ 2 * (v⁻¹ * v) * (u⁻¹ * u) ^ 2 := by
          simp only [div_eq_mul_inv, ← inv_pow]; ring
      _ = (z - b) * z * d ^ 2 := by rw [hv, hu]; ring
  have hR1 : ((1 - b * star b) / d ^ 2) * v⁻¹ * (v * u ^ 2 * d ^ 2) = (1 - b * star b) * u ^ 2 := by
    calc ((1 - b * star b) / d ^ 2) * v⁻¹ * (v * u ^ 2 * d ^ 2)
        = (1 - b * star b) * u ^ 2 * (v⁻¹ * v) * (d⁻¹ * d) ^ 2 := by
          simp only [div_eq_mul_inv, ← inv_pow]; ring
      _ = (1 - b * star b) * u ^ 2 := by rw [hv, hd]; ring
  have hR2 : (-((1 - b * star b) / d ^ 2)) * u⁻¹ * (v * u ^ 2 * d ^ 2) =
      -(1 - b * star b) * u * v := by
    calc (-((1 - b * star b) / d ^ 2)) * u⁻¹ * (v * u ^ 2 * d ^ 2)
        = -(1 - b * star b) * u * v * (u⁻¹ * u) * (d⁻¹ * d) ^ 2 := by
          simp only [div_eq_mul_inv, ← inv_pow]; ring
      _ = -(1 - b * star b) * u * v := by rw [hu, hd]; ring
  have hR3 : (-b - (1 - b * star b) / d) * (z / u ^ 2) * (v * u ^ 2 * d ^ 2) =
      -b * z * v * d ^ 2 - (1 - b * star b) * z * v * d := by
    calc (-b - (1 - b * star b) / d) * (z / u ^ 2) * (v * u ^ 2 * d ^ 2)
        = (-b * z * v * d ^ 2) * (u⁻¹ * u) ^ 2 -
            (1 - b * star b) * z * v * d * (u⁻¹ * u) ^ 2 * (d⁻¹ * d) := by
          simp only [div_eq_mul_inv, ← inv_pow]; ring
      _ = -b * z * v * d ^ 2 - (1 - b * star b) * z * v * d := by
        rw [hu, hd]; ring
  rw [add_mul, add_mul, hL, hR1, hR2, hR3]
  dsimp only [u, v, d]
  ring

private lemma blaschke_toeplitz_mem_model {r : ℕ}
    {lamtilde : Fin r → ↥(Metric.ball (0 : ℂ) 1)}
    (hlam : Function.Injective lamtilde) (j : Fin r) :
    (⟨TauCeti.toeplitz (TauCeti.finiteBlaschkeLp lamtilde)
      (TauCeti.HardySpace.reproducingKernel (lamtilde j))⟩ : DiskHardy) ∈
      modelSubspaceDiff DiskHardy (Metric.ball 0 1) lamtilde (fun _ ↦ 1) ⊔
        derivModelSubspaceDiff DiskHardy (Metric.ball 0 1) lamtilde (fun _ ↦ 1) := by
  let V_S : Finset (Fin r) → Submodule ℂ DiskHardy := fun S ↦
    Submodule.span ℂ {v : DiskHardy | ∃ k ∈ insert j S, v = szegoKer (lamtilde k)}
  let W : Submodule ℂ DiskHardy :=
    Submodule.span ℂ {conjWirtingerSlice DiskHardy (Metric.ball 0 1) 1 (lamtilde j).1}
  have hind : ∀ S : Finset (Fin r), j ∉ S → ∃ u ∈ V_S S ⊔ W, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      u.eval z = (∏ l ∈ insert j S, TauCeti.blaschkeFactorDisk (lamtilde l).1 z) *
        (1 - star (lamtilde j).1 * z)⁻¹ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      let a : ℂ := (lamtilde j).1
      let u : DiskHardy := (-a) • szegoKer (lamtilde j) +
        (1 - star a * a) • conjWirtingerSlice DiskHardy (Metric.ball 0 1) 1 a
      refine ⟨u, Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_), ?_⟩
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.mem_insert_self j ∅, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · intro z hz
        have hden : 1 - star a * z ≠ 0 := by
          simpa [Complex.star_def, a] using
            TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz (lamtilde j).2
        dsimp only [u]
        rw [DiskHardy.eval_add _ _ hz, DiskHardy.eval_smul, DiskHardy.eval_smul,
          eval_szegoKer (lamtilde j) hz, DiskHardy.eval_conjWirtingerSlice_one (lamtilde j) hz,
          Finset.prod_insert (Finset.notMem_empty j), Finset.prod_empty, mul_one,
          TauCeti.blaschkeFactorDisk_def, ← Complex.star_def]
        field_simp [hden]
        ring
    | @insert i S hiS ih =>
      intro hj_ins
      have hij : i ≠ j := fun h ↦ hj_ins (h ▸ Finset.mem_insert_self i S)
      have hjS : j ∉ S := fun h ↦ hj_ins (Finset.mem_insert_of_mem h)
      rcases ih hjS with ⟨u, hu_mem, hu_ev⟩
      let M : DiskHardy →ₗ[ℂ] DiskHardy :=
        { toFun := fun f ↦ ⟨TauCeti.toeplitz (TauCeti.blaschkeFactorLp (lamtilde i)) f.val⟩
          map_add' := fun f g ↦ by ext1; exact (TauCeti.toeplitz _).map_add f.val g.val
          map_smul' := fun c f ↦ by ext1; exact (TauCeti.toeplitz _).map_smul c f.val }
      have hM_ev : ∀ (f : DiskHardy) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
          (M f).eval z = TauCeti.blaschkeFactorDisk (lamtilde i).1 z * f.eval z := fun f z hz ↦
        TauCeti.diskFunction_toeplitz_blaschkeFactorLp (lamtilde i) f.val (mem_ball_zero_iff.mp hz)
      let Tgt : Submodule ℂ DiskHardy := V_S (insert i S) ⊔ W
      have hV_le : V_S S ≤ Submodule.comap M Tgt := by
        rw [Submodule.span_le]
        rintro _ ⟨k, hk, rfl⟩
        have hki : k ≠ i := by
          rintro rfl
          rcases Finset.mem_insert.mp hk with h1 | h2
          · exact hij h1
          · exact hiS h2
        have hne : star (lamtilde i).1 - star (lamtilde k).1 ≠ 0 := fun h ↦
          hki (hlam (Subtype.ext (star_injective (sub_eq_zero.mp h).symm)))
        let b : ℂ := (lamtilde i).1
        let c : ℂ := (lamtilde k).1
        let A : ℂ := (1 - star b * b) / (star b - star c)
        let B : ℂ := -b - A
        have hMeq : M (szegoKer (lamtilde k)) =
            A • szegoKer (lamtilde i) + B • szegoKer (lamtilde k) := by
          refine RKHS.ext fun z ↦ ?_
          change (M (szegoKer (lamtilde k))).eval z.1 =
            (A • szegoKer (lamtilde i) + B • szegoKer (lamtilde k)).eval z.1
          rw [hM_ev _ z.2, DiskHardy.eval_add _ _ z.2, DiskHardy.eval_smul, DiskHardy.eval_smul,
            eval_szegoKer (lamtilde k) z.2, eval_szegoKer (lamtilde i) z.2,
            TauCeti.blaschkeFactorDisk_def, ← Complex.star_def]
          have hdb : 1 - star b * z.1 ≠ 0 := by
            simpa [Complex.star_def, b] using
              TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball z.2 (lamtilde i).2
          have hdc : 1 - star c * z.1 ≠ 0 := by
            simpa [Complex.star_def, c] using
              TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball z.2 (lamtilde k).2
          exact blaschke_szego_partial_fraction hne hdb hdc
        change M (szegoKer (lamtilde k)) ∈ Tgt
        rw [hMeq]
        refine Tgt.add_mem (Tgt.smul_mem A (Submodule.mem_sup_left ?_))
          (Tgt.smul_mem B (Submodule.mem_sup_left ?_))
        · exact Submodule.subset_span
            ⟨i, Finset.mem_insert_of_mem (Finset.mem_insert_self i S), rfl⟩
        · exact Submodule.subset_span ⟨k, by
            rcases Finset.mem_insert.mp hk with rfl | hkS
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hkS), rfl⟩
      have hW_le : W ≤ Submodule.comap M Tgt := by
        rw [Submodule.span_le]
        rintro _ rfl
        have hne : star (lamtilde i).1 - star (lamtilde j).1 ≠ 0 := fun h ↦
          hij (hlam (Subtype.ext (star_injective (sub_eq_zero.mp h))))
        let a : ℂ := (lamtilde j).1
        let b : ℂ := (lamtilde i).1
        let d : ℂ := star b - star a
        let c₁ : ℂ := (1 - b * star b) / d ^ 2
        let c₂ : ℂ := -c₁
        let c₃ : ℂ := -b - (1 - b * star b) / d
        have hMeq : M (conjWirtingerSlice DiskHardy (Metric.ball 0 1) 1 a) =
            c₁ • szegoKer (lamtilde i) + c₂ • szegoKer (lamtilde j) +
              c₃ • conjWirtingerSlice DiskHardy (Metric.ball 0 1) 1 a := by
          refine RKHS.ext fun z ↦ ?_
          change (M (conjWirtingerSlice DiskHardy (Metric.ball 0 1) 1 a)).eval z.1 =
            (c₁ • szegoKer (lamtilde i) + c₂ • szegoKer (lamtilde j) +
              c₃ • conjWirtingerSlice DiskHardy (Metric.ball 0 1) 1 a).eval z.1
          rw [hM_ev _ z.2, DiskHardy.eval_add _ _ z.2, DiskHardy.eval_add _ _ z.2,
            DiskHardy.eval_smul, DiskHardy.eval_smul, DiskHardy.eval_smul,
            eval_szegoKer (lamtilde i) z.2, eval_szegoKer (lamtilde j) z.2,
            DiskHardy.eval_conjWirtingerSlice_one (lamtilde j) z.2,
            TauCeti.blaschkeFactorDisk_def, ← Complex.star_def]
          have hda : 1 - star a * z.1 ≠ 0 := by
            simpa [Complex.star_def, a] using
              TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball z.2 (lamtilde j).2
          have hdb : 1 - star b * z.1 ≠ 0 := by
            simpa [Complex.star_def, b] using
              TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball z.2 (lamtilde i).2
          exact blaschke_genSzego_partial_fraction hne hda hdb
        change M (conjWirtingerSlice DiskHardy (Metric.ball 0 1) 1 a) ∈ Tgt
        rw [hMeq]
        refine Tgt.add_mem (Tgt.add_mem (Tgt.smul_mem c₁ (Submodule.mem_sup_left ?_))
          (Tgt.smul_mem c₂ (Submodule.mem_sup_left ?_)))
          (Tgt.smul_mem c₃ (Submodule.mem_sup_right ?_))
        · exact Submodule.subset_span
            ⟨i, Finset.mem_insert_of_mem (Finset.mem_insert_self i S), rfl⟩
        · exact Submodule.subset_span ⟨j, Finset.mem_insert_self j _, rfl⟩
        · exact Submodule.subset_span (Set.mem_singleton _)
      have hMu_mem : M u ∈ Tgt := (sup_le hV_le hW_le) hu_mem
      refine ⟨M u, hMu_mem, fun z hz ↦ ?_⟩
      have hins : i ∉ insert j S := by simp [hij, hiS]
      rw [hM_ev u hz, hu_ev z hz, Finset.insert_comm j i S, Finset.prod_insert hins]
      ring
  rcases hind (Finset.univ.erase j) (Finset.notMem_erase j Finset.univ) with ⟨u, hu_mem, hu_ev⟩
  have hu_eq : u = ⟨TauCeti.toeplitz (TauCeti.finiteBlaschkeLp lamtilde)
      (TauCeti.HardySpace.reproducingKernel (lamtilde j))⟩ := by
    refine RKHS.ext fun z ↦ ?_
    change u.eval z.1 = (TauCeti.toeplitz (TauCeti.finiteBlaschkeLp lamtilde)
      (TauCeti.HardySpace.reproducingKernel (lamtilde j))).diskFunction z.1
    rw [hu_ev z.1 z.2, Finset.insert_erase (Finset.mem_univ j),
      TauCeti.diskFunction_toeplitz_finiteBlaschkeLp lamtilde _ (mem_ball_zero_iff.mp z.2),
      TauCeti.HardySpace.diskFunction_reproducingKernel (lamtilde j) (mem_ball_zero_iff.mp z.2),
      TauCeti.finiteBlaschkeDisk_def, ← Complex.star_def]
  rw [← hu_eq]
  have hV_sub : V_S (Finset.univ.erase j) ≤
      modelSubspaceDiff DiskHardy (Metric.ball 0 1) lamtilde (fun _ ↦ 1) := by
    rw [modelSubspaceDiff_def]
    refine Submodule.span_mono ?_
    rintro _ ⟨k, _, rfl⟩
    exact ⟨k, 0, zero_lt_one, by
      rw [conjWirtingerSlice_zero, kernelSliceExt_apply_mem (lamtilde k).2,
        scalarKer_diskHardy_eq]⟩
  have hW_sub : W ≤
      derivModelSubspaceDiff DiskHardy (Metric.ball 0 1) lamtilde (fun _ ↦ 1) := by
    rw [derivModelSubspaceDiff_def]
    refine Submodule.span_mono ?_
    rintro _ rfl
    exact ⟨j, 0, zero_lt_one, rfl⟩
  exact sup_le_sup hV_sub hW_sub hu_mem

/-- Equilibrium necessary optimality condition in `H_2(𝔻)` (`thm:equib`): if
`G_r = ∑ j, γtilde j • ρ_{lamtilde j}` is a local minimizer of `morError G` over
`genModelSpace DiskHardy (ball 0 1) r` with distinct centers `lamtilde`, then
`F_G(lamtilde) = 0`. -/
theorem diskHardy_equib_eq_zero {n r : ℕ} (γ : Fin n → ℂ)
    (lam : Fin n → ↥(Metric.ball (0 : ℂ) 1)) {lamtilde : Fin r → ↥(Metric.ball (0 : ℂ) 1)}
    (hlam : Function.Injective lamtilde) {γtilde : Fin r → ℂ}
    (hmin : IsLocalMinOn (morError (∑ k : Fin n, γ k • szegoKer (lam k)))
      (genModelSpace DiskHardy (Metric.ball 0 1) r)
      (∑ j : Fin r, γtilde j • szegoKer (lamtilde j)))
    (j : Fin r) :
    diskEquibFun γ lam lamtilde j = 0 := by
  let G : DiskHardy := ∑ k : Fin n, γ k • szegoKer (lam k)
  let Gr : DiskHardy := ∑ k : Fin r, γtilde k • szegoKer (lamtilde k)
  let uj : DiskHardy := ⟨TauCeti.toeplitz (TauCeti.finiteBlaschkeLp lamtilde)
    (TauCeti.HardySpace.reproducingKernel (lamtilde j))⟩
  have huj_Gr : ⟪uj, Gr⟫_ℂ = 0 := by
    have hGr_val : Gr.val =
        ∑ k : Fin r, γtilde k • TauCeti.HardySpace.reproducingKernel (lamtilde k) := by
      change DiskHardy.toHardyEquiv (∑ k : Fin r, γtilde k • szegoKer (lamtilde k)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul]
      rfl
    change ⟪uj.val, Gr.val⟫_ℂ = 0
    rw [hGr_val, inner_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [inner_smul_right, ← inner_conj_symm, TauCeti.HardySpace.inner_reproducingKernel,
      TauCeti.diskFunction_toeplitz_finiteBlaschkeLp lamtilde _
        (mem_ball_zero_iff.mp (lamtilde k).2),
      TauCeti.finiteBlaschkeDisk_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      TauCeti.blaschkeFactorDisk_self, zero_mul, zero_mul, map_zero, mul_zero]
  rw [diskEquibFun_eq_inner_toeplitz]
  change ⟪uj, G⟫_ℂ = 0
  have hGr' : Gr = ∑ k : Fin r, γtilde k • RKHS.scalarKer DiskHardy (lamtilde k) := by
    dsimp only [Gr]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [scalarKer_diskHardy_eq]
  by_cases hγ : ∀ k : Fin r, γtilde k ≠ 0
  · have hGr1 : Gr = ∑ k : Fin r, ∑ i ∈ Finset.range 1,
        (fun l _ ↦ γtilde l) k i •
          conjWirtingerSlice DiskHardy (Metric.ball 0 1) i (lamtilde k).1 := by
      rw [hGr']
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [conjWirtingerSlice_zero, kernelSliceExt_apply_mem (lamtilde k).2]
    have hmin1 : IsLocalMinOn (morError G)
        (genModelSpaceDiff DiskHardy (Metric.ball 0 1) r 1) Gr := by
      rwa [← genModelSpace_eq_genModelSpaceDiff_one]
    have hortho := orthocond_full (m := 1) (r := r) (k := r) isOpen_ball
      (DiskHardy.contDiffOn_kernelSliceExt.of_le le_top)
      DiskHardy.wirtingerDeriv_kernelSliceExt_eq_zero G Gr hlam
      (fun _ ↦ ⟨le_rfl, le_rfl⟩) (by simp) (fun k ↦ by simpa using hγ k) hGr1 hmin1
    rcases Submodule.mem_sup.mp (blaschke_toeplitz_mem_model hlam j) with
      ⟨H₁, hH₁, H₂, hH₂, hu_sum⟩
    have hperp : ⟪G - Gr, uj⟫_ℂ = 0 := by
      dsimp only [uj]
      rw [← hu_sum]
      exact hortho H₁ hH₁ H₂ hH₂
    rw [← inner_conj_symm, map_eq_zero, inner_sub_right, sub_eq_zero] at hperp
    exact hperp.trans huj_Gr
  · push Not at hγ
    rcases hγ with ⟨j₀, hj₀⟩
    rw [localMin_eq_of_coeff_zero G Gr hlam hGr' hmin hj₀]
    exact huj_Gr

end DiskSpecializations

end Papers.arxiv_2610_28224
