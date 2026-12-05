module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnankan Landry Regis N'guessan, Bum Jun
   Kim, "Radial Müntz-Szász Networks: Neural Architectures with Learnable Power Bases for
   Multidimensional Singularities", arXiv:2602.08419 (v2), https://arxiv.org/abs/2602.08419v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2602_08419.PuncturedCubePoisson
public import Papers.arxiv_2602_08419.RadialCalculus
public import Papers.arxiv_2602_08419.RadialMuntzSzasz
public import Papers.arxiv_2602_08419.SeparabilityObstruction
public import Papers.arxiv_2602_08419.VariantsAndPoisson

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Quantitative Obstruction Floors, Parameter-Count Audits, and Sharpness Witnesses

This module formalizes quantitative counterexamples, parameter-count discrepancies, normalization
checks, approximation error floors, and non-degenerate multi-center witnesses accompanying
N'guessan and Kim, *Radial Müntz-Szász Networks: Neural Architectures with Learnable Power Bases for
Multidimensional Singularities* (`arXiv:2602.08419v2`).

## Main declarations

- `Papers.arxiv_2602_08419.exists_bilateral_complete_not_bilateral_muntz`:
  bilateral radial Müntz completeness with divergent positive exponents $\mu_k^+ = k + 1$ and
  summable reciprocal negative exponents $\mu_k^- = -(k + 1)^2$.
- `Papers.arxiv_2602_08419.rmnMC_paramCount_ne_table3` and
  `Papers.arxiv_2602_08419.rmnMC_paramCount_dim_step`:
  exact arithmetic audit of the RMN-MC parameter count formula $J d + 2 J K + J + 1$.
- `Papers.arxiv_2602_08419.additivelySeparable_log_norm_approx_floor` and
  `Papers.arxiv_2602_08419.msnCoord_log_norm_approx_floor`:
  explicit positive uniform approximation floor $\frac{1}{4} \log\frac{a^2 + b^2}{2ab}$ for
  additively separable functions and coordinate-wise Müntz–Szász networks approximating
  $\log\|x\|$ on $A_{a,b}$ in dimension $d \ge 2$.
- `Papers.arxiv_2602_08419.unitSphereTesseral_dipole_ne_unnormalized`:
  normalization distinction between $\|x\|^{-2} Y_1^0(\hat{x})$ and $x_2 / \|x\|^3$.
- `Papers.arxiv_2602_08419.singularSmooth_twoCharge_witness`:
  non-degenerate $J = 2$ separated-centers singular-smooth witness exercising interior
  harmonicity and Gauss puncture sphere fluxes.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_08419

open Filter InnerProductSpace Metric Set

/-! ### 1. One-Sided Sufficiency vs. Bilateral Divergence -/

/-- Bilateral radial Müntz completeness holds for $\mu_k^+ = k + 1$ and $\mu_k^- = -(k + 1)^2$
even though $\sum_k 1/|\mu_k^-| < \infty$. -/
theorem exists_bilateral_complete_not_bilateral_muntz {d : ℕ} (hd : 1 ≤ d)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ μ_pos μ_neg : ℕ → ℝ,
      Function.Injective μ_pos ∧ (∀ k, 0 < μ_pos k) ∧
      Filter.Tendsto μ_pos Filter.atTop Filter.atTop ∧
      ¬ Summable (fun k ↦ 1 / μ_pos k) ∧
      Function.Injective μ_neg ∧ (∀ k, μ_neg k < 0) ∧
      Filter.Tendsto μ_neg Filter.atTop Filter.atBot ∧
      Summable (fun k ↦ 1 / |μ_neg k|) ∧
      radialMuntzSpace d a b ha (bilateralExponents μ_pos μ_neg) = radialL2Subspace d a b := by
  let μ_pos : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  let μ_neg : ℕ → ℝ := fun k ↦ -(((k : ℝ) + 1) ^ 2)
  have hinj_pos : Function.Injective μ_pos := fun i j hij ↦
    Nat.cast_injective (add_right_cancel hij)
  have hpos : ∀ k, 0 < μ_pos k := fun k ↦ by dsimp only [μ_pos]; positivity
  have htend_pos : Filter.Tendsto μ_pos Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hdiv_pos : ¬ Summable (fun k ↦ 1 / μ_pos k) := by
    intro hsum
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff 1).mp (by simpa [μ_pos] using hsum))
  have hinj_neg : Function.Injective μ_neg := by
    intro i j hij
    dsimp only [μ_neg] at hij
    have hsq : ((i : ℝ) + 1) ^ 2 = ((j : ℝ) + 1) ^ 2 := by linarith
    exact Nat.cast_injective
      (add_right_cancel ((sq_eq_sq₀ (by positivity) (by positivity)).mp hsq))
  have hneg : ∀ k, μ_neg k < 0 := fun k ↦ by
    dsimp only [μ_neg]
    linarith [sq_pos_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  have htend_neg : Filter.Tendsto μ_neg Filter.atTop Filter.atBot :=
    tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp htend_pos)
  have hsum_neg : Summable (fun k ↦ 1 / |μ_neg k|) := by
    refine ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr fun k ↦ ?_
    dsimp only [μ_neg]
    rw [abs_neg, abs_of_pos (by positivity)]
    push_cast
    rfl
  refine ⟨μ_pos, μ_neg, hinj_pos, hpos, htend_pos, hdiv_pos,
    hinj_neg, hneg, htend_neg, hsum_neg, ?_⟩
  have hdense_pos :=
    radial_muntz_szasz_density_pos hd ha hab hinj_pos hpos htend_pos hdiv_pos
  refine le_antisymm (radialMuntzSpace_le_radialL2Subspace hd ha _) ?_
  rw [← hdense_pos, radialMuntzSpace_def, radialMuntzSpace_def]
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
  rintro _ ⟨n, rfl⟩
  have hmem : zeroOrExponents μ_pos n ∈ Set.range (bilateralExponents μ_pos μ_neg) := by
    rw [range_bilateralExponents]
    rcases n with _ | k <;> simp
  obtain ⟨m, hm⟩ := hmem
  exact ⟨m, by dsimp only; rw [hm]⟩

/-! ### 2. RMN-MC Parameter Count Arithmetic Audit -/

/-- For all `K : ℕ`, `RMNMCParams.paramCount` never attains the Table 3 values `41`, `47`,
`61`, `70` at `(d, J) ∈ {(2, 2), (3, 2), (2, 3), (3, 3)}`. -/
theorem rmnMC_paramCount_ne_table3 (K : ℕ) :
    RMNMCParams.paramCount 2 2 K ≠ 41 ∧
    RMNMCParams.paramCount 3 2 K ≠ 47 ∧
    RMNMCParams.paramCount 2 3 K ≠ 61 ∧
    RMNMCParams.paramCount 3 3 K ≠ 70 := by
  simp only [RMNMCParams.paramCount_def]
  omega

/-- Increasing the spatial dimension from `d = 2` to `d = 3` in `RMNMCParams.paramCount` adds
`J` parameters. -/
theorem rmnMC_paramCount_dim_step (J K : ℕ) :
    RMNMCParams.paramCount 3 J K = RMNMCParams.paramCount 2 J K + J := by
  simp only [RMNMCParams.paramCount_def]
  ring

/-! ### 3. Quantitative Approximation Floor for Separable Networks -/

private noncomputable def twoAxisVec {d : ℕ} (i₀ i₁ : Fin d) (r s : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  r • EuclideanSpace.single i₀ 1 + s • EuclideanSpace.single i₁ 1

private lemma twoAxisVec_apply_left {d : ℕ} {i₀ i₁ : Fin d} (hi : i₀ ≠ i₁) (r s : ℝ) :
    twoAxisVec i₀ i₁ r s i₀ = r := by
  simp [twoAxisVec, hi.symm]

private lemma twoAxisVec_apply_right {d : ℕ} {i₀ i₁ : Fin d} (hi : i₀ ≠ i₁) (r s : ℝ) :
    twoAxisVec i₀ i₁ r s i₁ = s := by
  simp [twoAxisVec, hi]

private lemma twoAxisVec_apply_of_ne {d : ℕ} {i₀ i₁ k : Fin d}
    (hk0 : k ≠ i₀) (hk1 : k ≠ i₁) (r s : ℝ) :
    twoAxisVec i₀ i₁ r s k = 0 := by
  simp [twoAxisVec, hk0.symm, hk1.symm]

private lemma norm_twoAxisVec {d : ℕ} {i₀ i₁ : Fin d} (hi : i₀ ≠ i₁) (r s : ℝ) :
    ‖twoAxisVec i₀ i₁ r s‖ = Real.sqrt (r ^ 2 + s ^ 2) := by
  have hsq : ‖twoAxisVec i₀ i₁ r s‖ ^ 2 = r ^ 2 + s ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hterm : ∀ k : Fin d,
        (twoAxisVec i₀ i₁ r s k) ^ 2 =
          (if k = i₀ then r ^ 2 else 0) + (if k = i₁ then s ^ 2 else 0) := by
      intro k
      by_cases hk0 : k = i₀
      · subst hk0; simp [twoAxisVec_apply_left hi, hi]
      · by_cases hk1 : k = i₁
        · subst hk1; simp [twoAxisVec_apply_right hi, hi.symm]
        · simp [twoAxisVec_apply_of_ne hk0 hk1, hk0, hk1]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Any function additively separable on `annulus d a b` (`d ≥ 2`, `0 < a < b`) incurs a uniform
error at least `(1 / 4) * Real.log ((a ^ 2 + b ^ 2) / (2 * a * b)) > 0` against `Real.log ‖x‖`. -/
theorem additivelySeparable_log_norm_approx_floor {d : ℕ} (hd : 2 ≤ d)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsAdditivelySeparableOn d (annulus d a b) f) :
    0 < (1 / 4 : ℝ) * Real.log ((a ^ 2 + b ^ 2) / (2 * a * b)) ∧
    ∃ x ∈ annulus d a b,
      (1 / 4 : ℝ) * Real.log ((a ^ 2 + b ^ 2) / (2 * a * b)) ≤ |f x - Real.log ‖x‖| := by
  have hb : 0 < b := ha.trans hab
  have hratio_gt : 1 < (a ^ 2 + b ^ 2) / (2 * a * b) := by
    rw [one_lt_div (by positivity)]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hab)]
  set L : ℝ := Real.log ((a ^ 2 + b ^ 2) / (2 * a * b))
  have hL_pos : 0 < L := Real.log_pos hratio_gt
  refine ⟨by positivity, ?_⟩
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let r₁ : ℝ := a / Real.sqrt 2
  let r₂ : ℝ := b / Real.sqrt 2
  let p₁₁ := twoAxisVec i₀ i₁ r₁ r₁
  let p₁₂ := twoAxisVec i₀ i₁ r₁ r₂
  let p₂₁ := twoAxisVec i₀ i₁ r₂ r₁
  let p₂₂ := twoAxisVec i₀ i₁ r₂ r₂
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hn11 : ‖p₁₁‖ = a := by
    rw [norm_twoAxisVec hi₀₁ r₁ r₁,
      show r₁ ^ 2 + r₁ ^ 2 = a ^ 2 by dsimp only [r₁]; rw [div_pow, hsqrt2_sq]; ring,
      Real.sqrt_sq ha.le]
  have hn22 : ‖p₂₂‖ = b := by
    rw [norm_twoAxisVec hi₀₁ r₂ r₂,
      show r₂ ^ 2 + r₂ ^ 2 = b ^ 2 by dsimp only [r₂]; rw [div_pow, hsqrt2_sq]; ring,
      Real.sqrt_sq hb.le]
  have hm_eq : r₁ ^ 2 + r₂ ^ 2 = (a ^ 2 + b ^ 2) / 2 := by
    dsimp only [r₁, r₂]; rw [div_pow, div_pow, hsqrt2_sq]; ring
  have hn12 : ‖p₁₂‖ = Real.sqrt ((a ^ 2 + b ^ 2) / 2) := by
    rw [norm_twoAxisVec hi₀₁ r₁ r₂, hm_eq]
  have hn21 : ‖p₂₁‖ = Real.sqrt ((a ^ 2 + b ^ 2) / 2) := by
    rw [norm_twoAxisVec hi₀₁ r₂ r₁, add_comm, hm_eq]
  have hm_bounds : a ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 ∧ (a ^ 2 + b ^ 2) / 2 ≤ b ^ 2 := by
    constructor <;> nlinarith [sq_pos_of_pos (sub_pos.mpr hab)]
  have hsqrt_bounds :
      a ≤ Real.sqrt ((a ^ 2 + b ^ 2) / 2) ∧ Real.sqrt ((a ^ 2 + b ^ 2) / 2) ≤ b :=
    ⟨(Real.sqrt_sq ha.le).symm.trans_le (Real.sqrt_le_sqrt hm_bounds.1),
      (Real.sqrt_le_sqrt hm_bounds.2).trans_eq (Real.sqrt_sq hb.le)⟩
  have hp₁₁ : p₁₁ ∈ annulus d a b := ⟨hn11 ▸ le_rfl, hn11 ▸ hab.le⟩
  have hp₂₂ : p₂₂ ∈ annulus d a b := ⟨hn22 ▸ hab.le, hn22 ▸ le_rfl⟩
  have hp₁₂ : p₁₂ ∈ annulus d a b := ⟨hn12 ▸ hsqrt_bounds.1, hn12 ▸ hsqrt_bounds.2⟩
  have hp₂₁ : p₂₁ ∈ annulus d a b := ⟨hn21 ▸ hsqrt_bounds.1, hn21 ▸ hsqrt_bounds.2⟩
  obtain ⟨g, hg⟩ := hf
  have hf_alt : f p₁₁ - f p₁₂ - f p₂₁ + f p₂₂ = 0 := by
    rw [hg p₁₁ hp₁₁, hg p₁₂ hp₁₂, hg p₂₁ hp₂₁, hg p₂₂ hp₂₂]
    have hterm : ∀ k : Fin d,
        g k (p₁₁ k) - g k (p₁₂ k) - g k (p₂₁ k) + g k (p₂₂ k) = 0 := by
      intro k
      by_cases hk0 : k = i₀
      · subst hk0
        simp [p₁₁, p₁₂, p₂₁, p₂₂, twoAxisVec_apply_left hi₀₁]
      · by_cases hk1 : k = i₁
        · subst hk1
          simp [p₁₁, p₁₂, p₂₁, p₂₂, twoAxisVec_apply_right hi₀₁]
        · simp [p₁₁, p₁₂, p₂₁, p₂₂, twoAxisVec_apply_of_ne hk0 hk1]
    have hsum : ∑ k : Fin d, (g k (p₁₁ k) - g k (p₁₂ k) - g k (p₂₁ k) + g k (p₂₂ k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hterm k
    simpa [Finset.sum_add_distrib, Finset.sum_sub_distrib] using hsum
  have hm_pos : 0 < (a ^ 2 + b ^ 2) / 2 := by positivity
  have hlog_mid :
      Real.log (Real.sqrt ((a ^ 2 + b ^ 2) / 2)) + Real.log (Real.sqrt ((a ^ 2 + b ^ 2) / 2)) =
        Real.log ((a ^ 2 + b ^ 2) / 2) := by
    have hsq_pos : 0 < Real.sqrt ((a ^ 2 + b ^ 2) / 2) := Real.sqrt_pos.mpr hm_pos
    rw [← Real.log_mul hsq_pos.ne' hsq_pos.ne', Real.mul_self_sqrt hm_pos.le]
  have hlog_alt :
      Real.log ‖p₁₂‖ + Real.log ‖p₂₁‖ - Real.log ‖p₁₁‖ - Real.log ‖p₂₂‖ = L := by
    rw [hn12, hn21, hn11, hn22, hlog_mid]
    rw [sub_sub, ← Real.log_mul ha.ne' hb.ne', ← Real.log_div hm_pos.ne' (by positivity)]
    congr 1
    ring
  by_contra! h
  have h1 := (abs_lt.mp (h p₁₁ hp₁₁)).2
  have h2 := (abs_lt.mp (h p₁₂ hp₁₂)).1
  have h3 := (abs_lt.mp (h p₂₁ hp₂₁)).1
  have h4 := (abs_lt.mp (h p₂₂ hp₂₂)).2
  linarith

/-- Quantitative uniform approximation floor for coordinate-wise Müntz–Szász networks
approximating `Real.log ‖x‖` on `annulus d a b` in dimension `d ≥ 2`. -/
theorem msnCoord_log_norm_approx_floor {d K : ℕ} (hd : 2 ≤ d)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (w : Fin d → Fin K → ℝ) (μ : Fin K → ℝ) :
    0 < (1 / 4 : ℝ) * Real.log ((a ^ 2 + b ^ 2) / (2 * a * b)) ∧
    ∃ x ∈ annulus d a b,
      (1 / 4 : ℝ) * Real.log ((a ^ 2 + b ^ 2) / (2 * a * b)) ≤
        |msnCoordEval d K w μ x - Real.log ‖x‖| :=
  additivelySeparable_log_norm_approx_floor hd ha hab
    (isAdditivelySeparableOn_msnCoordEval d K w μ (annulus d a b))

/-! ### 4. Spherical Harmonic Normalization Witness -/

/-- The unnormalized product `‖x‖ ^ (-2 : ℝ) * unitSphereTesseral 1 0 (‖x‖⁻¹ • x)` differs from
`x 2 / ‖x‖ ^ 3` by the tesseral harmonic normalization factor `√(3 / (4π)) ≠ 1`. -/
theorem unitSphereTesseral_dipole_ne_unnormalized :
    ∃ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 ∧
      ‖x‖ ^ (-2 : ℝ) * unitSphereTesseral 1 0 (‖x‖⁻¹ • x) ≠ x 2 / ‖x‖ ^ 3 := by
  let x : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) 1
  have hx_norm : ‖x‖ = 1 := by simp [x]
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (hx_norm.symm ▸ one_ne_zero)
  have hx2 : x 2 = 1 := by simp [x]
  refine ⟨x, hx_ne, ?_⟩
  rw [unitSphereTesseral_one_zero_unitVec hx_ne, hx_norm, hx2]
  simp only [Real.one_rpow, one_div, inv_one, mul_one, one_mul, one_pow]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hlt : 3 / (4 * Real.pi) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  exact ((Real.sqrt_lt' one_pos).mpr (by linarith)).ne

/-! ### 5. Non-Degenerate Two-Charge Singular-Smooth Witness -/

private lemma harmonicOnNhd_coordZero_finThree :
    InnerProductSpace.HarmonicOnNhd (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) Set.univ := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  have hL_eq : (L : EuclideanSpace ℝ (Fin 3) → ℝ) = fun x ↦ x 0 := rfl
  have hfderiv_eq : fderiv ℝ (L : EuclideanSpace ℝ (Fin 3) → ℝ) = fun _ ↦ L :=
    funext fun z ↦ L.hasFDerivAt.fderiv
  rw [← hL_eq]
  intro x _
  refine ⟨L.contDiff.contDiffAt, Eventually.of_forall fun y ↦ ?_⟩
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ (L : EuclideanSpace ℝ (Fin 3) → ℝ)) y := by
    rw [hfderiv_eq]
    exact differentiableAt_const (𝕜 := ℝ) (c := L) (x := y)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (stdOrthonormalBasis ℝ _) hfderiv_diff,
    hfderiv_eq]
  simp

/-- Non-degenerate `J = 2` separated-centers singular-smooth witness on `puncturedCubeDomain`
with charges `q = ![1, -2]`, centers `c = ![(-3/10) • e₀, (3/10) • e₀]`, puncture radius `2/25`,
and smooth harmonic part `v x = x 0`. -/
theorem singularSmooth_twoCharge_witness :
    ∃ (q : Fin 2 → ℝ) (c : Fin 2 → EuclideanSpace ℝ (Fin 3))
      (v : EuclideanSpace ℝ (Fin 3) → ℝ),
      (∀ i k : Fin 2, i ≠ k → (2 / 25 : ℝ) < ‖c i - c k‖) ∧
      InnerProductSpace.HarmonicOnNhd (fun x ↦ coulombSuperposition q c x + v x)
        (puncturedCubeDomain 3 2 c (2 / 25)) ∧
      sphereOutwardFlux 3 (fun x ↦ coulombSuperposition q c x + v x) (c 0) (2 / 25) = -1 ∧
      sphereOutwardFlux 3 (fun x ↦ coulombSuperposition q c x + v x) (c 1) (2 / 25) = 2 ∧
      (∀ j : Fin 2,
        gaussFluxError (fun x ↦ coulombSuperposition q c x + v x) (q j) (c j) (2 / 25) = 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let q : Fin 2 → ℝ := ![1, -2]
  let c : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![(-3 / 10 : ℝ) • e₀, (3 / 10 : ℝ) • e₀]
  let v : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ x 0
  have hε : (0 : ℝ) < 2 / 25 := by norm_num
  have hsep : ∀ i k : Fin 2, i ≠ k → (2 / 25 : ℝ) < ‖c i - c k‖ := by
    intro i k hik
    fin_cases i <;> fin_cases k
    · exact absurd rfl hik
    · change (2 / 25 : ℝ) < ‖c 0 - c 1‖
      have hsub : c 0 - c 1 = (-3 / 5 : ℝ) • e₀ := by
        simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, ← sub_smul]
        norm_num
      rw [hsub, norm_smul, he₀, mul_one]
      norm_num
    · change (2 / 25 : ℝ) < ‖c 1 - c 0‖
      have hsub : c 1 - c 0 = (3 / 5 : ℝ) • e₀ := by
        simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, ← sub_smul]
        norm_num
      rw [hsub, norm_smul, he₀, mul_one]
      norm_num
    · exact absurd rfl hik
  have hv_univ : InnerProductSpace.HarmonicOnNhd v Set.univ := harmonicOnNhd_coordZero_finThree
  refine ⟨q, c, v, hsep, ?_, ?_, ?_, ?_⟩
  · exact harmonicOnNhd_singularSmooth_puncturedCube q c v hε (hv_univ.mono (Set.subset_univ _))
  · have hflux0 := sphereOutwardFlux_singularSmooth q c hε hsep 0 isOpen_univ (Set.subset_univ _)
      hv_univ
    simpa [q] using hflux0
  · have hflux1 := sphereOutwardFlux_singularSmooth q c hε hsep 1 isOpen_univ (Set.subset_univ _)
      hv_univ
    simpa [q] using hflux1
  · intro j
    exact gaussFluxError_singularSmooth q c hε hsep j isOpen_univ (Set.subset_univ _) hv_univ

end Papers.arxiv_2602_08419

end
