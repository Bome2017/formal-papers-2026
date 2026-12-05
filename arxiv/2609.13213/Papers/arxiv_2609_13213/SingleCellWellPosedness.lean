module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomás Caraballo, Macarena Gómez-Mármol,
   Ignacio Roldán, "A Stochastic Model of Intracellular Calcium Concentrations",
   arXiv:2609.13213 (v1), https://arxiv.org/abs/2609.13213. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticDifferentialEquation.KhasminskiiExistence
public import Papers.arxiv_2609_13213.Positivity

/-!
# Single-Cell Strong Existence and Pathwise Uniqueness
(`\label{eu}`, `\eqref{Ito}`)

This file formalizes:
1. **Theorem 2.1 (`\label{eu}`, `main.tex:201-217`) and Matrix Itô Formula (`\eqref{Ito}`,
   `main.tex:221-230`)**: general Khasminskii–Mao strong existence & uniqueness in
   $\mathcal{M}^2([0, T]; \mathbb{R}^d)$ and the non-autonomous matrix-dispersion $C^2$ Itô
   formula.
2. **Theorem 2.3 (`\label{EUICC}`, `main.tex:291-372`) & Remark (`main.tex:374-380`)**: strong
   existence & uniqueness in $\mathcal{R} = \mathbb{R}^2 \times [0, \infty)$ for the 3D stochastic
   ICC model `\eqref{SICC}` on $[0, T]$ and $[0, \infty)$, plus specialization to the linear
   multiplicative noise model `\eqref{lineal}` with $K = \max\{\sigma_1^2 + \varepsilon \sigma_3^2,
   \sigma_2^2 + \varepsilon \sigma_4^2\}$.
-/

namespace Papers.arxiv_2609_13213

open MeasureTheory ProbabilityTheory TauCeti Filter Set Finset Matrix Topology
open scoped NNReal ENNReal InnerProductSpace Matrix.Norms.Frobenius

@[expose] public section

noncomputable section

/-! ### 1. Theorem 2.1 and Matrix Itô Formula (`\eqref{Ito}`) -/

/-- **Theorem 2.1 (`\label{eu}`, `main.tex:201-217`)**: Mao (2007, Theorem 2.3.6) strong $L^2$
existence and pathwise uniqueness in $\mathcal{M}^2([0, T]; \mathbb{R}^d)$ under joint
measurability, local Lipschitz continuity on bounded balls, and Khasminskii monotone growth. -/
theorem mao_existence_uniqueness_frobenius
    {Ω : Type*} {d m : ℕ} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (T : ℝ≥0)
    {f : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {U₀ : Ω → EuclideanSpace ℝ (Fin d)} {K : ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hg_meas : ∀ i k, Measurable (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2 i k))
    (hLip : ∀ n : ℕ, 1 ≤ n → ∃ L : ℝ, 0 ≤ L ∧ ∀ t ≤ T, ∀ x y,
      ‖x‖ ≤ n → ‖y‖ ≤ n → ‖f t x - f t y‖ + ‖g t x - g t y‖ ≤ L * ‖x - y‖)
    (hK : 0 ≤ K)
    (hMono : ∀ t ≤ T, ∀ x, ⟪x, f t x⟫_ℝ + (1 / 2) * ‖g t x‖ ^ 2 ≤ K * (1 + ‖x‖ ^ 2))
    (hU₀_meas : StronglyMeasurable[ℱ 0] U₀)
    (hU₀_lp : MemLp U₀ 2 P) :
    ∃ U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      IsStrongItoSDESolutionOn hB T f (fun k t x ↦ matrixColVec (g t x) k) U₀ U ∧
        ∀ (U₀' : Ω → EuclideanSpace ℝ (Fin d))
          (U' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
          U₀' =ᵐ[P] U₀ →
            IsStrongItoSDESolutionOn hB T f (fun k t x ↦ matrixColVec (g t x) k) U₀' U' →
              ∀ᵐ ω ∂P, ∀ t ≤ T, U' t ω = U t ω :=
  exists_unique_isStrongItoSDESolutionOn_of_frobenius_monotoneGrowth
    hB hcW T hf_meas hg_meas hLip hK hMono hU₀_meas hU₀_lp

/-- **Matrix-Dispersion Time–Space $C^2$ Itô Formula (`\eqref{Ito}`, `main.tex:221-230`)**:
proved purely under standard Lean axioms. -/
theorem mao_ito_formula_matrix
    {Ω : Type*} {d m : ℕ} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ W P}
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) {T : ℝ≥0}
    {f : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {U₀ : Ω → EuclideanSpace ℝ (Fin d)} {U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hU : IsStrongItoSDESolutionOn hB T f (fun k s x ↦ matrixColVec (g s x) k) U₀ U)
    {V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, V ((t : ℝ), U t ω) - V (0, U 0 ω) =
      (∫ s in Ioc 0 t, itoGeneratorMatrix f g V s (U s ω) ∂nnvolume) +
      multiLocalItoIntegral hB
        (fun k s ω' ↦
          fderiv ℝ (fun y ↦ V ((s : ℝ), y)) (U s ω')
            (if s ≤ T then matrixColVec (g s (U s ω')) k else 0)) t ω :=
  hU.ito_formula_timeSpace_contDiff hcW hV

/-! ### 2. Clamped Auxiliary Coefficients and Theorem 2.3 -/

private lemma norm_sq_fin3 (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

private lemma inner_fin3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 + u.ofLp 2 * v.ofLp 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
  ring

/-- Non-expansiveness of the positive-part clamping map $a \mapsto \max(a, 0)$ on $\mathbb{R}$. -/
lemma abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rw [abs_le]
  constructor
  · rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
    · simp [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb]
      linarith [le_abs_self (b - a), abs_sub_comm a b]
    · rw [max_eq_left ha, max_eq_right hb]; linarith [abs_nonneg (a - b)]
    · rw [max_eq_left ha, max_eq_left hb]; linarith [neg_abs_le (a - b)]
  · rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
    · simp [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb]; linarith [abs_nonneg (a - b)]
    · rw [max_eq_left ha, max_eq_right hb]; linarith [le_abs_self (a - b)]
    · rw [max_eq_left ha, max_eq_left hb]; linarith [le_abs_self (a - b)]

/-- Quadratic contraction $(\max(a, 0))^2 \le a^2$ on $\mathbb{R}$. -/
lemma max_zero_sq_le (a : ℝ) : (max a 0) ^ 2 ≤ a ^ 2 := by
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha]; simpa using sq_nonneg a
  · rw [max_eq_left ha]

private lemma norm_iccDomainProj_le (ξ : EuclideanSpace ℝ (Fin 3)) :
    ‖iccDomainProj ξ‖ ≤ ‖ξ‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg ξ)]
  refine Real.sqrt_le_sqrt ?_
  rw [norm_sq_fin3, norm_sq_fin3]
  simp only [iccDomainProj_apply_zero, iccDomainProj_apply_one, iccDomainProj_apply_two]
  linarith [max_zero_sq_le (ξ.ofLp 2)]

private lemma norm_iccDomainProj_sub_le (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖iccDomainProj u - iccDomainProj v‖ ≤ ‖u - v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (u - v))]
  refine Real.sqrt_le_sqrt ?_
  rw [norm_sq_fin3, norm_sq_fin3]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, iccDomainProj_apply_zero, iccDomainProj_apply_one,
    iccDomainProj_apply_two]
  have hsq : (max (u.ofLp 2) 0 - max (v.ofLp 2) 0) ^ 2 ≤ (u.ofLp 2 - v.ofLp 2) ^ 2 := by
    rw [← sq_abs, ← sq_abs (u.ofLp 2 - v.ofLp 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_max_zero_sub_le (u.ofLp 2) (v.ofLp 2)) 2
  linarith

private def ICCParams.clampedDrift (p : ICCParams) (ξ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    p.τ * (p.b₀ * ξ.ofLp 1 + p.b₁ * ξ.ofLp 0 - (ξ.ofLp 0) ^ 3 -
      hillFeedback p.μ p.z₀ (max (ξ.ofLp 2) 0)),
    p.τ * p.ε * p.k * (p.a₀ * ξ.ofLp 0 + p.a₁ * ξ.ofLp 1 + p.a₂),
    p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon (ξ.ofLp 0) -
      (ξ.ofLp 2 - p.zb) / p.τz)
  ]

private lemma ICCParams.clampedDrift_eq_drift {p : ICCParams} {ξ : EuclideanSpace ℝ (Fin 3)}
    (hξ : ξ ∈ iccDomain) : p.clampedDrift ξ = p.drift ξ := by
  rw [mem_iccDomain_iff] at hξ
  ext i
  fin_cases i <;> simp [ICCParams.clampedDrift, max_eq_left hξ]

private lemma mul_le_sq_add_sq (a b : ℝ) : a * b ≤ a ^ 2 + b ^ 2 := by
  have h : (a - b) ^ 2 = a ^ 2 + b ^ 2 - 2 * (a * b) := by ring
  have hnn : 0 ≤ a ^ 2 + b ^ 2 - 2 * (a * b) := h ▸ sq_nonneg (a - b)
  linarith [sq_nonneg a, sq_nonneg b]

private lemma abs_mul_le_sq_add_sq (a b : ℝ) : |a * b| ≤ a ^ 2 + b ^ 2 := by
  rw [abs_mul, ← sq_abs a, ← sq_abs b]
  exact mul_le_sq_add_sq |a| |b|

private lemma le_one_add_sq (a : ℝ) : a ≤ 1 + a ^ 2 := by
  have h : (a - 1) ^ 2 = 1 + a ^ 2 - 2 * a := by ring
  have hnn : 0 ≤ 1 + a ^ 2 - 2 * a := h ▸ sq_nonneg (a - 1)
  linarith [sq_nonneg a]

private lemma abs_le_one_add_sq (a : ℝ) : |a| ≤ 1 + a ^ 2 := by
  rw [← sq_abs a]
  exact le_one_add_sq |a|

private lemma continuous_iccDomainProj : Continuous iccDomainProj := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (EuclideanSpace.proj 0).continuous
  · exact (EuclideanSpace.proj 1).continuous
  · exact ((EuclideanSpace.proj 2).continuous).max continuous_const

private lemma ICCParams.continuous_clampedDrift (p : ICCParams) :
    Continuous p.clampedDrift := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · have hc_hill : Continuous (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
        hillFeedback p.μ p.z₀ (max (ξ.ofLp 2) 0)) := by
      simp only [hillFeedback_apply]
      exact (continuous_const.mul
        (((EuclideanSpace.proj 2).continuous).max continuous_const)).div
        ((((EuclideanSpace.proj 2).continuous).max continuous_const).add continuous_const)
        fun ξ ↦ by linarith [le_max_right (ξ.ofLp 2) 0, p.hz₀]
    exact continuous_const.mul
      ((((continuous_const.mul (EuclideanSpace.proj 1).continuous).add
        (continuous_const.mul (EuclideanSpace.proj 0).continuous)).sub
          (((EuclideanSpace.proj 0).continuous).pow 3)).sub hc_hill)
  · exact continuous_const.mul
      (((continuous_const.mul (EuclideanSpace.proj 0).continuous).add
        (continuous_const.mul (EuclideanSpace.proj 1).continuous)).add continuous_const)
  · exact continuous_const.mul
      (((continuous_sigmoidActivation p.lam p.ρ p.xon).comp
        (EuclideanSpace.proj 0).continuous).sub
          ((((EuclideanSpace.proj 2).continuous).sub continuous_const).div_const p.τz))

private lemma ICCParams.clampedDrift_localLipschitz (p : ICCParams) (n : ℕ) :
    ∃ L_f : ℝ, 0 ≤ L_f ∧ ∀ u v : EuclideanSpace ℝ (Fin 3), ‖u‖ ≤ n → ‖v‖ ≤ n →
      ‖p.clampedDrift u - p.clampedDrift v‖ ^ 2 ≤ L_f ^ 2 * ‖u - v‖ ^ 2 := by
  have := p.hτ; have := p.hb₁; have := p.hz₀; have := p.hε
  have := p.hk; have := p.ha₀; have := p.hlam; have := p.hρ; have := p.hτz; have := p.hμ
  let L₁ : ℝ := p.τ * (|p.b₀| + p.b₁ + 3 * (n : ℝ) ^ 2 + p.μ / p.z₀)
  let L₂ : ℝ := p.τ * p.ε * p.k * (p.a₀ + |p.a₁|)
  let L₃ : ℝ := p.τ * p.ε * (p.lam * p.ρ / 4 + 1 / p.τz)
  let L_f : ℝ := Real.sqrt (L₁ ^ 2 + L₂ ^ 2 + L₃ ^ 2)
  refine ⟨L_f, Real.sqrt_nonneg _, fun u v hu hv ↦ ?_⟩
  have hcoord_le (w : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) : |w.ofLp j| ≤ ‖w‖ := by
    have hsq : (w.ofLp j) ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (f := fun i : Fin 3 ↦ ‖w.ofLp i‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg w)]
    exact Real.sqrt_le_sqrt hsq
  have hu0 : |u.ofLp 0| ≤ n := (hcoord_le u 0).trans hu
  have hv0 : |v.ofLp 0| ≤ n := (hcoord_le v 0).trans hv
  have hcub : |(u.ofLp 0) ^ 3 - (v.ofLp 0) ^ 3| ≤ 3 * (n : ℝ) ^ 2 * |u.ofLp 0 - v.ofLp 0| := by
    rw [show (u.ofLp 0) ^ 3 - (v.ofLp 0) ^ 3 =
      ((u.ofLp 0) ^ 2 + u.ofLp 0 * v.ofLp 0 + (v.ofLp 0) ^ 2) * (u.ofLp 0 - v.ofLp 0) by ring,
      abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h1 : (u.ofLp 0) ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu0 2
    have h2 : (v.ofLp 0) ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv0 2
    have h3 : |u.ofLp 0 * v.ofLp 0| ≤ (n : ℝ) ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul hu0 hv0 (abs_nonneg _) (by positivity)
    linarith [abs_add_three ((u.ofLp 0) ^ 2) (u.ofLp 0 * v.ofLp 0) ((v.ofLp 0) ^ 2),
      abs_of_nonneg (sq_nonneg (u.ofLp 0)), abs_of_nonneg (sq_nonneg (v.ofLp 0))]
  have hhill : |hillFeedback p.μ p.z₀ (max (u.ofLp 2) 0) -
      hillFeedback p.μ p.z₀ (max (v.ofLp 2) 0)| ≤
        (p.μ / p.z₀) * |u.ofLp 2 - v.ofLp 2| :=
    (abs_hillFeedback_sub_le p.hμ p.hz₀ (le_max_right _ _) (le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_left (abs_max_zero_sub_le _ _) (div_pos p.hμ p.hz₀).le)
  have hsig : |sigmoidActivation p.lam p.ρ p.xon (u.ofLp 0) -
      sigmoidActivation p.lam p.ρ p.xon (v.ofLp 0)| ≤
        (p.lam * p.ρ / 4) * |u.ofLp 0 - v.ofLp 0| :=
    abs_sigmoidActivation_sub_le p.hlam p.hρ _ _
  have hd0 : |(p.clampedDrift u - p.clampedDrift v).ofLp 0| ≤ L₁ * ‖u - v‖ := by
    have hsub0 : |u.ofLp 0 - v.ofLp 0| ≤ ‖u - v‖ := hcoord_le (u - v) 0
    have hsub1 : |u.ofLp 1 - v.ofLp 1| ≤ ‖u - v‖ := hcoord_le (u - v) 1
    have hsub2 : |u.ofLp 2 - v.ofLp 2| ≤ ‖u - v‖ := hcoord_le (u - v) 2
    have heq : (p.clampedDrift u - p.clampedDrift v).ofLp 0 =
        p.τ * (p.b₀ * (u.ofLp 1 - v.ofLp 1) + p.b₁ * (u.ofLp 0 - v.ofLp 0) -
          ((u.ofLp 0) ^ 3 - (v.ofLp 0) ^ 3) -
          (hillFeedback p.μ p.z₀ (max (u.ofLp 2) 0) -
            hillFeedback p.μ p.z₀ (max (v.ofLp 2) 0))) := by
      simp [ICCParams.clampedDrift]; ring
    rw [heq, abs_mul, abs_of_pos p.hτ]
    dsimp only [L₁]; rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ p.hτ.le
    have hb0_term : |p.b₀ * (u.ofLp 1 - v.ofLp 1)| ≤ |p.b₀| * ‖u - v‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hsub1 (abs_nonneg _)
    have hb1_term : |p.b₁ * (u.ofLp 0 - v.ofLp 0)| ≤ p.b₁ * ‖u - v‖ := by
      rw [abs_mul, abs_of_pos p.hb₁]; exact mul_le_mul_of_nonneg_left hsub0 p.hb₁.le
    have hcub_term : |(u.ofLp 0) ^ 3 - (v.ofLp 0) ^ 3| ≤ 3 * (n : ℝ) ^ 2 * ‖u - v‖ :=
      hcub.trans (mul_le_mul_of_nonneg_left hsub0 (by positivity))
    have hhill_term : |hillFeedback p.μ p.z₀ (max (u.ofLp 2) 0) -
        hillFeedback p.μ p.z₀ (max (v.ofLp 2) 0)| ≤ (p.μ / p.z₀) * ‖u - v‖ :=
      hhill.trans (mul_le_mul_of_nonneg_left hsub2 (div_pos p.hμ p.hz₀).le)
    have htri1 := abs_sub_le
      (p.b₀ * (u.ofLp 1 - v.ofLp 1) + p.b₁ * (u.ofLp 0 - v.ofLp 0) -
        ((u.ofLp 0) ^ 3 - (v.ofLp 0) ^ 3)) 0
      (hillFeedback p.μ p.z₀ (max (u.ofLp 2) 0) -
        hillFeedback p.μ p.z₀ (max (v.ofLp 2) 0))
    have htri2 := abs_sub_le
      (p.b₀ * (u.ofLp 1 - v.ofLp 1) + p.b₁ * (u.ofLp 0 - v.ofLp 0)) 0
      ((u.ofLp 0) ^ 3 - (v.ofLp 0) ^ 3)
    have htri3 := abs_add_le (p.b₀ * (u.ofLp 1 - v.ofLp 1)) (p.b₁ * (u.ofLp 0 - v.ofLp 0))
    simp only [sub_zero, zero_sub, abs_neg] at htri1 htri2
    linarith
  have hd1 : |(p.clampedDrift u - p.clampedDrift v).ofLp 1| ≤ L₂ * ‖u - v‖ := by
    have hsub0 : |u.ofLp 0 - v.ofLp 0| ≤ ‖u - v‖ := hcoord_le (u - v) 0
    have hsub1 : |u.ofLp 1 - v.ofLp 1| ≤ ‖u - v‖ := hcoord_le (u - v) 1
    have heq : (p.clampedDrift u - p.clampedDrift v).ofLp 1 =
        p.τ * p.ε * p.k * (p.a₀ * (u.ofLp 0 - v.ofLp 0) + p.a₁ * (u.ofLp 1 - v.ofLp 1)) := by
      simp [ICCParams.clampedDrift]; ring
    have ha0_term : |p.a₀ * (u.ofLp 0 - v.ofLp 0)| ≤ p.a₀ * ‖u - v‖ := by
      rw [abs_mul, abs_of_pos p.ha₀]; exact mul_le_mul_of_nonneg_left hsub0 p.ha₀.le
    have ha1_term : |p.a₁ * (u.ofLp 1 - v.ofLp 1)| ≤ |p.a₁| * ‖u - v‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hsub1 (abs_nonneg _)
    have hin : |p.a₀ * (u.ofLp 0 - v.ofLp 0) + p.a₁ * (u.ofLp 1 - v.ofLp 1)| ≤
        (p.a₀ + |p.a₁|) * ‖u - v‖ := by
      linarith [abs_add_le (p.a₀ * (u.ofLp 0 - v.ofLp 0)) (p.a₁ * (u.ofLp 1 - v.ofLp 1))]
    rw [heq, abs_mul, abs_of_pos (mul_pos (mul_pos p.hτ p.hε) p.hk)]
    simpa [L₂, mul_assoc] using
      mul_le_mul_of_nonneg_left hin (mul_pos (mul_pos p.hτ p.hε) p.hk).le
  have hd2 : |(p.clampedDrift u - p.clampedDrift v).ofLp 2| ≤ L₃ * ‖u - v‖ := by
    have hsub0 : |u.ofLp 0 - v.ofLp 0| ≤ ‖u - v‖ := hcoord_le (u - v) 0
    have hsub2 : |u.ofLp 2 - v.ofLp 2| ≤ ‖u - v‖ := hcoord_le (u - v) 2
    have heq : (p.clampedDrift u - p.clampedDrift v).ofLp 2 =
        p.τ * p.ε * ((sigmoidActivation p.lam p.ρ p.xon (u.ofLp 0) -
          sigmoidActivation p.lam p.ρ p.xon (v.ofLp 0)) -
            (1 / p.τz) * (u.ofLp 2 - v.ofLp 2)) := by
      simp [ICCParams.clampedDrift]; ring
    have hs_term : |sigmoidActivation p.lam p.ρ p.xon (u.ofLp 0) -
        sigmoidActivation p.lam p.ρ p.xon (v.ofLp 0)| ≤ (p.lam * p.ρ / 4) * ‖u - v‖ :=
      hsig.trans (mul_le_mul_of_nonneg_left hsub0 (by positivity))
    have hz_term : |(1 / p.τz) * (u.ofLp 2 - v.ofLp 2)| ≤ (1 / p.τz) * ‖u - v‖ := by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr p.hτz)]
      exact mul_le_mul_of_nonneg_left hsub2 (one_div_pos.mpr p.hτz).le
    have htri := abs_sub_le (sigmoidActivation p.lam p.ρ p.xon (u.ofLp 0) -
      sigmoidActivation p.lam p.ρ p.xon (v.ofLp 0)) 0 ((1 / p.τz) * (u.ofLp 2 - v.ofLp 2))
    simp only [sub_zero, zero_sub, abs_neg] at htri
    have hin : |(sigmoidActivation p.lam p.ρ p.xon (u.ofLp 0) -
          sigmoidActivation p.lam p.ρ p.xon (v.ofLp 0)) -
        (1 / p.τz) * (u.ofLp 2 - v.ofLp 2)| ≤
        (p.lam * p.ρ / 4 + 1 / p.τz) * ‖u - v‖ := by linarith
    rw [heq, abs_mul, abs_of_pos (mul_pos p.hτ p.hε)]
    simpa [L₃, mul_assoc] using mul_le_mul_of_nonneg_left hin (mul_pos p.hτ p.hε).le
  rw [norm_sq_fin3]
  have h0sq := pow_le_pow_left₀ (abs_nonneg _) hd0 2
  have h1sq := pow_le_pow_left₀ (abs_nonneg _) hd1 2
  have h2sq := pow_le_pow_left₀ (abs_nonneg _) hd2 2
  rw [sq_abs, mul_pow] at h0sq h1sq h2sq
  have hLf_sq : L_f ^ 2 = L₁ ^ 2 + L₂ ^ 2 + L₃ ^ 2 := Real.sq_sqrt (by positivity)
  rw [hLf_sq]
  linarith

private lemma ICCParams.inner_clampedDrift_le (p : ICCParams) :
    ∃ K_f : ℝ, 0 ≤ K_f ∧ ∀ ξ : EuclideanSpace ℝ (Fin 3),
      ⟪ξ, p.clampedDrift ξ⟫_ℝ ≤ K_f * (1 + ‖ξ‖ ^ 2) := by
  have := p.hτ; have := p.hb₁; have := p.hz₀; have := p.hε
  have := p.hk; have := p.ha₀; have := p.ha₂; have := p.hlam
  have := p.hρ; have := p.hzb; have := p.hτz; have := p.hμ
  let K_f : ℝ := p.τ * (|p.b₀| + p.b₁ + p.μ) +
    p.τ * p.ε * p.k * (p.a₀ + p.a₂) + p.τ * p.ε * (p.lam + p.zb / p.τz)
  refine ⟨K_f, by dsimp [K_f]; positivity, fun ξ ↦ ?_⟩
  set x := ξ.ofLp 0
  set y := ξ.ofLp 1
  set z := ξ.ofLp 2
  have hnorm : ‖ξ‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := norm_sq_fin3 ξ
  have hS_nn : 0 ≤ 1 + x ^ 2 + y ^ 2 + z ^ 2 := by positivity
  have hxy_le : x ^ 2 + y ^ 2 ≤ 1 + x ^ 2 + y ^ 2 + z ^ 2 := by
    linarith [sq_nonneg z]
  have hx_le : x ^ 2 ≤ 1 + x ^ 2 + y ^ 2 + z ^ 2 := by
    linarith [sq_nonneg y, sq_nonneg z]
  have h1x_le : 1 + x ^ 2 ≤ 1 + x ^ 2 + y ^ 2 + z ^ 2 := by
    linarith [sq_nonneg y, sq_nonneg z]
  have h1y_le : 1 + y ^ 2 ≤ 1 + x ^ 2 + y ^ 2 + z ^ 2 := by
    linarith [sq_nonneg x, sq_nonneg z]
  have h1z_le : 1 + z ^ 2 ≤ 1 + x ^ 2 + y ^ 2 + z ^ 2 := by
    linarith [sq_nonneg x, sq_nonneg y]
  have hhill0 : 0 ≤ hillFeedback p.μ p.z₀ (max z 0) :=
    hillFeedback_nonneg p.hμ p.hz₀ (le_max_right z 0)
  have hhill_le : hillFeedback p.μ p.z₀ (max z 0) ≤ p.μ :=
    hillFeedback_le p.hμ p.hz₀ (le_max_right z 0)
  have hsig0 : 0 ≤ sigmoidActivation p.lam p.ρ p.xon x := (sigmoidActivation_pos p.hlam x).le
  have hsig_le : sigmoidActivation p.lam p.ρ p.xon x ≤ p.lam := sigmoidActivation_le p.hlam x
  rw [inner_fin3, hnorm]
  have hf0 : (p.clampedDrift ξ).ofLp 0 =
      p.τ * (p.b₀ * y + p.b₁ * x - x ^ 3 - hillFeedback p.μ p.z₀ (max z 0)) := rfl
  have hf1 : (p.clampedDrift ξ).ofLp 1 = p.τ * p.ε * p.k * (p.a₀ * x + p.a₁ * y + p.a₂) := rfl
  have hf2 : (p.clampedDrift ξ).ofLp 2 =
      p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon x - (z - p.zb) / p.τz) := rfl
  rw [hf0, hf1, hf2]
  have hb0_xy : p.b₀ * x * y ≤ |p.b₀| * (1 + x ^ 2 + y ^ 2 + z ^ 2) := by
    have habs : p.b₀ * x * y ≤ |p.b₀| * |x * y| := by
      have := le_abs_self (p.b₀ * (x * y)); rwa [abs_mul, ← mul_assoc] at this
    exact habs.trans (mul_le_mul_of_nonneg_left
      ((abs_mul_le_sq_add_sq x y).trans hxy_le) (abs_nonneg _))
  have hb1_x2 : p.b₁ * x ^ 2 ≤ p.b₁ * (1 + x ^ 2 + y ^ 2 + z ^ 2) :=
    mul_le_mul_of_nonneg_left hx_le p.hb₁.le
  have hhill_x : -x * hillFeedback p.μ p.z₀ (max z 0) ≤
      p.μ * (1 + x ^ 2 + y ^ 2 + z ^ 2) := by
    have h1 : |-x * hillFeedback p.μ p.z₀ (max z 0)| ≤ |x| * p.μ := by
      rw [abs_mul, abs_neg, abs_of_nonneg hhill0]
      exact mul_le_mul_of_nonneg_left hhill_le (abs_nonneg _)
    have h2 : |x| ≤ 1 + x ^ 2 + y ^ 2 + z ^ 2 := (abs_le_one_add_sq x).trans h1x_le
    linarith [le_abs_self (-x * hillFeedback p.μ p.z₀ (max z 0)),
      mul_le_mul_of_nonneg_right h2 p.hμ.le]
  have hx4 : 0 ≤ p.τ * x ^ 4 := by positivity
  have hterm0 : x * (p.τ * (p.b₀ * y + p.b₁ * x - x ^ 3 - hillFeedback p.μ p.z₀ (max z 0))) ≤
      p.τ * (|p.b₀| + p.b₁ + p.μ) * (1 + x ^ 2 + y ^ 2 + z ^ 2) := by
    have hexp : x * (p.τ * (p.b₀ * y + p.b₁ * x - x ^ 3 - hillFeedback p.μ p.z₀ (max z 0))) =
        p.τ * (p.b₀ * x * y + p.b₁ * x ^ 2 + (-x * hillFeedback p.μ p.z₀ (max z 0))) -
          p.τ * x ^ 4 := by ring
    rw [hexp]
    have hsum_in : p.b₀ * x * y + p.b₁ * x ^ 2 + (-x * hillFeedback p.μ p.z₀ (max z 0)) ≤
        (|p.b₀| + p.b₁ + p.μ) * (1 + x ^ 2 + y ^ 2 + z ^ 2) := by linarith
    have hm := mul_le_mul_of_nonneg_left hsum_in p.hτ.le
    linarith
  have ha1_y2 : p.τ * p.ε * p.k * p.a₁ * y ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_neg_of_pos_of_neg (mul_pos (mul_pos p.hτ p.hε) p.hk) p.ha₁).le (sq_nonneg y)
  have ha0_xy : p.a₀ * (x * y) ≤ p.a₀ * (1 + x ^ 2 + y ^ 2 + z ^ 2) :=
    mul_le_mul_of_nonneg_left ((mul_le_sq_add_sq x y).trans hxy_le) p.ha₀.le
  have ha2_y : p.a₂ * y ≤ p.a₂ * (1 + x ^ 2 + y ^ 2 + z ^ 2) :=
    mul_le_mul_of_nonneg_left ((le_one_add_sq y).trans h1y_le) p.ha₂.le
  have hterm1 : y * (p.τ * p.ε * p.k * (p.a₀ * x + p.a₁ * y + p.a₂)) ≤
      p.τ * p.ε * p.k * (p.a₀ + p.a₂) * (1 + x ^ 2 + y ^ 2 + z ^ 2) := by
    have hexp : y * (p.τ * p.ε * p.k * (p.a₀ * x + p.a₁ * y + p.a₂)) =
        p.τ * p.ε * p.k * (p.a₀ * (x * y) + p.a₂ * y) + p.τ * p.ε * p.k * p.a₁ * y ^ 2 := by
      ring
    rw [hexp]
    have hsum_in : p.a₀ * (x * y) + p.a₂ * y ≤
        (p.a₀ + p.a₂) * (1 + x ^ 2 + y ^ 2 + z ^ 2) := by linarith
    have hm := mul_le_mul_of_nonneg_left hsum_in (mul_pos (mul_pos p.hτ p.hε) p.hk).le
    linarith
  have hsig_z : z * sigmoidActivation p.lam p.ρ p.xon x ≤
      p.lam * (1 + x ^ 2 + y ^ 2 + z ^ 2) := by
    have h1 : |z * sigmoidActivation p.lam p.ρ p.xon x| ≤ |z| * p.lam := by
      rw [abs_mul, abs_of_nonneg hsig0]
      exact mul_le_mul_of_nonneg_left hsig_le (abs_nonneg _)
    have h2 : |z| ≤ 1 + x ^ 2 + y ^ 2 + z ^ 2 := (abs_le_one_add_sq z).trans h1z_le
    linarith [le_abs_self (z * sigmoidActivation p.lam p.ρ p.xon x),
      mul_le_mul_of_nonneg_right h2 p.hlam.le]
  have hzb_z : z * (p.zb / p.τz) ≤ (p.zb / p.τz) * (1 + x ^ 2 + y ^ 2 + z ^ 2) :=
    (mul_comm z _).trans_le
      (mul_le_mul_of_nonneg_left ((le_one_add_sq z).trans h1z_le) (div_pos p.hzb p.hτz).le)
  have hz_diss : -(z ^ 2 / p.τz) ≤ 0 := neg_nonpos.mpr (div_nonneg (sq_nonneg z) p.hτz.le)
  have hterm2 : z * (p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon x - (z - p.zb) / p.τz)) ≤
      p.τ * p.ε * (p.lam + p.zb / p.τz) * (1 + x ^ 2 + y ^ 2 + z ^ 2) := by
    have hexp : z * (p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon x - (z - p.zb) / p.τz)) =
        p.τ * p.ε * (z * sigmoidActivation p.lam p.ρ p.xon x + z * (p.zb / p.τz) +
          (-(z ^ 2 / p.τz))) := by ring
    rw [hexp]
    have hsum_in : z * sigmoidActivation p.lam p.ρ p.xon x + z * (p.zb / p.τz) +
        (-(z ^ 2 / p.τz)) ≤ (p.lam + p.zb / p.τz) * (1 + x ^ 2 + y ^ 2 + z ^ 2) := by linarith
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hsum_in (mul_pos p.hτ p.hε).le
  dsimp only [K_f]
  linarith

/-- **Theorem 2.3 (`\label{EUICC}`, `main.tex:291-372`, finite horizon $[0, T]$)**: if
$g_1, g_2 : \mathbb{R}^3 \to \mathbb{R}$ are Borel measurable, locally Lipschitz on bounded subsets
of $\mathcal{R} = \mathbb{R}^2 \times [0, \infty)$, and satisfy
$\frac{1}{2}g_1(\xi)^2 + \frac{1}{2}\varepsilon g_2(\xi)^2 \le K(1 + \|\xi\|^2)$ on $\mathcal{R}$,
then for every $\mathcal{F}_0$-strongly measurable $\xi_0 \in L^2(\Omega; \mathbb{R}^3)$ with
$\xi_0 \in \mathcal{R}$ $P$-almost surely, there exists a pathwise unique strong $L^2$ solution
$\xi_t$ of `\eqref{SICC}` on $[0, T]$ remaining $P$-almost surely in $\mathcal{R}$. -/
theorem ICCParams.exists_unique_stochasticSolutionOn (p : ICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (T : ℝ≥0)
    {g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ} {K : ℝ}
    (hg₁_meas : Measurable g₁) (hg₂_meas : Measurable g₂)
    (hg_lip : ∀ n : ℕ, 1 ≤ n → ∃ L_g : ℝ, 0 ≤ L_g ∧ ∀ u v : EuclideanSpace ℝ (Fin 3),
      u ∈ iccDomain → v ∈ iccDomain → ‖u‖ ≤ n → ‖v‖ ≤ n →
        |g₁ u - g₁ v| ≤ L_g * ‖u - v‖ ∧ |g₂ u - g₂ v| ≤ L_g * ‖u - v‖)
    (hg_growth : ∀ ξ ∈ iccDomain,
      (1 / 2) * (g₁ ξ) ^ 2 + (1 / 2) * p.ε * (g₂ ξ) ^ 2 ≤ K * (1 + ‖ξ‖ ^ 2))
    {ξ₀ : Ω → EuclideanSpace ℝ (Fin 3)}
    (hξ₀_meas : StronglyMeasurable[ℱ 0] ξ₀)
    (hξ₀_lp : MemLp ξ₀ 2 P)
    (hξ₀_dom : ∀ᵐ ω ∂P, ξ₀ ω ∈ iccDomain) :
    ∃ ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3),
      p.IsStochasticSolutionOn hB T g₁ g₂ ξ₀ ξ ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, ξ t ω ∈ iccDomain) ∧
      ∀ (ξ₀' : Ω → EuclideanSpace ℝ (Fin 3))
        (ξ' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)),
        ξ₀' =ᵐ[P] ξ₀ → p.IsStochasticSolutionOn hB T g₁ g₂ ξ₀' ξ' →
          ∀ᵐ ω ∂P, ∀ t ≤ T, ξ' t ω = ξ t ω := by
  have hK_nn : 0 ≤ K := by
    have h0 := hg_growth 0 (by simp)
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      mul_one] at h0
    exact (add_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (by norm_num) p.hε.le) (sq_nonneg _))).trans h0
  let f_cl : ℝ≥0 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun _ ξ ↦ p.clampedDrift ξ
  let σ_cl : Fin 2 → ℝ≥0 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun k _ ξ ↦ p.diffusionVec (g₁ ∘ iccDomainProj) (g₂ ∘ iccDomainProj) k ξ
  have hf_cl_meas : Measurable (Function.uncurry f_cl) :=
    p.continuous_clampedDrift.measurable.comp measurable_snd
  have hσ_unclamped_meas (k : Fin 2) :
      Measurable (Function.uncurry fun (_ : ℝ≥0) ξ ↦ p.diffusionVec g₁ g₂ k ξ) := by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.measurable.comp
      (Measurable.of_eval fun i : Fin 3 ↦ ?_)
    fin_cases k <;> fin_cases i
    · exact hg₁_meas.comp measurable_snd
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const.mul (hg₂_meas.comp measurable_snd)
    · exact measurable_const
  have hσ_cl_meas (k : Fin 2) : Measurable (Function.uncurry (σ_cl k)) := by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.measurable.comp
      (Measurable.of_eval fun i : Fin 3 ↦ ?_)
    fin_cases k <;> fin_cases i
    · exact (hg₁_meas.comp continuous_iccDomainProj.measurable).comp measurable_snd
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const.mul
        ((hg₂_meas.comp continuous_iccDomainProj.measurable).comp measurable_snd)
    · exact measurable_const
  have hLip_cl : ∀ n : ℕ, 1 ≤ n → ∃ L : ℝ, 0 ≤ L ∧ ∀ t ≤ T, ∀ u v : EuclideanSpace ℝ (Fin 3),
      ‖u‖ ≤ n → ‖v‖ ≤ n →
        ‖f_cl t u - f_cl t v‖ ^ 2 + ∑ k : Fin 2, ‖σ_cl k t u - σ_cl k t v‖ ^ 2 ≤
          L ^ 2 * ‖u - v‖ ^ 2 := by
    intro n hn
    obtain ⟨L_f, _, hLf⟩ := p.clampedDrift_localLipschitz n
    obtain ⟨L_g, hLg_nn, hLg⟩ := hg_lip n hn
    let L_tot : ℝ := Real.sqrt (L_f ^ 2 + (1 + p.ε) * L_g ^ 2)
    have := p.hε
    refine ⟨L_tot, Real.sqrt_nonneg _, fun _ _ u v hu hv ↦ ?_⟩
    have hg_pair := hLg (iccDomainProj u) (iccDomainProj v) (iccDomainProj_mem u)
      (iccDomainProj_mem v) ((norm_iccDomainProj_le u).trans hu)
      ((norm_iccDomainProj_le v).trans hv)
    have hg1_le : |g₁ (iccDomainProj u) - g₁ (iccDomainProj v)| ≤ L_g * ‖u - v‖ :=
      hg_pair.1.trans (mul_le_mul_of_nonneg_left (norm_iccDomainProj_sub_le u v) hLg_nn)
    have hg2_le : |g₂ (iccDomainProj u) - g₂ (iccDomainProj v)| ≤ L_g * ‖u - v‖ :=
      hg_pair.2.trans (mul_le_mul_of_nonneg_left (norm_iccDomainProj_sub_le u v) hLg_nn)
    have hf_sq : ‖f_cl 0 u - f_cl 0 v‖ ^ 2 ≤ L_f ^ 2 * ‖u - v‖ ^ 2 := hLf u v hu hv
    have hσ_sq : ∑ k : Fin 2, ‖σ_cl k 0 u - σ_cl k 0 v‖ ^ 2 ≤
        (1 + p.ε) * L_g ^ 2 * ‖u - v‖ ^ 2 := by
      rw [Fin.sum_univ_two]
      have hk0 : ‖σ_cl 0 0 u - σ_cl 0 0 v‖ ^ 2 =
          (g₁ (iccDomainProj u) - g₁ (iccDomainProj v)) ^ 2 := by
        rw [norm_sq_fin3]; simp [σ_cl]
      have hk1 : ‖σ_cl 1 0 u - σ_cl 1 0 v‖ ^ 2 =
          p.ε * (g₂ (iccDomainProj u) - g₂ (iccDomainProj v)) ^ 2 := by
        rw [norm_sq_fin3]
        have c0 : (σ_cl 1 0 u - σ_cl 1 0 v).ofLp 0 = 0 := by simp [σ_cl]
        have c1 : (σ_cl 1 0 u - σ_cl 1 0 v).ofLp 1 =
            Real.sqrt p.ε * (g₂ (iccDomainProj u) - g₂ (iccDomainProj v)) := by
          simp [σ_cl]; ring
        have c2 : (σ_cl 1 0 u - σ_cl 1 0 v).ofLp 2 = 0 := by simp [σ_cl]
        rw [c0, c1, c2, mul_pow, Real.sq_sqrt p.hε.le]; ring
      rw [hk0, hk1]
      have h1sq := pow_le_pow_left₀ (abs_nonneg _) hg1_le 2
      have h2sq := pow_le_pow_left₀ (abs_nonneg _) hg2_le 2
      rw [sq_abs, mul_pow] at h1sq h2sq
      have h2ε := mul_le_mul_of_nonneg_left h2sq p.hε.le
      linarith
    have hLtot_sq : L_tot ^ 2 = L_f ^ 2 + (1 + p.ε) * L_g ^ 2 := Real.sq_sqrt (by positivity)
    change ‖f_cl 0 u - f_cl 0 v‖ ^ 2 + ∑ k : Fin 2, ‖σ_cl k 0 u - σ_cl k 0 v‖ ^ 2 ≤
      L_tot ^ 2 * ‖u - v‖ ^ 2
    rw [hLtot_sq]
    linarith
  obtain ⟨K_f, hKf_nn, hKf⟩ := p.inner_clampedDrift_le
  let K_tot : ℝ := K + K_f
  have hKtot_nn : 0 ≤ K_tot := add_nonneg hK_nn hKf_nn
  have hMono_cl : ∀ t ≤ T, ∀ ξ : EuclideanSpace ℝ (Fin 3),
      ⟪ξ, f_cl t ξ⟫_ℝ + (1 / 2) * ∑ k : Fin 2, ‖σ_cl k t ξ‖ ^ 2 ≤
        K_tot * (1 + ‖ξ‖ ^ 2) := by
    intro _ _ ξ
    have hinner : ⟪ξ, f_cl 0 ξ⟫_ℝ ≤ K_f * (1 + ‖ξ‖ ^ 2) := hKf ξ
    have hdiff_cl : (1 / 2) * ∑ k : Fin 2, ‖σ_cl k 0 ξ‖ ^ 2 ≤ K * (1 + ‖ξ‖ ^ 2) := by
      rw [Fin.sum_univ_two]
      have hk0 : ‖σ_cl 0 0 ξ‖ ^ 2 = (g₁ (iccDomainProj ξ)) ^ 2 := by
        rw [norm_sq_fin3]; simp [σ_cl]
      have hk1 : ‖σ_cl 1 0 ξ‖ ^ 2 = p.ε * (g₂ (iccDomainProj ξ)) ^ 2 := by
        rw [norm_sq_fin3]
        have c0 : (σ_cl 1 0 ξ).ofLp 0 = 0 := by simp [σ_cl]
        have c1 : (σ_cl 1 0 ξ).ofLp 1 = Real.sqrt p.ε * g₂ (iccDomainProj ξ) := by simp [σ_cl]
        have c2 : (σ_cl 1 0 ξ).ofLp 2 = 0 := by simp [σ_cl]
        rw [c0, c1, c2, mul_pow, Real.sq_sqrt p.hε.le]; ring
      rw [hk0, hk1, mul_add, ← mul_assoc]
      refine (hg_growth (iccDomainProj ξ) (iccDomainProj_mem ξ)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hK_nn
      linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_iccDomainProj_le ξ) 2]
    dsimp only [K_tot]
    change ⟪ξ, f_cl 0 ξ⟫_ℝ + (1 / 2) * ∑ k : Fin 2, ‖σ_cl k 0 ξ‖ ^ 2 ≤ K_tot * (1 + ‖ξ‖ ^ 2)
    linarith
  obtain ⟨ξ, hξ_cl, hξ_cl_uniq⟩ := exists_unique_isStrongItoSDESolutionOn_of_monotoneGrowth
    hB hcW T hf_cl_meas hσ_cl_meas hLip_cl hKtot_nn hMono_cl hξ₀_meas hξ₀_lp
  have hσ2_zero : ∀ (k : Fin 2) (s : ℝ≥0) (v : EuclideanSpace ℝ (Fin 3)),
      (σ_cl k s v).ofLp 2 = 0 := by
    intro k s v; fin_cases k <;> simp [σ_cl]
  have hz_cl_eq := hξ_cl.ae_forall_le_drift_coord_eq_of_zero_diff hcW 2 hσ2_zero
  have hξ_dom : ∀ᵐ ω ∂P, ∀ t ≤ T, ξ t ω ∈ iccDomain := by
    filter_upwards [hξ₀_dom, hξ_cl.ae_continuous, hz_cl_eq] with ω h0 hcξ heq
    exact ((calcium_nonneg_and_pos_of_variation_of_constants p
      ((EuclideanSpace.proj 0).continuous.comp hcξ)
      ((EuclideanSpace.proj 2).continuous.comp hcξ) heq).1 h0).1
  have hξ_sol : p.IsStochasticSolutionOn hB T g₁ g₂ ξ₀ ξ := by
    refine hξ_cl.of_ae_forall_le_eq hcW hξ_cl.isStronglyPredictable hξ_cl.ae_continuous
      hσ_unclamped_meas ?_
    filter_upwards [hξ_dom] with ω hdom t ht
    have hdt := hdom t ht
    have hproj := iccDomainProj_eq_self hdt
    refine ⟨rfl, (ICCParams.clampedDrift_eq_drift hdt).symm, fun k ↦ ?_⟩
    fin_cases k <;> simp [σ_cl, hproj]
  refine ⟨ξ, hξ_sol, hξ_dom, fun ξ₀' ξ' hξ₀' hξ' ↦ ?_⟩
  have hξ₀'_dom : ∀ᵐ ω ∂P, ξ₀' ω ∈ iccDomain := by
    filter_upwards [hξ₀', hξ₀_dom] with ω heq hdom
    rwa [heq]
  have hξ'_dom : ∀ᵐ ω ∂P, ∀ t ≤ T, ξ' t ω ∈ iccDomain := by
    filter_upwards [(p.calcium_positivity_on hcW hξ').2.1 hξ₀'_dom] with ω hω
    exact hω.1
  have hξ'_cl : IsStrongItoSDESolutionOn hB T f_cl σ_cl ξ₀' ξ' := by
    refine hξ'.of_ae_forall_le_eq hcW hξ'.isStronglyPredictable hξ'.ae_continuous hσ_cl_meas ?_
    filter_upwards [hξ'_dom] with ω hdom t ht
    have hdt := hdom t ht
    have hproj := iccDomainProj_eq_self hdt
    refine ⟨rfl, ICCParams.clampedDrift_eq_drift hdt, fun k ↦ ?_⟩
    fin_cases k <;> simp [σ_cl, hproj]
  exact hξ_cl_uniq ξ₀' ξ' hξ₀' hξ'_cl

/-- **Global $[0, \infty)$ version of Theorem 2.3**: under the hypotheses of
Theorem 2.3, there exists a pathwise unique global strong $L^2$ solution $\xi$ of `\eqref{SICC}` on
$[0, \infty)$ remaining $P$-almost surely in $\mathcal{R}$. -/
theorem ICCParams.exists_unique_stochasticSolution (p : ICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ} {K : ℝ}
    (hg₁_meas : Measurable g₁) (hg₂_meas : Measurable g₂)
    (hg_lip : ∀ n : ℕ, 1 ≤ n → ∃ L_g : ℝ, 0 ≤ L_g ∧ ∀ u v : EuclideanSpace ℝ (Fin 3),
      u ∈ iccDomain → v ∈ iccDomain → ‖u‖ ≤ n → ‖v‖ ≤ n →
        |g₁ u - g₁ v| ≤ L_g * ‖u - v‖ ∧ |g₂ u - g₂ v| ≤ L_g * ‖u - v‖)
    (hg_growth : ∀ ξ ∈ iccDomain,
      (1 / 2) * (g₁ ξ) ^ 2 + (1 / 2) * p.ε * (g₂ ξ) ^ 2 ≤ K * (1 + ‖ξ‖ ^ 2))
    {ξ₀ : Ω → EuclideanSpace ℝ (Fin 3)}
    (hξ₀_meas : StronglyMeasurable[ℱ 0] ξ₀)
    (hξ₀_lp : MemLp ξ₀ 2 P)
    (hξ₀_dom : ∀ᵐ ω ∂P, ξ₀ ω ∈ iccDomain) :
    ∃ ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3),
      p.IsStochasticSolution hB g₁ g₂ ξ₀ ξ ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ξ t ω ∈ iccDomain) ∧
      ∀ (ξ₀' : Ω → EuclideanSpace ℝ (Fin 3))
        (ξ' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)),
        ξ₀' =ᵐ[P] ξ₀ → p.IsStochasticSolution hB g₁ g₂ ξ₀' ξ' →
          ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ξ' t ω = ξ t ω := by
  have hex (N : ℕ) := p.exists_unique_stochasticSolutionOn hB hcW (N + 1 : ℝ≥0)
    hg₁_meas hg₂_meas hg_lip hg_growth hξ₀_meas hξ₀_lp hξ₀_dom
  choose ξseq hξseq_sol _ hξseq_uniq using hex
  let ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3) := fun t ω ↦ ξseq ⌊(t : ℝ)⌋₊ t ω
  have hfst : @Measurable (ℝ≥0 × Ω) ℝ≥0 ℱ.predictable _ Prod.fst :=
    (StronglyAdapted.isStronglyPredictable_of_continuous
      (ℱ := ℱ) (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ continuous_id)).measurable
  have hξ_pred : IsStronglyPredictable ℱ ξ := by
    have hidx (N : ℕ) :
        MeasurableSet[ℱ.predictable] ((fun q : ℝ≥0 × Ω ↦ ⌊(q.1 : ℝ)⌋₊) ⁻¹' {N}) := by
      have hpre : ((fun q : ℝ≥0 × Ω ↦ ⌊(q.1 : ℝ)⌋₊) ⁻¹' {N}) =
          Prod.fst ⁻¹' Set.Ico (N : ℝ≥0) (N + 1 : ℝ≥0) := by
        ext ⟨t, ω⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico,
          Nat.floor_eq_iff (NNReal.coe_nonneg t)]
        exact_mod_cast Iff.rfl
      rw [hpre]
      exact hfst measurableSet_Ico
    refine Measurable.stronglyMeasurable fun S hS ↦ ?_
    have hset : (Function.uncurry ξ) ⁻¹' S =
        ⋃ N : ℕ, ((fun q : ℝ≥0 × Ω ↦ ⌊(q.1 : ℝ)⌋₊) ⁻¹' {N}) ∩
          (Function.uncurry (ξseq N) ⁻¹' S) := by ext q; simp [ξ, Function.uncurry]
    rw [hset]
    exact MeasurableSet.iUnion fun N ↦
      (hidx N).inter ((hξseq_sol N).isStronglyPredictable.measurable hS)
  have hcoh_pair (N M : ℕ) :
      ∀ᵐ ω ∂P, N ≤ M → ∀ t ≤ (N + 1 : ℝ≥0), ξseq M t ω = ξseq N t ω := by
    by_cases hNM : N ≤ M
    · have hle : (N + 1 : ℝ≥0) ≤ (M + 1 : ℝ≥0) := by exact_mod_cast Nat.add_le_add_right hNM 1
      filter_upwards [hξseq_uniq N ξ₀ (ξseq M) EventuallyEq.rfl
        ((hξseq_sol M).mono_horizon hcW hle)] with ω hω _
      exact hω
    · exact .of_forall fun _ h ↦ (hNM h).elim
  have hcoh : ∀ᵐ ω ∂P, (∀ (N : ℕ), Continuous (fun t ↦ ξseq N t ω)) ∧
      ∀ (M : ℕ), ∀ t ≤ (M + 1 : ℝ≥0), ξ t ω = ξseq M t ω := by
    filter_upwards [ae_all_iff.mpr fun N ↦ (hξseq_sol N).ae_continuous,
      ae_all_iff.mpr fun N ↦ ae_all_iff.mpr fun M ↦ hcoh_pair N M] with ω hc hpair
    refine ⟨hc, fun M t htM ↦ ?_⟩
    dsimp only [ξ]
    have ht_le : t ≤ (⌊(t : ℝ)⌋₊ + 1 : ℝ≥0) := by
      exact_mod_cast (Nat.lt_floor_add_one (t : ℝ)).le
    rcases le_total ⌊(t : ℝ)⌋₊ M with hNM | hMN
    · exact (hpair ⌊(t : ℝ)⌋₊ M hNM t ht_le).symm
    · exact hpair M ⌊(t : ℝ)⌋₊ hMN t htM
  have hξ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ ξ t ω) := by
    filter_upwards [hcoh] with ω ⟨hc, heq⟩
    refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
    let M := ⌊(t₀ : ℝ)⌋₊
    have ht₀_lt : t₀ < (M + 1 : ℝ≥0) := by
      exact_mod_cast (Nat.lt_floor_add_one (t₀ : ℝ))
    have hev : (fun t ↦ ξ t ω) =ᶠ[𝓝 t₀] (fun t ↦ ξseq M t ω) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht₀_lt) fun t ht ↦ heq M t (le_of_lt ht)
    exact (hc M).continuousAt.congr hev.symm
  have hσ_meas (k : Fin 2) :
      Measurable (Function.uncurry fun (_ : ℝ≥0) u ↦ p.diffusionVec g₁ g₂ k u) := by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.measurable.comp
      (Measurable.of_eval fun i : Fin 3 ↦ ?_)
    fin_cases k <;> fin_cases i
    · exact hg₁_meas.comp measurable_snd
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const.mul (hg₂_meas.comp measurable_snd)
    · exact measurable_const
  have hξ_sol : p.IsStochasticSolution hB g₁ g₂ ξ₀ ξ := by
    intro T
    let M := ⌊(T : ℝ)⌋₊
    have hTM : T ≤ (M + 1 : ℝ≥0) := by exact_mod_cast (Nat.lt_floor_add_one (T : ℝ)).le
    refine ((hξseq_sol M).mono_horizon hcW hTM).of_ae_forall_le_eq hcW hξ_pred hξ_cont
      hσ_meas ?_
    filter_upwards [hcoh] with ω ⟨_, heq⟩ t htT
    have heqt := heq M t (htT.trans hTM)
    exact ⟨heqt, by rw [heqt], fun _ ↦ by rw [heqt]⟩
  have hξ_dom : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ξ t ω ∈ iccDomain := by
    filter_upwards [p.calcium_positivity_global hcW hξ_sol hξ₀_dom] with ω hω
    exact hω.1
  refine ⟨ξ, hξ_sol, hξ_dom, fun ξ₀' ξ' hξ₀' hξ' ↦ ?_⟩
  have hN_eq (N : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ (N + 1 : ℝ≥0), ξ' t ω = ξ t ω := by
    filter_upwards [hξseq_uniq N ξ₀' ξ' hξ₀' (hξ' (N + 1 : ℝ≥0)), hcoh] with ω h1 ⟨_, h2⟩ t ht
    exact (h1 t ht).trans (h2 N t ht).symm
  filter_upwards [ae_all_iff.mpr hN_eq] with ω hω t
  have ht_le : t ≤ (⌊(t : ℝ)⌋₊ + 1 : ℝ≥0) := by
    exact_mod_cast (Nat.lt_floor_add_one (t : ℝ)).le
  exact hω ⌊(t : ℝ)⌋₊ t ht_le

/-! ### 3. Remark after Theorem 2.3 (`main.tex:374-380`, Linear Model `\eqref{lineal}`) -/

/-- **Exact growth constant for the 3D linear multiplicative noise model `\eqref{lineal}`
(`main.tex:374-380`)**: $g_1(\xi) = \sigma_1 x + \sigma_2 y$ and
$g_2(\xi) = \sigma_3 x + \sigma_4 y$ satisfy
$$\frac{1}{2}g_1(\xi)^2 + \frac{1}{2}\varepsilon g_2(\xi)^2
  \le \max\{\sigma_1^2 + \varepsilon \sigma_3^2,\; \sigma_2^2 + \varepsilon \sigma_4^2\}
    (1 + \|\xi\|^2).$$ -/
theorem ICCParams.linearICCNoise_growth (p : ICCParams)
    (σ₁ σ₂ σ₃ σ₄ : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    (1 / 2) * (linearICCNoise1 σ₁ σ₂ ξ) ^ 2 +
      (1 / 2) * p.ε * (linearICCNoise2 σ₃ σ₄ ξ) ^ 2 ≤
      max (σ₁ ^ 2 + p.ε * σ₃ ^ 2) (σ₂ ^ 2 + p.ε * σ₄ ^ 2) * (1 + ‖ξ‖ ^ 2) := by
  rw [norm_sq_fin3]
  simp only [linearICCNoise1_apply, linearICCNoise2_apply]
  set x := ξ.ofLp 0
  set y := ξ.ofLp 1
  set z := ξ.ofLp 2
  set K := max (σ₁ ^ 2 + p.ε * σ₃ ^ 2) (σ₂ ^ 2 + p.ε * σ₄ ^ 2)
  have := p.hε
  have hK1 : σ₁ ^ 2 + p.ε * σ₃ ^ 2 ≤ K := le_max_left _ _
  have hK2 : σ₂ ^ 2 + p.ε * σ₄ ^ 2 ≤ K := le_max_right _ _
  have hK_nn : 0 ≤ K := (by positivity : 0 ≤ σ₁ ^ 2 + p.ε * σ₃ ^ 2).trans hK1
  have hsq1 : (1 / 2) * (σ₁ * x + σ₂ * y) ^ 2 ≤ σ₁ ^ 2 * x ^ 2 + σ₂ ^ 2 * y ^ 2 := by
    nlinarith [sq_nonneg (σ₁ * x - σ₂ * y)]
  have hsq2 : (1 / 2) * p.ε * (σ₃ * x + σ₄ * y) ^ 2 ≤
      p.ε * (σ₃ ^ 2 * x ^ 2 + σ₄ ^ 2 * y ^ 2) := by
    have h : (1 / 2) * (σ₃ * x + σ₄ * y) ^ 2 ≤ σ₃ ^ 2 * x ^ 2 + σ₄ ^ 2 * y ^ 2 := by
      nlinarith [sq_nonneg (σ₃ * x - σ₄ * y)]
    linarith [mul_le_mul_of_nonneg_left h p.hε.le]
  linarith [mul_le_mul_of_nonneg_right hK1 (sq_nonneg x),
    mul_le_mul_of_nonneg_right hK2 (sq_nonneg y),
    mul_nonneg hK_nn (add_nonneg zero_le_one (sq_nonneg z))]

/-- **Well-posedness of the 3D linear stochastic ICC model `\eqref{lineal}` (`main.tex:374-380`)**:
applying Theorem 2.3 to `linearICCNoise1 σ₁ σ₂` and `linearICCNoise2 σ₃ σ₄` yields global strong
existence and pathwise uniqueness on $[0, \infty)$ in $\mathcal{R}$. -/
theorem ICCParams.exists_unique_linearStochasticSolution (p : ICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (σ₁ σ₂ σ₃ σ₄ : ℝ)
    {ξ₀ : Ω → EuclideanSpace ℝ (Fin 3)}
    (hξ₀_meas : StronglyMeasurable[ℱ 0] ξ₀)
    (hξ₀_lp : MemLp ξ₀ 2 P)
    (hξ₀_dom : ∀ᵐ ω ∂P, ξ₀ ω ∈ iccDomain) :
    ∃ ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3),
      p.IsStochasticSolution hB (linearICCNoise1 σ₁ σ₂) (linearICCNoise2 σ₃ σ₄) ξ₀ ξ ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ξ t ω ∈ iccDomain) ∧
      ∀ (ξ₀' : Ω → EuclideanSpace ℝ (Fin 3))
        (ξ' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)),
        ξ₀' =ᵐ[P] ξ₀ →
          p.IsStochasticSolution hB (linearICCNoise1 σ₁ σ₂) (linearICCNoise2 σ₃ σ₄) ξ₀' ξ' →
            ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ξ' t ω = ξ t ω := by
  have hg1_cont : Continuous (linearICCNoise1 σ₁ σ₂) :=
    (continuous_const.mul (EuclideanSpace.proj 0).continuous).add
      (continuous_const.mul (EuclideanSpace.proj 1).continuous)
  have hg2_cont : Continuous (linearICCNoise2 σ₃ σ₄) :=
    (continuous_const.mul (EuclideanSpace.proj 0).continuous).add
      (continuous_const.mul (EuclideanSpace.proj 1).continuous)
  have hg_lip : ∀ n : ℕ, 1 ≤ n → ∃ L_g : ℝ, 0 ≤ L_g ∧ ∀ u v : EuclideanSpace ℝ (Fin 3),
      u ∈ iccDomain → v ∈ iccDomain → ‖u‖ ≤ n → ‖v‖ ≤ n →
        |linearICCNoise1 σ₁ σ₂ u - linearICCNoise1 σ₁ σ₂ v| ≤ L_g * ‖u - v‖ ∧
        |linearICCNoise2 σ₃ σ₄ u - linearICCNoise2 σ₃ σ₄ v| ≤ L_g * ‖u - v‖ := by
    intro _ _
    refine ⟨|σ₁| + |σ₂| + |σ₃| + |σ₄|, by positivity, fun u v _ _ _ _ ↦ ?_⟩
    have h0 : |u.ofLp 0 - v.ofLp 0| ≤ ‖u - v‖ := by
      have hsq : ((u - v).ofLp 0) ^ 2 ≤ ‖u - v‖ ^ 2 := by
        rw [norm_sq_fin3]
        linarith [sq_nonneg ((u - v).ofLp 1), sq_nonneg ((u - v).ofLp 2)]
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (u - v))]
      exact Real.sqrt_le_sqrt hsq
    have h1 : |u.ofLp 1 - v.ofLp 1| ≤ ‖u - v‖ := by
      have hsq : ((u - v).ofLp 1) ^ 2 ≤ ‖u - v‖ ^ 2 := by
        rw [norm_sq_fin3]
        linarith [sq_nonneg ((u - v).ofLp 0), sq_nonneg ((u - v).ofLp 2)]
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (u - v))]
      exact Real.sqrt_le_sqrt hsq
    constructor
    · rw [show linearICCNoise1 σ₁ σ₂ u - linearICCNoise1 σ₁ σ₂ v =
        σ₁ * (u.ofLp 0 - v.ofLp 0) + σ₂ * (u.ofLp 1 - v.ofLp 1) by simp; ring]
      have ht1 : |σ₁ * (u.ofLp 0 - v.ofLp 0)| ≤ |σ₁| * ‖u - v‖ := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
      have ht2 : |σ₂ * (u.ofLp 1 - v.ofLp 1)| ≤ |σ₂| * ‖u - v‖ := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      have h34 : 0 ≤ (|σ₃| + |σ₄|) * ‖u - v‖ := mul_nonneg (by positivity) (norm_nonneg _)
      linarith [abs_add_le (σ₁ * (u.ofLp 0 - v.ofLp 0)) (σ₂ * (u.ofLp 1 - v.ofLp 1))]
    · rw [show linearICCNoise2 σ₃ σ₄ u - linearICCNoise2 σ₃ σ₄ v =
        σ₃ * (u.ofLp 0 - v.ofLp 0) + σ₄ * (u.ofLp 1 - v.ofLp 1) by simp; ring]
      have ht3 : |σ₃ * (u.ofLp 0 - v.ofLp 0)| ≤ |σ₃| * ‖u - v‖ := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
      have ht4 : |σ₄ * (u.ofLp 1 - v.ofLp 1)| ≤ |σ₄| * ‖u - v‖ := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      have h12 : 0 ≤ (|σ₁| + |σ₂|) * ‖u - v‖ := mul_nonneg (by positivity) (norm_nonneg _)
      linarith [abs_add_le (σ₃ * (u.ofLp 0 - v.ofLp 0)) (σ₄ * (u.ofLp 1 - v.ofLp 1))]
  exact p.exists_unique_stochasticSolution hB hcW hg1_cont.measurable hg2_cont.measurable
    hg_lip (fun ξ _ ↦ p.linearICCNoise_growth σ₁ σ₂ σ₃ σ₄ ξ) hξ₀_meas hξ₀_lp hξ₀_dom

end

end

end Papers.arxiv_2609_13213
