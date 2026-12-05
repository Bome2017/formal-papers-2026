module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Kol, Maor Ben-Shahar, Kfir Sulimany,
   Dirk Englund, "A Machine-Verified Proof of a Quantum-Optimization Conjecture",
   arXiv:2606.29687 (v1), https://arxiv.org/abs/2606.29687. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.MarkovBernstein.Univariate
public import Papers.arxiv_2606_29687.BlochQSP

import PaperLib.NumericalAnalysis.Approximation.TrapezoidalQuadrature

/-!
# Trigonometric Quadrature Reduction for Per-Mode Residual Energies

This module proves that the per-mode QAOA residual energy $k \mapsto \varepsilon_k(\gamma, \beta)$
at circuit depth $p$ lies in `Complex.IsTrigPolyDegLE (2 * p + 1)`
(`PaperLib.Analysis.MvPolynomial.MarkovBernstein.Univariate`), and deduces via
`Complex.sum_exp_two_pi_I_mul_div_eq`
(`PaperLib.NumericalAnalysis.Approximation.TrapezoidalQuadrature`) the exact discrete Fourier
quadrature identity reducing the $N$-mode average
$\frac{1}{N} \sum_{q=0}^{N-1} \varepsilon_{\theta_q}(\gamma, \beta)$ at
$\theta_q = \frac{(2q + 1)\pi}{N}$ (for all $N \ge 2p + 2$) to the $p$-mode critical sum
$\frac{1}{p + 1} + \frac{1}{p + 1} \sum_{\ell=1}^{p}
\varepsilon_{\ell \pi / (p + 1)}(\gamma, \beta)$.

## Main declarations

- `Papers.«arxiv-2606.29687».isTrigPolyDegLE_costAxis`,
  `Papers.«arxiv-2606.29687».isTrigPolyDegLE_blochMagnetization`,
  `Papers.«arxiv-2606.29687».isTrigPolyDegLE_modeResidual`: per-mode residual energy at depth $p$
  satisfies `Complex.IsTrigPolyDegLE (2 * p + 1)`.
- `Papers.«arxiv-2606.29687».trigPoly_avg_eq`: discrete $M$-point average invariance for any
  `Complex.IsTrigPolyDegLE D f` with $D < M$.
- `Papers.«arxiv-2606.29687».avg_modeResidual_eq`: exact $N$-to-$p$ mode quadrature reduction
  for all $N \ge 2p + 2$.

## Source correspondence

- `FGGring.tex` (`arXiv:2606.29687v1`):
  - `\label{sec:review}`, `\label{eq:decomp}`: `isTrigPolyDegLE_modeResidual`, `trigPoly_avg_eq`,
    `avg_modeResidual_eq`.

-/

public section

namespace Papers.arxiv_2606_29687

open Matrix Complex
open scoped BigOperators

section TrigPolyQuadrature

lemma isTrigPolyDegLE_costAxis (i : Fin 3) :
    Complex.IsTrigPolyDegLE 1 (fun k : ℝ ↦ (costAxis k i : ℂ)) := by
  fin_cases i
  · simpa [costAxis, Complex.ofReal_neg, Complex.ofReal_sin, mul_comm] using
      Complex.isTrigPolyDegLE_cos_sin (k := 1) (d := 1) le_rfl 0 (-1)
  · simpa [costAxis] using Complex.isTrigPolyDegLE_const 0 1
  · simpa [costAxis, Complex.ofReal_cos] using
      Complex.isTrigPolyDegLE_cos_sin (k := 1) (d := 1) le_rfl 1 0

lemma isTrigPolyDegLE_blochMagnetization :
    ∀ {p : ℕ} (γ β : Fin p → ℝ) (i : Fin 3),
      Complex.IsTrigPolyDegLE (2 * p) (fun k : ℝ ↦ (blochMagnetization k γ β i : ℂ))
  | 0, γ, β, i => by
      simp_rw [blochMagnetization_zero_depth]
      exact Complex.isTrigPolyDegLE_const _ 0
  | p + 1, γ, β, i => by
      have ih : ∀ j : Fin 3, Complex.IsTrigPolyDegLE (2 * p)
          (fun k : ℝ ↦ (blochMagnetization k (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) j : ℂ)) :=
        fun j ↦ isTrigPolyDegLE_blochMagnetization (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) j
      let m : ℝ → Fin 3 → ℂ := fun k j ↦
        (blochMagnetization k (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) j : ℂ)
      have hdot : Complex.IsTrigPolyDegLE (2 * p + 1)
          (fun k : ℝ ↦ (costAxis k 0 : ℂ) * m k 0 + (costAxis k 1 : ℂ) * m k 1 +
            (costAxis k 2 : ℂ) * m k 2) := by
        have h0 := (ih 0).mul (isTrigPolyDegLE_costAxis 0)
        have h1 := (ih 1).mul (isTrigPolyDegLE_costAxis 1)
        have h2 := (ih 2).mul (isTrigPolyDegLE_costAxis 2)
        exact ((h0.add h1).add h2).congr fun _ ↦ by
          simp only [Pi.add_apply, Pi.mul_apply, m]
          ring
      have hcross : ∀ j : Fin 3, Complex.IsTrigPolyDegLE (2 * p + 1)
          (fun k : ℝ ↦ ((costAxis k ⨯₃
            blochMagnetization k (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc)) j : ℂ)) := by
        intro j
        have hc : ∀ a b : Fin 3, Complex.IsTrigPolyDegLE (2 * p + 1)
            (fun k : ℝ ↦ (costAxis k a : ℂ) * m k b - (costAxis k b : ℂ) * m k a) :=
          fun a b ↦ (((ih b).mul (isTrigPolyDegLE_costAxis a)).add
            (((ih a).mul (isTrigPolyDegLE_costAxis b)).smul (-1))).congr fun _ ↦ by
              simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
              ring
        fin_cases j
        · exact (hc 1 2).congr fun _ ↦ by simp [cross_apply, m]
        · exact (hc 2 0).congr fun _ ↦ by simp [cross_apply, m]
        · exact (hc 0 1).congr fun _ ↦ by simp [cross_apply, m]
      have hmid : ∀ j : Fin 3, Complex.IsTrigPolyDegLE (2 * p + 2)
          (fun k : ℝ ↦ ((rodriguesMat (costAxis k) (4 * γ (Fin.last p)) *ᵥ
            blochMagnetization k (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc)) j : ℂ)) := by
        intro j
        have ht1 := ((ih j).mono (by omega : 2 * p ≤ 2 * p + 2)).smul
          (Real.cos (4 * γ (Fin.last p)) : ℂ)
        have ht2 := ((hcross j).mono (by omega : 2 * p + 1 ≤ 2 * p + 2)).smul
          (Real.sin (4 * γ (Fin.last p)) : ℂ)
        have hdot' : Complex.IsTrigPolyDegLE (2 * p + 2) (fun k : ℝ ↦
            ((costAxis k 0 : ℂ) * m k 0 + (costAxis k 1 : ℂ) * m k 1 +
              (costAxis k 2 : ℂ) * m k 2) * (costAxis k j : ℂ)) :=
          hdot.mul (isTrigPolyDegLE_costAxis j)
        have ht3 := hdot'.smul ((1 - Real.cos (4 * γ (Fin.last p))) : ℂ)
        refine ((ht1.add ht2).add ht3).congr fun k ↦ ?_
        rw [rodriguesMat_mulVec]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three,
          Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
        dsimp [m]
        ring
      have hdeg : 2 * (p + 1) = 2 * p + 2 := by ring
      rw [hdeg]
      set R := rodriguesMat zHat (4 * β (Fin.last p))
      have h01 := ((hmid 0).smul (R i 0 : ℂ)).add ((hmid 1).smul (R i 1 : ℂ))
      refine (h01.add ((hmid 2).smul (R i 2 : ℂ))).congr fun k ↦ ?_
      rw [blochMagnetization_succ]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Complex.ofReal_add, Complex.ofReal_mul]
      ring

/-- Every per-mode residual energy $k \mapsto \varepsilon_k(\gamma, \beta)$ is a trigonometric
polynomial of degree at most $2p + 1$ (`Complex.IsTrigPolyDegLE (2 * p + 1)`). -/
theorem isTrigPolyDegLE_modeResidual {p : ℕ} (γ β : Fin p → ℝ) :
    Complex.IsTrigPolyDegLE (2 * p + 1) (fun k : ℝ ↦ (modeResidual k γ β : ℂ)) := by
  have h0 := (isTrigPolyDegLE_blochMagnetization γ β 0).mul (isTrigPolyDegLE_costAxis 0)
  have h1 := (isTrigPolyDegLE_blochMagnetization γ β 1).mul (isTrigPolyDegLE_costAxis 1)
  have h2 := (isTrigPolyDegLE_blochMagnetization γ β 2).mul (isTrigPolyDegLE_costAxis 2)
  have hdot := (h0.add h1).add h2
  have hc := Complex.isTrigPolyDegLE_const 1 (2 * p + 1)
  exact (hc.add (hdot.smul (-1))).congr fun k ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, modeResidual_def,
      dotProduct, Fin.sum_univ_three, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_add,
      Complex.ofReal_mul]
    ring

private lemma blochMagnetization_zero :
    ∀ {m : ℕ} (g b : Fin m → ℝ), blochMagnetization 0 g b = zHat
  | 0, _, _ => rfl
  | m + 1, g, b => by
      rw [blochMagnetization_succ, costAxis_zero, blochMagnetization_zero _ _,
        rodriguesMat_mulVec_self zHat_dot_self, rodriguesMat_mulVec_self zHat_dot_self]

@[simp] lemma modeResidual_zero {p : ℕ} (γ β : Fin p → ℝ) :
    modeResidual 0 γ β = 0 := by
  rw [modeResidual_def, costAxis_zero, blochMagnetization_zero, zHat_dot_self, sub_self]

private lemma blochMagnetization_pi :
    ∀ {m : ℕ} (g b : Fin m → ℝ), blochMagnetization Real.pi g b = zHat
  | 0, _, _ => rfl
  | m + 1, g, b => by
      rw [blochMagnetization_succ, costAxis_pi, blochMagnetization_pi _ _,
        rodriguesMat_mulVec_neg_self zHat_dot_self, rodriguesMat_mulVec_self zHat_dot_self]

@[simp] lemma modeResidual_pi {p : ℕ} (γ β : Fin p → ℝ) :
    modeResidual Real.pi γ β = 2 := by
  rw [modeResidual_def, costAxis_pi, blochMagnetization_pi, neg_dotProduct, zHat_dot_self]
  norm_num

private lemma blochMagnetization_add_two_pi (k : ℝ) :
    ∀ {m : ℕ} (g b : Fin m → ℝ),
      blochMagnetization (k + 2 * Real.pi) g b = blochMagnetization k g b
  | 0, _, _ => rfl
  | m + 1, g, b => by
      rw [blochMagnetization_succ, blochMagnetization_succ, costAxis_add_two_pi,
        blochMagnetization_add_two_pi k _ _]

lemma modeResidual_add_two_pi (k : ℝ) {p : ℕ} (γ β : Fin p → ℝ) :
    modeResidual (k + 2 * Real.pi) γ β = modeResidual k γ β := by
  rw [modeResidual_def, modeResidual_def, costAxis_add_two_pi, blochMagnetization_add_two_pi]

private def reflectY (v : Fin 3 → ℝ) : Fin 3 → ℝ := vec3 (-v 0) (-v 1) (v 2)

private lemma reflectY_zHat : reflectY zHat = zHat := by
  ext i; fin_cases i <;> simp [reflectY]

private lemma reflectY_costAxis (k : ℝ) : reflectY (costAxis k) = costAxis (-k) := by
  ext i; fin_cases i <;> simp [reflectY]

private lemma reflectY_dot (u v : Fin 3 → ℝ) : reflectY u ⬝ᵥ reflectY v = u ⬝ᵥ v := by
  simp [reflectY, dotProduct, Fin.sum_univ_three]

private lemma reflectY_cross (u v : Fin 3 → ℝ) :
    reflectY u ⨯₃ reflectY v = reflectY (u ⨯₃ v) := by
  ext i; fin_cases i <;> simp [reflectY, cross_apply] <;> ring

private lemma reflectY_rodrigues (n v : Fin 3 → ℝ) (θ : ℝ) :
    rodriguesMat (reflectY n) θ *ᵥ reflectY v = reflectY (rodriguesMat n θ *ᵥ v) := by
  rw [rodriguesMat_mulVec, rodriguesMat_mulVec, reflectY_cross, reflectY_dot]
  ext i; fin_cases i <;> simp [reflectY] <;> ring

private lemma blochMagnetization_neg (k : ℝ) :
    ∀ {m : ℕ} (g b : Fin m → ℝ),
      blochMagnetization (-k) g b = reflectY (blochMagnetization k g b)
  | 0, _, _ => by
      rw [blochMagnetization_zero_depth, blochMagnetization_zero_depth, reflectY_zHat]
  | m + 1, g, b => by
      rw [blochMagnetization_succ, blochMagnetization_succ, blochMagnetization_neg k _ _,
        ← reflectY_costAxis k, reflectY_rodrigues]
      nth_rw 1 [← reflectY_zHat]
      rw [reflectY_rodrigues]

lemma modeResidual_neg (k : ℝ) {p : ℕ} (γ β : Fin p → ℝ) :
    modeResidual (-k) γ β = modeResidual k γ β := by
  rw [modeResidual_def, modeResidual_def, blochMagnetization_neg, ← reflectY_costAxis k,
    reflectY_dot]

private lemma sum_exp_shift_eq_zero {M : ℕ} (hM : 0 < M) {d : ℤ} (hd0 : d ≠ 0)
    (hdM : d.natAbs < M) (α : ℝ) :
    ∑ q : Fin M, Complex.exp (Complex.I * (d : ℂ) * ↑(α + 2 * Real.pi * (q : ℝ) / M)) = 0 := by
  have hterm : ∀ q : Fin M,
      Complex.exp (Complex.I * (d : ℂ) * ↑(α + 2 * Real.pi * (q : ℝ) / M)) =
        Complex.exp (Complex.I * (d : ℂ) * α) *
          Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * ((q : ℕ) : ℂ) / (M : ℂ)) := fun q ↦ by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum, Complex.sum_exp_two_pi_I_mul_div_eq hM d]
  have hndvd : ¬ (M : ℤ) ∣ d := fun ⟨m, hm⟩ ↦ by
    have hm0 : m ≠ 0 := fun h ↦ hd0 (by simp [hm, h])
    have h1 : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm0
    have hnat := congrArg Int.natAbs hm
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hnat
    nlinarith
  rw [ite_eq_right hndvd, mul_zero]

private lemma sum_cos_shift_eq {k M : ℕ} (hk : 1 ≤ k) (hkM : k < M) (α : ℝ) :
    ∑ q : Fin M, Complex.cos ((k : ℂ) * ↑(α + 2 * Real.pi * (q : ℝ) / M)) = 0 := by
  have hcos : ∀ z : ℂ, Complex.cos z =
      (Complex.exp (Complex.I * z) + Complex.exp (Complex.I * (-z))) / 2 := fun z ↦ by
    have hp : Complex.exp (Complex.I * z) = Complex.cos z + Complex.sin z * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
    have hn : Complex.exp (Complex.I * (-z)) = Complex.cos z - Complex.sin z * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
    rw [hp, hn]; ring
  simp_rw [hcos, ← Finset.sum_div, Finset.sum_add_distrib]
  have hpos := sum_exp_shift_eq_zero (by omega : 0 < M) (d := (k : ℤ)) (by omega) (by simpa) α
  have hneg := sum_exp_shift_eq_zero (by omega : 0 < M) (d := -(k : ℤ)) (by omega) (by simpa) α
  have hp' :
      (∑ q : Fin M, Complex.exp (Complex.I * ((k : ℂ) * ↑(α + 2 * Real.pi * (q : ℝ) / M)))) =
        0 := by simpa only [Int.cast_natCast, mul_assoc] using hpos
  have hn' :
      (∑ q : Fin M, Complex.exp (Complex.I * -((k : ℂ) * ↑(α + 2 * Real.pi * (q : ℝ) / M)))) =
        0 := by simpa only [Int.cast_neg, Int.cast_natCast, neg_mul, mul_neg, mul_assoc] using hneg
  rw [hp', hn', add_zero, zero_div]

private lemma sum_sin_shift_eq {k M : ℕ} (hk : 1 ≤ k) (hkM : k < M) (α : ℝ) :
    ∑ q : Fin M, Complex.sin ((k : ℂ) * ↑(α + 2 * Real.pi * (q : ℝ) / M)) = 0 := by
  have hsin : ∀ z : ℂ, Complex.sin z =
      (Complex.exp (Complex.I * (-z)) - Complex.exp (Complex.I * z)) * Complex.I / 2 := fun z ↦ by
    have hp : Complex.exp (Complex.I * z) = Complex.cos z + Complex.sin z * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
    have hn : Complex.exp (Complex.I * (-z)) = Complex.cos z - Complex.sin z * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
    rw [hp, hn]
    calc
      Complex.sin z = -(Complex.sin z * Complex.I ^ 2) := by
        rw [Complex.I_sq]; ring
      _ = (Complex.cos z - Complex.sin z * Complex.I -
            (Complex.cos z + Complex.sin z * Complex.I)) * Complex.I / 2 := by ring
  simp_rw [hsin, ← Finset.sum_div, ← Finset.sum_mul, Finset.sum_sub_distrib]
  have hpos := sum_exp_shift_eq_zero (by omega : 0 < M) (d := (k : ℤ)) (by omega) (by simpa) α
  have hneg := sum_exp_shift_eq_zero (by omega : 0 < M) (d := -(k : ℤ)) (by omega) (by simpa) α
  have hp' :
      (∑ q : Fin M, Complex.exp (Complex.I * ((k : ℂ) * ↑(α + 2 * Real.pi * (q : ℝ) / M)))) =
        0 := by simpa only [Int.cast_natCast, mul_assoc] using hpos
  have hn' :
      (∑ q : Fin M, Complex.exp (Complex.I * -((k : ℂ) * ↑(α + 2 * Real.pi * (q : ℝ) / M)))) =
        0 := by simpa only [Int.cast_neg, Int.cast_natCast, neg_mul, mul_neg, mul_assoc] using hneg
  rw [hn', hp', sub_zero, zero_mul, zero_div]

private lemma trigPoly_avg_eq_coeff_zero {D M : ℕ} (hM : D < M) {f : ℝ → ℂ} {a b : ℕ → ℂ}
    (hab : ∀ θ : ℝ, f θ = ∑ k ∈ Finset.range (D + 1),
      (a k * Complex.cos (k * θ) + b k * Complex.sin (k * θ)))
    (α : ℝ) :
    ((M : ℂ)⁻¹) * ∑ q : Fin M, f (α + 2 * Real.pi * q / M) = a 0 := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [hab, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single 0]
  · simp only [CharP.cast_eq_zero, zero_mul, Complex.cos_zero, mul_one, Complex.sin_zero, mul_zero,
      add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hM0, one_mul]
  · intro k hk hk0
    have hk_le : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hkM : k < M := lt_of_le_of_lt hk_le hM
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum]
    rw [sum_cos_shift_eq hk1 hkM α, sum_sin_shift_eq hk1 hkM α, mul_zero, mul_zero, add_zero,
      mul_zero]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos D)) hmem

/-- Exact discrete Fourier quadrature: for any `Complex.IsTrigPolyDegLE D f` and any
shift $\alpha \in \mathbb{R}$, averaging $f(\alpha + \frac{2\pi q}{M})$ over $M > D$ points
is invariant and equals the constant cosine coefficient $a_0$. -/
theorem trigPoly_avg_eq {D M : ℕ} (hM : D < M) {f : ℝ → ℂ} (hf : Complex.IsTrigPolyDegLE D f) :
    ∀ α₁ α₂ : ℝ,
      ((M : ℂ)⁻¹) * ∑ q : Fin M, f (α₁ + 2 * Real.pi * q / M) =
        ((M : ℂ)⁻¹) * ∑ q : Fin M, f (α₂ + 2 * Real.pi * q / M) := by
  rcases Complex.isTrigPolyDegLE_iff.mp hf with ⟨a, b, hab⟩
  intro α₁ α₂
  rw [trigPoly_avg_eq_coeff_zero hM hab α₁, trigPoly_avg_eq_coeff_zero hM hab α₂]

/-- Exact quadrature reduction: for any depth $p \in \mathbb{N}$ and any ring size $N \ge 2p + 2$,
the $N$-mode discrete average of $\varepsilon_\theta(\gamma, \beta)$ at
$\theta_q = \frac{(2q + 1)\pi}{N}$ equals
$\frac{1}{p + 1} + \frac{1}{p + 1} \sum_{\ell = 1}^{p}
\varepsilon_{\ell \pi / (p + 1)}(\gamma, \beta)$. -/
theorem avg_modeResidual_eq {p N : ℕ} (hN : 2 * p + 2 ≤ N) (γ β : Fin p → ℝ) :
    (N : ℝ)⁻¹ * ∑ q : Fin N, modeResidual ((2 * (q : ℝ) + 1) * Real.pi / N) γ β =
      1 / (p + 1 : ℝ) +
        (1 / (p + 1 : ℝ)) *
          ∑ ℓ : Fin p, modeResidual (((ℓ : ℝ) + 1) * Real.pi / (p + 1 : ℝ)) γ β := by
  obtain ⟨a, b, hab⟩ := Complex.isTrigPolyDegLE_iff.mp (isTrigPolyDegLE_modeResidual γ β)
  set M : ℕ := 2 * p + 2
  have hD_M : 2 * p + 1 < M := by omega
  have hD_N : 2 * p + 1 < N := by omega
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  have hMval : (M : ℝ) = 2 * ((p : ℝ) + 1) := by dsimp [M]; push_cast; ring
  have harg1 : ∀ q : Fin N,
      (Real.pi / N + 2 * Real.pi * (q : ℝ) / N : ℝ) =
        (2 * (q : ℝ) + 1) * Real.pi / N := fun q ↦ by ring
  have harg2 : ∀ m : Fin M,
      (0 + 2 * Real.pi * (m : ℝ) / M : ℝ) = (m : ℝ) * Real.pi / (p + 1 : ℝ) := fun m ↦ by
    rw [hMval, zero_add]; field_simp
  have hM_to_N : (N : ℝ)⁻¹ * ∑ q : Fin N, modeResidual ((2 * (q : ℝ) + 1) * Real.pi / N) γ β =
      (M : ℝ)⁻¹ * ∑ m : Fin M, modeResidual ((m : ℝ) * Real.pi / (p + 1 : ℝ)) γ β := by
    have hEq := (trigPoly_avg_eq_coeff_zero hD_N hab (Real.pi / N)).trans
      (trigPoly_avg_eq_coeff_zero hD_M hab 0).symm
    have hEq' : (((N : ℝ)⁻¹ * ∑ q : Fin N,
          modeResidual ((2 * (q : ℝ) + 1) * Real.pi / N) γ β : ℝ) : ℂ) =
        (((M : ℝ)⁻¹ * ∑ m : Fin M,
          modeResidual ((m : ℝ) * Real.pi / (p + 1 : ℝ)) γ β : ℝ) : ℂ) := by
      push_cast
      simpa only [← harg1, ← harg2] using hEq
    exact_mod_cast hEq'
  let g : ℕ → ℝ := fun m ↦ modeResidual ((m : ℝ) * Real.pi / (p + 1 : ℝ)) γ β
  have hg_sym : ∀ ℓ : ℕ, ℓ < p + 1 → g (2 * p + 1 - ℓ) = g (ℓ + 1) := fun ℓ hℓ ↦ by
    dsimp [g]
    have hcast : ((2 * p + 1 - ℓ : ℕ) : ℝ) = 2 * (p : ℝ) + 1 - (ℓ : ℝ) := by
      have hle : ℓ ≤ 2 * p + 1 := by omega
      push_cast [hle]; ring
    have hangle : ((2 * p + 1 - ℓ : ℕ) : ℝ) * Real.pi / ((p : ℝ) + 1) =
        -(((ℓ + 1 : ℕ) : ℝ) * Real.pi / ((p : ℝ) + 1)) + 2 * Real.pi := by
      rw [hcast]; push_cast; field_simp; ring
    rw [hangle, modeResidual_add_two_pi, modeResidual_neg]
  have hg0 : g 0 = 0 := by dsimp [g]; rw [Nat.cast_zero, zero_mul, zero_div, modeResidual_zero]
  have hgpi : g (p + 1) = 2 := by
    dsimp [g]
    rw [show ((p + 1 : ℕ) : ℝ) * Real.pi / ((p : ℝ) + 1) = Real.pi by push_cast; field_simp,
      modeResidual_pi]
  have hsum_split : (∑ m : Fin M, g (m : ℕ)) = 2 + 2 * ∑ ℓ : Fin p, g ((ℓ : ℕ) + 1) := by
    rw [Fin.sum_univ_eq_sum_range (f := g) (n := M),
      Fin.sum_univ_eq_sum_range (f := fun x ↦ g (x + 1)) (n := p)]
    have hM_eq : M = (p + 1) + (p + 1) := by omega
    rw [hM_eq, Finset.sum_range_add]
    have hfirst : (∑ x ∈ Finset.range (p + 1), g x) =
        g 0 + ∑ x ∈ Finset.range p, g (x + 1) := by
      rw [add_comm p 1, Finset.sum_range_add, Finset.sum_range_one]
      congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [add_comm]
    have hsecond : (∑ x ∈ Finset.range (p + 1), g (p + 1 + x)) =
        g (p + 1) + ∑ x ∈ Finset.range p, g (x + 1) := by
      rw [Finset.sum_range_succ', add_zero, add_comm]
      congr 1
      rw [← Finset.sum_range_reflect (fun x ↦ g (p + 1 + (x + 1))) p]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx_lt : x < p := Finset.mem_range.mp hx
      rw [show p + 1 + (p - 1 - x + 1) = 2 * p + 1 - x by omega]
      exact hg_sym x (by omega)
    rw [hfirst, hsecond, hg0, hgpi]; ring
  set S : ℝ := ∑ ℓ : Fin p, modeResidual (((ℓ : ℝ) + 1) * Real.pi / (p + 1 : ℝ)) γ β
  have hsum_split' :
      (∑ m : Fin M, modeResidual ((m : ℝ) * Real.pi / (p + 1 : ℝ)) γ β) = 2 + 2 * S := by
    simpa [g, S, Nat.cast_add, Nat.cast_one] using hsum_split
  rw [hM_to_N, hsum_split', hMval]
  field_simp

end TrigPolyQuadrature

end Papers.arxiv_2606_29687
