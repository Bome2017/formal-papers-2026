module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Słomian, "Sharp bounds in
   Ionescu--Wainger multiplier theorem for canonical fractions", arXiv:2609.16426,
   https://arxiv.org/abs/2609.16426. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16426.Defs
public import Papers.arxiv_2609_16426.TwoPointOperators
public import Papers.arxiv_2609_16426.ZModOperators
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# One-Dimensional Lower Bound for $I - E_q$

This module formalizes Section 5 (`sec:lower bound`) of Wojciech Słomian, *Sharp bounds in
Ionescu--Wainger multiplier theorem for canonical fractions* (`arXiv:2609.16426`):

1. The $\ell^2(\mathbb{Z}/q\mathbb{Z})$ orthogonal decomposition
   $\|E_q f\|_{\ell^2}^2 + \|(I - E_q)f\|_{\ell^2}^2 = \|f\|_{\ell^2}^2$, yielding
   $\|I - E_q\|_{\ell^2 \to \ell^2} = 1$ for $q \geq 2$.
2. Exact computation of the two-point operator norm
   $\|I - \mathbb{E}_\theta\|_{L^p(X_\theta) \to L^p(X_\theta)} = C_p(\theta)$
   for $1 < p < \infty$ and $\theta \in (0, 1)$, where $C_p(\theta)$ is the Franchetti constant.
3. Strictness $C_p(\theta) > 1$ whenever $p \neq 2$ and $\theta \neq 1/2$.
4. The isometric embedding $U_q : L^p(X_{m/q}) \to \ell^p(\mathbb{Z}/q\mathbb{Z})$ intertwining
   $I - \mathbb{E}_{m/q}$ with $I - E_q$, and convergence $C_p(\lfloor \theta q \rfloor / q)
   \to C_p(\theta)$, yielding the uniform lower bound `one_dim_lower`.

## Main declarations

- `Papers.arxiv_2609_16426.norm_sq_avgZMod_add_subAvgZMod`
- `Papers.arxiv_2609_16426.zmodLpOpNorm_subAvgZMod_two_le_one`
- `Papers.arxiv_2609_16426.zmodLpOpNorm_subAvgZMod_two_eq_one`
- `Papers.arxiv_2609_16426.twoPointLpNorm_subAvgLM`
- `Papers.arxiv_2609_16426.twoPointSubAvgOpNorm_eq_franchettiConst`
- `Papers.arxiv_2609_16426.one_lt_franchettiConst`
- `Papers.arxiv_2609_16426.twoPointEmbedZMod`
- `Papers.arxiv_2609_16426.twoPointEmbedZModLM`
- `Papers.arxiv_2609_16426.zmodLpNorm_twoPointEmbedZMod`
- `Papers.arxiv_2609_16426.subAvgZModLM_twoPointEmbedZMod`
- `Papers.arxiv_2609_16426.franchettiConst_div_le_zmodLpOpNorm`
- `Papers.arxiv_2609_16426.continuousOn_franchettiConst`
- `Papers.arxiv_2609_16426.tendsto_franchettiConst_floor`
- `Papers.arxiv_2609_16426.one_dim_lower_of_theta`
- `Papers.arxiv_2609_16426.one_dim_lower`

## Source correspondence

- `main.tex` (Section 5, `lem:one-dimensional-lower`,
  `eq:two-point-exact-norm`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_16426

open scoped BigOperators

public section

/-! ### Hilbert-Space ($\ell^2$) Orthogonal Projection Identity -/

private lemma zmodLpNorm_two_sq (q : ℕ) [NeZero q] (F : ZMod q → ℂ) :
    zmodLpNorm q 2 F ^ 2 = (1 / (q : ℝ)) * ∑ x : ZMod q, ‖F x‖ ^ 2 := by
  rw [zmodLpNorm_def]
  have hnonneg : 0 ≤ (1 / (q : ℝ)) * ∑ x : ZMod q, ‖F x‖ ^ (2 : ℝ) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦ ?_)
    exact Real.rpow_nonneg (norm_nonneg _) _
  have hsq : (((1 / (q : ℝ)) * ∑ x : ZMod q, ‖F x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ (2 : ℕ) =
      (1 / (q : ℝ)) * ∑ x : ZMod q, ‖F x‖ ^ (2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
    norm_num
  rw [hsq]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma norm_sq_ofReal_eq_mul_conj (z : ℂ) :
    (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := by
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]

lemma norm_sq_avgZMod_add_subAvgZMod (q : ℕ) [NeZero q] (f : ZMod q → ℂ) :
    zmodLpNorm q 2 (avgZMod q f) ^ 2 + zmodLpNorm q 2 (subAvgZModLM q f) ^ 2 =
      zmodLpNorm q 2 f ^ 2 := by
  rw [zmodLpNorm_two_sq, zmodLpNorm_two_sq, zmodLpNorm_two_sq, ← mul_add]
  congr 1
  set c : ℂ := ((1 / (q : ℝ) : ℝ) : ℂ) * ∑ y : ZMod q, f y
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hsum_f : ∑ y : ZMod q, f y = (q : ℂ) * c := by
    simp only [c, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    field_simp [hq0]
  have havg : ∀ x : ZMod q, avgZMod q f x = c := fun x ↦ by
    rw [avgZMod_def]
    simp only [c, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  have hsub : ∀ x : ZMod q, subAvgZModLM q f x = f x - c := fun x ↦ by
    rw [subAvgZModLM_apply, havg x]
  have hsum_avg : ∑ x : ZMod q, ‖avgZMod q f x‖ ^ 2 = (q : ℝ) * ‖c‖ ^ 2 := by
    simp only [havg, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hsum_sub :
      ∑ x : ZMod q, ‖subAvgZModLM q f x‖ ^ 2 = ∑ x : ZMod q, ‖f x - c‖ ^ 2 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hsub x]
  rw [hsum_avg, hsum_sub]
  apply Complex.ofReal_injective
  push_cast
  simp_rw [norm_sq_ofReal_eq_mul_conj]
  have hexpand : ∑ x : ZMod q, (f x - c) * starRingEnd ℂ (f x - c) =
      (∑ x : ZMod q, f x * starRingEnd ℂ (f x)) -
        (∑ x : ZMod q, f x) * starRingEnd ℂ c -
        c * starRingEnd ℂ (∑ x : ZMod q, f x) +
        (q : ℂ) * (c * starRingEnd ℂ c) := by
    calc ∑ x : ZMod q, (f x - c) * starRingEnd ℂ (f x - c)
        = ∑ x : ZMod q, (f x * starRingEnd ℂ (f x) - f x * starRingEnd ℂ c -
            c * starRingEnd ℂ (f x) + c * starRingEnd ℂ c) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [map_sub]
          ring
      _ = (∑ x : ZMod q, f x * starRingEnd ℂ (f x)) -
            (∑ x : ZMod q, f x * starRingEnd ℂ c) -
            (∑ x : ZMod q, c * starRingEnd ℂ (f x)) +
            ∑ _x : ZMod q, c * starRingEnd ℂ c := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ x : ZMod q, f x * starRingEnd ℂ (f x)) -
            (∑ x : ZMod q, f x) * starRingEnd ℂ c -
            c * starRingEnd ℂ (∑ x : ZMod q, f x) +
            (q : ℂ) * (c * starRingEnd ℂ c) := by
          simp only [Finset.sum_mul, Finset.mul_sum, map_sum, Finset.sum_const,
            Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hconj_sum : starRingEnd ℂ (∑ x : ZMod q, f x) = (q : ℂ) * starRingEnd ℂ c := by
    rw [hsum_f, map_mul, Complex.conj_natCast]
  rw [hexpand, hconj_sum, hsum_f]
  ring

/-- For any modulus $q \ge 1$, the $\ell^2(\mathbb{Z}/q\mathbb{Z})$ operator norm of
$I - E_q$ is at most $1$. -/
theorem zmodLpOpNorm_subAvgZMod_two_le_one (q : ℕ) [NeZero q] :
    zmodLpOpNorm q 2 (by norm_num) (subAvgZModLM q) ≤ 1 := by
  refine zmodLpOpNorm_le_of_bound q (by norm_num) (subAvgZModLM q) zero_le_one fun f ↦ ?_
  rw [one_mul]
  have hid := norm_sq_avgZMod_add_subAvgZMod q f
  have hsq : zmodLpNorm q 2 (subAvgZModLM q f) ^ 2 ≤ zmodLpNorm q 2 f ^ 2 := by
    nlinarith [sq_nonneg (zmodLpNorm q 2 (avgZMod q f))]
  exact (sq_le_sq₀ (zmodLpNorm_nonneg q 2 _) (zmodLpNorm_nonneg q 2 _)).mp hsq

/-- For any modulus $q \ge 2$, the $\ell^2(\mathbb{Z}/q\mathbb{Z})$ operator norm of
$I - E_q$ equals $1$. -/
theorem zmodLpOpNorm_subAvgZMod_two_eq_one {q : ℕ} (hq : 2 ≤ q) :
    let _ : NeZero q := ⟨by omega⟩
    zmodLpOpNorm q 2 (by norm_num) (subAvgZModLM q) = 1 := by
  intro _
  refine le_antisymm (zmodLpOpNorm_subAvgZMod_two_le_one q) ?_
  let f : ZMod q → ℂ := Pi.single 0 1 - Pi.single 1 1
  have h01 : (0 : ZMod q) ≠ 1 := by
    intro heq
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_zero, ZMod.val_one'' (by omega : q ≠ 1)] at hv
    omega
  have hf0 : f ≠ 0 := by
    intro hzero
    have h0 := congrFun hzero 0
    simp [f, h01] at h0
  have hsum : ∑ y : ZMod q, f y = 0 := by
    simp [f, Finset.sum_sub_distrib]
  have hsub : subAvgZModLM q f = f := by
    ext x
    rw [subAvgZModLM_apply, avgZMod_def, hsum, mul_zero, sub_zero]
  have hpos : 0 < zmodLpNorm q 2 f := zmodLpNorm_pos q 2 hf0
  have hle := le_zmodLpOpNorm_of_witness q (p := 2) (by norm_num) (subAvgZModLM q) hf0
  rw [hsub, div_self hpos.ne'] at hle
  exact hle

/-! ### Exact Two-Point Operator Norm `eq:two-point-exact-norm` -/

lemma twoPointLpNorm_subAvgLM {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {p : ℝ} (hp : 1 ≤ p)
    (f : Fin 2 → ℂ) :
    twoPointLpNorm θ p (twoPointSubAvgLM θ f) =
      ‖f 0 - f 1‖ * (θ * (1 - θ) ^ p + (1 - θ) * θ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1.le
  rw [twoPointLpNorm_def, (twoPointSubAvgLM_apply θ f).1, (twoPointSubAvgLM_apply θ f).2]
  rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg h1θ, Real.norm_of_nonneg hθ0.le]
  rw [Real.mul_rpow h1θ (norm_nonneg _), Real.mul_rpow hθ0.le (norm_nonneg _)]
  have hfac : θ * ((1 - θ) ^ p * ‖f 0 - f 1‖ ^ p) + (1 - θ) * (θ ^ p * ‖f 0 - f 1‖ ^ p) =
      ‖f 0 - f 1‖ ^ p * (θ * (1 - θ) ^ p + (1 - θ) * θ ^ p) := by
    ring
  rw [hfac, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) p) (by positivity),
    one_div, Real.rpow_rpow_inv (norm_nonneg _) hp0.ne', ← one_div]

private lemma franchettiConst_nonneg {p θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    0 ≤ franchettiConst p θ := by
  rw [franchettiConst_def]
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  exact mul_nonneg
    (Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg hθ0 _) (Real.rpow_nonneg h1θ _)) _)
    (Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg hθ0 _) (Real.rpow_nonneg h1θ _)) _)

private lemma twoPointSubAvg_factor_eq_franchettiConst {θ p : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hp : 1 < p) :
    (θ * (1 - θ) ^ p + (1 - θ) * θ ^ p) ^ (1 / p) *
      (θ ^ (-1 / (p - 1)) + (1 - θ) ^ (-1 / (p - 1))) ^ ((p - 1) / p) =
      franchettiConst p θ := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hA : θ * (1 - θ) ^ p + (1 - θ) * θ ^ p =
      (θ * (1 - θ)) * (θ ^ (p - 1) + (1 - θ) ^ (p - 1)) := by
    have hθp : θ ^ p = θ * θ ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add hθ0, Real.rpow_one]
    have h1θp : (1 - θ) ^ p = (1 - θ) * (1 - θ) ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add h1θ, Real.rpow_one]
    rw [hθp, h1θp]
    ring
  have hB : θ ^ (-1 / (p - 1)) + (1 - θ) ^ (-1 / (p - 1)) =
      (θ * (1 - θ)) ^ (-1 / (p - 1)) * (θ ^ (1 / (p - 1)) + (1 - θ) ^ (1 / (p - 1))) := by
    rw [Real.mul_rpow hθ0.le h1θ.le, mul_add]
    have h1 : θ ^ (-1 / (p - 1)) * (1 - θ) ^ (-1 / (p - 1)) * θ ^ (1 / (p - 1)) =
        (1 - θ) ^ (-1 / (p - 1)) := by
      rw [mul_right_comm, ← Real.rpow_add hθ0, show -1 / (p - 1) + 1 / (p - 1) = 0 by ring,
        Real.rpow_zero, one_mul]
    have h2 : θ ^ (-1 / (p - 1)) * (1 - θ) ^ (-1 / (p - 1)) * (1 - θ) ^ (1 / (p - 1)) =
        θ ^ (-1 / (p - 1)) := by
      rw [mul_assoc, ← Real.rpow_add h1θ, show -1 / (p - 1) + 1 / (p - 1) = 0 by ring,
        Real.rpow_zero, mul_one]
    rw [h1, h2, add_comm]
  rw [hA, hB, franchettiConst_def]
  rw [Real.mul_rpow (mul_pos hθ0 h1θ).le (by positivity),
    Real.mul_rpow (Real.rpow_nonneg (mul_pos hθ0 h1θ).le _) (by positivity)]
  have hpow : ((θ * (1 - θ)) ^ (-1 / (p - 1))) ^ ((p - 1) / p) =
      (θ * (1 - θ)) ^ (-1 / p) := by
    rw [← Real.rpow_mul (mul_pos hθ0 h1θ).le]
    congr 1
    field_simp [hp1.ne', hp0.ne']
  rw [hpow]
  have hcancel : (θ * (1 - θ)) ^ (1 / p) * (θ * (1 - θ)) ^ (-1 / p) = 1 := by
    rw [← Real.rpow_add (mul_pos hθ0 h1θ), show 1 / p + -1 / p = 0 by ring, Real.rpow_zero]
  calc (θ * (1 - θ)) ^ (1 / p) * (θ ^ (p - 1) + (1 - θ) ^ (p - 1)) ^ (1 / p) *
        ((θ * (1 - θ)) ^ (-1 / p) * (θ ^ (1 / (p - 1)) + (1 - θ) ^ (1 / (p - 1))) ^ ((p - 1) / p))
      = ((θ * (1 - θ)) ^ (1 / p) * (θ * (1 - θ)) ^ (-1 / p)) *
          ((θ ^ (p - 1) + (1 - θ) ^ (p - 1)) ^ (1 / p) *
            (θ ^ (1 / (p - 1)) + (1 - θ) ^ (1 / (p - 1))) ^ ((p - 1) / p)) := by ring
    _ = (θ ^ (p - 1) + (1 - θ) ^ (p - 1)) ^ (1 / p) *
          (θ ^ (1 / (p - 1)) + (1 - θ) ^ (1 / (p - 1))) ^ ((p - 1) / p) := by
        rw [hcancel, one_mul]

/-- Exact formula $\|I - \mathbb{E}_\theta\|_{L^p(X_\theta) \to L^p(X_\theta)} = C_p(\theta)$
for $1 < p < \infty$ and $\theta \in (0, 1)$, where $C_p(\theta)$ is the Franchetti constant. -/
theorem twoPointSubAvgOpNorm_eq_franchettiConst {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {p : ℝ} (hp : 1 < p) :
    twoPointSubAvgOpNorm θ p hθ0 hθ1 hp.le = franchettiConst p θ := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  set q : ℝ := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq_eq : q = p / (p - 1) := rfl
  have h1q : 1 / q = (p - 1) / p := by
    rw [hq_eq, one_div_div]
  refine le_antisymm ?_ ?_
  · refine twoPointSubAvgOpNorm_le_of_bound hθ0 hθ1 hp.le
      (franchettiConst_nonneg hθ0.le hθ1.le) fun f ↦ ?_
    rw [twoPointLpNorm_subAvgLM hθ0 hθ1 hp.le f]
    let u : Fin 2 → ℝ := fun i ↦ if i = 0 then θ ^ (1 / p) * ‖f 0‖ else (1 - θ) ^ (1 / p) * ‖f 1‖
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then θ ^ (-1 / p) else (1 - θ) ^ (-1 / p)
    have hu_nn : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ u i := fun i _ ↦ by
      fin_cases i <;> dsimp [u] <;> positivity
    have hv_nn : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ v i := fun i _ ↦ by
      fin_cases i <;> dsimp [v] <;> positivity
    have hHolder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) hpq hu_nn hv_nn
    have hsum_uv : ∑ i : Fin 2, u i * v i = ‖f 0‖ + ‖f 1‖ := by
      rw [Fin.sum_univ_two]
      simp only [u, v, ↓reduceIte, h10]
      have hc0 : θ ^ (1 / p) * θ ^ (-1 / p) = 1 := by
        rw [← Real.rpow_add hθ0, show 1 / p + -1 / p = 0 by ring, Real.rpow_zero]
      have hc1 : (1 - θ) ^ (1 / p) * (1 - θ) ^ (-1 / p) = 1 := by
        rw [← Real.rpow_add h1θ, show 1 / p + -1 / p = 0 by ring, Real.rpow_zero]
      calc θ ^ (1 / p) * ‖f 0‖ * θ ^ (-1 / p) + (1 - θ) ^ (1 / p) * ‖f 1‖ * (1 - θ) ^ (-1 / p)
          = (θ ^ (1 / p) * θ ^ (-1 / p)) * ‖f 0‖ +
              ((1 - θ) ^ (1 / p) * (1 - θ) ^ (-1 / p)) * ‖f 1‖ := by
            ring
        _ = ‖f 0‖ + ‖f 1‖ := by rw [hc0, hc1, one_mul, one_mul]
    have hsum_u : (∑ i : Fin 2, u i ^ p) ^ (1 / p) = twoPointLpNorm θ p f := by
      rw [Fin.sum_univ_two, twoPointLpNorm_def]
      simp only [u, ↓reduceIte, h10]
      rw [Real.mul_rpow (by positivity) (norm_nonneg _),
        Real.mul_rpow (by positivity) (norm_nonneg _),
        ← Real.rpow_mul hθ0.le, ← Real.rpow_mul h1θ.le]
      simp [hp0.ne']
    have hsum_v : (∑ i : Fin 2, v i ^ q) ^ (1 / q) =
        (θ ^ (-1 / (p - 1)) + (1 - θ) ^ (-1 / (p - 1))) ^ ((p - 1) / p) := by
      rw [Fin.sum_univ_two, h1q]
      simp only [v, ↓reduceIte, h10]
      rw [← Real.rpow_mul hθ0.le, ← Real.rpow_mul h1θ.le, hq_eq]
      have hexp : (-1 / p) * (p / (p - 1)) = -1 / (p - 1) := by field_simp [hp0.ne', hp1.ne']
      rw [hexp]
    rw [hsum_uv, hsum_u, hsum_v] at hHolder
    have hdiff : ‖f 0 - f 1‖ ≤
        twoPointLpNorm θ p f *
          (θ ^ (-1 / (p - 1)) + (1 - θ) ^ (-1 / (p - 1))) ^ ((p - 1) / p) :=
      (norm_sub_le (f 0) (f 1)).trans hHolder
    calc ‖f 0 - f 1‖ * (θ * (1 - θ) ^ p + (1 - θ) * θ ^ p) ^ (1 / p)
        ≤ (twoPointLpNorm θ p f *
            (θ ^ (-1 / (p - 1)) + (1 - θ) ^ (-1 / (p - 1))) ^ ((p - 1) / p)) *
              (θ * (1 - θ) ^ p + (1 - θ) * θ ^ p) ^ (1 / p) :=
          mul_le_mul_of_nonneg_right hdiff (by positivity)
      _ = ((θ * (1 - θ) ^ p + (1 - θ) * θ ^ p) ^ (1 / p) *
            (θ ^ (-1 / (p - 1)) + (1 - θ) ^ (-1 / (p - 1))) ^ ((p - 1) / p)) *
              twoPointLpNorm θ p f := by ring
      _ = franchettiConst p θ * twoPointLpNorm θ p f := by
          rw [twoPointSubAvg_factor_eq_franchettiConst hθ0 hθ1 hp]
  · let c0 : ℝ := θ ^ (-1 / (p - 1))
    let c1 : ℝ := (1 - θ) ^ (-1 / (p - 1))
    let f : Fin 2 → ℂ := fun i ↦ if i = 0 then (c0 : ℂ) else -(c1 : ℂ)
    have hc0_pos : 0 < c0 := Real.rpow_pos_of_pos hθ0 _
    have hc1_pos : 0 < c1 := Real.rpow_pos_of_pos h1θ _
    have hf0 : f ≠ 0 := by
      intro hzero
      have h0 := congrFun hzero 0
      simp only [f, ↓reduceIte, Pi.zero_apply, Complex.ofReal_eq_zero] at h0
      exact hc0_pos.ne' h0
    have hdiff : ‖f 0 - f 1‖ = c0 + c1 := by
      simp only [f, ↓reduceIte, h10, sub_neg_eq_add]
      rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnorm_f : twoPointLpNorm θ p f = (c0 + c1) ^ (1 / p) := by
      rw [twoPointLpNorm_def]
      simp only [f, ↓reduceIte, h10, norm_neg,
        Complex.norm_real, Real.norm_of_nonneg hc0_pos.le, Real.norm_of_nonneg hc1_pos.le]
      have hpow0 : θ * c0 ^ p = c0 := by
        dsimp [c0]
        rw [← Real.rpow_mul hθ0.le]
        conv_lhs =>
          lhs
          rw [← Real.rpow_one θ]
        rw [← Real.rpow_add hθ0]
        congr 1
        field_simp [hp1.ne']
        ring
      have hpow1 : (1 - θ) * c1 ^ p = c1 := by
        dsimp [c1]
        rw [← Real.rpow_mul h1θ.le]
        conv_lhs =>
          lhs
          rw [← Real.rpow_one (1 - θ)]
        rw [← Real.rpow_add h1θ]
        congr 1
        field_simp [hp1.ne']
        ring
      rw [hpow0, hpow1]
    have hle := le_twoPointSubAvgOpNorm_of_witness hθ0 hθ1 hp.le hf0
    rw [twoPointLpNorm_subAvgLM hθ0 hθ1 hp.le f, hdiff, hnorm_f] at hle
    have hB_pos : 0 < c0 + c1 := add_pos hc0_pos hc1_pos
    have hdiv : (c0 + c1) / (c0 + c1) ^ (1 / p) = (c0 + c1) ^ ((p - 1) / p) := by
      conv_lhs =>
        lhs
        rw [← Real.rpow_one (c0 + c1)]
      rw [← Real.rpow_sub hB_pos]
      congr 1
      field_simp [hp0.ne']
    have hratio : (c0 + c1) * (θ * (1 - θ) ^ p + (1 - θ) * θ ^ p) ^ (1 / p) /
        (c0 + c1) ^ (1 / p) = franchettiConst p θ := by
      rw [mul_div_right_comm, hdiv, mul_comm]
      exact twoPointSubAvg_factor_eq_franchettiConst hθ0 hθ1 hp
    exact hratio ▸ hle

/-! ### Strict Franchetti Bound $C_p(\theta) > 1$ -/

/-- Strictness of the Franchetti constant: $C_p(\theta) > 1$ whenever $1 < p$, $p \ne 2$,
$\theta \in (0, 1)$, and $\theta \ne 1/2$. -/
theorem one_lt_franchettiConst {p θ : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hθhalf : θ ≠ 1 / 2) : 1 < franchettiConst p θ := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  set q : ℝ := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq_eq : q = p / (p - 1) := rfl
  have h1q : 1 / q = (p - 1) / p := by rw [hq_eq, one_div_div]
  set X : ℝ := θ ^ (p - 1) + (1 - θ) ^ (p - 1)
  set Y : ℝ := θ ^ (1 / (p - 1)) + (1 - θ) ^ (1 / (p - 1))
  have hX_pos : 0 < X := add_pos (Real.rpow_pos_of_pos hθ0 _) (Real.rpow_pos_of_pos h1θ _)
  have hY_pos : 0 < Y := add_pos (Real.rpow_pos_of_pos hθ0 _) (Real.rpow_pos_of_pos h1θ _)
  have hC_def : franchettiConst p θ = X ^ (1 / p) * Y ^ (1 / q) := by
    rw [franchettiConst_def, h1q]
  have hC_pos : 0 < franchettiConst p θ := by
    rw [hC_def]
    exact mul_pos (Real.rpow_pos_of_pos hX_pos _) (Real.rpow_pos_of_pos hY_pos _)
  let a0 : ℝ := (θ ^ (p - 1) / X) ^ (1 / p)
  let b0 : ℝ := (θ ^ (1 / (p - 1)) / Y) ^ (1 / q)
  let a1 : ℝ := ((1 - θ) ^ (p - 1) / X) ^ (1 / p)
  let b1 : ℝ := ((1 - θ) ^ (1 / (p - 1)) / Y) ^ (1 / q)
  have ha0_nn : 0 ≤ a0 := Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg hθ0.le _) hX_pos.le) _
  have hb0_nn : 0 ≤ b0 := Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg hθ0.le _) hY_pos.le) _
  have ha1_nn : 0 ≤ a1 := Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg h1θ.le _) hX_pos.le) _
  have hb1_nn : 0 ≤ b1 := Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg h1θ.le _) hY_pos.le) _
  have hY0 := Real.young_inequality_of_nonneg ha0_nn hb0_nn hpq
  have hY1 := Real.young_inequality_of_nonneg ha1_nn hb1_nn hpq
  have ha0p : a0 ^ p = θ ^ (p - 1) / X := by
    dsimp [a0]
    rw [show (1 : ℝ) / p = p⁻¹ from one_div p, Real.rpow_inv_rpow (by positivity) hp0.ne']
  have hb0q : b0 ^ q = θ ^ (1 / (p - 1)) / Y := by
    dsimp [b0]
    rw [show (1 : ℝ) / q = q⁻¹ from one_div q,
      Real.rpow_inv_rpow (by positivity) hpq.symm.ne_zero]
  have ha1p : a1 ^ p = (1 - θ) ^ (p - 1) / X := by
    dsimp [a1]
    rw [show (1 : ℝ) / p = p⁻¹ from one_div p, Real.rpow_inv_rpow (by positivity) hp0.ne']
  have hb1q : b1 ^ q = (1 - θ) ^ (1 / (p - 1)) / Y := by
    dsimp [b1]
    rw [show (1 : ℝ) / q = q⁻¹ from one_div q,
      Real.rpow_inv_rpow (by positivity) hpq.symm.ne_zero]
  have hab0 : a0 * b0 = θ / franchettiConst p θ := by
    dsimp [a0, b0]
    rw [Real.div_rpow (Real.rpow_nonneg hθ0.le _) hX_pos.le,
      Real.div_rpow (Real.rpow_nonneg hθ0.le _) hY_pos.le,
      ← Real.rpow_mul hθ0.le, ← Real.rpow_mul hθ0.le, h1q]
    have hθ_pow : θ ^ ((p - 1) * (1 / p)) * θ ^ (1 / (p - 1) * ((p - 1) / p)) = θ := by
      rw [← Real.rpow_add hθ0]
      have hexp : (p - 1) * (1 / p) + 1 / (p - 1) * ((p - 1) / p) = 1 := by
        field_simp [hp0.ne', hp1.ne']
        ring
      rw [hexp, Real.rpow_one]
    calc (θ ^ ((p - 1) * (1 / p)) / X ^ (1 / p)) *
          (θ ^ (1 / (p - 1) * ((p - 1) / p)) / Y ^ ((p - 1) / p))
        = (θ ^ ((p - 1) * (1 / p)) * θ ^ (1 / (p - 1) * ((p - 1) / p))) /
            (X ^ (1 / p) * Y ^ ((p - 1) / p)) := by ring
      _ = θ / franchettiConst p θ := by rw [hθ_pow, hC_def, h1q]
  have hab1 : a1 * b1 = (1 - θ) / franchettiConst p θ := by
    dsimp [a1, b1]
    rw [Real.div_rpow (Real.rpow_nonneg h1θ.le _) hX_pos.le,
      Real.div_rpow (Real.rpow_nonneg h1θ.le _) hY_pos.le,
      ← Real.rpow_mul h1θ.le, ← Real.rpow_mul h1θ.le, h1q]
    have h1θ_pow : (1 - θ) ^ ((p - 1) * (1 / p)) *
        (1 - θ) ^ (1 / (p - 1) * ((p - 1) / p)) = 1 - θ := by
      rw [← Real.rpow_add h1θ]
      have hexp : (p - 1) * (1 / p) + 1 / (p - 1) * ((p - 1) / p) = 1 := by
        field_simp [hp0.ne', hp1.ne']
        ring
      rw [hexp, Real.rpow_one]
    calc ((1 - θ) ^ ((p - 1) * (1 / p)) / X ^ (1 / p)) *
          ((1 - θ) ^ (1 / (p - 1) * ((p - 1) / p)) / Y ^ ((p - 1) / p))
        = ((1 - θ) ^ ((p - 1) * (1 / p)) * (1 - θ) ^ (1 / (p - 1) * ((p - 1) / p))) /
            (X ^ (1 / p) * Y ^ ((p - 1) / p)) := by ring
      _ = (1 - θ) / franchettiConst p θ := by rw [h1θ_pow, hC_def, h1q]
  have hsum_rhs : (a0 ^ p / p + b0 ^ q / q) + (a1 ^ p / p + b1 ^ q / q) = 1 := by
    rw [ha0p, hb0q, ha1p, hb1q]
    have hXsum : (θ ^ (p - 1) / X) / p + ((1 - θ) ^ (p - 1) / X) / p = 1 / p := by
      have : (θ ^ (p - 1) + (1 - θ) ^ (p - 1)) / X = 1 := div_self hX_pos.ne'
      calc (θ ^ (p - 1) / X) / p + ((1 - θ) ^ (p - 1) / X) / p
          = ((θ ^ (p - 1) + (1 - θ) ^ (p - 1)) / X) / p := by ring
        _ = 1 / p := by rw [this]
    have hYsum : (θ ^ (1 / (p - 1)) / Y) / q + ((1 - θ) ^ (1 / (p - 1)) / Y) / q = 1 / q := by
      have : (θ ^ (1 / (p - 1)) + (1 - θ) ^ (1 / (p - 1))) / Y = 1 := div_self hY_pos.ne'
      calc (θ ^ (1 / (p - 1)) / Y) / q + ((1 - θ) ^ (1 / (p - 1)) / Y) / q
          = ((θ ^ (1 / (p - 1)) + (1 - θ) ^ (1 / (p - 1))) / Y) / q := by ring
        _ = 1 / q := by rw [this]
    calc (θ ^ (p - 1) / X / p + θ ^ (1 / (p - 1)) / Y / q) +
          ((1 - θ) ^ (p - 1) / X / p + (1 - θ) ^ (1 / (p - 1)) / Y / q)
        = (θ ^ (p - 1) / X / p + (1 - θ) ^ (p - 1) / X / p) +
            (θ ^ (1 / (p - 1)) / Y / q + (1 - θ) ^ (1 / (p - 1)) / Y / q) := by ring
      _ = 1 / p + 1 / q := by rw [hXsum, hYsum]
      _ = 1 := by simpa using hpq.one_div_add_one_div
  have hsum_lhs : a0 * b0 + a1 * b1 = 1 / franchettiConst p θ := by
    rw [hab0, hab1]
    ring
  have hle_inv : 1 / franchettiConst p θ ≤ 1 := by
    rw [← hsum_lhs, ← hsum_rhs]
    exact add_le_add hY0 hY1
  have hle : 1 ≤ franchettiConst p θ := by
    rwa [one_div, inv_le_one₀ hC_pos] at hle_inv
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have heq_sum : a0 * b0 + a1 * b1 = (a0 ^ p / p + b0 ^ q / q) + (a1 ^ p / p + b1 ^ q / q) := by
    rw [hsum_lhs, hsum_rhs, ← heq, div_one]
  have heq0 : a0 * b0 = a0 ^ p / p + b0 ^ q / q := by linarith
  have heq1 : a1 * b1 = a1 ^ p / p + b1 ^ q / q := by linarith
  rw [Real.young_inequality_eq_iff_of_nonneg ha0_nn hb0_nn hpq, ha0p, hb0q] at heq0
  rw [Real.young_inequality_eq_iff_of_nonneg ha1_nn hb1_nn hpq, ha1p, hb1q] at heq1
  set e : ℝ := p - 1 - 1 / (p - 1)
  have he_ne : e ≠ 0 := by
    dsimp [e]
    have hnum : p - 2 ≠ 0 := sub_ne_zero.mpr hp2
    have hcalc : p - 1 - 1 / (p - 1) = p * (p - 2) / (p - 1) := by
      field_simp [hp1.ne']
      ring
    rw [hcalc]
    exact div_ne_zero (mul_ne_zero hp0.ne' hnum) hp1.ne'
  have hpow_eq : θ ^ e = (1 - θ) ^ e := by
    have hcross0 : θ ^ (p - 1) * Y = θ ^ (1 / (p - 1)) * X :=
      (div_eq_div_iff hX_pos.ne' hY_pos.ne').mp heq0
    have hcross1 : (1 - θ) ^ (p - 1) * Y = (1 - θ) ^ (1 / (p - 1)) * X :=
      (div_eq_div_iff hX_pos.ne' hY_pos.ne').mp heq1
    have hXY0 : θ ^ e = X / Y := by
      dsimp [e]
      rw [Real.rpow_sub hθ0, div_eq_div_iff (Real.rpow_pos_of_pos hθ0 _).ne' hY_pos.ne']
      linarith [hcross0]
    have hXY1 : (1 - θ) ^ e = X / Y := by
      dsimp [e]
      rw [Real.rpow_sub h1θ, div_eq_div_iff (Real.rpow_pos_of_pos h1θ _).ne' hY_pos.ne']
      linarith [hcross1]
    exact hXY0.trans hXY1.symm
  have hθ_eq : θ = 1 - θ := by
    have hinv := congrArg (fun x : ℝ ↦ x ^ (1 / e)) hpow_eq
    rw [← Real.rpow_mul hθ0.le, ← Real.rpow_mul h1θ.le, mul_one_div_cancel he_ne,
      Real.rpow_one, Real.rpow_one] at hinv
    exact hinv
  exact hθhalf (by linarith)

/-! ### Isometric Embedding $U_q$ and Convergence -/

/-- Isometric embedding $U_q : L^p(X_{m/q}) \to \ell^p(\mathbb{Z}/q\mathbb{Z})$ supported on the
set $\{n \in \mathbb{Z}/q\mathbb{Z} : n.\mathrm{val} < m\}$ of cardinality $m$. -/
noncomputable def twoPointEmbedZMod (q m : ℕ) (f : Fin 2 → ℂ) (n : ZMod q) : ℂ :=
  if n.val < m then f 0 else f 1

lemma twoPointEmbedZMod_def (q m : ℕ) (f : Fin 2 → ℂ) (n : ZMod q) :
    twoPointEmbedZMod q m f n = if n.val < m then f 0 else f 1 := by
  rfl

/-- Linear-map bundle for the isometric embedding `twoPointEmbedZMod`. -/
noncomputable def twoPointEmbedZModLM (q m : ℕ) :
    (Fin 2 → ℂ) →ₗ[ℂ] (ZMod q → ℂ) where
  toFun := twoPointEmbedZMod q m
  map_add' f g := by
    ext n
    simp only [twoPointEmbedZMod_def, Pi.add_apply]
    split_ifs <;> rfl
  map_smul' c f := by
    ext n
    simp only [twoPointEmbedZMod_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> rfl

@[simp]
lemma twoPointEmbedZModLM_apply (q m : ℕ) (f : Fin 2 → ℂ) (n : ZMod q) :
    twoPointEmbedZModLM q m f n = twoPointEmbedZMod q m f n := by
  rfl

private lemma card_filter_val_lt (q m : ℕ) [NeZero q] (hmq : m ≤ q) :
    (Finset.univ.filter fun n : ZMod q ↦ n.val < m).card = m := by
  have hbij : (Finset.univ.filter fun n : ZMod q ↦ n.val < m) =
      (Finset.range m).image (fun k : ℕ ↦ (k : ZMod q)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hlt
      exact ⟨n.val, hlt, ZMod.natCast_zmod_val n⟩
    · rintro ⟨k, hk, rfl⟩
      rw [ZMod.val_cast_of_lt (lt_of_lt_of_le hk hmq)]
      exact hk
  rw [hbij, Finset.card_image_of_injOn]
  · exact Finset.card_range m
  · intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_cast_of_lt (lt_of_lt_of_le ha hmq),
      ZMod.val_cast_of_lt (lt_of_lt_of_le hb hmq)] at hval

private lemma sum_ite_val_lt {α : Type*} [AddCommMonoid α] (q m : ℕ) [NeZero q]
    (hmq : m ≤ q) (a b : α) :
    ∑ n : ZMod q, (if n.val < m then a else b) = m • a + (q - m) • b := by
  have hcard1 := card_filter_val_lt q m hmq
  have hcard2 : (Finset.univ.filter fun n : ZMod q ↦ ¬ n.val < m).card = q - m := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod q)))
      (p := fun n : ZMod q ↦ n.val < m)
    rw [hcard1, Finset.card_univ, ZMod.card q] at htot
    omega
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard1, hcard2]

lemma zmodLpNorm_twoPointEmbedZMod {q m : ℕ} [NeZero q] (hmq : m ≤ q) {p : ℝ}
    (f : Fin 2 → ℂ) :
    zmodLpNorm q p (twoPointEmbedZMod q m f) = twoPointLpNorm ((m : ℝ) / q) p f := by
  rw [zmodLpNorm_def, twoPointLpNorm_def]
  congr 1
  have hterm : ∑ n : ZMod q, ‖twoPointEmbedZMod q m f n‖ ^ p =
      (m : ℝ) * ‖f 0‖ ^ p + ((q - m : ℕ) : ℝ) * ‖f 1‖ ^ p := by
    have hpt : ∀ n : ZMod q, ‖twoPointEmbedZMod q m f n‖ ^ p =
        if n.val < m then ‖f 0‖ ^ p else ‖f 1‖ ^ p := fun n ↦ by
      rw [twoPointEmbedZMod_def]
      split_ifs <;> rfl
    simp_rw [hpt]
    rw [sum_ite_val_lt q m hmq, nsmul_eq_mul, nsmul_eq_mul]
  rw [hterm]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hqm : ((q - m : ℕ) : ℝ) = (q : ℝ) - (m : ℝ) := by
    rw [Nat.cast_sub hmq]
  rw [hqm]
  field_simp [hq0]

lemma subAvgZModLM_twoPointEmbedZMod (q m : ℕ) [NeZero q] (hmq : m ≤ q) (f : Fin 2 → ℂ) :
    subAvgZModLM q (twoPointEmbedZMod q m f) =
      twoPointEmbedZMod q m (twoPointSubAvgLM ((m : ℝ) / q) f) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hqm : ((q - m : ℕ) : ℂ) = (q : ℂ) - (m : ℂ) := by
    exact Nat.cast_sub hmq
  have havg : ∀ x : ZMod q, avgZMod q (twoPointEmbedZMod q m f) x =
      ((((m : ℝ) / q : ℝ) : ℂ) * f 0 + ((1 - (m : ℝ) / q : ℝ) : ℂ) * f 1) := by
    intro x
    rw [avgZMod_def]
    have hsum : ∑ y : ZMod q, twoPointEmbedZMod q m f y =
        (m : ℂ) * f 0 + ((q - m : ℕ) : ℂ) * f 1 := by
      simp_rw [twoPointEmbedZMod_def]
      rw [sum_ite_val_lt q m hmq, nsmul_eq_mul, nsmul_eq_mul]
    rw [hsum, hqm]
    simp only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sub, Complex.ofReal_one]
    field_simp [hq0]
  ext n
  rw [subAvgZModLM_apply, havg n, twoPointEmbedZMod_def, twoPointEmbedZMod_def]
  split_ifs
  · rw [(twoPointSubAvgLM_apply ((m : ℝ) / q) f).1]
    simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  · rw [(twoPointSubAvgLM_apply ((m : ℝ) / q) f).2]
    push_cast
    ring

/-- Lower bound $C_p(m/q) \le \|I - E_q\|_{\ell^p(\mathbb{Z}/q\mathbb{Z}) \to
\ell^p(\mathbb{Z}/q\mathbb{Z})}$ for $0 < m < q$ and $1 < p$, obtained by testing against
the isometric embedding $U_q$. -/
theorem franchettiConst_div_le_zmodLpOpNorm {q m : ℕ} [NeZero q] (hm0 : 0 < m) (hmq : m < q)
    {p : ℝ} (hp : 1 < p) :
    franchettiConst p ((m : ℝ) / q) ≤ zmodLpOpNorm q p hp.le (subAvgZModLM q) := by
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  have hθ0 : 0 < (m : ℝ) / q := div_pos hmpos hqpos
  have hθ1 : (m : ℝ) / q < 1 := (div_lt_one hqpos).mpr (Nat.cast_lt.mpr hmq)
  rw [← twoPointSubAvgOpNorm_eq_franchettiConst hθ0 hθ1 hp]
  refine twoPointSubAvgOpNorm_le_of_bound hθ0 hθ1 hp.le
    (zmodLpOpNorm_nonneg q p hp.le (subAvgZModLM q)) fun f ↦ ?_
  rw [← zmodLpNorm_twoPointEmbedZMod hmq.le,
    ← subAvgZModLM_twoPointEmbedZMod q m hmq.le f,
    ← zmodLpNorm_twoPointEmbedZMod hmq.le f]
  set F : ZMod q → ℂ := twoPointEmbedZMod q m f
  by_cases hF : F = 0
  · rw [hF]
    simp only [map_zero]
    have h0 : zmodLpNorm q p 0 = 0 := by
      simpa using zmodLpNorm_smul q hp.le (0 : ℂ) 0
    rw [h0, mul_zero]
  · have hFpos : 0 < zmodLpNorm q p F := zmodLpNorm_pos q p hF
    exact (div_le_iff₀ hFpos).mp (le_zmodLpOpNorm_of_witness q hp.le (subAvgZModLM q) hF)

lemma continuousOn_franchettiConst {p : ℝ} (hp : 1 < p) :
    ContinuousOn (franchettiConst p) (Set.Ioo 0 1) := by
  have hp0 : 0 ≤ p - 1 := (sub_pos.mpr hp).le
  have hp1 : 0 ≤ 1 / (p - 1) := by positivity
  have hp2 : 0 ≤ 1 / p := by positivity
  have hp3 : 0 ≤ (p - 1) / p := by positivity
  have hcont : Continuous (franchettiConst p) := by
    have hfun : franchettiConst p = fun θ : ℝ ↦
        (θ ^ (p - 1) + (1 - θ) ^ (p - 1)) ^ (1 / p) *
          (θ ^ (1 / (p - 1)) + (1 - θ) ^ (1 / (p - 1))) ^ ((p - 1) / p) := by
      ext θ
      exact franchettiConst_def p θ
    rw [hfun]
    refine Continuous.mul ?_ ?_
    · refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr hp2)
      exact Continuous.add (continuous_id.rpow_const (fun _ ↦ Or.inr hp0))
        (((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).sub continuous_id).rpow_const
          (fun _ ↦ Or.inr hp0))
    · refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr hp3)
      exact Continuous.add (continuous_id.rpow_const (fun _ ↦ Or.inr hp1))
        (((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).sub continuous_id).rpow_const
          (fun _ ↦ Or.inr hp1))
  exact hcont.continuousOn

lemma tendsto_franchettiConst_floor {p θ : ℝ} (hp : 1 < p) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    Filter.Tendsto (fun q : ℕ ↦ franchettiConst p ((Nat.floor (θ * q) : ℝ) / q))
      Filter.atTop (nhds (franchettiConst p θ)) := by
  have hcontAt : ContinuousAt (franchettiConst p) θ :=
    (continuousOn_franchettiConst hp).continuousAt (isOpen_Ioo.mem_nhds ⟨hθ0, hθ1⟩)
  refine hcontAt.tendsto.comp ?_
  have hlow : Filter.Tendsto (fun q : ℕ ↦ θ - (1 : ℝ) / q) Filter.atTop (nhds θ) := by
    simpa using (tendsto_const_nhds (x := θ)).sub tendsto_one_div_atTop_nhds_zero_nat
  have hhigh : Filter.Tendsto (fun _ : ℕ ↦ θ) Filter.atTop (nhds θ) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun q hq ↦ ?_⟩
    have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have hfl : θ * q - 1 < (Nat.floor (θ * q) : ℝ) :=
      Nat.sub_one_lt_floor (θ * q)
    rw [le_div_iff₀ hqpos]
    linarith [show (1 : ℝ) / q * q = 1 by field_simp [hqpos.ne']]
  · refine Filter.eventually_atTop.mpr ⟨1, fun q hq ↦ ?_⟩
    have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have hfl : (Nat.floor (θ * q) : ℝ) ≤ θ * q :=
      Nat.floor_le (mul_nonneg hθ0.le hqpos.le)
    exact (div_le_iff₀ hqpos).mpr hfl

/-! ### Main One-Dimensional Lower Bound (`lem:one-dimensional-lower`) -/

/-- For any fixed $\theta \in (0, 1) \setminus \{1/2\}$ and $p \in (1, \infty) \setminus \{2\}$,
the $\ell^p(\mathbb{Z}/q\mathbb{Z}) \to \ell^p(\mathbb{Z}/q\mathbb{Z})$ operator norm of
$I - E_q$ is at least $1 + (C_p(\theta) - 1)/2$ for all sufficiently large $q$. -/
theorem one_dim_lower_of_theta {p θ : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hθhalf : θ ≠ 1 / 2) :
    ∃ q_p : ℕ, 2 ≤ q_p ∧
      ∀ (q : ℕ) [NeZero q], q_p ≤ q →
        1 + (franchettiConst p θ - 1) / 2 ≤ zmodLpOpNorm q p hp.le (subAvgZModLM q) := by
  have hlt : 1 < franchettiConst p θ := one_lt_franchettiConst hp hp2 hθ0 hθ1 hθhalf
  have htarget : 1 + (franchettiConst p θ - 1) / 2 < franchettiConst p θ := by linarith
  have hev_bound : ∀ᶠ q : ℕ in Filter.atTop,
      1 + (franchettiConst p θ - 1) / 2 ≤
        franchettiConst p ((Nat.floor (θ * q) : ℝ) / q) :=
    (tendsto_franchettiConst_floor hp hθ0 hθ1).eventually (Ici_mem_nhds htarget)
  have hev_m0 : ∀ᶠ q : ℕ in Filter.atTop, 0 < Nat.floor (θ * q) := by
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil (1 / θ), fun q hq ↦ ?_⟩
    have h1θ : 1 / θ ≤ q := (Nat.ceil_le.mp hq)
    have hle1 : 1 ≤ θ * q := by
      calc 1 = θ * (1 / θ) := by field_simp [hθ0.ne']
        _ ≤ θ * q := mul_le_mul_of_nonneg_left h1θ hθ0.le
    exact Nat.floor_pos.mpr hle1
  have hev_mq : ∀ᶠ q : ℕ in Filter.atTop, Nat.floor (θ * q) < q := by
    refine Filter.eventually_atTop.mpr ⟨1, fun q hq ↦ ?_⟩
    have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have hfl : (Nat.floor (θ * q) : ℝ) ≤ θ * q := Nat.floor_le (mul_nonneg hθ0.le hqpos.le)
    have hltq : (Nat.floor (θ * q) : ℝ) < q := lt_of_le_of_lt hfl (by nlinarith)
    exact Nat.cast_lt.mp hltq
  have hev_q2 : ∀ᶠ q : ℕ in Filter.atTop, 2 ≤ q :=
    Filter.eventually_atTop.mpr ⟨2, fun _ hq ↦ hq⟩
  obtain ⟨q_p, hqp⟩ := Filter.eventually_atTop.mp (hev_q2.and (hev_m0.and (hev_mq.and hev_bound)))
  refine ⟨max q_p 2, le_max_right _ _, fun q _ hq ↦ ?_⟩
  have hqq : q_p ≤ q := (le_max_left _ _).trans hq
  obtain ⟨_hq2, hm0, hmq, hC⟩ := hqp q hqq
  exact hC.trans (franchettiConst_div_le_zmodLpOpNorm hm0 hmq hp)

/-- Uniform one-dimensional lower bound: for $p \in (1, \infty) \setminus \{2\}$, there exist
$\eta_p > 0$ and $q_p \geq 2$ such that $\|I - E_q\|_{\ell^p \to \ell^p} \geq 1 + \eta_p$ for
all $q \geq q_p$. -/
theorem one_dim_lower {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) :
    ∃ η_p : ℝ, 0 < η_p ∧ ∃ q_p : ℕ, 2 ≤ q_p ∧
      ∀ (q : ℕ) [NeZero q], q_p ≤ q →
        1 + η_p ≤ zmodLpOpNorm q p hp.le (subAvgZModLM q) := by
  have hη : 0 < (franchettiConst p (1 / 3) - 1) / 2 := by
    have hlt :=
      one_lt_franchettiConst (θ := 1 / 3) hp hp2 (by norm_num) (by norm_num) (by norm_num)
    linarith
  obtain ⟨q_p, hq2, hbound⟩ :=
    one_dim_lower_of_theta (θ := 1 / 3) hp hp2 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨(franchettiConst p (1 / 3) - 1) / 2, hη, q_p, hq2, hbound⟩

end

end Papers.arxiv_2609_16426
