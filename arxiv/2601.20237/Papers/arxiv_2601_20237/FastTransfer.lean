module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabor Lippner, Yujia Shi, "Fast state
   transfer via loop weights", arXiv:2601.20237 (v1), https://arxiv.org/abs/2601.20237. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20237.Calculus
public import Papers.arxiv_2601_20237.Transfer

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Fast State Transfer and Main Theorem

Formalizes Section 3.3 (`sec:time`) and Theorem 1.2 (`thm:main`) of Lippner and Shi,
*Fast state transfer via loop weights* (`arXiv:2601.20237v1`), establishing high-fidelity
quantum state transfer across an $n$-node spin chain in time $t_0 < O(n / \varepsilon)$ with
loop weight $Q = O(\sqrt{n} / \varepsilon)$ (and $Q = O(\sqrt{n / \varepsilon})$ for
$0 < \varepsilon < 1$), together with concrete intended-domain witnesses.

## Main declarations

- `fast_state_transfer_of_ge`: explicit quantitative construction (Section 3.3) for
  $0 < \varepsilon < 1$ and $k \ge 810000 / \varepsilon$, yielding $Q > 2$,
  $Q \le 5\sqrt{k + 3} / \sqrt{\varepsilon}$, and $0 < t_0 < 1000(k + 3) / \varepsilon$.
- `fast_state_transfer_lt_one`: asymptotic fast transfer for $0 < \varepsilon < 1$ with
  $Q = O(\sqrt{n / \varepsilon})$ and $t_0 < O(n / \varepsilon)$.
- `fast_state_transfer`: Theorem 1.2 (`thm:main`) for arbitrary $\varepsilon > 0$ and nonempty
  chains $n \ge \Omega(1 / \varepsilon)$, with $Q = O(\sqrt{n} / \varepsilon)$ and
  $t_0 < O(n / \varepsilon)$.
- `picktheta_concrete_witness`, `fast_state_transfer_concrete_witness`: concrete non-vacuity and
  joint-satisfiability sanity checks on non-degenerate spin chains.

## Source correspondence

- Section 3.3 (`sec:time`): `fast_state_transfer_of_ge`.
- Section 1.1 (`thm:main`): `fast_state_transfer_lt_one`, `fast_state_transfer`.
-/

public section

namespace Papers.arxiv_2601_20237

private lemma exists_int_between_bounds {k : ℕ} {ε : ℝ} (hkε : 810000 ≤ (k : ℝ) * ε) :
    ∃ m : ℤ,
      (k : ℝ) + Real.sqrt ((k : ℝ) * ε) / 10 + 1 / 2 < 8 * (m : ℝ) + 1 ∧
      8 * (m : ℝ) + 1 < (k : ℝ) + Real.sqrt ((k : ℝ) * ε) / 9 - 1 / 2 := by
  let L : ℝ := (k : ℝ) + Real.sqrt ((k : ℝ) * ε) / 10 + 1 / 2
  let m : ℤ := Int.floor ((L - 1) / 8) + 1
  have hm_gt : (L - 1) / 8 < (m : ℝ) := by
    dsimp [m]
    push_cast
    exact Int.lt_floor_add_one ((L - 1) / 8)
  have hm_le : (m : ℝ) ≤ (L - 1) / 8 + 1 := by
    dsimp [m]
    push_cast
    linarith [Int.floor_le ((L - 1) / 8)]
  have hsqrt_ge : (900 : ℝ) ≤ Real.sqrt ((k : ℝ) * ε) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have hleft : L < 8 * (m : ℝ) + 1 := by linarith
  have hright : 8 * (m : ℝ) + 1 < (k : ℝ) + Real.sqrt ((k : ℝ) * ε) / 9 - 1 / 2 := by
    have h8 : 8 * (m : ℝ) + 1 ≤ L + 8 := by linarith
    dsimp [L] at h8 ⊢
    linarith
  exact ⟨m, hleft, hright⟩

private lemma sin_pi_div_eight_pos : 0 < Real.sin (Real.pi / 8) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private lemma sin_pi_div_eight_sq :
    Real.sin (Real.pi / 8) ^ 2 = (2 - Real.sqrt 2) / 4 := by
  have hcos := Real.cos_two_mul_eq_one_sub (Real.pi / 8)
  have h2 : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  rw [h2, Real.cos_pi_div_four] at hcos
  linarith

private lemma pi_div_nine_lt_sin_pi_div_eight {k : ℕ} (hk : 6 ≤ k) {ε : ℝ} (hε0 : 0 < ε) :
    Real.pi * Real.sqrt ε / (9 * Real.sqrt k) ≤
      Real.sqrt ε / Real.sqrt ((k : ℝ) + 1) * Real.sin (Real.pi / 8) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk6 : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlhs_nn : 0 ≤ Real.pi * Real.sqrt ε / (9 * Real.sqrt k) := by positivity
  have hrhs_nn : 0 ≤ Real.sqrt ε / Real.sqrt ((k : ℝ) + 1) * Real.sin (Real.pi / 8) :=
    mul_nonneg (by positivity) sin_pi_div_eight_pos.le
  rw [← sq_le_sq₀ hlhs_nn hrhs_nn]
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hk_pos.le,
    mul_pow, div_pow, Real.sq_sqrt hε0.le, Real.sq_sqrt hk1_pos.le, sin_pi_div_eight_sq]
  have hpi_sq : Real.pi ^ 2 < 9.9225 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    nlinarith only [hpi, hpi_pos]
  have hsqrt2_lt : Real.sqrt 2 < 1.42 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hcross : 4 * Real.pi ^ 2 * ((k : ℝ) + 1) ≤ 81 * (2 - Real.sqrt 2) * (k : ℝ) := by
    have h1 : 4 * Real.pi ^ 2 * ((k : ℝ) + 1) < 4 * 9.9225 * ((k : ℝ) + 1) := by
      nlinarith only [hpi_sq, hk_pos]
    have h2 : 81 * (2 - 1.42 : ℝ) * (k : ℝ) < 81 * (2 - Real.sqrt 2) * (k : ℝ) := by
      nlinarith only [hsqrt2_lt, hk_pos]
    linarith
  have hmul_eps := mul_le_mul_of_nonneg_left hcross hε0.le
  have hlhs_eq : Real.pi ^ 2 * ε / (9 ^ 2 * (k : ℝ)) =
      Real.pi ^ 2 * ε / (81 * (k : ℝ)) := by norm_num
  have hrhs_eq : ε / ((k : ℝ) + 1) * ((2 - Real.sqrt 2) / 4) =
      ε * (2 - Real.sqrt 2) / (4 * ((k : ℝ) + 1)) := by
    field_simp
  rw [hlhs_eq, hrhs_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma sin_gt_half_of_mem_Ioo_pi2_3pi4 {x : ℝ}
    (hx : x ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 4)) :
    1 / 2 < Real.sin x := by
  set t : ℝ := x - Real.pi / 2
  have ht0 : 0 ≤ t := by dsimp [t]; linarith [hx.1]
  have ht_lt : t < Real.pi / 4 := by dsimp [t]; linarith [hx.2]
  have hcos_eq : Real.sin x = Real.cos t := by
    rw [show x = t + Real.pi / 2 by dsimp [t]; ring, Real.sin_add_pi_div_two]
  have hanti := Real.strictAntiOn_cos
    ⟨ht0, by linarith [ht_lt, Real.pi_pos]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩
    ht_lt
  rw [Real.cos_pi_div_four] at hanti
  have hsqrt2 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

private lemma cos_bound_near_pi_div_two {k : ℕ} {ε θ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hk_gt : (810000 : ℝ) < (k : ℝ)) (hlo : Real.pi / 2 < θ)
    (hhi : θ < Real.pi / 2 + Real.pi * Real.sqrt ε / (18 * Real.sqrt k)) :
    Real.cos θ ≠ 0 ∧ 2 * |Real.cos θ| ≤ Real.pi * Real.sqrt ε / (9 * Real.sqrt k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hsqrt_eps_lt : Real.sqrt ε < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hsqrt_k_gt : 2 < Real.sqrt k := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hpi_eps_small : Real.pi * Real.sqrt ε / (18 * Real.sqrt k) < Real.pi / 4 := by
    have h1 : Real.pi * Real.sqrt ε / (18 * Real.sqrt k) < Real.pi * 1 / 36 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [Real.pi_pos, hsqrt_eps_lt, hsqrt_k_gt]
    linarith [Real.pi_pos]
  set δ : ℝ := θ - Real.pi / 2
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt : δ < Real.pi * Real.sqrt ε / (18 * Real.sqrt k) := by dsimp [δ]; linarith
  have hδ_pi : δ < Real.pi := by linarith [hδ_lt, hpi_eps_small, Real.pi_pos]
  have hcos_eq : Real.cos θ = -Real.sin δ := by
    rw [show θ = δ + Real.pi / 2 by dsimp [δ]; ring, Real.cos_add_pi_div_two]
  have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 hδ_pi
  have hcos_ne : Real.cos θ ≠ 0 := by rw [hcos_eq]; linarith
  have habs : |Real.cos θ| = Real.sin δ := by rw [hcos_eq, abs_neg, abs_of_pos hsin_pos]
  have hsin_le : Real.sin δ ≤ δ := Real.sin_le hδ0.le
  have h2 : 2 * (Real.pi * Real.sqrt ε / (18 * Real.sqrt k)) =
      Real.pi * Real.sqrt ε / (9 * Real.sqrt k) := by ring
  refine ⟨hcos_ne, ?_⟩
  rw [habs]
  linarith

private lemma loop_weight_bounds {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hk_gt : (810000 : ℝ) < (k : ℝ)) {m : ℤ}
    (hm_lo : (k : ℝ) + Real.sqrt ((k : ℝ) * ε) / 10 + 1 / 2 < 8 * (m : ℝ) + 1)
    (hm_hi : 8 * (m : ℝ) + 1 < (k : ℝ) + Real.sqrt ((k : ℝ) * ε) / 9 - 1 / 2) :
    let θ₀ : ℝ := (16 * (m : ℝ) + 2) / (4 * (k : ℝ)) * Real.pi
    let Q : ℝ := baseCharFn θ₀
    2 < Q ∧ Q ≤ 5 * Real.sqrt ((k + 3 : ℕ) : ℝ) / Real.sqrt ε := by
  intro θ₀ Q
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hsqrt_prod : Real.sqrt ((k : ℝ) * ε) = Real.sqrt k * Real.sqrt ε :=
    Real.sqrt_mul hk_pos.le ε
  have hsqrt_eps_lt : Real.sqrt ε < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  set δ₀ : ℝ := θ₀ - Real.pi / 2
  have hδ₀_lo : Real.pi * Real.sqrt ε / (20 * Real.sqrt k) < δ₀ := by
    have hsub : Real.sqrt ((k : ℝ) * ε) / 10 < 8 * (m : ℝ) + 1 - (k : ℝ) := by linarith
    have hδ₀_eq : δ₀ = (8 * (m : ℝ) + 1 - (k : ℝ)) / (2 * (k : ℝ)) * Real.pi := by
      dsimp [δ₀, θ₀]
      field_simp [hk_pos.ne']
      ring
    rw [hδ₀_eq, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul : 2 * Real.pi * Real.sqrt k * (Real.sqrt ((k : ℝ) * ε) / 10) <
        2 * Real.pi * Real.sqrt k * (8 * (m : ℝ) + 1 - (k : ℝ)) :=
      mul_lt_mul_of_pos_left hsub (by positivity)
    have hsq : Real.sqrt k * Real.sqrt k = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
    have hlhs_eq : Real.pi * Real.sqrt ε * (2 * (k : ℝ)) =
        (2 * Real.pi * Real.sqrt k * (Real.sqrt ((k : ℝ) * ε) / 10)) * 10 := by
      rw [hsqrt_prod]
      calc
        Real.pi * Real.sqrt ε * (2 * (k : ℝ)) =
            2 * Real.pi * Real.sqrt ε * (Real.sqrt k * Real.sqrt k) := by rw [hsq]; ring
        _ = (2 * Real.pi * Real.sqrt k * (Real.sqrt k * Real.sqrt ε / 10)) * 10 := by ring
    have hrhs_eq : (8 * (m : ℝ) + 1 - (k : ℝ)) * Real.pi * (20 * Real.sqrt k) =
        (2 * Real.pi * Real.sqrt k * (8 * (m : ℝ) + 1 - (k : ℝ))) * 10 := by ring
    rw [hlhs_eq, hrhs_eq]
    linarith
  have hδ₀_hi : δ₀ < Real.pi * Real.sqrt ε / (18 * Real.sqrt k) := by
    have h16m : 16 * (m : ℝ) + 2 < 2 * (k : ℝ) + 2 * Real.sqrt ((k : ℝ) * ε) / 9 := by linarith
    have hδ₀_eq : δ₀ = (16 * (m : ℝ) + 2 - 2 * (k : ℝ)) / (4 * (k : ℝ)) * Real.pi := by
      dsimp [δ₀, θ₀]
      field_simp [hk_pos.ne']
      ring
    rw [hδ₀_eq, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul : (16 * (m : ℝ) + 2 - 2 * (k : ℝ)) * Real.pi <
        2 * Real.sqrt ((k : ℝ) * ε) / 9 * Real.pi :=
      mul_lt_mul_of_pos_right (by linarith) Real.pi_pos
    have hsq : Real.sqrt k * Real.sqrt k = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
    have hlhs_eq : (16 * (m : ℝ) + 2 - 2 * (k : ℝ)) * Real.pi * (18 * Real.sqrt k) =
        18 * Real.sqrt k * ((16 * (m : ℝ) + 2 - 2 * (k : ℝ)) * Real.pi) := by ring
    have hrhs_eq : Real.pi * Real.sqrt ε * (4 * (k : ℝ)) =
        18 * Real.sqrt k * (2 * Real.sqrt ((k : ℝ) * ε) / 9 * Real.pi) := by
      rw [hsqrt_prod]
      calc
        Real.pi * Real.sqrt ε * (4 * (k : ℝ)) =
            4 * Real.pi * Real.sqrt ε * (Real.sqrt k * Real.sqrt k) := by rw [hsq]; ring
        _ = 18 * Real.sqrt k * (2 * (Real.sqrt k * Real.sqrt ε) / 9 * Real.pi) := by ring
    rw [hlhs_eq, hrhs_eq]
    exact mul_lt_mul_of_pos_left hmul (by positivity)
  have hδ₀_pos : 0 < δ₀ := lt_trans (by positivity) hδ₀_lo
  have hsqrt_k_gt : 900 < Real.sqrt k := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hδ₀_small : δ₀ < 1 / 10 := by
    have hprod_lt : Real.pi * Real.sqrt ε < 4 := by
      nlinarith only [Real.pi_lt_four, Real.pi_pos, hsqrt_eps_lt, Real.sqrt_nonneg ε]
    have h1 : Real.pi * Real.sqrt ε / (18 * Real.sqrt k) < 4 / (18 * 900) := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hprod_lt, hsqrt_k_gt, Real.pi_pos, Real.sqrt_nonneg ε]
    linarith
  have hδ₀_pi2 : δ₀ ≤ Real.pi / 2 := by linarith [hδ₀_small, Real.pi_gt_three]
  have hsin_δ₀_pos : 0 < Real.sin δ₀ :=
    Real.sin_pos_of_pos_of_lt_pi hδ₀_pos (by linarith [hδ₀_pi2, Real.pi_pos])
  have hcos_θ₀ : Real.cos θ₀ = -Real.sin δ₀ := by
    rw [show θ₀ = δ₀ + Real.pi / 2 by dsimp [δ₀]; ring, Real.cos_add_pi_div_two]
  have hQ_eq : Q = 1 / (2 * Real.sin δ₀) - Real.sin δ₀ := by
    dsimp [Q]
    rw [baseCharFn_def, hcos_θ₀]
    ring
  have hQ_gt2 : 2 < Q := by
    have hsin_le : Real.sin δ₀ ≤ δ₀ := Real.sin_le hδ₀_pos.le
    have hsin_small : Real.sin δ₀ < 1 / 10 := lt_of_le_of_lt hsin_le hδ₀_small
    have hinv : 5 < 1 / (2 * Real.sin δ₀) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith
  have hQ_ub : Q ≤ 5 * Real.sqrt ((k + 3 : ℕ) : ℝ) / Real.sqrt ε := by
    have hjordan : (2 / Real.pi) * δ₀ ≤ Real.sin δ₀ := Real.mul_le_sin hδ₀_pos.le hδ₀_pi2
    have hsin_lo : Real.sqrt ε / (10 * Real.sqrt k) ≤ Real.sin δ₀ := by
      have h1 : (2 / Real.pi) * (Real.pi * Real.sqrt ε / (20 * Real.sqrt k)) =
          Real.sqrt ε / (10 * Real.sqrt k) := by
        field_simp [Real.pi_pos.ne']
        ring
      have h2 : (2 / Real.pi) * (Real.pi * Real.sqrt ε / (20 * Real.sqrt k)) ≤
          (2 / Real.pi) * δ₀ :=
        mul_le_mul_of_nonneg_left hδ₀_lo.le (by positivity)
      linarith
    have hinv : 1 / (2 * Real.sin δ₀) ≤ 5 * Real.sqrt k / Real.sqrt ε := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hprod_eq : 1 * Real.sqrt ε =
          2 * (Real.sqrt ε / (10 * Real.sqrt k)) * (5 * Real.sqrt k) := by
        field_simp [(Real.sqrt_pos.mpr hk_pos).ne']
        ring
      have hmul : 2 * (Real.sqrt ε / (10 * Real.sqrt k)) * (5 * Real.sqrt k) ≤
          2 * Real.sin δ₀ * (5 * Real.sqrt k) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsin_lo (by norm_num))
          (by positivity)
      linarith
    have hsqrt_mono : Real.sqrt k ≤ Real.sqrt ((k + 3 : ℕ) : ℝ) := by
      apply Real.sqrt_le_sqrt
      exact_mod_cast (by omega : k ≤ k + 3)
    have hfrac_mono : 5 * Real.sqrt k / Real.sqrt ε ≤
        5 * Real.sqrt ((k + 3 : ℕ) : ℝ) / Real.sqrt ε := by
      gcongr
    linarith
  exact ⟨hQ_gt2, hQ_ub⟩

private lemma transfer_time_upper_bound {k : ℕ} (hk : 1 ≤ k) {ε θ₁ θ₂ : ℝ} (hε0 : 0 < ε)
    (hθ₁_mem : θ₁ ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 4))
    (hθ₂_mem : θ₂ ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 4)) (h12 : θ₁ < θ₂)
    (hsep : (Real.sqrt 2 - 1) / (3 * (k : ℝ)) * (Real.sqrt ε * Real.pi / 20) ^ 2 ≤ θ₂ - θ₁) :
    let t₀ : ℝ := Real.pi / (2 * |Real.cos θ₁ - Real.cos θ₂|)
    0 < t₀ ∧ t₀ < 1000 * ((k + 3 : ℕ) : ℝ) / ε := by
  intro t₀
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hmvt : ∃ ξ ∈ Set.Ioo θ₁ θ₂, -Real.sin ξ = (Real.cos θ₂ - Real.cos θ₁) / (θ₂ - θ₁) :=
    exists_hasDerivAt_eq_slope Real.cos (fun x ↦ -Real.sin x) h12
      Real.continuous_cos.continuousOn (fun x _ ↦ Real.hasDerivAt_cos x)
  obtain ⟨ξ, hξ, hslope⟩ := hmvt
  have hξ_mem : ξ ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 4) :=
    ⟨hθ₁_mem.1.trans hξ.1, hξ.2.trans hθ₂_mem.2⟩
  have hsin_ξ : 1 / 2 < Real.sin ξ := sin_gt_half_of_mem_Ioo_pi2_3pi4 hξ_mem
  have hθ_pos : 0 < θ₂ - θ₁ := sub_pos.mpr h12
  have hcos_diff_eq : |Real.cos θ₁ - Real.cos θ₂| = Real.sin ξ * (θ₂ - θ₁) := by
    have hdiff : Real.cos θ₁ - Real.cos θ₂ = Real.sin ξ * (θ₂ - θ₁) := by
      have h := congrArg (· * (θ₂ - θ₁)) hslope
      rw [div_mul_cancel₀ _ hθ_pos.ne'] at h
      linarith
    rw [hdiff, abs_of_pos (mul_pos (by linarith) hθ_pos)]
  have hc_sq : (Real.sqrt ε * Real.pi / 20) ^ 2 = ε * Real.pi ^ 2 / 400 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hε0.le]
    ring
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hcos_diff_lb : (Real.sqrt 2 - 1) * Real.pi ^ 2 * ε / (2400 * (k : ℝ)) ≤
      |Real.cos θ₁ - Real.cos θ₂| := by
    have hnum_pos : 0 ≤ (Real.sqrt 2 - 1) / (3 * (k : ℝ)) * (Real.sqrt ε * Real.pi / 20) ^ 2 := by
      positivity
    calc
      (Real.sqrt 2 - 1) * Real.pi ^ 2 * ε / (2400 * (k : ℝ)) =
          (1 / 2) * ((Real.sqrt 2 - 1) / (3 * (k : ℝ)) * (Real.sqrt ε * Real.pi / 20) ^ 2) := by
        rw [hc_sq]
        field_simp [hk_pos.ne']
        ring
      _ ≤ Real.sin ξ * ((Real.sqrt 2 - 1) / (3 * (k : ℝ)) * (Real.sqrt ε * Real.pi / 20) ^ 2) :=
          mul_le_mul_of_nonneg_right hsin_ξ.le hnum_pos
      _ ≤ Real.sin ξ * (θ₂ - θ₁) := mul_le_mul_of_nonneg_left hsep (by linarith)
      _ = |Real.cos θ₁ - Real.cos θ₂| := hcos_diff_eq.symm
  have hdiff_pos : 0 < |Real.cos θ₁ - Real.cos θ₂| :=
    lt_of_lt_of_le (by positivity) hcos_diff_lb
  have ht₀_pos : 0 < t₀ := by positivity
  have hsqrt2_gt : 7 / 5 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hconst : (1200 : ℝ) < 1000 * ((Real.sqrt 2 - 1) * Real.pi) := by
    nlinarith only [hsqrt2_gt, Real.pi_gt_three]
  have hle_k : t₀ ≤ 1200 * (k : ℝ) / ((Real.sqrt 2 - 1) * Real.pi * ε) := by
    dsimp [t₀]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : Real.pi * ((Real.sqrt 2 - 1) * Real.pi * ε) =
        2 * ((Real.sqrt 2 - 1) * Real.pi ^ 2 * ε / (2400 * (k : ℝ))) * (1200 * (k : ℝ)) := by
      field_simp [hk_pos.ne']
      ring
    have h2 : 2 * ((Real.sqrt 2 - 1) * Real.pi ^ 2 * ε / (2400 * (k : ℝ))) * (1200 * (k : ℝ)) ≤
        2 * |Real.cos θ₁ - Real.cos θ₂| * (1200 * (k : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos_diff_lb (by norm_num))
        (by positivity)
    linarith
  have hlt_k : 1200 * (k : ℝ) / ((Real.sqrt 2 - 1) * Real.pi * ε) < 1000 * (k : ℝ) / ε := by
    rw [div_lt_div_iff₀ (by positivity) hε0]
    have hmul := mul_lt_mul_of_pos_right hconst (mul_pos hk_pos hε0)
    linarith
  have hk_lt_n : (k : ℝ) < ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : k < k + 3)
  have hn_lt : 1000 * (k : ℝ) / ε < 1000 * ((k + 3 : ℕ) : ℝ) / ε := by gcongr
  exact ⟨ht₀_pos, by linarith⟩

/-- **Section 3.3 (`sec:time`)**: Quantitative fast state transfer for $0 < \varepsilon < 1$ and
$k \ge 810000 / \varepsilon$, constructing $Q > 2$ with $Q \le 5\sqrt{k + 3} / \sqrt{\varepsilon}$
and transfer time $0 < t_0 < 1000(k + 3) / \varepsilon$ achieving fidelity at least
$1 - \varepsilon$ on `chainHamiltonian (k + 3) Q`. -/
theorem fast_state_transfer_of_ge {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hkε : 810000 / ε ≤ (k : ℝ)) :
    ∃ Q t₀ : ℝ,
      2 < Q ∧ Q ≤ 5 * Real.sqrt ((k + 3 : ℕ) : ℝ) / Real.sqrt ε ∧
      0 < t₀ ∧ t₀ < 1000 * ((k + 3 : ℕ) : ℝ) / ε ∧
      HasStateTransfer (k + 3) Q t₀ ε := by
  have hk_real_ge : (810000 : ℝ) < (k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hkε hε0.le
    rw [div_mul_cancel₀ _ hε0.ne'] at hmul
    nlinarith only [hmul, hε1, hkε, hε0]
  have hk : 1 ≤ k := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (k : ℝ))
  have hk6 : 6 ≤ k := by exact_mod_cast (by linarith : (6 : ℝ) ≤ (k : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkε_mul : 810000 ≤ (k : ℝ) * ε := by
    have hmul := mul_le_mul_of_nonneg_right hkε hε0.le
    rwa [div_mul_cancel₀ _ hε0.ne'] at hmul
  obtain ⟨m, hm_lo, hm_hi⟩ := exists_int_between_bounds hkε_mul
  let c : ℝ := Real.sqrt ε * Real.pi / 20
  have hc0 : 0 < c := by positivity
  have hsqrt_eps_lt : Real.sqrt ε < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hc1 : c < 1 / 2 := by
    have hprod : Real.sqrt ε * Real.pi < 4 := by
      nlinarith only [Real.pi_lt_four, Real.pi_pos, hsqrt_eps_lt, Real.sqrt_nonneg ε]
    dsimp [c]
    linarith
  have hsqrt_prod : Real.sqrt ((k : ℝ) * ε) = Real.sqrt k * Real.sqrt ε :=
    Real.sqrt_mul hk_pos.le ε
  have hm1 : (k : ℝ) + 2 * c / Real.pi * Real.sqrt k + 1 / 2 < 8 * (m : ℝ) + 1 := by
    have heq : 2 * c / Real.pi * Real.sqrt k = Real.sqrt ((k : ℝ) * ε) / 10 := by
      dsimp [c]
      rw [hsqrt_prod]
      field_simp [Real.pi_pos.ne']
      ring
    linarith
  have hm2 : 8 * (m : ℝ) + 1 < (k : ℝ) + 1 / Real.pi * Real.sqrt k - 1 / 2 := by
    have hpi9 : Real.pi < 9 := by linarith [Real.pi_lt_four]
    have hcmp1 : Real.sqrt ((k : ℝ) * ε) / 9 ≤ Real.sqrt k / 9 := by
      rw [hsqrt_prod]
      nlinarith only [hsqrt_eps_lt, Real.sqrt_nonneg k]
    have hcmp2 : Real.sqrt k / 9 < 1 / Real.pi * Real.sqrt k := by
      rw [one_div_mul_eq_div, div_lt_div_iff₀ (by norm_num) Real.pi_pos]
      exact mul_lt_mul_of_pos_left hpi9 (Real.sqrt_pos.mpr hk_pos)
    linarith
  let θ₀ : ℝ := (16 * (m : ℝ) + 2) / (4 * (k : ℝ)) * Real.pi
  let Q : ℝ := baseCharFn θ₀
  obtain ⟨θ₁, θ₂, hθ₁_lo, hθ₁_lt, hθ₂_gt, hθ₂_hi, hS_eq, hA_eq, hsep⟩ :=
    exists_char_roots hk hc0 hc1 m hm1 hm2
  have hθh₁_pi2 : Real.pi / 2 < (16 * (m : ℝ) + 1) / (4 * (k : ℝ)) * Real.pi := by
    have h2k : 2 * (k : ℝ) < 16 * (m : ℝ) + 1 := by
      have hsq_nn : 0 ≤ Real.sqrt ((k : ℝ) * ε) := Real.sqrt_nonneg _
      linarith
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith only [h2k, Real.pi_pos, hk_pos]
  have hθh₂_ub : (16 * (m : ℝ) + 3) / (4 * (k : ℝ)) * Real.pi <
      Real.pi / 2 + Real.pi * Real.sqrt ε / (18 * Real.sqrt k) := by
    have h16m : 16 * (m : ℝ) + 3 < 2 * (k : ℝ) + 2 * Real.sqrt ((k : ℝ) * ε) / 9 := by linarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have hrhs : (Real.pi / 2 + Real.pi * Real.sqrt ε / (18 * Real.sqrt k)) * (4 * (k : ℝ)) =
        2 * (k : ℝ) * Real.pi + 2 * Real.pi * Real.sqrt ((k : ℝ) * ε) / 9 := by
      rw [hsqrt_prod]
      field_simp [(Real.sqrt_pos.mpr hk_pos).ne']
      have hsq : Real.sqrt k * Real.sqrt k = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
      linear_combination -72 * Real.sqrt ε * hsq
    have hmul := mul_lt_mul_of_pos_right h16m Real.pi_pos
    linarith
  have hpi_eps_small : Real.pi * Real.sqrt ε / (18 * Real.sqrt k) < Real.pi / 4 := by
    have hsqrt_k_gt : 2 < Real.sqrt k := by rw [Real.lt_sqrt (by norm_num)]; linarith
    have h1 : Real.pi * Real.sqrt ε / (18 * Real.sqrt k) < Real.pi * 1 / 36 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [Real.pi_pos, hsqrt_eps_lt, hsqrt_k_gt]
    linarith [Real.pi_pos]
  have hθ₁_mem : θ₁ ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 4) :=
    ⟨hθh₁_pi2.trans hθ₁_lo, by linarith [hθ₁_lt, hθ₂_gt, hθ₂_hi, hθh₂_ub, hpi_eps_small]⟩
  have hθ₂_mem : θ₂ ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 4) :=
    ⟨hθ₁_mem.1.trans (hθ₁_lt.trans hθ₂_gt), by linarith [hθ₂_hi, hθh₂_ub, hpi_eps_small]⟩
  obtain ⟨hcos₁_ne, hcos₁_bd⟩ := cos_bound_near_pi_div_two hε0 hε1 hk_real_ge hθ₁_mem.1
    (by linarith [hθ₁_lt, hθ₂_gt, hθ₂_hi, hθh₂_ub])
  obtain ⟨hcos₂_ne, hcos₂_bd⟩ :=
    cos_bound_near_pi_div_two hε0 hε1 hk_real_ge hθ₂_mem.1 (hθ₂_hi.trans hθh₂_ub)
  have hk_range : (m : ℝ) * (2 * Real.pi) + Real.pi / 8 < (k : ℝ) / 2 * θ₁ ∧
      (k : ℝ) / 2 * θ₁ < (m : ℝ) * (2 * Real.pi) + 3 * Real.pi / 8 ∧
      (m : ℝ) * (2 * Real.pi) + Real.pi / 8 < (k : ℝ) / 2 * θ₂ ∧
      (k : ℝ) / 2 * θ₂ < (m : ℝ) * (2 * Real.pi) + 3 * Real.pi / 8 := by
    have hk2 : 0 < (k : ℝ) / 2 := by positivity
    have hlo_eq : (k : ℝ) / 2 * ((16 * (m : ℝ) + 1) / (4 * (k : ℝ)) * Real.pi) =
        (m : ℝ) * (2 * Real.pi) + Real.pi / 8 := by
      field_simp [hk_pos.ne']; ring
    have hhi_eq : (k : ℝ) / 2 * ((16 * (m : ℝ) + 3) / (4 * (k : ℝ)) * Real.pi) =
        (m : ℝ) * (2 * Real.pi) + 3 * Real.pi / 8 := by
      field_simp [hk_pos.ne']; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hlo_eq]; exact mul_lt_mul_of_pos_left hθ₁_lo hk2
    · rw [← hhi_eq]; exact mul_lt_mul_of_pos_left ((hθ₁_lt.trans hθ₂_gt).trans hθ₂_hi) hk2
    · rw [← hlo_eq]; exact mul_lt_mul_of_pos_left ((hθ₁_lo.trans hθ₁_lt).trans hθ₂_gt) hk2
    · rw [← hhi_eq]; exact mul_lt_mul_of_pos_left hθ₂_hi hk2
  have hkθ₁_cos : Real.sin (Real.pi / 8) ≤ |Real.cos ((k : ℝ) / 2 * θ₁)| := by
    set u₁ : ℝ := (k : ℝ) / 2 * θ₁ - (m : ℝ) * (2 * Real.pi)
    have hper := Real.cos_periodic.int_mul m u₁
    have heq : (k : ℝ) / 2 * θ₁ = u₁ + (m : ℝ) * (2 * Real.pi) := by dsimp [u₁]; ring
    rw [heq, hper]
    have hu₁_lo : 0 ≤ u₁ := by dsimp [u₁]; linarith [hk_range.1, Real.pi_pos]
    have hu₁_hi : u₁ ≤ 3 * Real.pi / 8 := by dsimp [u₁]; linarith [hk_range.2.1]
    have hanti := Real.strictAntiOn_cos.antitoneOn
      ⟨hu₁_lo, by linarith [hu₁_hi, Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      hu₁_hi
    have h38 : Real.cos (3 * Real.pi / 8) = Real.sin (Real.pi / 8) := by
      rw [show 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 by ring, Real.cos_pi_div_two_sub]
    rw [h38] at hanti
    exact hanti.trans (le_abs_self _)
  have hkθ₂_sin : Real.sin (Real.pi / 8) ≤ |Real.sin ((k : ℝ) / 2 * θ₂)| := by
    set u₂ : ℝ := (k : ℝ) / 2 * θ₂ - (m : ℝ) * (2 * Real.pi)
    have hper := Real.sin_periodic.int_mul m u₂
    have heq : (k : ℝ) / 2 * θ₂ = u₂ + (m : ℝ) * (2 * Real.pi) := by dsimp [u₂]; ring
    rw [heq, hper]
    have hu₂_lo : Real.pi / 8 ≤ u₂ := by dsimp [u₂]; linarith [hk_range.2.2.1]
    have hu₂_hi : u₂ ≤ Real.pi / 2 := by dsimp [u₂]; linarith [hk_range.2.2.2, Real.pi_pos]
    have hmono := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [hu₂_lo, Real.pi_pos], hu₂_hi⟩
      hu₂_lo
    exact hmono.trans (le_abs_self _)
  have hbd₁ : 2 * |Real.cos θ₁| ≤
      Real.sqrt ε / Real.sqrt ((k : ℝ) + 1) * |Real.cos ((k : ℝ) / 2 * θ₁)| := by
    have hfrac_nn : 0 ≤ Real.sqrt ε / Real.sqrt ((k : ℝ) + 1) := by positivity
    calc
      2 * |Real.cos θ₁| ≤ Real.pi * Real.sqrt ε / (9 * Real.sqrt k) := hcos₁_bd
      _ ≤ Real.sqrt ε / Real.sqrt ((k : ℝ) + 1) * Real.sin (Real.pi / 8) :=
          pi_div_nine_lt_sin_pi_div_eight hk6 hε0
      _ ≤ Real.sqrt ε / Real.sqrt ((k : ℝ) + 1) * |Real.cos ((k : ℝ) / 2 * θ₁)| :=
          mul_le_mul_of_nonneg_left hkθ₁_cos hfrac_nn
  have hbd₂ : 2 * |Real.cos θ₂| ≤
      Real.sqrt ε / Real.sqrt ((k : ℝ) + 1) * |Real.sin ((k : ℝ) / 2 * θ₂)| := by
    have hfrac_nn : 0 ≤ Real.sqrt ε / Real.sqrt ((k : ℝ) + 1) := by positivity
    calc
      2 * |Real.cos θ₂| ≤ Real.pi * Real.sqrt ε / (9 * Real.sqrt k) := hcos₂_bd
      _ ≤ Real.sqrt ε / Real.sqrt ((k : ℝ) + 1) * Real.sin (Real.pi / 8) :=
          pi_div_nine_lt_sin_pi_div_eight hk6 hε0
      _ ≤ Real.sqrt ε / Real.sqrt ((k : ℝ) + 1) * |Real.sin ((k : ℝ) / 2 * θ₂)| :=
          mul_le_mul_of_nonneg_left hkθ₂_sin hfrac_nn
  have htrans := transfer_of_char_roots hk Q ε θ₁ θ₂ hcos₁_ne hcos₂_ne hS_eq hA_eq hbd₁ hbd₂
  obtain ⟨hQ_gt2, hQ_ub⟩ := loop_weight_bounds hε0 hε1 hk_real_ge hm_lo hm_hi
  obtain ⟨ht₀_pos, ht₀_ub⟩ :=
    transfer_time_upper_bound hk hε0 hθ₁_mem hθ₂_mem (hθ₁_lt.trans hθ₂_gt) hsep
  exact ⟨Q, Real.pi / (2 * |Real.cos θ₁ - Real.cos θ₂|), hQ_gt2, hQ_ub, ht₀_pos, ht₀_ub, htrans⟩

private lemma fast_state_transfer_lt_one_at {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {n : ℕ}
    (hn : 810003 / ε ≤ (n : ℝ)) :
    ∃ Q t₀ : ℝ, 2 < Q ∧ Q ≤ 5 * Real.sqrt n / Real.sqrt ε ∧
      0 < t₀ ∧ t₀ < 1000 * (n : ℝ) / ε ∧ HasStateTransfer n Q t₀ ε := by
  have hn_gt : (810003 : ℝ) < (n : ℝ) := by
    have h1 : 810003 / 1 < 810003 / ε := by
      rw [div_lt_div_iff₀ zero_lt_one hε0]
      linarith
    linarith
  have hn4 : 4 ≤ n := by exact_mod_cast (by linarith : (4 : ℝ) ≤ (n : ℝ))
  set k : ℕ := n - 3
  have hk_add : k + 3 = n := Nat.sub_add_cancel (by omega)
  have hkε : 810000 / ε ≤ (k : ℝ) := by
    have hk_cast : (k : ℝ) = (n : ℝ) - 3 := by
      have : (k : ℝ) + 3 = (n : ℝ) := by exact_mod_cast hk_add
      linarith
    have h3 : (3 : ℝ) ≤ 3 / ε := by
      rw [le_div_iff₀ hε0]
      linarith
    have hsplit : (810003 : ℝ) / ε = 810000 / ε + 3 / ε := by ring
    rw [hk_cast]
    linarith
  obtain ⟨Q, t₀, hQ2, hQub, ht0, ht_ub, htr⟩ := fast_state_transfer_of_ge hε0 hε1 hkε
  rw [hk_add] at hQub ht_ub htr
  exact ⟨Q, t₀, hQ2, hQub, ht0, ht_ub, htr⟩

/-- Asymptotic fast state transfer for $0 < \varepsilon < 1$ with sharp coupling scaling
$Q = O(\sqrt{n / \varepsilon})$ and transfer time $t_0 < O(n / \varepsilon)$. -/
theorem fast_state_transfer_lt_one :
    ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ n : ℕ, C₁ / ε ≤ (n : ℝ) →
        ∃ Q t₀ : ℝ, 2 < Q ∧ Q ≤ C₂ * Real.sqrt n / Real.sqrt ε ∧
          0 < t₀ ∧ t₀ < C₃ * (n : ℝ) / ε ∧ HasStateTransfer n Q t₀ ε :=
  ⟨810003, 5, 1000, by norm_num, by norm_num, by norm_num,
    fun _ hε0 hε1 _ hn ↦ fast_state_transfer_lt_one_at hε0 hε1 hn⟩

/-- **Theorem 1.2 (`thm:main`)**: For any $\varepsilon > 0$ and nonempty spin chain of length
$n = \Omega(1 / \varepsilon)$, there exist loop weight $Q = O(\sqrt{n} / \varepsilon)$ and
time $0 < t_0 < O(n / \varepsilon)$ achieving endpoint quantum state transfer with fidelity at
least $1 - \varepsilon$. -/
theorem fast_state_transfer :
    ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 0 < n → C₁ / ε ≤ (n : ℝ) →
        ∃ Q t₀ : ℝ, 0 ≤ Q ∧ Q ≤ C₂ * Real.sqrt n / ε ∧
          0 < t₀ ∧ t₀ < C₃ * (n : ℝ) / ε ∧ HasStateTransfer n Q t₀ ε := by
  refine ⟨810003, 5, 1000, by norm_num, by norm_num, by norm_num, ?_⟩
  intro ε hε0 n hn_pos hn_bd
  by_cases hε1 : ε < 1
  · obtain ⟨Q, t₀, hQ2, hQub, ht0, ht_ub, htr⟩ :=
      fast_state_transfer_lt_one_at hε0 hε1 hn_bd
    have hsqrt_le : Real.sqrt ε ≤ 1 := by
      rw [Real.sqrt_le_one]
      exact hε1.le
    have hε_le_sqrt : ε ≤ Real.sqrt ε := by
      have := mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg ε)
      rwa [Real.mul_self_sqrt hε0.le, mul_one] at this
    have hQub' : Q ≤ 5 * Real.sqrt n / ε := by
      calc
        Q ≤ 5 * Real.sqrt n / Real.sqrt ε := hQub
        _ ≤ 5 * Real.sqrt n / ε := by gcongr
    exact ⟨Q, t₀, by linarith, hQub', ht0, ht_ub, htr⟩
  · push Not at hε1
    refine ⟨0, 1 / ε, le_rfl, by positivity, by positivity, ?_,
      hasStateTransfer_of_one_le hn_pos 0 (1 / ε) hε1⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    rw [div_lt_div_iff₀ hε0 hε0]
    nlinarith only [hn1, hε0]

/-- Concrete non-vacuity check for Theorem 3.4 (`exists_char_roots`) on a non-degenerate chain
($k = 40000$, $n = 40003$, $m = 5005$, $c = 1 / 10$): all hypothesis bundles are jointly
inhabited. -/
theorem picktheta_concrete_witness :
    let k : ℕ := 40000
    let c : ℝ := 1 / 10
    let m : ℤ := 5005
    let θ₀ : ℝ := (16 * (m : ℝ) + 2) / (4 * (k : ℝ)) * Real.pi
    let Q : ℝ := baseCharFn θ₀
    ∃ θ₁ θ₂ : ℝ,
      (16 * (m : ℝ) + 1) / (4 * (k : ℝ)) * Real.pi < θ₁ ∧ θ₁ < θ₀ ∧
      θ₀ < θ₂ ∧ θ₂ < (16 * (m : ℝ) + 3) / (4 * (k : ℝ)) * Real.pi ∧
      symCharFn k θ₁ = Q ∧ altCharFn k θ₂ = Q ∧
      (Real.sqrt 2 - 1) / (3 * (k : ℝ)) * c ^ 2 ≤ θ₂ - θ₁ := by
  have hk : 1 ≤ (40000 : ℕ) := by omega
  have hsqrt : Real.sqrt (40000 : ℕ) = 200 := by
    rw [show ((40000 : ℕ) : ℝ) = 200 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hm1 : ((40000 : ℕ) : ℝ) + 2 * (1 / 10 : ℝ) / Real.pi * Real.sqrt (40000 : ℕ) + 1 / 2 <
      8 * ((5005 : ℤ) : ℝ) + 1 := by
    rw [hsqrt]
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have hdiv : (1 : ℝ) / 5 / Real.pi * 200 < 40 / 3 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    norm_num at hdiv ⊢
    linarith
  have hm2 : 8 * ((5005 : ℤ) : ℝ) + 1 <
      ((40000 : ℕ) : ℝ) + 1 / Real.pi * Real.sqrt (40000 : ℕ) - 1 / 2 := by
    rw [hsqrt]
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hdiv : (50 : ℝ) < 1 / Real.pi * 200 := by
      rw [one_div_mul_eq_div, lt_div_iff₀ Real.pi_pos]
      linarith
    rw [one_div] at hdiv
    norm_num at hdiv ⊢
    linarith
  exact exists_char_roots hk (by norm_num) (by norm_num) 5005 hm1 hm2

/-- Concrete non-vacuity check for Theorem 1.2 (`fast_state_transfer`) on a concrete chain
with $\varepsilon = 1 / 2$ and $n = 2000000$. -/
theorem fast_state_transfer_concrete_witness :
    ∃ Q t₀ : ℝ, 0 ≤ Q ∧ 0 < t₀ ∧ HasStateTransfer 2000000 Q t₀ (1 / 2) := by
  obtain ⟨Q, t₀, hQ2, _, ht0, _, htr⟩ :=
    fast_state_transfer_of_ge (k := 1999997) (ε := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨Q, t₀, by linarith, ht0, by simpa using htr⟩

end Papers.arxiv_2601_20237
