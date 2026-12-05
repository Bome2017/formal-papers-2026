module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxu Zhong, Yong Lu, "Sufficient
   conditions for fractional $k$-factor-critical graphs with minimum degree to be
   $k$-factor-critical", arXiv:2605.27173, https://arxiv.org/abs/2605.27173. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_27173/README.md.
-/

public import Papers.arxiv_2605_27173.JoinCliqueSpectrum

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Case 3 (`k + 2 ≤ s ≤ δ - 1`) Spectral Radius Bound for Theorem 1.4

This module formalizes the Case 3 (`k + 2 ≤ s ≤ δ - 1`) spectral radius bound in Section 4 of
Zhong and Lu (`arXiv:2605.27173`):

- `adjSpectralRadius_caseThree_lt_extremalCriticalGraph` (**Case 3**, `k + 2 ≤ s ≤ δ - 1`):
  when $n \ge \max\{8\delta - 5k + 20,\, \delta(\delta - k - 1)^2 - 2\delta - 1\}$ and
  $k + 2 \le s \le \delta - 1$,
  $$\rho(K_s \vee (K_{n - s - (s - k)(\delta + 1 - s) - 3} \cup K_3
      \cup (s - k) K_{\delta + 1 - s}))
    < \rho(K_\delta \vee (K_{n - 2\delta + k - 3} \cup K_3 \cup (\delta - k) K_1)).$$

## Main declarations

- `adjSpectralRadius_caseThree_lt_extremalCriticalGraph`

## Source correspondence

Corresponds to `fractional.tex` (`arXiv:2605.27173`):
- Section 4 (`\label{th:1.4.}`, Case 3): all declarations in this module.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_27173

open SimpleGraph Matrix

/-! ### Case 3 (`k + 2 ≤ s ≤ δ - 1`): Spectral Radius Bound -/

section SpectralCase3

private lemma nat_cast_sub_int {a b : ℕ} (h : b ≤ a) :
    ((a - b : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) :=
  Nat.cast_sub h

private lemma case3_poly_bound1 {k s δ : ℤ} (hk : 1 ≤ k) (hs_lo : k + 2 ≤ s) (hs_hi : s + 1 ≤ δ)
    (hd3 : 3 ≤ δ - k - 1) :
    (s - k) * (δ + 1 - s) + 3 * δ + 6 ≤ δ * ((δ - k - 1) ^ 2) := by
  have hu : 2 ≤ s - k := by linarith
  have hv : 1 ≤ δ - s := by linarith
  have hδ5 : 5 ≤ δ := by linarith
  have huv_sq : 4 * ((s - k) * (δ - s)) ≤ (δ - k) ^ 2 := by
    nlinarith [sq_nonneg ((s - k) - (δ - s))]
  have hd_sq : (s - k) * (δ - s) + 5 ≤ (δ - k - 1) ^ 2 := by
    nlinarith [sq_nonneg (δ - k - 4)]
  have hexp : (s - k) * (δ + 1 - s) = (s - k) * (δ - s) + (s - k) := by ring
  have huv_nn : 0 ≤ (s - k) * (δ - s) := by nlinarith
  have h5uv : 5 * ((s - k) * (δ - s)) ≤ δ * ((s - k) * (δ - s)) := by nlinarith
  have h1 : δ * ((s - k) * (δ - s) + 5) ≤ δ * ((δ - k - 1) ^ 2) := by nlinarith
  linarith

private lemma case3_poly_bound2 {k s δ : ℤ} (hk : 1 ≤ k) (hs_lo : k + 2 ≤ s) (hs_hi : s + 1 ≤ δ)
    (hd3 : 3 ≤ δ - k - 1) :
    s * ((s - k) * (δ - s) + 2) + (s - k) * (δ + 1 - s) + (δ + 1 - s) + 2 * δ + 5 ≤
      δ * ((δ - k - 1) ^ 2) := by
  have hu : 2 ≤ s - k := by linarith
  have hv : 1 ≤ δ - s := by linarith
  have hδ5 : 5 ≤ δ := by linarith
  have huv_nn : 0 ≤ (s - k) * (δ - s) := mul_nonneg (by linarith) (by linarith)
  have hexp : (s - k) * (δ + 1 - s) = (s - k) * (δ - s) + (s - k) := by ring
  by_cases hv1 : δ - s = 1
  · have hu3 : 3 ≤ s - k := by linarith
    have hd_sq : (s - k) * (δ - s) + 6 ≤ (δ - k - 1) ^ 2 := by
      nlinarith [sq_nonneg (s - k - 3)]
    have h1 : δ * ((s - k) * (δ - s) + 6) ≤ δ * ((δ - k - 1) ^ 2) := by nlinarith
    have h2 : (s + 1) * ((s - k) * (δ - s)) ≤ δ * ((s - k) * (δ - s)) := by nlinarith
    linarith
  · have hv2 : 2 ≤ δ - s := by omega
    have huv_sq : 4 * ((s - k) * (δ - s)) ≤ (δ - k) ^ 2 := by
      nlinarith [sq_nonneg ((s - k) - (δ - s))]
    have hd_sq : (s - k) * (δ - s) + 5 ≤ (δ - k - 1) ^ 2 := by
      nlinarith [sq_nonneg (δ - k - 4)]
    have huv4 : 4 ≤ (s - k) * (δ - s) := by nlinarith
    have h1 : δ * ((s - k) * (δ - s) + 5) ≤ δ * ((δ - k - 1) ^ 2) := by nlinarith
    have h1' : δ * ((s - k) * (δ - s)) + 5 * δ ≤ δ * ((δ - k - 1) ^ 2) := by linarith
    have h2 : (s + 2) * ((s - k) * (δ - s)) ≤ δ * ((s - k) * (δ - s)) := by nlinarith
    have h2' : s * ((s - k) * (δ - s)) + 2 * ((s - k) * (δ - s)) ≤
        δ * ((s - k) * (δ - s)) := by linarith
    linarith

private lemma case3_poly_bound3 {k s δ n : ℤ} (hk : 1 ≤ k) (hs_lo : k + 2 ≤ s) (hs_hi : s + 1 ≤ δ)
    (hlow : s * ((s - k) * (δ - s) + 2) + 1 ≤ n - (s - k) * (δ + 1 - s) - (δ + 1 - s) - 3) :
    (3 + (s - k) * (δ + 1 - s)) * s * (s + 1) <
      (n - (s - k) * (δ + 1 - s) - 2) *
        (n - (s - k) * (δ + 1 - s) - (δ + 1 - s) - 3) := by
  have hu : 2 ≤ s - k := by linarith
  have hv : 1 ≤ δ - s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have huv_nn : 0 ≤ (s - k) * (δ - s) := mul_nonneg (by linarith) (by linarith)
  have hbase_nn : 0 ≤ s * ((s - k) * (δ - s) + 2) + 1 := by nlinarith
  have huv_ge : (s - k) * (δ + 1 - s) + 3 ≤ 2 * ((s - k) * (δ - s)) + 3 := by nlinarith
  have hsq_ge : 3 + (s - k) * (δ + 1 - s) ≤ ((s - k) * (δ - s) + 2) ^ 2 := by
    nlinarith [sq_nonneg ((s - k) * (δ - s))]
  have h1 : (3 + (s - k) * (δ + 1 - s)) * (s ^ 2) ≤
      ((s - k) * (δ - s) + 2) ^ 2 * (s ^ 2) :=
    mul_le_mul_of_nonneg_right hsq_ge (sq_nonneg s)
  have h2 : (3 + (s - k) * (δ + 1 - s)) * s < 2 * s * ((s - k) * (δ - s) + 2) := by
    nlinarith
  have hid1 : (3 + (s - k) * (δ + 1 - s)) * s * (s + 1) =
      (3 + (s - k) * (δ + 1 - s)) * (s ^ 2) + (3 + (s - k) * (δ + 1 - s)) * s := by ring
  have hid2 : (s * ((s - k) * (δ - s) + 2) + 1) ^ 2 =
      ((s - k) * (δ - s) + 2) ^ 2 * (s ^ 2) + 2 * s * ((s - k) * (δ - s) + 2) + 1 := by ring
  have hprod : (s * ((s - k) * (δ - s) + 2) + 1) ^ 2 ≤
      (n - (s - k) * (δ + 1 - s) - 2) *
        (n - (s - k) * (δ + 1 - s) - (δ + 1 - s) - 3) := by
    nlinarith
  linarith

private lemma case3_rat_split {a s m : ℝ} (hs1 : s + 1 ≠ 0) (has1 : a + s + 1 = m) :
    s + a * s / (s + 1) = m - m / (s + 1) := by
  rw [← has1]
  field_simp [hs1]
  ring

private lemma case3_n_bounds {n δ k s : ℕ} (hk : 1 ≤ k) (hs_lo : k + 2 ≤ s) (hs_hi : s + 1 ≤ δ)
    (hn_lin : 8 * δ + 20 ≤ n + 5 * k)
    (hn_quad : (δ : ℝ) * ((δ - k - 1 : ℕ) : ℝ) ^ 2 - 2 * (δ : ℝ) - 1 ≤ (n : ℝ)) :
    (s - k) * (δ + 1 - s) + (δ + 1 - s) + 3 ≤ n ∧
      (s - k) * (δ + 1 - s) + δ + 2 ≤ n - 3 ∧
      (3 + (s - k) * (δ + 1 - s)) * s * (s + 1) <
        (n - (s - k) * (δ + 1 - s) - 2) *
          (n - (s - k) * (δ + 1 - s) - (δ + 1 - s) - 3) := by
  have hn_nat : δ * ((δ - k - 1) ^ 2) ≤ n + 2 * δ + 1 := by
    have hcast : ((δ * ((δ - k - 1) ^ 2) : ℕ) : ℝ) ≤ ((n + 2 * δ + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hcast
  by_cases hd2 : δ - k - 1 = 2
  · have hs_eq : s = k + 2 := by omega
    have hδ_eq : δ = k + 3 := by omega
    subst hs_eq hδ_eq
    have h1 : k + 2 - k = 2 := by omega
    have h2 : k + 3 + 1 - (k + 2) = 2 := by omega
    rw [h1, h2]
    refine ⟨by omega, by omega, ?_⟩
    have hn_ge : 3 * k + 44 ≤ n := by omega
    have hcast : (((3 + 2 * 2) * (k + 2) * (k + 2 + 1) : ℕ) : ℤ) <
        (((n - 2 * 2 - 2) * (n - 2 * 2 - 2 - 3) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        nat_cast_sub_int (by omega : 2 ≤ n - 2 * 2),
        nat_cast_sub_int (by omega : 3 ≤ n - 2 * 2 - 2),
        nat_cast_sub_int (by omega : 2 ≤ n - 2 * 2),
        nat_cast_sub_int (by omega : 2 * 2 ≤ n)]
      push_cast
      have hk1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
      have hn1 : 3 * (k : ℤ) + 44 ≤ (n : ℤ) := by exact_mod_cast hn_ge
      nlinarith
    exact_mod_cast hcast
  · have hd3_nat : 3 ≤ δ - k - 1 := by omega
    have hk_z : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    have hs_lo_z : (k : ℤ) + 2 ≤ (s : ℤ) := by exact_mod_cast hs_lo
    have hs_hi_z : (s : ℤ) + 1 ≤ (δ : ℤ) := by exact_mod_cast hs_hi
    have hd3_z : (3 : ℤ) ≤ (δ : ℤ) - (k : ℤ) - 1 := by
      have : (3 : ℤ) + (k : ℤ) + 1 ≤ (δ : ℤ) := by exact_mod_cast (by omega : 3 + k + 1 ≤ δ)
      linarith
    have hquad1 : (s - k) * (δ + 1 - s) + 3 * δ + 6 ≤ δ * ((δ - k - 1) ^ 2) := by
      have hcast : (((s - k) * (δ + 1 - s) + 3 * δ + 6 : ℕ) : ℤ) ≤
          ((δ * ((δ - k - 1) ^ 2) : ℕ) : ℤ) := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
          nat_cast_sub_int (by omega : k ≤ s),
          nat_cast_sub_int (by omega : s ≤ δ + 1),
          nat_cast_sub_int (by omega : 1 ≤ δ - k),
          nat_cast_sub_int (by omega : k ≤ δ)]
        exact case3_poly_bound1 hk_z hs_lo_z hs_hi_z hd3_z
      exact_mod_cast hcast
    have hquad2 :
        s * ((s - k) * (δ - s) + 2) + (s - k) * (δ + 1 - s) + (δ + 1 - s) + 2 * δ + 5 ≤
          δ * ((δ - k - 1) ^ 2) := by
      have hcast :
          ((s * ((s - k) * (δ - s) + 2) + (s - k) * (δ + 1 - s) +
              (δ + 1 - s) + 2 * δ + 5 : ℕ) : ℤ) ≤
            ((δ * ((δ - k - 1) ^ 2) : ℕ) : ℤ) := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
          nat_cast_sub_int (by omega : k ≤ s),
          nat_cast_sub_int (by omega : s ≤ δ + 1),
          nat_cast_sub_int (by omega : s ≤ δ),
          nat_cast_sub_int (by omega : 1 ≤ δ - k),
          nat_cast_sub_int (by omega : k ≤ δ)]
        exact case3_poly_bound2 hk_z hs_lo_z hs_hi_z hd3_z
      exact_mod_cast hcast
    have hb1 : (s - k) * (δ + 1 - s) + (δ + 1 - s) + 3 ≤ n := by omega
    have hb2 : (s - k) * (δ + 1 - s) + δ + 2 ≤ n - 3 := by omega
    have hb3_cast :
        (((3 + (s - k) * (δ + 1 - s)) * s * (s + 1) : ℕ) : ℤ) <
          (((n - (s - k) * (δ + 1 - s) - 2) *
            (n - (s - k) * (δ + 1 - s) - (δ + 1 - s) - 3) : ℕ) : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        nat_cast_sub_int (by omega : 2 ≤ n - (s - k) * (δ + 1 - s)),
        nat_cast_sub_int (by omega : 3 ≤ n - (s - k) * (δ + 1 - s) - (δ + 1 - s)),
        nat_cast_sub_int (by omega : δ + 1 - s ≤ n - (s - k) * (δ + 1 - s)),
        nat_cast_sub_int (by omega : (s - k) * (δ + 1 - s) ≤ n),
        nat_cast_sub_int (by omega : k ≤ s),
        nat_cast_sub_int (by omega : s ≤ δ + 1)]
      have hlow : (s : ℤ) * (((s : ℤ) - (k : ℤ)) * ((δ : ℤ) - (s : ℤ)) + 2) + 1 ≤
          (n : ℤ) - ((s : ℤ) - (k : ℤ)) * ((δ : ℤ) + 1 - (s : ℤ)) -
            ((δ : ℤ) + 1 - (s : ℤ)) - 3 := by
        have hcast2 :
            ((s * ((s - k) * (δ - s) + 2) + (s - k) * (δ + 1 - s) +
                (δ + 1 - s) + 2 * δ + 5 : ℕ) : ℤ) ≤
              ((n + 2 * δ + 1 : ℕ) : ℤ) := by
          exact_mod_cast (hquad2.trans hn_nat)
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
          nat_cast_sub_int (by omega : k ≤ s),
          nat_cast_sub_int (by omega : s ≤ δ),
          nat_cast_sub_int (by omega : s ≤ δ + 1)] at hcast2
        linarith
      exact case3_poly_bound3 hk_z hs_lo_z hs_hi_z hlow
    exact ⟨hb1, hb2, by exact_mod_cast hb3_cast⟩

private lemma case3_index_le {n δ k s : ℕ} (hs_lo : k + 2 ≤ s) (hs_hi : s + 1 ≤ δ)
    (hprod : (s - k) * (δ + 1 - s) + 3 ≤ n) (hδ4 : δ + 4 ≤ n + k) :
    n - (s - k) * (δ + 1 - s) - 3 ≤ n + k - δ - 4 := by
  have hcast : ((n - (s - k) * (δ + 1 - s) - 3 : ℕ) : ℤ) ≤ ((n + k - δ - 4 : ℕ) : ℤ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      nat_cast_sub_int (by omega : 3 ≤ n - (s - k) * (δ + 1 - s)),
      nat_cast_sub_int (by omega : (s - k) * (δ + 1 - s) ≤ n),
      nat_cast_sub_int (by omega : 4 ≤ n + k - δ),
      nat_cast_sub_int (by omega : δ ≤ n + k),
      nat_cast_sub_int (by omega : k ≤ s),
      nat_cast_sub_int (by omega : s ≤ δ + 1)]
    have hu : (2 : ℤ) ≤ (s : ℤ) - (k : ℤ) := by
      have : (2 : ℤ) + (k : ℤ) ≤ (s : ℤ) := by exact_mod_cast (by omega : 2 + k ≤ s)
      linarith
    have hv : (1 : ℤ) ≤ (δ : ℤ) - (s : ℤ) := by
      have : (1 : ℤ) + (s : ℤ) ≤ (δ : ℤ) := by exact_mod_cast (by omega : 1 + s ≤ δ)
      linarith
    have huv : 2 * ((δ : ℤ) - (s : ℤ)) ≤ ((s : ℤ) - (k : ℤ)) * ((δ : ℤ) - (s : ℤ)) := by nlinarith
    have hexp : ((s : ℤ) - (k : ℤ)) * ((δ : ℤ) + 1 - (s : ℤ)) =
        ((s : ℤ) - (k : ℤ)) * ((δ : ℤ) - (s : ℤ)) + ((s : ℤ) - (k : ℤ)) := by ring
    linarith
  exact_mod_cast hcast

private lemma case3_ring_id (s a t p d y : ℝ) :
    (s - 1) * y + y + a * (s * y / (s + 1)) + 3 * (s * y / d) + t * p * (s * y / d) =
      (s + a * s / (s + 1) + (3 + t * p) * s / d) * y := by
  ring

/-- **Theorem 1.4 Case 3 (`k + 2 ≤ s ≤ δ - 1`, Section 4)**: when
`n ≥ max{8 * δ - 5 * k + 20, δ * (δ - k - 1)^2 - 2 * δ - 1}` and `k + 2 ≤ s ≤ δ - 1`,
`ρ(K_s ∨ (K_{n - s - (s - k)(δ + 1 - s) - 3} ∪ K_3 ∪ (s - k)K_{δ + 1 - s})) < ρ(G_δ)`. -/
theorem adjSpectralRadius_caseThree_lt_extremalCriticalGraph
    {n δ k s : ℕ} (hk : 1 ≤ k) (hs_lo : k + 2 ≤ s) (hs_hi : s + 1 ≤ δ)
    (hn_lin : 8 * δ + 20 ≤ n + 5 * k)
    (hn_quad : (δ : ℝ) * ((δ - k - 1 : ℕ) : ℝ) ^ 2 - 2 * (δ : ℝ) - 1 ≤ (n : ℝ)) :
    (joinCliqueWithTriangle s (n - s - (s - k) * (δ + 1 - s) - 3)
        (s - k) (δ + 1 - s)).adjSpectralRadius <
      (extremalCriticalGraph n δ k).adjSpectralRadius := by
  obtain ⟨hprod_bound, hδ2_bound, hquad_prod⟩ := case3_n_bounds hk hs_lo hs_hi hn_lin hn_quad
  have hprod3 : (s - k) * (δ + 1 - s) + 3 ≤ n := by omega
  have hδ4 : δ + 4 ≤ n + k := by omega
  have hkδ : k + 1 ≤ δ := by omega
  have h2δ4 : 2 * δ + 4 ≤ n + k := by omega
  obtain ⟨a, ha_def⟩ : ∃ a, a = n - s - (s - k) * (δ + 1 - s) - 3 := ⟨_, rfl⟩
  obtain ⟨t, ht_def⟩ : ∃ t, t = s - k := ⟨_, rfl⟩
  obtain ⟨p, hp_def⟩ : ∃ p, p = δ + 1 - s := ⟨_, rfl⟩
  have htp : t * p = (s - k) * (δ + 1 - s) := by rw [ht_def, hp_def]
  rw [← ha_def, ← ht_def, ← hp_def]
  set ns : Fin (t + 2) → ℕ := triangleProfile a t p with hns_def
  let G := joinCliqueUnion s ns
  change G.adjSpectralRadius < (extremalCriticalGraph n δ k).adjSpectralRadius
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ, ρ = G.adjSpectralRadius := ⟨_, rfl⟩
  obtain ⟨y, hy_def⟩ : ∃ y, y = perronLeftVal s ns := ⟨_, rfl⟩
  obtain ⟨x0, hx0_def⟩ : ∃ x0, x0 = perronRightVal s ns 0 := ⟨_, rfl⟩
  obtain ⟨x1, hx1_def⟩ : ∃ x1, x1 = perronRightVal s ns 1 := ⟨_, rfl⟩
  have ha3 : 3 ≤ a := by omega
  have ht2 : 2 ≤ t := by omega
  have hp2 : 2 ≤ p := by omega
  have hns0_nat : ns 0 = a := by rw [hns_def]; exact triangleProfile_zero a t p
  have hns1_nat : ns 1 = 3 := by rw [hns_def]; exact triangleProfile_one a t p
  have hnsj_nat : ∀ j : Fin t, ns j.succ.succ = p := fun j ↦ by
    rw [hns_def]; exact triangleProfile_succ_succ a t p j
  have hρ_lt : ρ < (n - t * p - 3 : ℕ) := by
    by_contra hge
    push Not at hge
    have hρ_ge : ((n - t * p - 3 : ℕ) : ℝ) ≤ ρ := hge
    have hsum : 1 ≤ ∑ i : Fin (t + 2), ns i := by
      rw [hns_def, sum_triangleProfile]; omega
    have hy_pos : 0 < y := hy_def ▸ perronLeftVal_pos (by omega) hsum
    have heq_l : ρ * y = ((s : ℝ) - 1) * y +
        ∑ i : Fin (t + 2), (ns i : ℝ) * perronRightVal s ns i := by
      rw [hρ_def, hy_def]
      exact perron_joinCliqueUnion_eq_left (by omega : 1 ≤ s) hsum
    have heq_0 : ρ * x0 = (s : ℝ) * y + ((ns 0 : ℝ) - 1) * x0 := by
      rw [hρ_def, hy_def, hx0_def]
      exact perron_joinCliqueUnion_eq_right (s := s) (ns := ns) (by omega) (i := 0) (by omega)
    have heq_1 : ρ * x1 = (s : ℝ) * y + ((ns 1 : ℝ) - 1) * x1 := by
      rw [hρ_def, hy_def, hx1_def]
      exact perron_joinCliqueUnion_eq_right (s := s) (ns := ns) (by omega) (i := 1) (by omega)
    obtain ⟨D, hD_def⟩ : ∃ D : ℝ, D = ((n - t * p - p - 3 : ℕ) : ℝ) := ⟨_, rfl⟩
    have hρ_a1_ge : (s : ℝ) + 1 ≤ ρ - ((a : ℝ) - 1) := by
      have ha_eq : (a : ℝ) - 1 = ((n - t * p - 3 : ℕ) : ℝ) - (s : ℝ) - 1 := by
        have ha_nat : a + s = n - t * p - 3 := by omega
        have hcast := congrArg (Nat.cast : ℕ → ℝ) ha_nat
        push_cast at hcast
        linarith
      linarith
    have hρ_p1_ge : D ≤ ρ - ((p : ℝ) - 1) := by
      have hp_eq : (p : ℝ) = ((n - t * p - 3 : ℕ) : ℝ) - D := by
        rw [hD_def]
        have hp_nat : (n - t * p - p - 3) + p = n - t * p - 3 := by omega
        have hcast := congrArg (Nat.cast : ℕ → ℝ) hp_nat
        push_cast at hcast
        linarith
      linarith
    have hρ_2_ge : D ≤ ρ - 2 := by
      have h2_le : D + 2 ≤ ((n - t * p - 3 : ℕ) : ℝ) := by
        rw [hD_def]
        exact_mod_cast (by omega : (n - t * p - p - 3) + 2 ≤ n - t * p - 3)
      linarith
    have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    have hden_pos : (0 : ℝ) < D := by
      rw [hD_def]
      have : (1 : ℝ) ≤ ((n - t * p - p - 3 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ n - t * p - p - 3)
      linarith
    have hx0_lt : x0 ≤ (s : ℝ) * y / ((s : ℝ) + 1) := by
      have hns0 : (ns 0 : ℝ) = (a : ℝ) := by exact_mod_cast hns0_nat
      rw [hns0] at heq_0
      have hx0_pos : 0 < x0 := hx0_def ▸ perronRightVal_pos (by omega) (by omega)
      rw [le_div_iff₀ hs1_pos]
      have h1 : x0 * ((s : ℝ) + 1) ≤ x0 * (ρ - ((a : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hρ_a1_ge hx0_pos.le
      linarith
    have hx1_lt : x1 ≤ (s : ℝ) * y / D := by
      have hns1 : (ns 1 : ℝ) = 3 := by exact_mod_cast hns1_nat
      rw [hns1] at heq_1
      have hx1_pos : 0 < x1 := hx1_def ▸ perronRightVal_pos (by omega) (by omega)
      rw [le_div_iff₀ hden_pos]
      have h1 : x1 * D ≤ x1 * (ρ - 2) := mul_le_mul_of_nonneg_left hρ_2_ge hx1_pos.le
      linarith
    have hxj_lt : ∀ j : Fin t, perronRightVal s ns j.succ.succ ≤ (s : ℝ) * y / D := by
      intro j
      have heq_j' : ρ * perronRightVal s ns j.succ.succ =
          (s : ℝ) * y + ((ns j.succ.succ : ℝ) - 1) * perronRightVal s ns j.succ.succ := by
        rw [hρ_def, hy_def]
        exact perron_joinCliqueUnion_eq_right (s := s) (ns := ns) (by omega)
          (i := j.succ.succ) (by rw [hnsj_nat]; omega)
      have hnsj : (ns j.succ.succ : ℝ) = (p : ℝ) := by exact_mod_cast hnsj_nat j
      rw [hnsj] at heq_j'
      have hxj_pos : 0 < perronRightVal s ns j.succ.succ :=
        perronRightVal_pos (by omega) (by rw [hnsj_nat]; omega)
      rw [le_div_iff₀ hden_pos]
      have h1 : perronRightVal s ns j.succ.succ * D ≤
          perronRightVal s ns j.succ.succ * (ρ - ((p : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hρ_p1_ge hxj_pos.le
      linarith
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, ← hx0_def, ← hx1_def] at heq_l
    have hns0 : (ns 0 : ℝ) = (a : ℝ) := by exact_mod_cast hns0_nat
    have hns1 : (ns 1 : ℝ) = 3 := by exact_mod_cast hns1_nat
    have hnsj : ∀ j : Fin t, (ns j.succ.succ : ℝ) = (p : ℝ) := fun j ↦ by
      exact_mod_cast hnsj_nat j
    simp_rw [hns0, hns1, hnsj] at heq_l
    have htail_sum : ∑ j : Fin t, (p : ℝ) * perronRightVal s ns j.succ.succ ≤
        (t : ℝ) * (p : ℝ) * ((s : ℝ) * y / D) := by
      calc ∑ j : Fin t, (p : ℝ) * perronRightVal s ns j.succ.succ
          ≤ ∑ _ : Fin t, (p : ℝ) * ((s : ℝ) * y / D) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hxj_lt j) (Nat.cast_nonneg p)
        _ = (t : ℝ) * (p : ℝ) * ((s : ℝ) * y / D) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    have hρ_ub : (ρ + 1) * y ≤
        ((s : ℝ) + (a : ℝ) * (s : ℝ) / ((s : ℝ) + 1) +
          (3 + (t : ℝ) * (p : ℝ)) * (s : ℝ) / D) * y := by
      have ha_pos : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have h1 : (a : ℝ) * x0 ≤ (a : ℝ) * ((s : ℝ) * y / ((s : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hx0_lt ha_pos
      have h2 : 3 * x1 ≤ 3 * ((s : ℝ) * y / D) := by linarith
      calc
        (ρ + 1) * y
          = ((s : ℝ) - 1) * y + y + (a : ℝ) * x0 + 3 * x1 +
              ∑ j : Fin t, (p : ℝ) * perronRightVal s ns j.succ.succ := by linarith
        _ ≤ ((s : ℝ) - 1) * y + y + (a : ℝ) * ((s : ℝ) * y / ((s : ℝ) + 1)) +
              3 * ((s : ℝ) * y / D) + (t : ℝ) * (p : ℝ) * ((s : ℝ) * y / D) := by linarith
        _ = ((s : ℝ) + (a : ℝ) * (s : ℝ) / ((s : ℝ) + 1) +
              (3 + (t : ℝ) * (p : ℝ)) * (s : ℝ) / D) * y :=
            case3_ring_id (s : ℝ) (a : ℝ) (t : ℝ) (p : ℝ) D y
    have hρ_ub' : ρ + 1 ≤ (s : ℝ) + (a : ℝ) * (s : ℝ) / ((s : ℝ) + 1) +
        (3 + (t : ℝ) * (p : ℝ)) * (s : ℝ) / D :=
      le_of_mul_le_mul_right hρ_ub hy_pos
    have hquad_rhs : (s : ℝ) + (a : ℝ) * (s : ℝ) / ((s : ℝ) + 1) +
        (3 + (t : ℝ) * (p : ℝ)) * (s : ℝ) / D <
        ((n - t * p - 3 : ℕ) : ℝ) + 1 := by
      have hcast_prod :
          ((3 + (t : ℝ) * (p : ℝ)) * (s : ℝ) * ((s : ℝ) + 1)) <
            ((n - t * p - 2 : ℕ) : ℝ) * D := by
        rw [hD_def]
        have hnat : (3 + t * p) * s * (s + 1) <
            (n - t * p - 2) * (n - t * p - p - 3) := by
          rw [htp, hp_def]
          exact hquad_prod
        exact_mod_cast hnat
      have has1_eq : (a : ℝ) + (s : ℝ) + 1 = ((n - t * p - 2 : ℕ) : ℝ) := by
        have hnat : a + s + 1 = n - t * p - 2 := by omega
        exact_mod_cast hnat
      have hnrhs_eq : ((n - t * p - 3 : ℕ) : ℝ) + 1 = ((n - t * p - 2 : ℕ) : ℝ) := by
        have hnat : (n - t * p - 3) + 1 = n - t * p - 2 := by omega
        exact_mod_cast hnat
      have hs_split : (s : ℝ) + (a : ℝ) * (s : ℝ) / ((s : ℝ) + 1) =
          ((n - t * p - 2 : ℕ) : ℝ) - ((n - t * p - 2 : ℕ) : ℝ) / ((s : ℝ) + 1) :=
        case3_rat_split (ne_of_gt hs1_pos) has1_eq
      have hterm_lt : (3 + (t : ℝ) * (p : ℝ)) * (s : ℝ) / D <
          ((n - t * p - 2 : ℕ) : ℝ) / ((s : ℝ) + 1) :=
        (div_lt_div_iff₀ hden_pos hs1_pos).mpr hcast_prod
      calc (s : ℝ) + (a : ℝ) * (s : ℝ) / ((s : ℝ) + 1) +
              (3 + (t : ℝ) * (p : ℝ)) * (s : ℝ) / D
          < (((n - t * p - 2 : ℕ) : ℝ) - ((n - t * p - 2 : ℕ) : ℝ) / ((s : ℝ) + 1)) +
              ((n - t * p - 2 : ℕ) : ℝ) / ((s : ℝ) + 1) :=
            add_lt_add_of_le_of_lt (le_of_eq hs_split) hterm_lt
        _ = ((n - t * p - 3 : ℕ) : ℝ) + 1 := by rw [sub_add_cancel, hnrhs_eq]
    exact not_lt_of_ge hge (lt_of_add_lt_add_right (lt_of_le_of_lt hρ_ub' hquad_rhs))
  have hle_sub : ((n - t * p - 3 : ℕ) : ℝ) ≤ ((n + k - δ - 4 : ℕ) : ℝ) := by
    have hnat : n - t * p - 3 ≤ n + k - δ - 4 := by
      rw [htp]
      exact case3_index_le hs_lo hs_hi hprod3 hδ4
    exact_mod_cast hnat
  have hGδ_gt := sub_lt_adjSpectralRadius_extremalCriticalGraph hkδ h2δ4
  rw [← hρ_def]
  linarith

end SpectralCase3

end Papers.arxiv_2605_27173
