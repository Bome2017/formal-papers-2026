module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Arne Decadt, Yanni Dong, Tao
   Hu, Quanyu Tang, "On the maximum product of distances of diameter $2$ point sets",
   arXiv:2603.07088, https://arxiv.org/abs/2603.07088. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07088.SixMultPolygon
public import Papers.arxiv_2603_07088.SixMultDiameter
public import Papers.arxiv_2603_07088.SixMultRegimes

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Block Factorization of $\Delta(Y)/\Delta(X)$ for the $6k$-Gon

This module defines the Regime 1--3 products and the junction boundary product
`sixMultRegime2BdyProd` for the $6k$-gon construction from Section 4
of `arXiv:2603.07088`, proves positivity of all regime factors and products, computes the
closed-form boundary factors, and establishes the exact block factorization
$\Delta(Y)/\Delta(X) = (\mathrm{Regime}_1 \cdot (\mathrm{Regime}_2 / \mathrm{Bdy}_2) \cdot
\mathrm{Regime}_3)^3$.

## Main declarations

- `Papers.arxiv_2603_07088.sixMultRegime1Prod`,
  `Papers.arxiv_2603_07088.sixMultRegime2Prod`,
  `Papers.arxiv_2603_07088.sixMultRegime3Prod`,
  `Papers.arxiv_2603_07088.sixMultRegime2BdyProd`: regime and boundary ratio products
- `Papers.arxiv_2603_07088.sixMultRegime2BdyProd_factor_eq`,
  `Papers.arxiv_2603_07088.sixMultRegime2BdyProd_pos`: exact boundary factor formula and
  positivity
- `Papers.arxiv_2603_07088.sixMultRegime1Prod_pos`,
  `Papers.arxiv_2603_07088.sixMultRegime2Prod_pos`,
  `Papers.arxiv_2603_07088.sixMultRegime3Prod_pos`: positivity of the regime products
- `Papers.arxiv_2603_07088.discProd_sixMult_Y_div_X`: block factorization of
  $\Delta(Y)/\Delta(X)$

## Source correspondence

- `paper.tex`, `arXiv:2603.07088`:
  - Section 4: $2k$-rotational symmetry and block decomposition of
    $\Delta(Y)/\Delta(X)$ into Regimes 1--3 (`lem:2ndregime`, `lem:3rdregime`, `lem:4thregime`)

## Formalization Notes

None.
-/

public section

open Filter Set Finset Complex Real
open scoped Topology BigOperators

namespace Papers.arxiv_2603_07088

/-! ### Block Factorization of `discProd (sixMultY k) / discProd (sixMultX k)` -/

/-- Regime 1 product over $1 \le i, j \le k$ (`lem:2ndregime`). -/
noncomputable def sixMultRegime1Prod (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc 1 k,
    (‖sixMultYNat k (k - i) - sixMultYNat k (k + j)‖ ^ 2 *
        ‖sixMultYNat k (2 * k - i) - sixMultYNat k (2 * k + j)‖ ^ 2) /
      (‖sixMultXNat k (k - i) - sixMultXNat k (k + j)‖ ^ 2 *
        ‖sixMultXNat k (2 * k - i) - sixMultXNat k (2 * k + j)‖ ^ 2)

/-- Definitional unfolding of `sixMultRegime1Prod`. -/
theorem sixMultRegime1Prod_def (k : ℕ) :
    sixMultRegime1Prod k =
      ∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc 1 k,
        (‖sixMultYNat k (k - i) - sixMultYNat k (k + j)‖ ^ 2 *
            ‖sixMultYNat k (2 * k - i) - sixMultYNat k (2 * k + j)‖ ^ 2) /
          (‖sixMultXNat k (k - i) - sixMultXNat k (k + j)‖ ^ 2 *
            ‖sixMultXNat k (2 * k - i) - sixMultXNat k (2 * k + j)‖ ^ 2) := by rfl

/-- Regime 2 product over $1 \le i, j \le k$ (`lem:3rdregime`). -/
noncomputable def sixMultRegime2Prod (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc 1 k,
    (‖sixMultYNat k (k - i) - sixMultYNat k (2 * k + j)‖ ^ 2 *
        ‖sixMultYNat k (2 * k - i) - sixMultYNat k (3 * k + j)‖ ^ 2) /
      (‖sixMultXNat k (k - i) - sixMultXNat k (2 * k + j)‖ ^ 2 *
        ‖sixMultXNat k (2 * k - i) - sixMultXNat k (3 * k + j)‖ ^ 2)

/-- Definitional unfolding of `sixMultRegime2Prod`. -/
theorem sixMultRegime2Prod_def (k : ℕ) :
    sixMultRegime2Prod k =
      ∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc 1 k,
        (‖sixMultYNat k (k - i) - sixMultYNat k (2 * k + j)‖ ^ 2 *
            ‖sixMultYNat k (2 * k - i) - sixMultYNat k (3 * k + j)‖ ^ 2) /
          (‖sixMultXNat k (k - i) - sixMultXNat k (2 * k + j)‖ ^ 2 *
            ‖sixMultXNat k (2 * k - i) - sixMultXNat k (3 * k + j)‖ ^ 2) := by rfl

/-- Regime 3 product of squared-norm ratios over $1 \le i, j \le k$. -/
noncomputable def sixMultRegime3Prod (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc 1 k,
    ‖sixMultYNat k (k - i) - sixMultYNat k (4 * k - j)‖ ^ 2 /
      ‖sixMultXNat k (k - i) - sixMultXNat k (4 * k - j)‖ ^ 2

/-- Definitional unfolding of `sixMultRegime3Prod`. -/
theorem sixMultRegime3Prod_def (k : ℕ) :
    sixMultRegime3Prod k =
      ∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc 1 k,
        ‖sixMultYNat k (k - i) - sixMultYNat k (4 * k - j)‖ ^ 2 /
          ‖sixMultXNat k (k - i) - sixMultXNat k (4 * k - j)‖ ^ 2 := by rfl

/-- Squaring `sixMultRegime3Prod k` recovers the fourth-power product in `lem:4thregime`. -/
theorem sixMultRegime3Prod_sq (k : ℕ) :
    sixMultRegime3Prod k ^ 2 =
      ∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc 1 k,
        ‖sixMultYNat k (k - i) - sixMultYNat k (4 * k - j)‖ ^ 4 /
          ‖sixMultXNat k (k - i) - sixMultXNat k (4 * k - j)‖ ^ 4 := by
  rw [sixMultRegime3Prod_def, sq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ by ring

/-- Junction boundary overlap product at $j = k$ separating Regime 2 from the block products. -/
noncomputable def sixMultRegime2BdyProd (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 k,
    (‖sixMultYNat k (k - i) - sixMultYNat k (3 * k)‖ ^ 2 *
        ‖sixMultYNat k (2 * k - i) - sixMultYNat k (4 * k)‖ ^ 2) /
      (‖sixMultXNat k (k - i) - sixMultXNat k (3 * k)‖ ^ 2 *
        ‖sixMultXNat k (2 * k - i) - sixMultXNat k (4 * k)‖ ^ 2)

/-- Definitional unfolding of `sixMultRegime2BdyProd`. -/
theorem sixMultRegime2BdyProd_def (k : ℕ) :
    sixMultRegime2BdyProd k =
      ∏ i ∈ Finset.Icc 1 k,
        (‖sixMultYNat k (k - i) - sixMultYNat k (3 * k)‖ ^ 2 *
            ‖sixMultYNat k (2 * k - i) - sixMultYNat k (4 * k)‖ ^ 2) /
          (‖sixMultXNat k (k - i) - sixMultXNat k (3 * k)‖ ^ 2 *
            ‖sixMultXNat k (2 * k - i) - sixMultXNat k (4 * k)‖ ^ 2) := by rfl

theorem norm_sq_sixMultXNat_pos {k r s : ℕ} (hr : r < 6 * k) (hs : s < 6 * k) (hrs : r ≠ s) :
    0 < ‖sixMultXNat k r - sixMultXNat k s‖ ^ 2 := by
  have hne : sixMultXNat k r - sixMultXNat k s ≠ 0 := by
    rw [sub_ne_zero, ← sixMultX_def k ⟨r, hr⟩, ← sixMultX_def k ⟨s, hs⟩]
    exact (sixMultX_injective k).ne (fun h ↦ hrs (congr_arg Fin.val h))
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

theorem norm_sq_sixMultX_pos {k : ℕ} {r s : Fin (6 * k)} (hrs : r ≠ s) :
    0 < ‖sixMultX k r - sixMultX k s‖ ^ 2 := by
  rw [sixMultX_def, sixMultX_def]
  exact norm_sq_sixMultXNat_pos r.isLt s.isLt (fun h ↦ hrs (Fin.ext h))

private lemma shift2k_2k_4k {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) (f : Fin (6 * k) → ℂ)
    (hf : ∀ r s : Fin (6 * k),
      ‖f ⟨(r.val + 2 * k) % (6 * k), Nat.mod_lt _ (by have := r.isLt; omega)⟩ -
        f ⟨(s.val + 2 * k) % (6 * k), Nat.mod_lt _ (by have := s.isLt; omega)⟩‖ =
        ‖f r - f s‖) :
    ‖f ⟨2 * k - i, by omega⟩ - f ⟨4 * k, by omega⟩‖ =
      ‖f ⟨k - k, by omega⟩ - f ⟨4 * k - i, by omega⟩‖ := by
  have h := hf ⟨2 * k - i, by omega⟩ ⟨4 * k, by omega⟩
  have h1 : (⟨(2 * k - i + 2 * k) % (6 * k), Nat.mod_lt _ (by omega)⟩ : Fin (6 * k)) =
      ⟨4 * k - i, by omega⟩ := Fin.ext (by
    dsimp only; rw [Nat.mod_eq_of_lt (by omega : 2 * k - i + 2 * k < 6 * k)]; omega)
  have h2 : (⟨(4 * k + 2 * k) % (6 * k), Nat.mod_lt _ (by omega)⟩ : Fin (6 * k)) =
      ⟨k - k, by omega⟩ := Fin.ext (by
    dsimp only; rw [show 4 * k + 2 * k = 6 * k by ring, Nat.mod_self, Nat.sub_self])
  dsimp only at h; rw [h1, h2, norm_sub_rev] at h; exact h.symm

theorem sixMultRegime2BdyProd_factor_eq {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) :
    (‖sixMultYNat k (k - i) - sixMultYNat k (3 * k)‖ ^ 2 *
        ‖sixMultYNat k (2 * k - i) - sixMultYNat k (4 * k)‖ ^ 2) /
      (‖sixMultXNat k (k - i) - sixMultXNat k (3 * k)‖ ^ 2 *
        ‖sixMultXNat k (2 * k - i) - sixMultXNat k (4 * k)‖ ^ 2) =
      (1 - Real.sin (sixMultDelta k / 2) ^ 2 /
        Real.cos ((i : ℝ) * sixMultDelta k - Real.pi / 6) ^ 2) ^ 2 := by
  set δ := sixMultDelta k; set u := (i : ℝ) * δ - Real.pi / 6
  have hkδ := k_mul_sixMultDelta hk; have hδpos := sixMultDelta_pos hk
  have hidk : (i : ℝ) * δ ≤ Real.pi / 6 := hkδ ▸ mul_le_mul_of_nonneg_right
    (by exact_mod_cast hi) hδpos.le
  have hu_cos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo (by
    have h0 : 0 ≤ (i : ℝ) * δ := by positivity
    dsimp [u]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  have hy1 : ‖sixMultYNat k (k - i) - sixMultYNat k (3 * k)‖ ^ 2 = Real.cos (u - δ / 2) ^ 2 := by
    rw [show 3 * k = 4 * k - k by omega, norm_sq_sixMultYNat_regime3 hk hi (le_refl k), hkδ]
  have hy2 : ‖sixMultYNat k (2 * k - i) - sixMultYNat k (4 * k)‖ ^ 2 =
      Real.cos (u + δ / 2) ^ 2 := by
    rw [← sixMultY_def k ⟨2 * k - i, by omega⟩, ← sixMultY_def k ⟨4 * k, by omega⟩,
      shift2k_2k_4k hk hi _ (norm_sixMultY_shift2k k), sixMultY_def, sixMultY_def,
      norm_sq_sixMultYNat_regime3 hk (le_refl k) hi, hkδ,
      show Real.pi / 6 - (i : ℝ) * δ - δ / 2 = -(u + δ / 2) by dsimp [u]; ring, Real.cos_neg]
  have hx1 : ‖sixMultXNat k (k - i) - sixMultXNat k (3 * k)‖ ^ 2 = Real.cos u ^ 2 := by
    rw [show 3 * k = 4 * k - k by omega, norm_sq_sixMultXNat_opp hk hi (le_refl k), hkδ]
  have hx2 : ‖sixMultXNat k (2 * k - i) - sixMultXNat k (4 * k)‖ ^ 2 = Real.cos u ^ 2 := by
    rw [← sixMultX_def k ⟨2 * k - i, by omega⟩, ← sixMultX_def k ⟨4 * k, by omega⟩,
      shift2k_2k_4k hk hi _ (norm_sixMultX_shift2k k), sixMultX_def, sixMultX_def,
      norm_sq_sixMultXNat_opp hk (le_refl k) hi, hkδ,
      show Real.pi / 6 - (i : ℝ) * δ = -u by dsimp [u]; ring, Real.cos_neg]
  have hcos_id : Real.cos (u - δ / 2) * Real.cos (u + δ / 2) =
      Real.cos u ^ 2 - Real.sin (δ / 2) ^ 2 := by
    rw [Real.cos_sub, Real.cos_add]
    linear_combination Real.cos u ^ 2 * Real.cos_sq_add_sin_sq (δ / 2) -
      Real.sin (δ / 2) ^ 2 * Real.cos_sq_add_sin_sq u
  rw [hy1, hy2, hx1, hx2, show Real.cos (u - δ / 2) ^ 2 * Real.cos (u + δ / 2) ^ 2 =
      (Real.cos u ^ 2 - Real.sin (δ / 2) ^ 2) ^ 2 by
    linear_combination (Real.cos (u - δ / 2) * Real.cos (u + δ / 2) +
      (Real.cos u ^ 2 - Real.sin (δ / 2) ^ 2)) * hcos_id]
  field_simp [hu_cos.ne']

theorem sixMultRegime2BdyProd_pos {k : ℕ} (hk : 1 ≤ k) : 0 < sixMultRegime2BdyProd k := by
  rw [sixMultRegime2BdyProd_def]; refine Finset.prod_pos fun i hi ↦ ?_
  have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
  rw [sixMultRegime2BdyProd_factor_eq hk hik]; refine sq_pos_of_pos (sub_pos.mpr ?_)
  set δ := sixMultDelta k; set u := (i : ℝ) * δ - Real.pi / 6
  have hδpos := sixMultDelta_pos hk; have hδle := sixMultDelta_le_pi_div_six hk
  have hidk : (i : ℝ) * δ ≤ Real.pi / 6 := k_mul_sixMultDelta hk ▸
    mul_le_mul_of_nonneg_right (by exact_mod_cast hik) hδpos.le
  have h1 : Real.sin (δ / 2) ≤ Real.sin (Real.pi / 12) := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith) (by linarith [Real.pi_pos]) (by linarith)
  have h2 : Real.cos (Real.pi / 6) ≤ Real.cos u := by
    rw [← Real.cos_abs u]; refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg u)
      (by linarith [Real.pi_pos]) (abs_le.mpr ?_)
    have h0 : 0 ≤ (i : ℝ) * δ := by positivity
    dsimp [u]; exact ⟨by linarith, by linarith⟩
  have h3 : Real.sin (Real.pi / 12) < Real.cos (Real.pi / 6) := by
    rw [← Real.sin_pi_div_two_sub, show Real.pi / 2 - Real.pi / 6 = Real.pi / 3 by ring]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsin_nn : 0 ≤ Real.sin (δ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by linarith [Real.pi_pos])
  rw [div_lt_one (sq_pos_of_pos (by linarith))]; exact sq_lt_sq' (by linarith) (by linarith)

private lemma sin_mul_sixMultDelta_pos {k i : ℕ} (hk : 1 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    0 < Real.sin ((i : ℝ) * sixMultDelta k) := by
  have hδ := sixMultDelta_pos hk
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi1
  have h3 : (i : ℝ) ≤ k := by exact_mod_cast hik
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) hδ)
    ((k_mul_sixMultDelta hk ▸ mul_le_mul_of_nonneg_right h3 hδ.le).trans_lt
      (by linarith [Real.pi_pos]))

private lemma mul_sixMultDelta_bounds {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) :
    0 ≤ (i : ℝ) * sixMultDelta k ∧ (i : ℝ) * sixMultDelta k ≤ Real.pi / 6 ∧
      0 ≤ Real.sin ((i : ℝ) * sixMultDelta k) := by
  have hδ := sixMultDelta_pos hk
  have h0 : 0 ≤ (i : ℝ) * sixMultDelta k := by positivity
  have hle : (i : ℝ) * sixMultDelta k ≤ Real.pi / 6 := k_mul_sixMultDelta hk ▸
    mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hδ.le
  exact ⟨h0, hle, Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])⟩

theorem norm_sq_sixMultYNat_regime1_a_pos {k i j : ℕ} (hk : 1 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    0 < ‖sixMultYNat k (k - i) - sixMultYNat k (k + j)‖ ^ 2 := by
  rw [norm_sq_sixMultYNat_regime1_a hk hik hjk]
  have hsin_i := sin_mul_sixMultDelta_pos hk hi1 hik
  have hsin_j := sin_mul_sixMultDelta_pos hk hj1 hjk
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi1
  have h2 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hcos : 0 ≤ Real.cos ((i : ℝ) * sixMultDelta k + (j : ℝ) * sixMultDelta k -
      sixMultDelta k) := by
    have ⟨_, hi', _⟩ := mul_sixMultDelta_bounds hk hik
    have ⟨_, hj', _⟩ := mul_sixMultDelta_bounds hk hjk
    have hδ := sixMultDelta_pos hk
    exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  positivity

theorem norm_sq_sixMultYNat_regime1_b_pos {k i j : ℕ} (hk : 1 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    0 < ‖sixMultYNat k (2 * k - i) - sixMultYNat k (2 * k + j)‖ ^ 2 := by
  rw [norm_sq_sixMultYNat_regime1_b hk hik hjk]
  have hsin_i := sin_mul_sixMultDelta_pos hk hi1 hik
  have hsin_j := sin_mul_sixMultDelta_pos hk hj1 hjk
  have hcos : 0 ≤ Real.cos ((i : ℝ) * sixMultDelta k + (j : ℝ) * sixMultDelta k +
      sixMultDelta k) := by
    have ⟨hi0, hi', _⟩ := mul_sixMultDelta_bounds hk hik
    have ⟨hj0, hj', _⟩ := mul_sixMultDelta_bounds hk hjk
    have hδ := sixMultDelta_pos hk; have hδle := sixMultDelta_le_pi_div_six hk
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  positivity

theorem norm_sq_sixMultYNat_regime2_a_pos {k i j : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) (hj : j ≤ k) :
    0 < ‖sixMultYNat k (k - i) - sixMultYNat k (2 * k + j)‖ ^ 2 := by
  rw [norm_sq_sixMultYNat_regime2_a hk hi hj]
  set δ := sixMultDelta k; have hδ := sixMultDelta_pos hk
  have hδle := sixMultDelta_le_pi_div_six hk
  obtain ⟨hi0, hi', hs1⟩ := mul_sixMultDelta_bounds hk hi
  obtain ⟨hj0, hj', hs2⟩ := mul_sixMultDelta_bounds hk hj
  have hc1 : 0 ≤ Real.cos (Real.pi / 6 + (i : ℝ) * δ - δ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hc2 : 0 ≤ Real.cos (Real.pi / 6 + (j : ℝ) * δ + δ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hterm : 0 < 1 / 2 + Real.cos (Real.pi / 6 + (i : ℝ) * δ - δ) * Real.sin ((i : ℝ) * δ) +
      Real.cos (Real.pi / 6 + (j : ℝ) * δ + δ) * Real.sin ((j : ℝ) * δ) := by positivity
  positivity

theorem norm_sq_sixMultYNat_regime2_b_pos {k i j : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) (hj : j ≤ k) :
    0 < ‖sixMultYNat k (2 * k - i) - sixMultYNat k (3 * k + j)‖ ^ 2 := by
  rw [norm_sq_sixMultYNat_regime2_b hk hi hj]
  set δ := sixMultDelta k; have hδ := sixMultDelta_pos hk
  have hδle := sixMultDelta_le_pi_div_six hk
  obtain ⟨hi0, hi', hs1⟩ := mul_sixMultDelta_bounds hk hi
  obtain ⟨hj0, hj', hs2⟩ := mul_sixMultDelta_bounds hk hj
  have hc1 : 0 ≤ Real.cos (Real.pi / 6 + (i : ℝ) * δ + δ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hc2 : 0 ≤ Real.cos (Real.pi / 6 + (j : ℝ) * δ - δ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hterm : 0 < 1 / 2 + Real.cos (Real.pi / 6 + (i : ℝ) * δ + δ) * Real.sin ((i : ℝ) * δ) +
      Real.cos (Real.pi / 6 + (j : ℝ) * δ - δ) * Real.sin ((j : ℝ) * δ) := by positivity
  positivity

theorem norm_sq_sixMultYNat_regime3_pos {k i j : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) (hj : j ≤ k) :
    0 < ‖sixMultYNat k (k - i) - sixMultYNat k (4 * k - j)‖ ^ 2 := by
  rw [norm_sq_sixMultYNat_regime3 hk hi hj]
  set δ := sixMultDelta k; have hδ := sixMultDelta_pos hk
  have hδle := sixMultDelta_le_pi_div_six hk
  obtain ⟨hi0, hi', _⟩ := mul_sixMultDelta_bounds hk hi
  obtain ⟨hj0, hj', _⟩ := mul_sixMultDelta_bounds hk hj
  exact sq_pos_of_pos
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)

theorem sixMultRegime1Prod_pos {k : ℕ} (hk : 1 ≤ k) : 0 < sixMultRegime1Prod k := by
  rw [sixMultRegime1Prod_def]
  refine Finset.prod_pos fun i hi ↦ Finset.prod_pos fun j hj ↦ ?_
  obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi; obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
  refine div_pos (mul_pos (norm_sq_sixMultYNat_regime1_a_pos hk hi1 hik hj1 hjk)
      (norm_sq_sixMultYNat_regime1_b_pos hk hi1 hik hj1 hjk))
    (mul_pos (norm_sq_sixMultXNat_pos (by omega) (by omega) (by omega))
      (norm_sq_sixMultXNat_pos (by omega) (by omega) (by omega)))

theorem sixMultRegime2Prod_pos {k : ℕ} (hk : 1 ≤ k) : 0 < sixMultRegime2Prod k := by
  rw [sixMultRegime2Prod_def]
  refine Finset.prod_pos fun i hi ↦ Finset.prod_pos fun j hj ↦ ?_
  obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi; obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
  refine div_pos (mul_pos (norm_sq_sixMultYNat_regime2_a_pos hk hik hjk)
      (norm_sq_sixMultYNat_regime2_b_pos hk hik hjk))
    (mul_pos (norm_sq_sixMultXNat_pos (by omega) (by omega) (by omega))
      (norm_sq_sixMultXNat_pos (by omega) (by omega) (by omega)))

theorem sixMultRegime3Prod_pos {k : ℕ} (hk : 1 ≤ k) : 0 < sixMultRegime3Prod k := by
  rw [sixMultRegime3Prod_def]
  refine Finset.prod_pos fun i hi ↦ Finset.prod_pos fun j hj ↦ ?_
  obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi; obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
  exact div_pos (norm_sq_sixMultYNat_regime3_pos hk hik hjk)
    (norm_sq_sixMultXNat_pos (by omega) (by omega) (by omega))

private noncomputable def natRatio (k r s : ℕ) : ℝ :=
  ‖sixMultYNat k r - sixMultYNat k s‖ ^ 2 / ‖sixMultXNat k r - sixMultXNat k s‖ ^ 2

private noncomputable def pairRatio (k : ℕ) (r s : Fin (6 * k)) : ℝ :=
  ‖sixMultY k r - sixMultY k s‖ ^ 2 / ‖sixMultX k r - sixMultX k s‖ ^ 2

private lemma pairRatio_shift2k (k : ℕ) (r s : Fin (6 * k)) :
    pairRatio k ⟨(r.val + 2 * k) % (6 * k), Nat.mod_lt _ (by have := r.isLt; omega)⟩
        ⟨(s.val + 2 * k) % (6 * k), Nat.mod_lt _ (by have := s.isLt; omega)⟩ =
      pairRatio k r s := by
  simp only [pairRatio, norm_sixMultY_shift2k, norm_sixMultX_shift2k]

private def blockEquiv (k : ℕ) (hk : 1 ≤ k) : Fin 6 × Fin k ≃ Fin (6 * k) where
  toFun p := ⟨p.1.val * k + p.2.val, by have := p.1.isLt; have := p.2.isLt; nlinarith⟩
  invFun r := (⟨r.val / k, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨r.val % k, Nat.mod_lt _ (by omega)⟩)
  left_inv p := by
    ext <;> dsimp only
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt p.2.isLt,
        Nat.zero_add]
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv r := by ext; dsimp only; rw [mul_comm]; exact Nat.div_add_mod r.val k

private lemma blockEquiv_lt_iff {k : ℕ} (hk : 1 ≤ k) (p q : Fin 6 × Fin k) :
    blockEquiv k hk p < blockEquiv k hk q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  have hp2 := p.2.isLt; have hq2 := q.2.isLt
  simp only [Fin.lt_def, blockEquiv, Equiv.coe_fn_mk, Fin.ext_iff]
  rcases lt_trichotomy p.1.val q.1.val with hlt | heq | hgt
  · exact ⟨fun _ ↦ Or.inl hlt, fun _ ↦ by nlinarith⟩
  · refine ⟨fun h ↦ Or.inr ⟨heq, by rw [heq] at h; omega⟩, ?_⟩
    rintro (h | ⟨_, h2⟩) <;> [omega; (rw [heq]; omega)]
  · exact ⟨fun h ↦ absurd h (by nlinarith), by rintro (h | ⟨h1, _⟩) <;> omega⟩

private lemma blockEquiv_shift2 (k : ℕ) (hk : 1 ≤ k) (b : Fin 6) (t : Fin k) :
    (blockEquiv k hk (b + 2, t)).val = ((blockEquiv k hk (b, t)).val + 2 * k) % (6 * k) := by
  have hb := b.isLt; have ht := t.isLt
  change ((b.val + 2) % 6) * k + t.val = (b.val * k + t.val + 2 * k) % (6 * k)
  rcases Nat.lt_or_ge (b.val + 2) 6 with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by nlinarith)]; ring
  · have h4 : 4 * k ≤ b.val * k := Nat.mul_le_mul_right k (by omega)
    have h5 : b.val * k ≤ 5 * k := Nat.mul_le_mul_right k (by omega)
    have h6le : 6 * k ≤ b.val * k + t.val + 2 * k := by linarith
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod h6le, Nat.mod_eq_of_lt (by omega),
      show b.val + 2 - 6 = b.val - 4 by omega, Nat.sub_mul]
    zify [h4, h6le]; ring

private lemma prod_Icc0_split (f : ℕ → ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc 0 (k - 1), f i j) =
      (∏ i ∈ Finset.Icc 1 k, f i 0) *
        (∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc 1 (k - 1), f i j) := by
  have h0 : Finset.Icc 0 (k - 1) = insert 0 (Finset.Icc 1 (k - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  simp_rw [h0, Finset.prod_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 (k - 1)),
    Finset.prod_mul_distrib]

private lemma prod_Icck_split (f : ℕ → ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc 1 k, f i j) =
      (∏ i ∈ Finset.Icc 1 k, f i k) *
        (∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc 1 (k - 1), f i j) := by
  have hk' : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  simp_rw [hk', Finset.prod_insert (by simp; omega : k ∉ Finset.Icc 1 (k - 1)),
    Finset.prod_mul_distrib]; ring

private lemma prod_Icc_natRatio_same_block {k b : ℕ} (hk : 1 ≤ k) (hb : b < 5) :
    ∏ i ∈ Finset.Icc 1 k, natRatio k ((b + 1) * k - i) ((b + 1) * k) = 1 :=
  Finset.prod_eq_one fun i hi ↦ by
    have hik : i ≤ k := (Finset.mem_Icc.mp hi).2; have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hnorm := norm_sixMultYNat_eq_norm_sixMultXNat_of_same_block hk (b := b)
      (r := (b + 1) * k - i) (s := (b + 1) * k) (by rw [Nat.add_mul, one_mul]; omega)
      (Nat.sub_le _ _) (by rw [Nat.add_mul, one_mul]; omega) (le_refl _)
    have hbk_lo : k ≤ (b + 1) * k := Nat.le_mul_of_pos_left k (by omega)
    have hbk_hi : (b + 1) * k ≤ 5 * k := Nat.mul_le_mul_right k (by omega)
    have hpos := norm_sq_sixMultXNat_pos (k := k) (r := (b + 1) * k - i) (s := (b + 1) * k)
      (by omega) (by omega) (by omega)
    dsimp [natRatio]; rw [hnorm, div_self hpos.ne']

private lemma prod_Icc_mul_natRatio (k : ℕ) (f₁ f₂ : ℕ → ℕ → ℕ × ℕ) :
    (∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc 1 k,
        (‖sixMultYNat k (f₁ i j).1 - sixMultYNat k (f₁ i j).2‖ ^ 2 *
          ‖sixMultYNat k (f₂ i j).1 - sixMultYNat k (f₂ i j).2‖ ^ 2) /
        (‖sixMultXNat k (f₁ i j).1 - sixMultXNat k (f₁ i j).2‖ ^ 2 *
          ‖sixMultXNat k (f₂ i j).1 - sixMultXNat k (f₂ i j).2‖ ^ 2)) =
      (∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc 1 k, natRatio k (f₁ i j).1 (f₁ i j).2) *
        (∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc 1 k, natRatio k (f₂ i j).1 (f₂ i j).2) := by
  simp_rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by
    dsimp [natRatio]; ring

private lemma prod_fin6_lt_symm_shift (P : Fin 6 → Fin 6 → ℝ) (hP_symm : ∀ a b, P a b = P b a)
    (hP_shift : ∀ a b : Fin 6, P (a + 2) (b + 2) = P a b) :
    (∏ b ∈ Finset.univ.filter (fun b : Fin 6 × Fin 6 ↦ b.1 < b.2), P b.1 b.2) =
      (P 0 1 * P 1 2 * P 0 2 * P 1 3 * P 0 3) ^ 3 := by
  have h23 : P 2 3 = P 0 1 := hP_shift 0 1
  have h45 : P 4 5 = P 0 1 := (hP_shift 2 3).trans h23
  have h34 : P 3 4 = P 1 2 := hP_shift 1 2
  have h05 : P 0 5 = P 1 2 := (hP_symm 0 5).trans ((hP_shift 3 4).trans h34)
  have h24 : P 2 4 = P 0 2 := hP_shift 0 2
  have h04 : P 0 4 = P 0 2 := (hP_symm 0 4).trans ((hP_shift 2 4).trans h24)
  have h35 : P 3 5 = P 1 3 := hP_shift 1 3
  have h15 : P 1 5 = P 1 3 := (hP_symm 1 5).trans ((hP_shift 3 5).trans h35)
  have h25 : P 2 5 = P 0 3 := hP_shift 0 3
  have h14 : P 1 4 = P 0 3 := (hP_symm 1 4).trans ((hP_shift 2 5).trans h25)
  rw [show Finset.univ.filter (fun b : Fin 6 × Fin 6 ↦ b.1 < b.2) =
      {(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5),
        (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)} by decide]
  simp only [Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    Nat.reduceEqDiff, show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
    show (5 : Fin 6).val = 5 from rfl, and_false, false_and, or_self, not_false_eq_true]
  rw [h23, h45, h34, h05, h24, h04, h35, h15, h14, h25]; ring

private lemma blockProd_reindex {k : ℕ} (hk : 1 ≤ k) (b₁ b₂ : Fin 6) :
    (∏ t₁ : Fin k, ∏ t₂ : Fin k,
        pairRatio k (blockEquiv k hk (b₁, t₁)) (blockEquiv k hk (b₂, t₂))) =
      ∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc 0 (k - 1),
        natRatio k ((b₁.val + 1) * k - i) (b₂.val * k + j) :=
  Finset.prod_bij (fun t₁ _ ↦ k - t₁.val)
    (fun t₁ _ ↦ Finset.mem_Icc.mpr ⟨by have := t₁.isLt; omega, Nat.sub_le k _⟩)
    (fun a₁ _ a₂ _ h ↦ Fin.ext (by have := a₁.isLt; have := a₂.isLt; omega))
    (fun i hi ↦ ⟨⟨k - i, by simp only [Finset.mem_Icc] at hi; omega⟩, Finset.mem_univ _,
      by simp only [Finset.mem_Icc] at hi; dsimp only; omega⟩)
    (fun t₁ _ ↦ Finset.prod_bij (fun t₂ _ ↦ t₂.val)
      (fun t₂ _ ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, by have := t₂.isLt; omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, by simp only [Finset.mem_Icc] at hj; omega⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ by
        simp only [pairRatio, natRatio, sixMultY_def, sixMultX_def, blockEquiv, Equiv.coe_fn_mk]
        have ht1 := t₁.isLt
        rw [show b₁.val * k + t₁.val = (b₁.val + 1) * k - (k - t₁.val) by
          rw [Nat.add_mul, one_mul]; omega]))

theorem discProd_sixMult_Y_div_X {k : ℕ} (hk : 1 ≤ k) :
    discProd (sixMultY k) / discProd (sixMultX k) =
      (sixMultRegime1Prod k * (sixMultRegime2Prod k / sixMultRegime2BdyProd k) *
        sixMultRegime3Prod k) ^ 3 := by
  rw [discProd_eq_prod_lt_sq, discProd_eq_prod_lt_sq, ← Finset.prod_div_distrib]
  have hratio_eq :
      (∏ p ∈ Finset.univ.filter (fun p : Fin (6 * k) × Fin (6 * k) ↦ p.1 < p.2),
          ‖sixMultY k p.1 - sixMultY k p.2‖ ^ 2 / ‖sixMultX k p.1 - sixMultX k p.2‖ ^ 2) =
        ∏ p ∈ Finset.univ.filter (fun p : (Fin 6 × Fin k) × (Fin 6 × Fin k) ↦
            p.1.1 < p.2.1 ∨ (p.1.1 = p.2.1 ∧ p.1.2 < p.2.2)),
          pairRatio k (blockEquiv k hk p.1) (blockEquiv k hk p.2) := by
    symm; refine Finset.prod_bij (fun p _ ↦ (blockEquiv k hk p.1, blockEquiv k hk p.2))
      (fun p hp ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (blockEquiv_lt_iff hk p.1 p.2).mpr (Finset.mem_filter.mp hp).2⟩)
      (fun p₁ _ p₂ _ h ↦ Prod.ext ((blockEquiv k hk).injective (Prod.mk.inj h).1)
        ((blockEquiv k hk).injective (Prod.mk.inj h).2))
      (fun q hq ↦ ⟨((blockEquiv k hk).symm q.1, (blockEquiv k hk).symm q.2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← blockEquiv_lt_iff hk]; simpa using (Finset.mem_filter.mp hq).2⟩,
        by ext <;> simp⟩) (fun _ _ ↦ rfl)
  set S_diag := Finset.univ.filter (fun p : (Fin 6 × Fin k) × (Fin 6 × Fin k) ↦
    p.1.1 = p.2.1 ∧ p.1.2 < p.2.2)
  set S_off := Finset.univ.filter (fun p : (Fin 6 × Fin k) × (Fin 6 × Fin k) ↦ p.1.1 < p.2.1)
  have hsplit : Finset.univ.filter (fun p : (Fin 6 × Fin k) × (Fin 6 × Fin k) ↦
      p.1.1 < p.2.1 ∨ (p.1.1 = p.2.1 ∧ p.1.2 < p.2.2)) = S_off ∪ S_diag := by
    ext p; simp only [S_off, S_diag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  have hdiag_one : ∏ p ∈ S_diag, pairRatio k (blockEquiv k hk p.1) (blockEquiv k hk p.2) = 1 :=
    Finset.prod_eq_one fun p hp ↦ by
      obtain ⟨hb, ht⟩ := (Finset.mem_filter.mp hp).2
      have hnorm := norm_sixMultY_eq_norm_sixMultX_of_same_block (b := p.1.1.val)
        (r := blockEquiv k hk p.1) (s := blockEquiv k hk p.2)
        (by simp [blockEquiv]) (by simp [blockEquiv]; have := p.1.2.isLt; nlinarith)
        (by simp [blockEquiv, hb]) (by simp [blockEquiv, hb]; have := p.2.2.isLt; nlinarith)
      have hpos := norm_sq_sixMultXNat_pos (blockEquiv k hk p.1).isLt (blockEquiv k hk p.2).isLt
        (fun h ↦ absurd (Fin.ext (by
          simp only [blockEquiv, Equiv.coe_fn_mk, hb] at h; omega)) (ne_of_lt ht))
      rw [← sixMultX_def, ← sixMultX_def] at hpos; dsimp [pairRatio]; rw [hnorm, div_self hpos.ne']
  rw [hratio_eq, hsplit, Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 ⟨h2, _⟩ ↦
    absurd h2 (ne_of_lt h1)), hdiag_one, mul_one]
  let P : Fin 6 → Fin 6 → ℝ := fun b₁ b₂ ↦
    ∏ t₁ : Fin k, ∏ t₂ : Fin k, pairRatio k (blockEquiv k hk (b₁, t₁)) (blockEquiv k hk (b₂, t₂))
  let B := Finset.univ.filter (fun b : Fin 6 × Fin 6 ↦ b.1 < b.2)
  have hP_eq : ∏ p ∈ S_off, pairRatio k (blockEquiv k hk p.1) (blockEquiv k hk p.2) =
      ∏ b ∈ B, P b.1 b.2 := by
    have hbij : ∏ p ∈ S_off, pairRatio k (blockEquiv k hk p.1) (blockEquiv k hk p.2) =
        ∏ q ∈ B ×ˢ (Finset.univ : Finset (Fin k × Fin k)),
          pairRatio k (blockEquiv k hk (q.1.1, q.2.1)) (blockEquiv k hk (q.1.2, q.2.2)) := by
      symm; refine Finset.prod_bij (fun q _ ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2)))
        (fun q hq ↦ by simpa [B, S_off] using hq)
        (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ h ↦ by cases h; rfl)
        (fun p hp ↦ ⟨((p.1.1, p.2.1), (p.1.2, p.2.2)), by simpa [B, S_off] using hp, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, Finset.prod_product]; exact Finset.prod_congr rfl fun b _ ↦ Fintype.prod_prod_type _
  have hP_shift (b₁ b₂ : Fin 6) : P (b₁ + 2) (b₂ + 2) = P b₁ b₂ := by
    dsimp [P]; refine Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun t₂ _ ↦ ?_
    rw [show blockEquiv k hk (b₁ + 2, t₁) =
        ⟨((blockEquiv k hk (b₁, t₁)).val + 2 * k) % (6 * k),
          Nat.mod_lt _ (by have := (blockEquiv k hk (b₁, t₁)).isLt; omega)⟩ from
        Fin.ext (blockEquiv_shift2 k hk b₁ t₁),
      show blockEquiv k hk (b₂ + 2, t₂) =
        ⟨((blockEquiv k hk (b₂, t₂)).val + 2 * k) % (6 * k),
          Nat.mod_lt _ (by have := (blockEquiv k hk (b₂, t₂)).isLt; omega)⟩ from
        Fin.ext (blockEquiv_shift2 k hk b₂ t₂), pairRatio_shift2k]
  rw [hP_eq, prod_fin6_lt_symm_shift P (fun b₁ b₂ ↦ by
    dsimp [P]; rw [Finset.prod_comm]; exact Finset.prod_congr rfl fun _ _ ↦
      Finset.prod_congr rfl fun _ _ ↦ by simp only [pairRatio, norm_sub_rev]) hP_shift]
  congr 1
  have hP03 : P 0 3 = sixMultRegime3Prod k := by
    dsimp [P]; rw [blockProd_reindex hk, sixMultRegime3Prod_def]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_bij (fun j _ ↦ k - j)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun j' hj' ↦ ⟨k - j', Finset.mem_Icc.mpr (by simp only [Finset.mem_Icc] at hj'; omega),
        by simp only [Finset.mem_Icc] at hj'; omega⟩)
      (fun j hj ↦ by
        simp only [Finset.mem_Icc] at hj; dsimp [natRatio]
        rw [one_mul, show 3 * k + j = 4 * k - (k - j) by omega])
  have hPadj (b₁ b₂ : Fin 6) (hb₁ : b₁.val < 5) (hb : b₂.val = b₁.val + 1) :
      P b₁ b₂ = ∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc 1 (k - 1),
        natRatio k ((b₁.val + 1) * k - i) ((b₁.val + 1) * k + j) := by
    dsimp [P]; rw [blockProd_reindex hk, prod_Icc0_split _ hk, hb]
    simp only [add_zero, prod_Icc_natRatio_same_block hk hb₁, one_mul]
  have hP01 := hPadj 0 1 (by omega) rfl; have hP12 := hPadj 1 2 (by omega) rfl
  simp only [Fin.val_zero, zero_add, one_mul, Fin.val_one, show (1 + 1) * k = 2 * k by ring]
    at hP01 hP12
  have hP02 : P 0 2 = (∏ i ∈ Finset.Icc 1 k, natRatio k (k - i) (2 * k)) *
      ∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc 1 (k - 1), natRatio k (k - i) (2 * k + j) := by
    dsimp [P]; rw [blockProd_reindex hk, prod_Icc0_split _ hk]; simp
  have hP13 : P 1 3 = (∏ i ∈ Finset.Icc 1 k, natRatio k (2 * k - i) (3 * k)) *
      ∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc 1 (k - 1), natRatio k (2 * k - i) (3 * k + j) := by
    dsimp [P]; rw [blockProd_reindex hk, prod_Icc0_split _ hk]; simp
  have hR1 : sixMultRegime1Prod k =
      (∏ i ∈ Finset.Icc 1 k, natRatio k (k - i) (2 * k) * natRatio k (2 * k - i) (3 * k)) *
      ((∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc 1 (k - 1), natRatio k (k - i) (k + j)) *
       (∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc 1 (k - 1), natRatio k (2 * k - i) (2 * k + j))) := by
    rw [sixMultRegime1Prod_def, prod_Icc_mul_natRatio k
        (fun i j ↦ (k - i, k + j)) (fun i j ↦ (2 * k - i, 2 * k + j)),
      prod_Icck_split (fun i j ↦ natRatio k (k - i) (k + j)) hk,
      prod_Icck_split (fun i j ↦ natRatio k (2 * k - i) (2 * k + j)) hk,
      Finset.prod_mul_distrib, show k + k = 2 * k by ring, show 2 * k + k = 3 * k by ring]; ring
  have hBdy : sixMultRegime2BdyProd k = (∏ i ∈ Finset.Icc 1 k, natRatio k (k - i) (3 * k)) *
      (∏ i ∈ Finset.Icc 1 k, natRatio k (2 * k - i) (4 * k)) := by
    rw [sixMultRegime2BdyProd_def, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by dsimp [natRatio]; ring
  have hR2 : sixMultRegime2Prod k = sixMultRegime2BdyProd k *
      ((∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc 1 (k - 1), natRatio k (k - i) (2 * k + j)) *
       (∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc 1 (k - 1), natRatio k (2 * k - i) (3 * k + j))) := by
    rw [sixMultRegime2Prod_def, hBdy, prod_Icc_mul_natRatio k
        (fun i j ↦ (k - i, 2 * k + j)) (fun i j ↦ (2 * k - i, 3 * k + j)),
      prod_Icck_split (fun i j ↦ natRatio k (k - i) (2 * k + j)) hk,
      prod_Icck_split (fun i j ↦ natRatio k (2 * k - i) (3 * k + j)) hk,
      show 2 * k + k = 3 * k by ring, show 3 * k + k = 4 * k by ring]; ring
  rw [hP03, hP01, hP12, hP02, hP13, hR1, hR2,
    mul_div_cancel_left₀ _ (sixMultRegime2BdyProd_pos hk).ne', Finset.prod_mul_distrib]; ring

end Papers.arxiv_2603_07088
