module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emma Hart, Bas Peters, Julianne Chung,
   Matthias Chung, "Latent Space Inference via Paired Autoencoders", arXiv:2601.11397 (v1),
   https://arxiv.org/abs/2601.11397. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2601_11397.Defs

import Mathlib.Tactic.NormNum

/-!
# Source Discrepancy Counterexamples for Section 3.2 Bounds

Explicit Euclidean counterexamples demonstrating why the unrestricted `\beta_P / \alpha_P` and
`\beta_P` factors in Proposition 1 and Statement 2 of `arXiv:2601.11397v1` (Section 3.2) do not
hold without
either replacing `\beta_P` with the global Lipschitz constant `L_P` or assuming `S`-membership
of `(d_y ∘ e_y)(y)` and `A(\widehat{x})`:

1. `proposition_counterexample_euclidean`: refutes Proposition 1 on
   `EuclideanSpace ℝ (Fin 1)` with global `L_P = 1`, restricted `\alpha_P = \beta_P = 1 / 110` on
   `S = {0, 11 / 2}`, `\varepsilon_y = 1`, `\delta = 1`, and `‖xHat - x‖ = 11 / 2 > 2`.
2. `proposition_counterexample_linear_manifold`: refutes Proposition 1 on the 2D-to-1D subset
   `Yset = {w : EuclideanSpace ℝ (Fin 2) | |w 1| ≤ 1 / 10}` where all eight maps
   `(e_x, d_x, e_y, d_y, m^→, m^←, P, A)` are linear and the `\delta` surrogate bound holds
   universally across all `x'` and all noise vectors `ε' ∈ NoiseSet`,
   with `‖xHat - x‖ = 11 / 2 > 1 / 5`.
3. `fact_actual_proj_res_counterexample_euclidean`: refutes Statement 2 on `EuclideanSpace ℝ
(Fin 1)` even when `(d_y ∘ e_y)(y) ∈ S`
   also holds, isolating the missing `A(xHat) ∈ S` hypothesis (`‖P(A(xHat)) - P(y)‖ = 20 > 2`).
4. `fact_actual_proj_res_unrepaired_counterexample`: refutes Statement 2 on
   `EuclideanSpace ℝ (Fin 1)` even when `A(xHat) ∈ S` holds, isolating the inherited
   `(d_y ∘ e_y)(y) ∈ S` discrepancy (`‖P(A(xHat)) - P(y)‖ = 1 / 20 > 1 / 55`).

## Source correspondence

From `main.tex` (`arXiv:2601.11397v1`, Section 3.2):
- `\label{proposition}` (lines 250–311)
- `\label{fact:actual_proj_res}` (lines 318–327)

See `README.md#formalization-notes` for discussion of these discrepancies and the amended bounds.
-/

@[expose] public section

namespace Papers.arxiv_2601_11397

private noncomputable def toEuclid1 (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ r)

private noncomputable def toEuclid2 (r₁ r₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r₁, r₂]

private lemma norm_toEuclid1 (r : ℝ) : ‖toEuclid1 r‖ = |r| := by
  rw [EuclideanSpace.norm_eq]
  simp [toEuclid1, Real.sqrt_sq_eq_abs]

private lemma norm_toEuclid2 (r₁ r₂ : ℝ) : ‖toEuclid2 r₁ r₂‖ = √(r₁ ^ 2 + r₂ ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [toEuclid2, Fin.sum_univ_two]

private noncomputable def errDy1 (v : ℝ) : ℝ :=
  if v < 5 then v else v + 1

private noncomputable def errP1 (w : ℝ) : ℝ :=
  if w ≤ 5 then 0
  else if w ≤ 11 / 2 then (w - 5) / 10
  else 1 / 20 + (w - 11 / 2)

private lemma errP1_lip (a b : ℝ) : |errP1 a - errP1 b| ≤ 1 * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm a b, abs_sub_comm (errP1 a) (errP1 b)]
    exact this b a (le_of_not_ge hab)
  rw [one_mul, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab), abs_le]
  simp only [errP1]
  split_ifs <;> constructor <;> linarith

private lemma errDy1_sub_self_abs (w : ℝ) : |errDy1 w - w| ≤ 1 := by
  simp only [errDy1]
  split_ifs <;> norm_num

private lemma errDy1_lower (a b : ℝ) : |a - b| ≤ |errDy1 a - errDy1 b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm a b, abs_sub_comm (errDy1 a) (errDy1 b)]
    exact this b a (le_of_not_ge hab)
  rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab),
    abs_sub_comm (errDy1 a) (errDy1 b)]
  have hle : b - a ≤ errDy1 b - errDy1 a := by
    simp only [errDy1]
    split_ifs <;> linarith
  exact hle.trans (le_abs_self _)

private noncomputable def errAe1 :
    PairedAutoencoder
      (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) where
  ex := id
  dx := id
  ey := id
  dy := fun v ↦ toEuclid1 (errDy1 (v 0))
  mTo := id
  mFrom := id

private noncomputable def errMapP1 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun w ↦ toEuclid1 (errP1 (w 0))

private lemma errAe1_zHat_min :
    IsObsLatentMin errAe1 errMapP1 (errMapP1 (toEuclid1 (11 / 2))) (toEuclid1 0) := by
  intro zy
  have hlhs : errMapP1 (errAe1.dy (toEuclid1 0)) - errMapP1 (toEuclid1 (11 / 2)) =
      toEuclid1 (-(1 / 20)) := by
    ext i; fin_cases i
    simp [errAe1, errMapP1, toEuclid1, errDy1, errP1]
    norm_num
  have hrhs : errMapP1 (errAe1.dy zy) - errMapP1 (toEuclid1 (11 / 2)) =
      toEuclid1 (errP1 (errDy1 (zy 0)) - 1 / 20) := by
    ext i; fin_cases i
    simp [errAe1, errMapP1, toEuclid1, errP1]
    norm_num
  rw [hlhs, hrhs, norm_toEuclid1, norm_toEuclid1]
  norm_num
  by_cases hzy : zy 0 < 5
  · have hdy : errDy1 (zy 0) < 5 := by simp [errDy1, hzy]
    have hp : errP1 (errDy1 (zy 0)) = 0 := by simp [errP1, hdy.le]
    rw [hp]
    norm_num
  · have hle : 5 ≤ zy 0 := not_lt.mp hzy
    have hdy : errDy1 (zy 0) = zy 0 + 1 := by simp [errDy1, hzy]
    have hge : 11 / 2 < errDy1 (zy 0) := by linarith
    have hp : errP1 (errDy1 (zy 0)) = 1 / 20 + (errDy1 (zy 0) - 11 / 2) := by
      simp only [errP1]
      split_ifs <;> linarith
    rw [hp]
    have hge12 : 1 / 2 ≤ 1 / 20 + (errDy1 (zy 0) - 11 / 2) - 1 / 20 := by linarith
    exact (by norm_num : (1 / 20 : ℝ) ≤ 1 / 2).trans (hge12.trans (le_abs_self _))

private lemma errAe1_counterexample_props :
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {w | w 0 = 0 ∨ w 0 = 11 / 2}
    let x : EuclideanSpace ℝ (Fin 1) := toEuclid1 (11 / 2)
    let y : EuclideanSpace ℝ (Fin 1) := toEuclid1 (11 / 2)
    let zHat : EuclideanSpace ℝ (Fin 1) := toEuclid1 0
    0 ≤ (1 : ℝ) ∧
    (∀ w₁ w₂, ‖errMapP1 w₁ - errMapP1 w₂‖ ≤ 1 * ‖w₁ - w₂‖) ∧
    (∀ w, ‖(errAe1.dy ∘ errAe1.ey) w - w‖ ≤ 1) ∧
    (0 : ℝ) < 1 / 110 ∧ (1 / 110 : ℝ) ≤ 1 / 110 ∧
    (∀ w₁ ∈ S, ∀ w₂ ∈ S,
      (1 / 110 : ℝ) * ‖w₁ - w₂‖ ≤ ‖errMapP1 w₁ - errMapP1 w₂‖ ∧
        ‖errMapP1 w₁ - errMapP1 w₂‖ ≤ (1 / 110 : ℝ) * ‖w₁ - w₂‖) ∧
    (∀ z₁ z₂, ‖errAe1.dx z₁ - errAe1.dx z₂‖ ≤ 1 * ‖z₁ - z₂‖) ∧
    (∀ z₁ z₂, ‖errAe1.mFrom z₁ - errAe1.mFrom z₂‖ ≤ 1 * ‖z₁ - z₂‖) ∧
    (∀ w₁ w₂, ‖errAe1.ey w₁ - errAe1.ey w₂‖ ≤ 1 * ‖w₁ - w₂‖) ∧
    (∀ t, ‖(errAe1.dx ∘ errAe1.ex) t - t‖ ≤ 0) ∧
    (∀ t, ‖(errAe1.mFrom ∘ errAe1.mTo) t - t‖ ≤ 0) ∧
    (∀ x', ‖id x' - (errAe1.dy ∘ errAe1.mTo ∘ errAe1.ex) x'‖ ≤ 1) ∧
    (∀ v₁ v₂, ‖v₁ - v₂‖ ≤ ‖(errAe1.ey ∘ errAe1.dy) v₁ - (errAe1.ey ∘ errAe1.dy) v₂‖) ∧
    y = id x + 0 ∧ y ∈ S ∧ errAe1.dy zHat ∈ S ∧
    IsObsLatentMin errAe1 errMapP1 (errMapP1 y) zHat ∧
    ‖y - (errAe1.dy ∘ errAe1.mTo ∘ errAe1.ex) x‖ ≤ 1 := by
  intro S x y zHat
  have hP : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 1), ‖errMapP1 w₁ - errMapP1 w₂‖ ≤ 1 * ‖w₁ - w₂‖ := by
    intro w₁ w₂
    have hp : errMapP1 w₁ - errMapP1 w₂ = toEuclid1 (errP1 (w₁ 0) - errP1 (w₂ 0)) := by
      ext i; fin_cases i; rfl
    have hw : w₁ - w₂ = toEuclid1 (w₁ 0 - w₂ 0) := by ext i; fin_cases i; rfl
    rw [hp, hw, norm_toEuclid1, norm_toEuclid1]
    exact errP1_lip (w₁ 0) (w₂ 0)
  have hAutoY : ∀ w : EuclideanSpace ℝ (Fin 1), ‖(errAe1.dy ∘ errAe1.ey) w - w‖ ≤ 1 := by
    intro w
    have h : (errAe1.dy ∘ errAe1.ey) w - w = toEuclid1 (errDy1 (w 0) - w 0) := by
      ext i; fin_cases i; rfl
    rw [h, norm_toEuclid1]
    exact errDy1_sub_self_abs (w 0)
  have hPRest : ∀ w₁ ∈ S, ∀ w₂ ∈ S,
      (1 / 110 : ℝ) * ‖w₁ - w₂‖ ≤ ‖errMapP1 w₁ - errMapP1 w₂‖ ∧
        ‖errMapP1 w₁ - errMapP1 w₂‖ ≤ (1 / 110 : ℝ) * ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂
    have hp : errMapP1 w₁ - errMapP1 w₂ = toEuclid1 (errP1 (w₁ 0) - errP1 (w₂ 0)) := by
      ext i; fin_cases i; rfl
    have hw : w₁ - w₂ = toEuclid1 (w₁ 0 - w₂ 0) := by ext i; fin_cases i; rfl
    rw [hp, hw, norm_toEuclid1, norm_toEuclid1]
    rcases hw₁ with h1 | h1 <;> rcases hw₂ with h2 | h2 <;>
      simp [h1, h2, errP1] <;> norm_num
  have hLipId : ∀ u v : EuclideanSpace ℝ (Fin 1), ‖u - v‖ ≤ 1 * ‖u - v‖ :=
    fun u v ↦ by rw [one_mul]
  have hIdZero : ∀ u : EuclideanSpace ℝ (Fin 1), ‖u - u‖ ≤ 0 :=
    fun u ↦ by rw [sub_self, norm_zero]
  have hSurrogate : ∀ x' : EuclideanSpace ℝ (Fin 1),
      ‖id x' - (errAe1.dy ∘ errAe1.mTo ∘ errAe1.ex) x'‖ ≤ 1 := by
    intro x'
    have h : id x' - (errAe1.dy ∘ errAe1.mTo ∘ errAe1.ex) x' =
        toEuclid1 (x' 0 - errDy1 (x' 0)) := by
      ext i; fin_cases i; rfl
    rw [h, norm_toEuclid1, abs_sub_comm]
    exact errDy1_sub_self_abs (x' 0)
  have hAutoRepre : ∀ v₁ v₂ : EuclideanSpace ℝ (Fin 1),
      ‖v₁ - v₂‖ ≤ ‖(errAe1.ey ∘ errAe1.dy) v₁ - (errAe1.ey ∘ errAe1.dy) v₂‖ := by
    intro v₁ v₂
    have hv : v₁ - v₂ = toEuclid1 (v₁ 0 - v₂ 0) := by ext i; fin_cases i; rfl
    have hcomp : (errAe1.ey ∘ errAe1.dy) v₁ - (errAe1.ey ∘ errAe1.dy) v₂ =
        toEuclid1 (errDy1 (v₁ 0) - errDy1 (v₂ 0)) := by
      ext i; fin_cases i; rfl
    rw [hv, hcomp, norm_toEuclid1, norm_toEuclid1]
    exact errDy1_lower (v₁ 0) (v₂ 0)
  have hyS : y ∈ S := Or.inr rfl
  have hdyS : errAe1.dy zHat ∈ S := Or.inl (by simp [errAe1, zHat, toEuclid1, errDy1])
  exact ⟨zero_le_one, hP, hAutoY, by norm_num, le_rfl, hPRest,
    hLipId, hLipId, hLipId, hIdZero, hIdZero, hSurrogate, hAutoRepre,
    (add_zero y).symm, hyS, hdyS, errAe1_zHat_min, hSurrogate x⟩

/-- **Counterexample 1 to Proposition 1.**
On `EuclideanSpace ℝ (Fin 1)`, every stated hypothesis of Statement 1 and Proposition 1 holds
with `L_P = 1`, `\alpha_P = \beta_P = 1 / 110` on `S = {0, 11 / 2}`,
`L_{d_x} = L_{m^←} = L_{e_y} = 1`, `\varepsilon_x = 0`, `\varepsilon_y = 1`, `\gamma_m = 0`,
and `\delta = 1`, yet `‖xHat - x‖ = 11 / 2 > 2`. -/
theorem proposition_counterexample_euclidean :
    ∃ (ae : PairedAutoencoder
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      (A : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (P : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (S : Set (EuclideanSpace ℝ (Fin 1)))
      (x y ε zHat : EuclideanSpace ℝ (Fin 1))
      (LP αP βP Ldx LmFrom Ley εx εy γm δ : ℝ),
      0 ≤ LP ∧
      (∀ w₁ w₂, ‖P w₁ - P w₂‖ ≤ LP * ‖w₁ - w₂‖) ∧
      (∀ w, ‖(ae.dy ∘ ae.ey) w - w‖ ≤ εy) ∧
      0 < αP ∧ αP ≤ βP ∧
      (∀ w₁ ∈ S, ∀ w₂ ∈ S,
        αP * ‖w₁ - w₂‖ ≤ ‖P w₁ - P w₂‖ ∧ ‖P w₁ - P w₂‖ ≤ βP * ‖w₁ - w₂‖) ∧
      0 ≤ Ldx ∧ (∀ z₁ z₂, ‖ae.dx z₁ - ae.dx z₂‖ ≤ Ldx * ‖z₁ - z₂‖) ∧
      0 ≤ LmFrom ∧ (∀ z₁ z₂, ‖ae.mFrom z₁ - ae.mFrom z₂‖ ≤ LmFrom * ‖z₁ - z₂‖) ∧
      0 ≤ Ley ∧ (∀ w₁ w₂, ‖ae.ey w₁ - ae.ey w₂‖ ≤ Ley * ‖w₁ - w₂‖) ∧
      (∀ t, ‖(ae.dx ∘ ae.ex) t - t‖ ≤ εx) ∧
      (∀ t, ‖(ae.mFrom ∘ ae.mTo) t - t‖ ≤ γm) ∧
      (∀ x', ‖A x' - (ae.dy ∘ ae.mTo ∘ ae.ex) x'‖ ≤ δ) ∧
      (∀ v₁ v₂, ‖v₁ - v₂‖ ≤ ‖(ae.ey ∘ ae.dy) v₁ - (ae.ey ∘ ae.dy) v₂‖) ∧
      y = A x + ε ∧ y ∈ S ∧ ae.dy zHat ∈ S ∧
      IsObsLatentMin ae P (P y) zHat ∧
      ‖y - (ae.dy ∘ ae.mTo ∘ ae.ex) x‖ ≤ δ ∧
      ¬ (‖lsiObsRecon ae zHat - x‖ ≤
        Ldx * (LmFrom * Ley * ((βP / αP) * εy + δ) + γm) + εx) := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {w | w 0 = 0 ∨ w 0 = 11 / 2}
  let x : EuclideanSpace ℝ (Fin 1) := toEuclid1 (11 / 2)
  let y : EuclideanSpace ℝ (Fin 1) := toEuclid1 (11 / 2)
  let zHat : EuclideanSpace ℝ (Fin 1) := toEuclid1 0
  obtain ⟨hLP, hP, hAutoY, hαP, hαβ, hPRest, hdx, hmFrom, hey,
    hAutoX, hLatentCycle, hSurrogate, hAutoRepre, hyEq, hyS, hdyS, hzHat, hδ⟩ :=
    errAe1_counterexample_props
  have hnot : ¬ (‖lsiObsRecon errAe1 zHat - x‖ ≤
      1 * (1 * 1 * (((1 / 110 : ℝ) / (1 / 110)) * 1 + 1) + 0) + 0) := by
    have hdiff : lsiObsRecon errAe1 zHat - x = toEuclid1 (-(11 / 2)) := by
      ext i; fin_cases i
      simp [errAe1, zHat, x, toEuclid1]
    rw [hdiff, norm_toEuclid1]
    norm_num
  exact ⟨errAe1, id, errMapP1, S, x, y, 0, zHat,
    1, 1 / 110, 1 / 110, 1, 1, 1, 0, 1, 0, 1,
    hLP, hP, hAutoY, hαP, hαβ, hPRest,
    zero_le_one, hdx, zero_le_one, hmFrom, zero_le_one, hey,
    hAutoX, hLatentCycle, hSurrogate, hAutoRepre,
    hyEq, hyS, hdyS, hzHat, hδ, hnot⟩

/-- **Counterexample 1b to Proposition 1 with all maps linear.**
On `X = Z_X = Z_Y = Y_sub = EuclideanSpace ℝ (Fin 1)`, observation manifold
`Yset = {w : EuclideanSpace ℝ (Fin 2) | |w 1| ≤ 1 / 10}`, and noise set
`NoiseSet = {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ ≤ 1 / 10}`, all eight maps
`(e_x, d_x, e_y, d_y, m^→, m^←, P, A)` are linear, the `\delta` surrogate bound holds
universally over all `x'` and all `ε' ∈ NoiseSet`, yet `‖xHat - x‖ = 11 / 2 > 1 / 5`. -/
theorem proposition_counterexample_linear_manifold :
    ∃ (ae : PairedAutoencoder
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      (A : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (Yset NoiseSet S : Set (EuclideanSpace ℝ (Fin 2)))
      (x : EuclideanSpace ℝ (Fin 1)) (y ε : EuclideanSpace ℝ (Fin 2))
      (zHat : EuclideanSpace ℝ (Fin 1))
      (LP αP βP Ldx LmFrom Ley εx εy γm δ : ℝ),
      0 ≤ LP ∧
      (∀ w₁ ∈ Yset, ∀ w₂ ∈ Yset, ‖P w₁ - P w₂‖ ≤ LP * ‖w₁ - w₂‖) ∧
      (∀ w ∈ Yset, ‖(ae.dy ∘ ae.ey) w - w‖ ≤ εy) ∧
      0 < αP ∧ αP ≤ βP ∧
      (∀ w₁ ∈ S, ∀ w₂ ∈ S,
        αP * ‖w₁ - w₂‖ ≤ ‖P w₁ - P w₂‖ ∧ ‖P w₁ - P w₂‖ ≤ βP * ‖w₁ - w₂‖) ∧
      0 ≤ Ldx ∧ (∀ z₁ z₂, ‖ae.dx z₁ - ae.dx z₂‖ ≤ Ldx * ‖z₁ - z₂‖) ∧
      0 ≤ LmFrom ∧ (∀ z₁ z₂, ‖ae.mFrom z₁ - ae.mFrom z₂‖ ≤ LmFrom * ‖z₁ - z₂‖) ∧
      0 ≤ Ley ∧ (∀ w₁ ∈ Yset, ∀ w₂ ∈ Yset, ‖ae.ey w₁ - ae.ey w₂‖ ≤ Ley * ‖w₁ - w₂‖) ∧
      (∀ t, ‖(ae.dx ∘ ae.ex) t - t‖ ≤ εx) ∧
      (∀ t, ‖(ae.mFrom ∘ ae.mTo) t - t‖ ≤ γm) ∧
      (∀ x', ∀ ε' ∈ NoiseSet, ‖(A x' + ε') - (ae.dy ∘ ae.mTo ∘ ae.ex) x'‖ ≤ δ) ∧
      (∀ v₁ v₂, ‖v₁ - v₂‖ ≤ ‖(ae.ey ∘ ae.dy) v₁ - (ae.ey ∘ ae.dy) v₂‖) ∧
      y = A x + ε ∧ ε ∈ NoiseSet ∧ y ∈ Yset ∧ y ∈ S ∧
      ae.dy zHat ∈ Yset ∧ ae.dy zHat ∈ S ∧
      IsObsLatentMin ae P (P y) zHat ∧
      ¬ (‖lsiObsRecon ae zHat - x‖ ≤
        Ldx * (LmFrom * Ley * ((βP / αP) * εy + δ) + γm) + εx) := by
  let ae : PairedAutoencoder
      (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) :=
    { ex := id
      dx := id
      ey := fun w ↦ toEuclid1 (w 0)
      dy := fun v ↦ toEuclid2 (v 0) 0
      mTo := id
      mFrom := id }
  let A : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun t ↦ toEuclid2 (t 0) 0
  let P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun w ↦ toEuclid1 (w 1)
  let Yset : Set (EuclideanSpace ℝ (Fin 2)) := {w | |w 1| ≤ 1 / 10}
  let NoiseSet : Set (EuclideanSpace ℝ (Fin 2)) := {v | ‖v‖ ≤ 1 / 10}
  let x : EuclideanSpace ℝ (Fin 1) := toEuclid1 (11 / 2)
  let y : EuclideanSpace ℝ (Fin 2) := toEuclid2 (11 / 2) (1 / 10)
  let ε : EuclideanSpace ℝ (Fin 2) := toEuclid2 0 (1 / 10)
  let zHat : EuclideanSpace ℝ (Fin 1) := toEuclid1 0
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {w | w = y ∨ w = ae.dy zHat}
  let d : ℝ := √((11 / 2 : ℝ) ^ 2 + (1 / 10 : ℝ) ^ 2)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
  let αP : ℝ := (1 / 10) / d
  have hP : ∀ w₁ ∈ Yset, ∀ w₂ ∈ Yset, ‖P w₁ - P w₂‖ ≤ 1 * ‖w₁ - w₂‖ := by
    intro w₁ _ w₂ _
    have hp : P w₁ - P w₂ = toEuclid1 (w₁ 1 - w₂ 1) := by
      ext i; fin_cases i; rfl
    rw [hp, norm_toEuclid1, one_mul]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w₁ - w₂) 1
  have hAutoY : ∀ w ∈ Yset, ‖(ae.dy ∘ ae.ey) w - w‖ ≤ 1 / 10 := by
    intro w hw
    have hdiff : (ae.dy ∘ ae.ey) w - w = toEuclid2 0 (-w 1) := by
      ext i; fin_cases i <;> simp [ae, toEuclid1, toEuclid2]
    rw [hdiff, norm_toEuclid2]
    have hsq : (0 : ℝ) ^ 2 + (-w 1) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
      have habs : |w 1| ≤ 1 / 10 := hw
      rw [zero_pow two_ne_zero, zero_add, neg_sq, ← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (w 1)]) habs
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, hsq⟩
  have hPRest : ∀ w₁ ∈ S, ∀ w₂ ∈ S,
      αP * ‖w₁ - w₂‖ ≤ ‖P w₁ - P w₂‖ ∧ ‖P w₁ - P w₂‖ ≤ αP * ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂
    have hy_dy : ‖y - ae.dy zHat‖ = d := by
      have hdiff : y - ae.dy zHat = toEuclid2 (11 / 2) (1 / 10) := by
        ext i; fin_cases i <;> simp [y, ae, zHat, toEuclid1, toEuclid2]
      rw [hdiff, norm_toEuclid2]
    have hPy_dy : ‖P y - P (ae.dy zHat)‖ = 1 / 10 := by
      have hdiff : P y - P (ae.dy zHat) = toEuclid1 (1 / 10) := by
        ext i; fin_cases i; simp [P, y, ae, zHat, toEuclid1, toEuclid2]
      rw [hdiff, norm_toEuclid1]
      norm_num
    rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl
    · simp
    · rw [hy_dy, hPy_dy, div_mul_cancel₀ _ hd_pos.ne']
      exact ⟨le_rfl, le_rfl⟩
    · rw [norm_sub_rev (ae.dy zHat) y, norm_sub_rev (P (ae.dy zHat)) (P y),
        hy_dy, hPy_dy, div_mul_cancel₀ _ hd_pos.ne']
      exact ⟨le_rfl, le_rfl⟩
    · simp
  have hLipId : ∀ u v : EuclideanSpace ℝ (Fin 1), ‖u - v‖ ≤ 1 * ‖u - v‖ :=
    fun u v ↦ by rw [one_mul]
  have hIdZero : ∀ u : EuclideanSpace ℝ (Fin 1), ‖u - u‖ ≤ 0 :=
    fun u ↦ by rw [sub_self, norm_zero]
  have hey : ∀ w₁ ∈ Yset, ∀ w₂ ∈ Yset, ‖ae.ey w₁ - ae.ey w₂‖ ≤ 1 * ‖w₁ - w₂‖ := by
    intro w₁ _ w₂ _
    have he : ae.ey w₁ - ae.ey w₂ = toEuclid1 (w₁ 0 - w₂ 0) := by
      ext i; fin_cases i; rfl
    rw [he, norm_toEuclid1, one_mul]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w₁ - w₂) 0
  have hSurrogate :
      ∀ x', ∀ ε' ∈ NoiseSet, ‖(A x' + ε') - (ae.dy ∘ ae.mTo ∘ ae.ex) x'‖ ≤ 1 / 10 := by
    intro x' ε' hε'
    have hdiff : (A x' + ε') - (ae.dy ∘ ae.mTo ∘ ae.ex) x' = ε' := by
      ext i; fin_cases i <;> simp [A, ae, toEuclid2]
    rw [hdiff]
    exact hε'
  have hAutoRepre : ∀ v₁ v₂ : EuclideanSpace ℝ (Fin 1),
      ‖v₁ - v₂‖ ≤ ‖(ae.ey ∘ ae.dy) v₁ - (ae.ey ∘ ae.dy) v₂‖ := by
    intro v₁ v₂
    have hcomp : (ae.ey ∘ ae.dy) v₁ - (ae.ey ∘ ae.dy) v₂ = v₁ - v₂ := by
      ext i; fin_cases i; rfl
    rw [hcomp]
  have hyEq : y = A x + ε := by
    ext i; fin_cases i <;> simp [A, x, y, ε, toEuclid1, toEuclid2]
  have hεMem : ε ∈ NoiseSet := by
    change ‖ε‖ ≤ 1 / 10
    have hε : ε = toEuclid2 0 (1 / 10) := rfl
    rw [hε, norm_toEuclid2, Real.sqrt_le_iff]
    constructor <;> norm_num
  have hyY : y ∈ Yset := by
    change |y 1| ≤ 1 / 10
    simp [y, toEuclid2]
  have hdyY : ae.dy zHat ∈ Yset := by
    change |(ae.dy zHat) 1| ≤ 1 / 10
    simp [ae, zHat, toEuclid2]
  have hzHat : IsObsLatentMin ae P (P y) zHat := by
    intro zy
    have h1 : P (ae.dy zHat) = 0 := by ext i; fin_cases i; simp [P, ae, zHat, toEuclid1, toEuclid2]
    have h2 : P (ae.dy zy) = 0 := by ext i; fin_cases i; simp [P, ae, toEuclid1, toEuclid2]
    rw [h1, h2]
  have hnot : ¬ (‖lsiObsRecon ae zHat - x‖ ≤
      1 * (1 * 1 * ((αP / αP) * (1 / 10) + 1 / 10) + 0) + 0) := by
    have hdiff : lsiObsRecon ae zHat - x = toEuclid1 (-(11 / 2)) := by
      ext i; fin_cases i; simp [ae, zHat, x, toEuclid1]
    rw [hdiff, norm_toEuclid1, div_self (div_pos (by norm_num) hd_pos).ne']
    norm_num
  exact ⟨ae, A, P, Yset, NoiseSet, S, x, y, ε, zHat,
    1, αP, αP, 1, 1, 1, 0, 1 / 10, 0, 1 / 10,
    zero_le_one, hP, hAutoY, div_pos (by norm_num) hd_pos, le_rfl, hPRest,
    zero_le_one, hLipId, zero_le_one, hLipId, zero_le_one, hey,
    hIdZero, hIdZero, hSurrogate, hAutoRepre,
    hyEq, hεMem, hyY, Or.inl rfl, hdyY, Or.inr rfl, hzHat, hnot⟩

private noncomputable def errP2 (w : ℝ) : ℝ :=
  if w ≤ 2 then w else 2 + 10 * (w - 2)

private lemma errP2_lip (a b : ℝ) : |errP2 a - errP2 b| ≤ 10 * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm a b, abs_sub_comm (errP2 a) (errP2 b)]
    exact this b a (le_of_not_ge hab)
  rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab), abs_le]
  simp only [errP2]
  split_ifs <;> constructor <;> linarith

/-- **Counterexample 2 to Statement 2, isolating `A(xHat) ∉ S`.**
On `EuclideanSpace ℝ (Fin 1)`, even when `(d_y ∘ e_y)(y) ∈ S` also holds (so Proposition 1 holds),
the forward image `A(xHat) = 4` lies outside `S = (-∞, 2]`, giving
`‖P(A(xHat)) - P(y)‖ = 20 > 2 = \beta_P * L_A * (...) + \beta_P * ‖\varepsilon‖`. -/
theorem fact_actual_proj_res_counterexample_euclidean :
    ∃ (ae : PairedAutoencoder
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      (A : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (P : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (S : Set (EuclideanSpace ℝ (Fin 1)))
      (x y ε zHat : EuclideanSpace ℝ (Fin 1))
      (LP αP βP LA Ldx LmFrom Ley εx εy γm δ : ℝ),
      0 ≤ LP ∧
      (∀ w₁ w₂, ‖P w₁ - P w₂‖ ≤ LP * ‖w₁ - w₂‖) ∧
      (∀ w, ‖(ae.dy ∘ ae.ey) w - w‖ ≤ εy) ∧
      0 < αP ∧ αP ≤ βP ∧
      (∀ w₁ ∈ S, ∀ w₂ ∈ S,
        αP * ‖w₁ - w₂‖ ≤ ‖P w₁ - P w₂‖ ∧ ‖P w₁ - P w₂‖ ≤ βP * ‖w₁ - w₂‖) ∧
      0 ≤ Ldx ∧ (∀ z₁ z₂, ‖ae.dx z₁ - ae.dx z₂‖ ≤ Ldx * ‖z₁ - z₂‖) ∧
      0 ≤ LmFrom ∧ (∀ z₁ z₂, ‖ae.mFrom z₁ - ae.mFrom z₂‖ ≤ LmFrom * ‖z₁ - z₂‖) ∧
      0 ≤ Ley ∧ (∀ w₁ w₂, ‖ae.ey w₁ - ae.ey w₂‖ ≤ Ley * ‖w₁ - w₂‖) ∧
      (∀ t, ‖(ae.dx ∘ ae.ex) t - t‖ ≤ εx) ∧
      (∀ t, ‖(ae.mFrom ∘ ae.mTo) t - t‖ ≤ γm) ∧
      (∀ x', ‖A x' - (ae.dy ∘ ae.mTo ∘ ae.ex) x'‖ ≤ δ) ∧
      (∀ v₁ v₂, ‖v₁ - v₂‖ ≤ ‖(ae.ey ∘ ae.dy) v₁ - (ae.ey ∘ ae.dy) v₂‖) ∧
      0 ≤ LA ∧ (∀ x₁ x₂, ‖A x₁ - A x₂‖ ≤ LA * ‖x₁ - x₂‖) ∧
      y = A x + ε ∧ y ∈ S ∧ ae.dy zHat ∈ S ∧ (ae.dy ∘ ae.ey) y ∈ S ∧
      IsObsLatentMin ae P (P y) zHat ∧
      ‖y - (ae.dy ∘ ae.mTo ∘ ae.ex) x‖ ≤ δ ∧
      ¬ (‖P (A (lsiObsRecon ae zHat)) - P y‖ ≤
        βP * LA * (Ldx * (LmFrom * Ley * ((βP / αP) * εy + δ) + γm) + εx) + βP * ‖ε‖) := by
  let ae : PairedAutoencoder
      (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) :=
    { ex := id, dx := id, ey := id, dy := id, mTo := id, mFrom := id }
  let A : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun t ↦ toEuclid1 (t 0 + 2)
  let P : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun w ↦ toEuclid1 (errP2 (w 0))
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {w | w 0 ≤ 2}
  let x : EuclideanSpace ℝ (Fin 1) := toEuclid1 0
  let y : EuclideanSpace ℝ (Fin 1) := toEuclid1 2
  let zHat : EuclideanSpace ℝ (Fin 1) := toEuclid1 2
  have hP : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 1), ‖P w₁ - P w₂‖ ≤ 10 * ‖w₁ - w₂‖ := by
    intro w₁ w₂
    have hp : P w₁ - P w₂ = toEuclid1 (errP2 (w₁ 0) - errP2 (w₂ 0)) := by
      ext i; fin_cases i; rfl
    have hw : w₁ - w₂ = toEuclid1 (w₁ 0 - w₂ 0) := by ext i; fin_cases i; rfl
    rw [hp, hw, norm_toEuclid1, norm_toEuclid1]
    exact errP2_lip (w₁ 0) (w₂ 0)
  have hPRest : ∀ w₁ ∈ S, ∀ w₂ ∈ S,
      (1 : ℝ) * ‖w₁ - w₂‖ ≤ ‖P w₁ - P w₂‖ ∧ ‖P w₁ - P w₂‖ ≤ (1 : ℝ) * ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂
    have h1 : P w₁ = w₁ := by
      ext i; fin_cases i; simp [P, toEuclid1, errP2, show w₁ 0 ≤ 2 from hw₁]
    have h2 : P w₂ = w₂ := by
      ext i; fin_cases i; simp [P, toEuclid1, errP2, show w₂ 0 ≤ 2 from hw₂]
    rw [h1, h2, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  have hLipId : ∀ u v : EuclideanSpace ℝ (Fin 1), ‖u - v‖ ≤ 1 * ‖u - v‖ :=
    fun u v ↦ by rw [one_mul]
  have hIdZero : ∀ u : EuclideanSpace ℝ (Fin 1), ‖u - u‖ ≤ 0 :=
    fun u ↦ by rw [sub_self, norm_zero]
  have hSurrogate : ∀ x' : EuclideanSpace ℝ (Fin 1),
      ‖A x' - (ae.dy ∘ ae.mTo ∘ ae.ex) x'‖ ≤ 2 := by
    intro x'
    have hdiff : A x' - (ae.dy ∘ ae.mTo ∘ ae.ex) x' = toEuclid1 2 := by
      ext i; fin_cases i; simp [A, ae, toEuclid1]
    rw [hdiff, norm_toEuclid1]
    norm_num
  have hδ : ‖y - (ae.dy ∘ ae.mTo ∘ ae.ex) x‖ ≤ 2 := by
    have hdiff : y - (ae.dy ∘ ae.mTo ∘ ae.ex) x = toEuclid1 2 := by
      ext i; fin_cases i; simp [ae, x, y, toEuclid1]
    rw [hdiff, norm_toEuclid1]
    norm_num
  have hA : ∀ x₁ x₂ : EuclideanSpace ℝ (Fin 1), ‖A x₁ - A x₂‖ ≤ 1 * ‖x₁ - x₂‖ := by
    intro x₁ x₂
    have ha : A x₁ - A x₂ = x₁ - x₂ := by
      ext i; fin_cases i; simp [A, toEuclid1]
    rw [ha, one_mul]
  have hyEq : y = A x + 0 := by
    ext i; fin_cases i; simp [A, x, y, toEuclid1]
  have hyS : y ∈ S := by
    change y 0 ≤ 2
    simp [y, toEuclid1]
  have hzHat : IsObsLatentMin ae P (P y) zHat := by
    intro zy
    have hdy : ae.dy zHat = y := rfl
    rw [hdy, sub_self, norm_zero]
    exact norm_nonneg _
  have hnot : ¬ (‖P (A (lsiObsRecon ae zHat)) - P y‖ ≤
      1 * 1 * (1 * (1 * 1 * ((1 / 1) * 0 + 2) + 0) + 0) +
        1 * ‖(0 : EuclideanSpace ℝ (Fin 1))‖) := by
    have hdiff : P (A (lsiObsRecon ae zHat)) - P y = toEuclid1 20 := by
      ext i; fin_cases i
      simp [ae, A, P, zHat, y, toEuclid1, errP2]
      norm_num
    rw [hdiff, norm_toEuclid1, norm_zero]
    norm_num
  exact ⟨ae, A, P, S, x, y, 0, zHat,
    10, 1, 1, 1, 1, 1, 1, 0, 0, 0, 2,
    by norm_num, hP, hIdZero, zero_lt_one, le_rfl, hPRest,
    zero_le_one, hLipId, zero_le_one, hLipId, zero_le_one, hLipId,
    hIdZero, hIdZero, hSurrogate, fun _ _ ↦ le_rfl,
    zero_le_one, hA, hyEq, hyS, hyS, hyS, hzHat, hδ, hnot⟩

/-- **Counterexample 2b to Statement 2,
isolating `(d_y ∘ e_y)(y) ∉ S`.**
On `EuclideanSpace ℝ (Fin 1)`, even when `A(xHat) ∈ S` holds (`A(xHat) = 0 ∈ S`), omitting
`(d_y ∘ e_y)(y) ∈ S` causes Statement 2's bound to fail
(`‖P(A(xHat)) - P(y)‖ = 1 / 20 > 1 / 55`). -/
theorem fact_actual_proj_res_unrepaired_counterexample :
    ∃ (ae : PairedAutoencoder
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      (A : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (P : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (S : Set (EuclideanSpace ℝ (Fin 1)))
      (x y ε zHat : EuclideanSpace ℝ (Fin 1))
      (LP αP βP LA Ldx LmFrom Ley εx εy γm δ : ℝ),
      0 ≤ LP ∧
      (∀ w₁ w₂, ‖P w₁ - P w₂‖ ≤ LP * ‖w₁ - w₂‖) ∧
      (∀ w, ‖(ae.dy ∘ ae.ey) w - w‖ ≤ εy) ∧
      0 < αP ∧ αP ≤ βP ∧
      (∀ w₁ ∈ S, ∀ w₂ ∈ S,
        αP * ‖w₁ - w₂‖ ≤ ‖P w₁ - P w₂‖ ∧ ‖P w₁ - P w₂‖ ≤ βP * ‖w₁ - w₂‖) ∧
      0 ≤ Ldx ∧ (∀ z₁ z₂, ‖ae.dx z₁ - ae.dx z₂‖ ≤ Ldx * ‖z₁ - z₂‖) ∧
      0 ≤ LmFrom ∧ (∀ z₁ z₂, ‖ae.mFrom z₁ - ae.mFrom z₂‖ ≤ LmFrom * ‖z₁ - z₂‖) ∧
      0 ≤ Ley ∧ (∀ w₁ w₂, ‖ae.ey w₁ - ae.ey w₂‖ ≤ Ley * ‖w₁ - w₂‖) ∧
      (∀ t, ‖(ae.dx ∘ ae.ex) t - t‖ ≤ εx) ∧
      (∀ t, ‖(ae.mFrom ∘ ae.mTo) t - t‖ ≤ γm) ∧
      (∀ x', ‖A x' - (ae.dy ∘ ae.mTo ∘ ae.ex) x'‖ ≤ δ) ∧
      (∀ v₁ v₂, ‖v₁ - v₂‖ ≤ ‖(ae.ey ∘ ae.dy) v₁ - (ae.ey ∘ ae.dy) v₂‖) ∧
      0 ≤ LA ∧ (∀ x₁ x₂, ‖A x₁ - A x₂‖ ≤ LA * ‖x₁ - x₂‖) ∧
      y = A x + ε ∧ y ∈ S ∧ ae.dy zHat ∈ S ∧ A (lsiObsRecon ae zHat) ∈ S ∧
      IsObsLatentMin ae P (P y) zHat ∧
      ‖y - (ae.dy ∘ ae.mTo ∘ ae.ex) x‖ ≤ δ ∧
      ¬ (‖P (A (lsiObsRecon ae zHat)) - P y‖ ≤
        βP * LA * (Ldx * (LmFrom * Ley * ((βP / αP) * εy + δ) + γm) + εx) + βP * ‖ε‖) := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {w | w 0 = 0 ∨ w 0 = 11 / 2}
  let x : EuclideanSpace ℝ (Fin 1) := toEuclid1 (11 / 2)
  let y : EuclideanSpace ℝ (Fin 1) := toEuclid1 (11 / 2)
  let zHat : EuclideanSpace ℝ (Fin 1) := toEuclid1 0
  obtain ⟨hLP, hP, hAutoY, hαP, hαβ, hPRest, hdx, hmFrom, hey,
    hAutoX, hLatentCycle, hSurrogate, hAutoRepre, hyEq, hyS, hdyS, hzHat, hδ⟩ :=
    errAe1_counterexample_props
  have hnot : ¬ (‖errMapP1 (id (lsiObsRecon errAe1 zHat)) - errMapP1 y‖ ≤
      (1 / 110 : ℝ) * 1 * (1 * (1 * 1 * (((1 / 110 : ℝ) / (1 / 110)) * 1 + 1) + 0) + 0) +
        (1 / 110 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 1))‖) := by
    have hdiff : errMapP1 (id (lsiObsRecon errAe1 zHat)) - errMapP1 y =
        toEuclid1 (-(1 / 20)) := by
      ext i; fin_cases i
      simp [errAe1, errMapP1, zHat, y, toEuclid1, errP1]
      norm_num
    rw [hdiff, norm_toEuclid1, norm_zero]
    norm_num
  have hAxHatS : id (lsiObsRecon errAe1 zHat) ∈ S :=
    Or.inl (by simp [errAe1, zHat, toEuclid1])
  exact ⟨errAe1, id, errMapP1, S, x, y, 0, zHat,
    1, 1 / 110, 1 / 110, 1, 1, 1, 1, 0, 1, 0, 1,
    hLP, hP, hAutoY, hαP, hαβ, hPRest,
    zero_le_one, hdx, zero_le_one, hmFrom, zero_le_one, hey,
    hAutoX, hLatentCycle, hSurrogate, hAutoRepre,
    zero_le_one, hdx,
    hyEq, hyS, hdyS, hAxHatS, hzHat, hδ, hnot⟩

end Papers.arxiv_2601_11397
