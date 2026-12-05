module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Noncommutative
   Spherical Codes", arXiv:2602.01638 (v1), https://arxiv.org/abs/2602.01638 (DOI:
   10.26117/2079-6641-2025-52-3-44-52). Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Geometry.Sphere.SphericalCode

/-!
# Classical Spherical Codes and Linear Programming Bounds

Formalization of Section 1 of K. Mahesh Krishna, *Noncommutative Spherical Codes*,
arXiv:2602.01638v1 (`CODES.tex`, lines 97–175), recalling the
canonical spherical-code, Gegenbauer, Delsarte–Goethals–Seidel LP, and Pfender machinery from
`PaperLib.Geometry.Sphere.SphericalCode` into `Papers.arxiv_2602_01638` together with the
section's concrete witnesses and polarization counterexample.

## Main declarations

All declarations live in `namespace Papers.arxiv_2602_01638`:

* **Spherical codes, extremal size, and chordal distance**:
  `Papers.arxiv_2602_01638.IsSphericalCode`,
  `Papers.arxiv_2602_01638.sphericalCodeMax`,
  `Papers.arxiv_2602_01638.kissingNumber`,
  `Papers.arxiv_2602_01638.real_inner_eq_two_sub_norm_sq_div_two`,
  `Papers.arxiv_2602_01638.exists_real_inner_ne_two_sub_norm_sq_div_two`,
  `Papers.arxiv_2602_01638.isSphericalCode_iff_norm_sub_ge`,
  `Papers.arxiv_2602_01638.bddAbove_sphericalCodeCards`,
  `Papers.arxiv_2602_01638.not_bddAbove_sphericalCodeCards_zero`,
  `Papers.arxiv_2602_01638.card_le_sphericalCodeMax`,
  `Papers.arxiv_2602_01638.sphericalCodeMax_one_pi_div_three`.
* **Gegenbauer correspondence**:
  `Papers.arxiv_2602_01638.sphericalGegenbauerPoly_eval_recurrence_codes`,
  `Papers.arxiv_2602_01638.integral_sphericalGegenbauerPoly_mul_eq_zero`.
* **Delsarte–Goethals–Seidel LP bound and hexagon tightness**:
  `Papers.arxiv_2602_01638.delsarte_lp_bound_sphericalCode`,
  `Papers.arxiv_2602_01638.delsarte_lp_bound_sphericalCode_dim`,
  `Papers.arxiv_2602_01638.isSphericalCode_hexagon`,
  `Papers.arxiv_2602_01638.sphericalCodeMax_two_pi_div_three`.
* **Pfender bound and tightness witness**:
  `Papers.arxiv_2602_01638.pfender_bound_sphericalCode_on_Icc`,
  `Papers.arxiv_2602_01638.pfender_bound_sphericalCode_inv_on_Icc`,
  `Papers.arxiv_2602_01638.pfender_bound_sphericalCode`,
  `Papers.arxiv_2602_01638.pfender_bound_sphericalCode_inv`,
  `Papers.arxiv_2602_01638.exists_tight_pfender_classical_witness`.

## Source correspondence

* `CODES.tex`, Section 1 (`lines 97–175`):
  - Eq. (1) (`lines 108–111`): `Papers.arxiv_2602_01638.IsSphericalCode`.
  - Unnumbered polarization and chordal-distance displays following Eq. (1) (`lines 112–119`):
    `Papers.arxiv_2602_01638.real_inner_eq_two_sub_norm_sq_div_two`,
    `Papers.arxiv_2602_01638.exists_real_inner_ne_two_sub_norm_sq_div_two`, and
    `Papers.arxiv_2602_01638.isSphericalCode_iff_norm_sub_ge`.
  - Problem 1.1 (`lines 121–125`):
    `Papers.arxiv_2602_01638.sphericalCodeMax`,
    `Papers.arxiv_2602_01638.kissingNumber`,
    `Papers.arxiv_2602_01638.bddAbove_sphericalCodeCards`,
    `Papers.arxiv_2602_01638.not_bddAbove_sphericalCodeCards_zero`,
    `Papers.arxiv_2602_01638.card_le_sphericalCodeMax`, and
    `Papers.arxiv_2602_01638.sphericalCodeMax_one_pi_div_three`.
  - Gegenbauer recurrence and weight orthogonality (`lines 126–136`, under `2 ≤ n` where the
    recurrence denominators and integrable weight are defined):
    `Papers.arxiv_2602_01638.sphericalGegenbauerPoly_eval_recurrence_codes` and
    `Papers.arxiv_2602_01638.integral_sphericalGegenbauerPoly_mul_eq_zero`.
  - Theorem 1.2 (`lines 137–155`) & kissing number on `S^1` (`line 124`):
    `Papers.arxiv_2602_01638.delsarte_lp_bound_sphericalCode` (literal `G_k^{(n)}` form for
    `2 ≤ n`), `Papers.arxiv_2602_01638.delsarte_lp_bound_sphericalCode_dim` (ambient-dimension
    `G_k^{(d)}` form for `2 ≤ d`), `Papers.arxiv_2602_01638.isSphericalCode_hexagon`, and
    `Papers.arxiv_2602_01638.sphericalCodeMax_two_pi_div_three`.
  - Theorem 1.3 (`lines 157–171`):
    `Papers.arxiv_2602_01638.pfender_bound_sphericalCode_on_Icc`,
    `Papers.arxiv_2602_01638.pfender_bound_sphericalCode_inv_on_Icc`,
    `Papers.arxiv_2602_01638.pfender_bound_sphericalCode`,
    `Papers.arxiv_2602_01638.pfender_bound_sphericalCode_inv`, and
    `Papers.arxiv_2602_01638.exists_tight_pfender_classical_witness`.
-/

public section

namespace Papers.arxiv_2602_01638

open Polynomial
open scoped RealInnerProductSpace

section SphericalCode

/-- A `(d, n, θ)`-spherical code in `EuclideanSpace ℝ (Fin d)`: an indexed family `τ` of `n`
unit vectors whose pairwise distinct inner products are bounded above by `Real.cos θ`. -/
abbrev IsSphericalCode (d n : ℕ) (θ : ℝ) (τ : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  InnerProductGeometry.IsSphericalCode θ τ

/-- The maximum cardinality `n` of a `(d, n, θ)`-spherical code in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable abbrev sphericalCodeMax (d : ℕ) (θ : ℝ) : ℕ :=
  InnerProductGeometry.sphericalCodeMax d θ

/-- The classical kissing number `K(d) = A(d, π / 3)` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable abbrev kissingNumber (d : ℕ) : ℕ :=
  InnerProductGeometry.kissingNumber d

/-- Unit-vector polarization identity: if `‖τ‖ = 1` and `‖ω‖ = 1` in a real inner product space,
then `⟪τ, ω⟫ = (2 - ‖τ - ω‖ ^ 2) / 2`. -/
theorem real_inner_eq_two_sub_norm_sq_div_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {τ ω : E} (hτ : ‖τ‖ = 1) (hω : ‖ω‖ = 1) :
    ⟪τ, ω⟫ = (2 - ‖τ - ω‖ ^ 2) / 2 :=
  InnerProductGeometry.inner_eq_two_sub_norm_sub_sq_div_two hτ hω

/-- Counterexample showing that the unguarded identity `⟪τ, ω⟫ = (2 - ‖τ - ω‖ ^ 2) / 2` fails
without the unit-norm hypotheses `‖τ‖ = ‖ω‖ = 1` (at `τ = ω = 0` in `EuclideanSpace ℝ (Fin 1)`). -/
theorem exists_real_inner_ne_two_sub_norm_sq_div_two :
    ∃ τ ω : EuclideanSpace ℝ (Fin 1), ⟪τ, ω⟫ ≠ (2 - ‖τ - ω‖ ^ 2) / 2 :=
  ⟨0, 0, by norm_num⟩

/-- Chordal-distance characterization of spherical codes: `τ` is a `(d, n, θ)`-spherical code iff
each `τ j` has norm `1` and `‖τ j - τ k‖ ≥ √(2(1 - cos θ))` for all `j ≠ k`. -/
theorem isSphericalCode_iff_norm_sub_ge {d n : ℕ} {θ : ℝ}
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} :
    IsSphericalCode d n θ τ ↔
      (∀ j, ‖τ j‖ = 1) ∧
        ∀ j k, j ≠ k → Real.sqrt (2 * (1 - Real.cos θ)) ≤ ‖τ j - τ k‖ :=
  InnerProductGeometry.isSphericalCode_iff_norm_sub θ τ

/-- When `Real.cos θ < 1`, the set of cardinalities of `(d, n, θ)`-spherical codes in
`EuclideanSpace ℝ (Fin d)` is bounded above. -/
theorem bddAbove_sphericalCodeCards {d : ℕ} {θ : ℝ} (hθ : Real.cos θ < 1) :
    BddAbove {n : ℕ | ∃ τ : Fin n → EuclideanSpace ℝ (Fin d), IsSphericalCode d n θ τ} :=
  InnerProductGeometry.bddAbove_admitsSphericalCode_of_cos_lt_one hθ

/-- Sharpness witness: when `θ = 0` (`Real.cos 0 = 1`) and `1 ≤ d`, repeated unit vectors form
`(d, n, 0)`-spherical codes for every `n : ℕ`, so the cardinalities are unbounded above. -/
theorem not_bddAbove_sphericalCodeCards_zero {d : ℕ} (hd : 1 ≤ d) :
    ¬ BddAbove {n : ℕ | ∃ τ : Fin n → EuclideanSpace ℝ (Fin d), IsSphericalCode d n 0 τ} := by
  rintro ⟨M, hM⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hcode : IsSphericalCode d (M + 1) 0 (fun _ ↦ e₀) := by
    refine ⟨fun _ ↦ he₀, fun _ _ _ ↦ ?_⟩
    rw [real_inner_self_eq_norm_sq, he₀, one_pow, Real.cos_zero]
  exact absurd (hM ⟨fun _ ↦ e₀, hcode⟩) (by omega)

/-- Every `(d, n, θ)`-spherical code with `Real.cos θ < 1` satisfies `n ≤ sphericalCodeMax d θ`. -/
theorem card_le_sphericalCodeMax {d n : ℕ} {θ : ℝ} (hθ : Real.cos θ < 1)
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hτ : IsSphericalCode d n θ τ) :
    n ≤ sphericalCodeMax d θ :=
  InnerProductGeometry.le_sphericalCodeMax_of_cos_lt_one hθ ⟨τ, hτ⟩

/-- The classical kissing number in dimension `1`: `sphericalCodeMax 1 (Real.pi / 3) = 2`. -/
theorem sphericalCodeMax_one_pi_div_three : sphericalCodeMax 1 (Real.pi / 3) = 2 :=
  InnerProductGeometry.kissingNumber_one

end SphericalCode

section Gegenbauer

/-- Pointwise evaluation form of the three-term Gegenbauer recurrence for
`Polynomial.sphericalGegenbauerPoly` matching the standard spherical-code indexing (`2 ≤ n`,
`2 ≤ k`). -/
theorem sphericalGegenbauerPoly_eval_recurrence_codes {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (r : ℝ) :
    (sphericalGegenbauerPoly ℝ n k).eval r =
      ((2 * (k : ℝ) + (n : ℝ) - 4) * r * (sphericalGegenbauerPoly ℝ n (k - 1)).eval r -
        ((k : ℝ) - 1) * (sphericalGegenbauerPoly ℝ n (k - 2)).eval r) /
      ((k : ℝ) + (n : ℝ) - 3) := by
  have hden : (k : ℝ) + (n : ℝ) - 3 ≠ 0 := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [sphericalGegenbauerPoly_rec_ge_two (K := ℝ) (D := n) hk]
  simp only [eval_sub, eval_mul, eval_C, eval_X]
  field_simp [hden]

/-- `L²` orthogonality of distinct normalized spherical Gegenbauer polynomials on `[-1, 1]`
against `(1 - r^2) ^ ((n - 3) / 2)` for all dimensions `2 ≤ n`. -/
theorem integral_sphericalGegenbauerPoly_mul_eq_zero {n : ℕ} (hn : 2 ≤ n) {j k : ℕ}
    (hjk : j ≠ k) :
    ∫ r in (-1 : ℝ)..1,
      (1 - r ^ 2) ^ (((n : ℝ) - 3) / 2) *
        (sphericalGegenbauerPoly ℝ n j).eval r *
        (sphericalGegenbauerPoly ℝ n k).eval r = 0 :=
  Polynomial.integral_sphericalGegenbauerPoly_mul_eq_zero hn hjk

end Gegenbauer

section DelsarteLP

/-- **Delsarte–Goethals–Seidel linear programming bound** (cardinality-indexed `G_k^{(n)}` form):
if `τ` is a `(d, n, θ)`-spherical code with `2 ≤ n` and `P = ∑ k ≤ m, a k * G_k^{(n)}` satisfies
`P(r) ≤ 0` on `[-1, cos θ]`, `0 < a 0`, and `0 ≤ a k` for `1 ≤ k ≤ m`, then `n ≤ P(1) / a 0`. -/
theorem delsarte_lp_bound_sphericalCode {d n m : ℕ} (hn : 2 ≤ n) {θ : ℝ}
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hτ : IsSphericalCode d n θ τ)
    {P : ℝ[X]} {a : ℕ → ℝ}
    (hP_le : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), P.eval r ≤ 0)
    (hP_eq : P = ∑ k ∈ Finset.range (m + 1), C (a k) * sphericalGegenbauerPoly ℝ n k)
    (ha0 : 0 < a 0) (ha : ∀ k ∈ Finset.Icc 1 m, 0 ≤ a k) :
    (n : ℝ) ≤ P.eval 1 / a 0 :=
  hτ.delsarte_lp_bound_card_index hn hP_le hP_eq ha0 fun k hk1 hkm ↦
    ha k (Finset.mem_Icc.mpr ⟨hk1, hkm⟩)

/-- **Delsarte–Goethals–Seidel linear programming bound** (ambient-dimension `G_k^{(d)}` form):
if `τ` is a `(d, n, θ)`-spherical code with `2 ≤ d` and `P = ∑ k ≤ m, a k * G_k^{(d)}` satisfies
`P(r) ≤ 0` on `[-1, cos θ]`, `0 < a 0`, and `0 ≤ a k` for `1 ≤ k ≤ m`, then `n ≤ P(1) / a 0`. -/
theorem delsarte_lp_bound_sphericalCode_dim {d n m : ℕ} (hd : 2 ≤ d) {θ : ℝ}
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hτ : IsSphericalCode d n θ τ)
    {P : ℝ[X]} {a : ℕ → ℝ}
    (hP_le : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), P.eval r ≤ 0)
    (hP_eq : P = ∑ k ∈ Finset.range (m + 1), C (a k) * sphericalGegenbauerPoly ℝ d k)
    (ha0 : 0 < a 0) (ha : ∀ k ∈ Finset.Icc 1 m, 0 ≤ a k) :
    (n : ℝ) ≤ P.eval 1 / a 0 :=
  hτ.euclidean_delsarte_lp_bound hd hP_le hP_eq ha0 fun k hk1 hkm ↦
    ha k (Finset.mem_Icc.mpr ⟨hk1, hkm⟩)

/-- Regular hexagon witness on the unit circle `S^1 ⊂ EuclideanSpace ℝ (Fin 2)`: the six roots
of unity `(cos(jπ/3), sin(jπ/3))` form a `(2, 6, π / 3)`-spherical code. -/
theorem isSphericalCode_hexagon :
    IsSphericalCode 2 6 (Real.pi / 3)
      (fun j : Fin 6 ↦
        !₂[Real.cos ((j : ℝ) * (Real.pi / 3)), Real.sin ((j : ℝ) * (Real.pi / 3))]) := by
  let τ : Fin 6 → EuclideanSpace ℝ (Fin 2) := fun j ↦
    !₂[Real.cos ((j : ℝ) * (Real.pi / 3)), Real.sin ((j : ℝ) * (Real.pi / 3))]
  refine ⟨fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · have hsq : ‖τ j‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [τ]
    nlinarith [norm_nonneg (τ j)]
  · have hdot : ⟪τ j, τ k⟫ = Real.cos (((j : ℝ) - (k : ℝ)) * (Real.pi / 3)) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simpa [τ, RCLike.inner_apply, sub_mul, mul_comm] using
        (Real.cos_sub ((j : ℝ) * (Real.pi / 3)) ((k : ℝ) * (Real.pi / 3))).symm
    rw [hdot]
    let d : ℕ := if j.1 < k.1 then k.1 - j.1 else j.1 - k.1
    have hd_pos : 1 ≤ d := by
      have hne : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
      dsimp only [d]; split_ifs <;> omega
    have hd_le : d ≤ 5 := by
      have hj6 := j.isLt
      have hk6 := k.isLt
      dsimp only [d]; split_ifs <;> omega
    have hcos_d : Real.cos (((j : ℝ) - (k : ℝ)) * (Real.pi / 3)) =
        Real.cos ((d : ℝ) * (Real.pi / 3)) := by
      dsimp only [d]
      split_ifs with hlt
      · rw [← Real.cos_neg, Nat.cast_sub hlt.le]
        congr 1; ring
      · rw [Nat.cast_sub (le_of_not_gt hlt)]
    rw [hcos_d]
    rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5) with h | h | h | h | h <;>
      rw [h]
    · simp
    · rw [show ((2 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by norm_num; ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
    · rw [show ((3 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi by norm_num; ring, Real.cos_pi,
        Real.cos_pi_div_three]
      norm_num
    · rw [show ((4 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi / 3 + Real.pi by norm_num; ring,
        Real.cos_add_pi, Real.cos_pi_div_three]
      norm_num
    · rw [show ((5 : ℕ) : ℝ) * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by norm_num; ring,
        Real.cos_two_pi_sub]

/-- The classical kissing number in dimension `2`: `sphericalCodeMax 2 (Real.pi / 3) = 6`, proved
using the regular hexagon witness and the Delsarte LP polynomial
`3 G_0^{(2)} + 6 G_1^{(2)} + 5 G_2^{(2)} + 3 G_3^{(2)} + G_4^{(2)}`. -/
theorem sphericalCodeMax_two_pi_div_three : sphericalCodeMax 2 (Real.pi / 3) = 6 := by
  have hcos : Real.cos (Real.pi / 3) < 1 := by rw [Real.cos_pi_div_three]; norm_num
  refine le_antisymm ?_ (card_le_sphericalCodeMax hcos isSphericalCode_hexagon)
  refine InnerProductGeometry.sphericalCodeMax_le fun n ⟨τ, hτ⟩ ↦ ?_
  let a : ℕ → ℝ := fun k ↦
    match k with
    | 0 => 3
    | 1 => 6
    | 2 => 5
    | 3 => 3
    | 4 => 1
    | _ => 0
  let P : ℝ[X] := ∑ k ∈ Finset.range 5, C (a k) * sphericalGegenbauerPoly ℝ 2 k
  have hP_eval (r : ℝ) : P.eval r = (r + 1) * (2 * r - 1) * (2 * r + 1) ^ 2 := by
    have hP2 : sphericalGegenbauerPoly ℝ 2 2 = C 2 * X ^ 2 - 1 :=
      sphericalGegenbauerPoly_two_two ℝ
    have hP3 : sphericalGegenbauerPoly ℝ 2 3 =
        C 2 * X * (C 2 * X ^ 2 - 1) - X := by
      rw [sphericalGegenbauerPoly_add_two, sphericalGegenbauerPoly_one, hP2]
      norm_num
    have hP4 : sphericalGegenbauerPoly ℝ 2 4 =
        C 2 * X * (C 2 * X * (C 2 * X ^ 2 - 1) - X) - (C 2 * X ^ 2 - 1) := by
      rw [sphericalGegenbauerPoly_add_two, hP3, hP2]
      norm_num
    dsimp only [P]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    rw [sphericalGegenbauerPoly_zero, sphericalGegenbauerPoly_one, hP2, hP3, hP4]
    simp only [a, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
    ring
  have hP_le : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos (Real.pi / 3)), P.eval r ≤ 0 := fun r hr ↦ by
    rw [Real.cos_pi_div_three] at hr
    rw [hP_eval]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith [hr.1]) (by linarith [hr.2]))
      (sq_nonneg _)
  have ha0 : 0 < a 0 := by norm_num [a]
  have ha : ∀ k ∈ Finset.Icc 1 4, 0 ≤ a k := fun k hk ↦ by
    have hk_mem := Finset.mem_Icc.mp hk
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl <;>
      norm_num [a]
  have hbound := delsarte_lp_bound_sphericalCode_dim (d := 2) (n := n) (m := 4)
    (by omega) hτ hP_le rfl ha0 ha
  have hval : P.eval 1 / a 0 = 6 := by rw [hP_eval]; norm_num [a]
  rw [hval] at hbound
  exact_mod_cast hbound

end DelsarteLP

section PfenderBound

/-- **Pfender bound** (interval-domain form): for a `(d, n, θ)`-spherical code `τ` with `1 ≤ n`,
`0 < c`, and `φ : [-1, 1] → ℝ` satisfying `∑ j, ∑ k, φ ⟪τ j, τ k⟫ ≥ 0` and `φ r + c ≤ 0` for
`r ∈ [-1, cos θ]`, we have `n ≤ (φ 1 + c) / c`. -/
theorem pfender_bound_sphericalCode_on_Icc {d n : ℕ} (hn : 1 ≤ n) {θ c : ℝ} (hc : 0 < c)
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hτ : IsSphericalCode d n θ τ)
    {φ : Set.Icc (-1 : ℝ) 1 → ℝ}
    (hφ_pos : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟨⟪τ j, τ k⟫, hτ.inner_mem_Icc j k⟩)
    (hφ_le : ∀ r : Set.Icc (-1 : ℝ) 1, (r : ℝ) ≤ Real.cos θ → φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ ⟨1, ⟨by norm_num, le_rfl⟩⟩ + c) / c :=
  hτ.pfender_bound hn hc hφ_pos hφ_le

/-- **Pfender bound** (inverse `1 / c` interval-domain form, valid for all `n : ℕ`): under the
hypotheses of the interval Pfender bound together with `φ 1 + c ≤ 1`, we have `n ≤ 1 / c`. -/
theorem pfender_bound_sphericalCode_inv_on_Icc {d n : ℕ} {θ c : ℝ} (hc : 0 < c)
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hτ : IsSphericalCode d n θ τ)
    {φ : Set.Icc (-1 : ℝ) 1 → ℝ}
    (hφ_pos : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟨⟪τ j, τ k⟫, hτ.inner_mem_Icc j k⟩)
    (hφ_le : ∀ r : Set.Icc (-1 : ℝ) 1, (r : ℝ) ≤ Real.cos θ → φ r + c ≤ 0)
    (hφ1 : φ ⟨1, ⟨by norm_num, le_rfl⟩⟩ + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  hτ.pfender_bound_inv hc hφ_pos hφ_le hφ1

/-- **Pfender bound** (`φ : ℝ → ℝ` form): for a `(d, n, θ)`-spherical code `τ` with `1 ≤ n`,
`0 < c`, and `φ : ℝ → ℝ` satisfying `∑ j, ∑ k, φ ⟪τ j, τ k⟫ ≥ 0` and `φ r + c ≤ 0` on
`[-1, cos θ]`, we have `n ≤ (φ 1 + c) / c`. -/
theorem pfender_bound_sphericalCode {d n : ℕ} (hn : 1 ≤ n) {θ c : ℝ} (hc : 0 < c)
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hτ : IsSphericalCode d n θ τ)
    {φ : ℝ → ℝ}
    (hφ_pos : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟪τ j, τ k⟫)
    (hφ_le : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ 1 + c) / c :=
  hτ.pfender_bound_real hn hc hφ_pos hφ_le

/-- **Pfender bound** (inverse `1 / c` form for `φ : ℝ → ℝ`, valid for all `n : ℕ`): if
`∑ j, ∑ k, φ ⟪τ j, τ k⟫ ≥ 0`, `φ r + c ≤ 0` on `[-1, cos θ]`, and `φ 1 + c ≤ 1`, then
`n ≤ 1 / c`. -/
theorem pfender_bound_sphericalCode_inv {d n : ℕ} {θ c : ℝ} (hc : 0 < c)
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hτ : IsSphericalCode d n θ τ)
    {φ : ℝ → ℝ}
    (hφ_pos : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟪τ j, τ k⟫)
    (hφ_le : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), φ r + c ≤ 0)
    (hφ1 : φ 1 + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  hτ.pfender_bound_inv_real hc hφ_pos hφ_le hφ1

/-- **Joint non-vacuity and tightness witness for `pfender_bound_sphericalCode_on_Icc`**: on the
4-point cross-polytope `InnerProductGeometry.crossPolytopeCode 2` in `EuclideanSpace ℝ (Fin 2)`
at `θ = π / 2`, the constant `c = 1` and kernel `φ r = if (r : ℝ) ≤ 0 then -1 else 3` satisfy
every hypothesis of `pfender_bound_sphericalCode_on_Icc` and achieve exact equality
`(4 : ℝ) = (φ 1 + c) / c`. -/
theorem exists_tight_pfender_classical_witness :
    ∃ (τ : Fin 4 → EuclideanSpace ℝ (Fin 2)) (c : ℝ) (φ : Set.Icc (-1 : ℝ) 1 → ℝ)
      (hτ : IsSphericalCode 2 4 (Real.pi / 2) τ),
      0 < c ∧
      (0 ≤ ∑ j : Fin 4, ∑ k : Fin 4, φ ⟨⟪τ j, τ k⟫, hτ.inner_mem_Icc j k⟩) ∧
      (∀ r : Set.Icc (-1 : ℝ) 1, (r : ℝ) ≤ Real.cos (Real.pi / 2) → φ r + c ≤ 0) ∧
      (4 : ℝ) = (φ ⟨1, ⟨by norm_num, le_rfl⟩⟩ + c) / c := by
  classical
  let τ : Fin 4 → EuclideanSpace ℝ (Fin 2) := InnerProductGeometry.crossPolytopeCode 2
  let φ : Set.Icc (-1 : ℝ) 1 → ℝ := fun r ↦ if (r : ℝ) ≤ 0 then -1 else 3
  have hτ : IsSphericalCode 2 4 (Real.pi / 2) τ :=
    InnerProductGeometry.isSphericalCode_crossPolytopeCode 2
  refine ⟨τ, 1, φ, hτ, zero_lt_one, ?_, ?_, ?_⟩
  · have hrow (j : Fin 4) :
        ∑ k : Fin 4, φ ⟨⟪τ j, τ k⟫, hτ.inner_mem_Icc j k⟩ = 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have hdiag : φ ⟨⟪τ j, τ j⟫, hτ.inner_mem_Icc j j⟩ = 3 := by
        have hjj : ⟪τ j, τ j⟫ = 1 := hτ.inner_self_eq_one j
        dsimp only [φ]
        split_ifs with h
        · linarith
        · rfl
      have hoff : ∑ k ∈ Finset.univ.erase j,
          φ ⟨⟪τ j, τ k⟫, hτ.inner_mem_Icc j k⟩ = -3 := by
        have hterm (k : Fin 4) (hk : k ∈ Finset.univ.erase j) :
            φ ⟨⟪τ j, τ k⟫, hτ.inner_mem_Icc j k⟩ = -1 := by
          have hle : ⟪τ j, τ k⟫ ≤ 0 := by
            simpa [Real.cos_pi_div_two] using hτ.inner_le_cos (Finset.ne_of_mem_erase hk).symm
          dsimp only [φ]
          split_ifs
          rfl
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        norm_num
      linarith
    simp [hrow]
  · intro r hr
    rw [Real.cos_pi_div_two] at hr
    dsimp only [φ]
    split_ifs
    norm_num
  · dsimp only [φ]
    split_ifs with h
    · norm_num at h
    · norm_num

end PfenderBound

end Papers.arxiv_2602_01638

end
