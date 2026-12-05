module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Franz Lemmermeyer, "Vieta jumping and small norms in quadratic number fields", arXiv:2601.15229
(v1, 2026-01-21, vieta-buq.tex), https://arxiv.org/abs/2601.15229. Original paper copyright (c)
2026 Franz Lemmermeyer, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.NumberTheory.QuadraticOrder.PellUnits.OrderUnits
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Papers.arxiv_2601_15229.Basic

import Mathlib.Tactic

/-!
# The Role of the Pell Conic

Formalization under standard Lean axioms of the first part of Section 3 of Franz Lemmermeyer,
*Vieta jumping and small norms in quadratic number fields* (`arXiv:2601.15229v1`,
`vieta-buq.tex`, lines 472–597).

## Main declarations

- `Papers.arxiv_2601_15229.imoConicFourEquivPellThree`, `Papers.arxiv_2601_15229.pellThreeFund`,
  `Papers.arxiv_2601_15229.pellThreeFund_isFundamental`,
  `Papers.arxiv_2601_15229.table_TC4_pos_points`,
  `Papers.arxiv_2601_15229.table_TC4_neg_points`,
  `Papers.arxiv_2601_15229.table_TC4_errata_witnesses`.
- `Papers.arxiv_2601_15229.imoConic_discr_mod_four`,
  `Papers.arxiv_2601_15229.imoConicEquivOrderNorm`,
  `Papers.arxiv_2601_15229.instMulActionNormOneUnitsImoConic`,
  `Papers.arxiv_2601_15229.instMulActionPosPellFourImoConic`,
  `Papers.arxiv_2601_15229.normOneUnits_smul_eq_self_imp_eq_one`,
  `Papers.arxiv_2601_15229.posPellFour_smul_eq_self_imp_eq_one`,
  `Papers.arxiv_2601_15229.pellFourUnitGen`, `Papers.arxiv_2601_15229.pellFourUnitGen_smul`,
  `Papers.arxiv_2601_15229.pellThreeFund_smul`,
  `Papers.arxiv_2601_15229.pellThreeFund_smul_two_zero`,
  `Papers.arxiv_2601_15229.pellFourUnitGen_three_eq_sq`.
- `Papers.arxiv_2601_15229.vietaConic_zero_one_iff`,
  `Papers.arxiv_2601_15229.sq_add_sq_eq_one_iff`,
  `Papers.arxiv_2601_15229.vietaConicZeroOneEquivOrderUnits`,
  `Papers.arxiv_2601_15229.vietaConicZeroOneEquivGaussianIntUnits`,
  `Papers.arxiv_2601_15229.vietaConic_one_one_six_iff`,
  `Papers.arxiv_2601_15229.vietaConicOneOneEquivNormOneUnits`,
  `Papers.arxiv_2601_15229.vietaConic_one_one_six_cycle`,
  `Papers.arxiv_2601_15229.pell_solution_of_d_le_neg_two`.

## Source correspondence

- `k = 4` & Table `\label{TC4}` (lines 486–514): `imoConicFourEquivPellThree`, `pellThreeFund`,
  `pellThreeFund_isFundamental`, `table_TC4_pos_points`, `table_TC4_neg_points`,
  `table_TC4_errata_witnesses`.
- Principal homogeneous space & Remark (lines 516–557): `imoConic_discr_mod_four`,
  `imoConicEquivOrderNorm`, `instMulActionNormOneUnitsImoConic`, `instMulActionPosPellFourImoConic`,
  `normOneUnits_smul_eq_self_imp_eq_one`, `posPellFour_smul_eq_self_imp_eq_one`, `pellFourUnitGen`,
  `pellFourUnitGen_smul`, `pellThreeToPosPellFour`, `instMulActionPellThreeImoConicFour`,
  `pellThreeFund_smul`, `pellThreeFund_smul_two_zero`, `imoConicFourEquivPellThree_smul`,
  `pellFourUnitGen_three_eq_sq`.
- Negative discriminants & Fig. `\label{AEll}` (lines 562–597): `vietaConic_zero_one_iff`,
  `sq_add_sq_eq_one_iff`, `card_vietaConic_zero_one`, `vietaConicZeroOneEquivOrderUnits`,
  `vietaConicZeroOneEquivGaussianIntUnits`, `vietaConic_one_one_six_iff`, `card_vietaConic_one_one`,
  `vietaConicOneOneEquivNormOneUnits`, `vietaConic_one_one_six_cycle`,
  `pell_solution_of_d_le_neg_two`.

## Formalization Notes

- Table `\label{TC4}` (lines 496–512, `arXiv:2601.15229v1`): at $k = 3$ left table prints $(82, 30)$
  for $(112, 30)$; for $k \in \{-2, -1, 1, 2, 3\}$ right table prints $(2x - 4y, 2y)$, i.e.
  $(-30, 8), (-8, 2), (0, -2), (2, -8), (8, -30)$, instead of $(2, 8), (0, 2), (-8, -2),
  (-30, -8), (-112, -30)$ (`table_TC4_errata_witnesses`).
- Line 527 (`arXiv:2601.15229v1`): claims that $\varepsilon = \kappa + \sqrt{m} =
  (k + \sqrt{k^2 - 4})/2$ is always the fundamental unit of $\mathbb{Q}(\sqrt{m})$; for $k = 3$
  (discriminant $5$), $\varepsilon = (3 + \sqrt{5})/2 = \varphi^2$ is the square of the norm-$-1$
  golden-ratio unit $\varphi = (1 + \sqrt{5})/2$ in $\mathcal{O}_5$ (`pellFourUnitGen_three_eq_sq`).
- Line 538 (`arXiv:2601.15229v1`): $((a - \kappa b) + b\sqrt{m})(\kappa + \sqrt{m}) =
  (a\kappa - b) + a\sqrt{m}$, not $(b + a\kappa) + a\sqrt{m}$ (`pellFourUnitGen_smul`).
-/

@[expose] public section

namespace Papers.arxiv_2601_15229

/-! ### The `k = 4` bijection and Table `\label{TC4}` -/

private lemma imoConic_four_even {a b : ℤ} (h : imoConic 4 a b) : 2 ∣ a ∧ 2 ∣ b := by
  rw [imoConic_iff] at h
  rcases Int.even_or_odd a with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;>
    rcases Int.even_or_odd b with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · exact ⟨⟨u, by omega⟩, ⟨v, by omega⟩⟩
  all_goals exfalso; have hm := congrArg (· % 4) h; ring_nf at hm; omega

/-- Explicit bijection between integral points on $\mathcal{C}_4$ and Pell solutions
to $x^2 - 3 y^2 = 1$. -/
def imoConicFourEquivPellThree : {z : ℤ × ℤ // imoConic 4 z.1 z.2} ≃ Pell.Solution₁ 3 where
  toFun z :=
    Pell.Solution₁.mk (z.1.1 / 2 - z.1.2) (z.1.2 / 2) <| by
      obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := imoConic_four_even z.2
      have hcon := imoConic_iff.mp z.2
      rw [hA, hB] at hcon
      rw [show z.1.1 / 2 = A by omega, show z.1.2 / 2 = B by omega, hB]
      linarith
  invFun p := ⟨(2 * p.x + 4 * p.y, 2 * p.y), by rw [imoConic_iff]; linear_combination 4 * p.prop⟩
  left_inv z := by
    obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := imoConic_four_even z.2
    ext <;> simp only [Pell.Solution₁.x_mk, Pell.Solution₁.y_mk] <;> omega
  right_inv p := by
    apply Pell.Solution₁.ext <;> dsimp only <;> [rw [Pell.Solution₁.x_mk]; rw [Pell.Solution₁.y_mk]]
      <;> omega

@[simp, grind =] theorem imoConicFourEquivPellThree_apply_x
    (z : {z : ℤ × ℤ // imoConic 4 z.1 z.2}) :
    (imoConicFourEquivPellThree z).x = z.1.1 / 2 - z.1.2 := rfl
@[simp, grind =] theorem imoConicFourEquivPellThree_apply_y
    (z : {z : ℤ × ℤ // imoConic 4 z.1 z.2}) :
    (imoConicFourEquivPellThree z).y = z.1.2 / 2 := rfl
@[simp, grind =] theorem imoConicFourEquivPellThree_symm_apply (p : Pell.Solution₁ 3) :
    (imoConicFourEquivPellThree.symm p).1 = (2 * p.x + 4 * p.y, 2 * p.y) := rfl

/-- Fundamental solution $(2, 1)$ of $x^2 - 3 y^2 = 1$. -/
def pellThreeFund : Pell.Solution₁ 3 := Pell.Solution₁.mk 2 1 (by decide)

theorem pellThreeFund_def : pellThreeFund = Pell.Solution₁.mk 2 1 (by decide) := rfl
@[simp, grind =] theorem pellThreeFund_x : pellThreeFund.x = 2 := rfl
@[simp, grind =] theorem pellThreeFund_y : pellThreeFund.y = 1 := rfl

/-- $(2, 1)$ is the fundamental solution of $x^2 - 3 y^2 = 1$. -/
theorem pellThreeFund_isFundamental : Pell.IsFundamental pellThreeFund :=
  ⟨by decide, by decide, fun {b} hb ↦ by rw [pellThreeFund_x]; omega⟩

private lemma pellThreeFund_zpow_coords :
    pellThreeFund ^ (-2 : ℤ) = Pell.Solution₁.mk 7 (-4) (by decide) ∧
      pellThreeFund ^ (-1 : ℤ) = Pell.Solution₁.mk 2 (-1) (by decide) ∧
      pellThreeFund ^ (0 : ℤ) = Pell.Solution₁.mk 1 0 (by decide) ∧
      pellThreeFund ^ (1 : ℤ) = Pell.Solution₁.mk 2 1 (by decide) ∧
      pellThreeFund ^ (2 : ℤ) = Pell.Solution₁.mk 7 4 (by decide) ∧
      pellThreeFund ^ (3 : ℤ) = Pell.Solution₁.mk 26 15 (by decide) := by
  have h1 : pellThreeFund ^ (1 : ℤ) = Pell.Solution₁.mk 2 1 (by decide) := by rw [zpow_one]; rfl
  have h2 : pellThreeFund ^ (2 : ℤ) = Pell.Solution₁.mk 7 4 (by decide) := by
    calc pellThreeFund ^ (2 : ℤ) = pellThreeFund ^ ((1 : ℤ) + 1) := rfl
      _ = pellThreeFund ^ (1 : ℤ) * pellThreeFund ^ (1 : ℤ) := zpow_add _ _ _
      _ = Pell.Solution₁.mk 7 4 (by decide) := by rw [h1]; ext <;> simp
  have h3 : pellThreeFund ^ (3 : ℤ) = Pell.Solution₁.mk 26 15 (by decide) := by
    calc pellThreeFund ^ (3 : ℤ) = pellThreeFund ^ ((2 : ℤ) + 1) := rfl
      _ = pellThreeFund ^ (2 : ℤ) * pellThreeFund ^ (1 : ℤ) := zpow_add _ _ _
      _ = Pell.Solution₁.mk 26 15 (by decide) := by rw [h2, h1]; ext <;> simp
  have hm1 : pellThreeFund ^ (-1 : ℤ) = Pell.Solution₁.mk 2 (-1) (by decide) := by
    rw [zpow_neg_one]; ext <;> simp
  have hm2 : pellThreeFund ^ (-2 : ℤ) = Pell.Solution₁.mk 7 (-4) (by decide) := by
    calc pellThreeFund ^ (-2 : ℤ) = (pellThreeFund ^ (2 : ℤ))⁻¹ := by rw [← zpow_neg]
      _ = Pell.Solution₁.mk 7 (-4) (by decide) := by rw [h2]; ext <;> simp
  exact ⟨hm2, hm1, by rw [zpow_zero]; ext <;> simp, h1, h2, h3⟩

/-- Corrected positive-branch rows of Table `\label{TC4}` for $k \in \{-2, -1, 0, 1, 2, 3\}$. -/
theorem table_TC4_pos_points :
    (imoConicFourEquivPellThree.symm (pellThreeFund ^ (-2 : ℤ))).1 = (-2, -8) ∧
      (imoConicFourEquivPellThree.symm (pellThreeFund ^ (-1 : ℤ))).1 = (0, -2) ∧
      (imoConicFourEquivPellThree.symm (pellThreeFund ^ (0 : ℤ))).1 = (2, 0) ∧
      (imoConicFourEquivPellThree.symm (pellThreeFund ^ (1 : ℤ))).1 = (8, 2) ∧
      (imoConicFourEquivPellThree.symm (pellThreeFund ^ (2 : ℤ))).1 = (30, 8) ∧
      (imoConicFourEquivPellThree.symm (pellThreeFund ^ (3 : ℤ))).1 = (112, 30) := by
  obtain ⟨hm2, hm1, h0, h1, h2, h3⟩ := pellThreeFund_zpow_coords
  exact ⟨by simp [hm2], by simp [hm1], by simp [h0], by simp [h1], by simp [h2], by simp [h3]⟩

/-- Corrected negative-branch rows of Table `\label{TC4}` for $k \in \{-2, -1, 0, 1, 2, 3\}$. -/
theorem table_TC4_neg_points :
    (imoConicFourEquivPellThree.symm (-pellThreeFund ^ (-2 : ℤ))).1 = (2, 8) ∧
      (imoConicFourEquivPellThree.symm (-pellThreeFund ^ (-1 : ℤ))).1 = (0, 2) ∧
      (imoConicFourEquivPellThree.symm (-pellThreeFund ^ (0 : ℤ))).1 = (-2, 0) ∧
      (imoConicFourEquivPellThree.symm (-pellThreeFund ^ (1 : ℤ))).1 = (-8, -2) ∧
      (imoConicFourEquivPellThree.symm (-pellThreeFund ^ (2 : ℤ))).1 = (-30, -8) ∧
      (imoConicFourEquivPellThree.symm (-pellThreeFund ^ (3 : ℤ))).1 = (-112, -30) := by
  obtain ⟨hm2, hm1, h0, h1, h2, h3⟩ := pellThreeFund_zpow_coords
  exact ⟨by simp [hm2], by simp [hm1], by simp [h0], by simp [h1], by simp [h2], by simp [h3]⟩

/-- Counterexamples verifying the Table `\label{TC4}` typographical discrepancies. -/
theorem table_TC4_errata_witnesses :
    ¬ imoConic 4 82 30 ∧ ¬ imoConic 4 (-30) 8 ∧ ¬ imoConic 4 (-8) 2 ∧
      ¬ imoConic 4 2 (-8) ∧ ¬ imoConic 4 8 (-30) ∧
      (imoConicFourEquivPellThree.symm (-pellThreeFund ^ (1 : ℤ))).1 ≠ (0, -2) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [table_TC4_neg_points.2.2.2.1]; decide

/-! ### Principal homogeneous space structure and Pell action on $\mathcal{C}_k$ -/

/-- For every $k \in \mathbb{Z}$, $(k^2 - 4) \bmod 4 \in \{0, 1\}$. -/
theorem imoConic_discr_mod_four (k : ℤ) : (k ^ 2 - 4) % 4 = 0 ∨ (k ^ 2 - 4) % 4 = 1 := by
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left
    have h : (m + m) ^ 2 - 4 = 4 * (m ^ 2 - 1) := by ring
    omega
  · right
    have h : (2 * m + 1) ^ 2 - 4 = 4 * (m ^ 2 + m - 1) + 1 := by ring
    omega

private lemma two_mul_ediv_two_mul_succ_sub_four (k : ℤ) :
    2 * ((k * (k + 1) - 4) / 2) = k * (k + 1) - 4 := by
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> ring_nf <;> omega

/-- Norm of the integral quadratic-order element attached to $(x, y)$ equals
$x^2 - k x y + y^2$. -/
theorem norm_order_eq_vietaConic (k x y : ℤ) :
    _root_.Algebra.norm ℤ
        (TauCeti.QuadraticOrder.equivToSubalgebra (k ^ 2 - 4) (imoConic_discr_mod_four k)
          ⟨x - ((k * (k + 1) - 4) / 2) * y, y⟩) =
      x ^ 2 - k * x * y + y ^ 2 := by
  rw [TauCeti.QuadraticOrder.norm_equivToSubalgebra]
  have h4 := TauCeti.QuadraticOrder.four_mul_norm_eq_trace_sq_sub (k ^ 2 - 4)
    (imoConic_discr_mod_four k) ⟨x - ((k * (k + 1) - 4) / 2) * y, y⟩
  have hlin : 2 * (x - ((k * (k + 1) - 4) / 2) * y) + (k ^ 2 - 4) * y = 2 * x - k * y := by
    linear_combination -y * two_mul_ediv_two_mul_succ_sub_four k
  dsimp only at h4; rw [hlin] at h4
  have hid : (2 * x - k * y) ^ 2 - (k ^ 2 - 4) * y ^ 2 = 4 * (x ^ 2 - k * x * y + y ^ 2) := by
    ring
  omega

/-- Genuine bijection between $\mathcal{C}_k(\mathbb{Z})$ and elements of norm $k$ in the
quadratic order of discriminant $k^2 - 4$. -/
noncomputable def imoConicEquivOrderNorm (k : ℤ) :
    {z : ℤ × ℤ // imoConic k z.1 z.2} ≃
      {α : TauCeti.QuadraticOrder.toSubalgebra (k ^ 2 - 4) (imoConic_discr_mod_four k) //
        _root_.Algebra.norm ℤ α = k} where
  toFun z :=
    ⟨TauCeti.QuadraticOrder.equivToSubalgebra (k ^ 2 - 4) (imoConic_discr_mod_four k)
        ⟨z.1.1 - ((k * (k + 1) - 4) / 2) * z.1.2, z.1.2⟩,
      by rw [norm_order_eq_vietaConic]; exact imoConic_iff.mp z.2⟩
  invFun α :=
    let w := (TauCeti.QuadraticOrder.equivToSubalgebra (k ^ 2 - 4)
      (imoConic_discr_mod_four k)).symm α.1
    ⟨(w.re + ((k * (k + 1) - 4) / 2) * w.im, w.im), by
      rw [imoConic_iff]
      have hnorm := norm_order_eq_vietaConic k (w.re + ((k * (k + 1) - 4) / 2) * w.im) w.im
      have hw : (⟨w.re + ((k * (k + 1) - 4) / 2) * w.im - ((k * (k + 1) - 4) / 2) * w.im, w.im⟩ :
          QuadraticAlgebra ℤ (((k ^ 2 - 4) - (k ^ 2 - 4) ^ 2) / 4) (k ^ 2 - 4)) = w := by
        ext <;> simp
      rw [hw, AlgEquiv.apply_symm_apply] at hnorm
      exact hnorm.symm.trans α.2⟩
  left_inv z := by
    ext <;> dsimp only <;> rw [AlgEquiv.symm_apply_apply]
    simp
  right_inv α := by
    apply Subtype.ext; dsimp only
    set w := (TauCeti.QuadraticOrder.equivToSubalgebra (k ^ 2 - 4)
      (imoConic_discr_mod_four k)).symm α.1
    have hw : (⟨w.re + ((k * (k + 1) - 4) / 2) * w.im - ((k * (k + 1) - 4) / 2) * w.im, w.im⟩ :
        QuadraticAlgebra ℤ (((k ^ 2 - 4) - (k ^ 2 - 4) ^ 2) / 4) (k ^ 2 - 4)) = w := by
      ext <;> simp
    rw [hw, AlgEquiv.apply_symm_apply]

@[simp]
theorem coe_imoConicEquivOrderNorm_apply (k : ℤ) (z : {z : ℤ × ℤ // imoConic k z.1 z.2}) :
    ((imoConicEquivOrderNorm k z :
        TauCeti.QuadraticOrder.toSubalgebra (k ^ 2 - 4) (imoConic_discr_mod_four k)) :
        QuadraticAlgebra ℚ ((k ^ 2 - 4 : ℤ) : ℚ) 0) =
      ⟨(z.1.1 : ℚ) - (k : ℚ) / 2 * (z.1.2 : ℚ), (z.1.2 : ℚ) / 2⟩ := by
  change (TauCeti.QuadraticOrder.equivToSubalgebra (k ^ 2 - 4) (imoConic_discr_mod_four k)
      ⟨z.1.1 - ((k * (k + 1) - 4) / 2) * z.1.2, z.1.2⟩ :
      QuadraticAlgebra ℚ ((k ^ 2 - 4 : ℤ) : ℚ) 0) = _
  rw [TauCeti.QuadraticOrder.coe_equivToSubalgebra_apply, TauCeti.QuadraticOrder.lift_apply,
    zsmul_eq_mul, zsmul_eq_mul]
  have hdivQ : 2 * (((k * (k + 1) - 4) / 2 : ℤ) : ℚ) = (k : ℚ) * ((k : ℚ) + 1) - 4 := by
    exact_mod_cast two_mul_ediv_two_mul_succ_sub_four k
  ext
  · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast,
      QuadraticAlgebra.im_intCast, TauCeti.QuadraticOrder.generator_re,
      TauCeti.QuadraticOrder.generator_im, mul_one, mul_zero, zero_mul, add_zero]
    push_cast
    linear_combination -((z.1.2 : ℚ) / 2) * hdivQ
  · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
      QuadraticAlgebra.im_intCast, TauCeti.QuadraticOrder.generator_re,
      TauCeti.QuadraticOrder.generator_im, mul_one, mul_zero, zero_mul, add_zero, zero_add]
    ring

@[simp]
theorem imoConicEquivOrderNorm_symm_apply_fst (k : ℤ)
    (α : {α : TauCeti.QuadraticOrder.toSubalgebra (k ^ 2 - 4) (imoConic_discr_mod_four k) //
      _root_.Algebra.norm ℤ α = k}) :
    (((imoConicEquivOrderNorm k).symm α).1.1 : ℚ) =
      ((α : TauCeti.QuadraticOrder.toSubalgebra (k ^ 2 - 4) (imoConic_discr_mod_four k)) :
          QuadraticAlgebra ℚ ((k ^ 2 - 4 : ℤ) : ℚ) 0).re +
        (k : ℚ) * ((α : TauCeti.QuadraticOrder.toSubalgebra (k ^ 2 - 4)
          (imoConic_discr_mod_four k)) : QuadraticAlgebra ℚ ((k ^ 2 - 4 : ℤ) : ℚ) 0).im := by
  have h := congrArg (fun β :
      {β : TauCeti.QuadraticOrder.toSubalgebra (k ^ 2 - 4) (imoConic_discr_mod_four k) //
        _root_.Algebra.norm ℤ β = k} ↦
      ((β : TauCeti.QuadraticOrder.toSubalgebra (k ^ 2 - 4) (imoConic_discr_mod_four k)) :
        QuadraticAlgebra ℚ ((k ^ 2 - 4 : ℤ) : ℚ) 0))
    ((imoConicEquivOrderNorm k).apply_symm_apply α)
  rw [coe_imoConicEquivOrderNorm_apply] at h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  dsimp only at hre him
  linear_combination hre + (k : ℚ) * him

@[simp]
theorem imoConicEquivOrderNorm_symm_apply_snd (k : ℤ)
    (α : {α : TauCeti.QuadraticOrder.toSubalgebra (k ^ 2 - 4) (imoConic_discr_mod_four k) //
      _root_.Algebra.norm ℤ α = k}) :
    (((imoConicEquivOrderNorm k).symm α).1.2 : ℚ) =
      2 * ((α : TauCeti.QuadraticOrder.toSubalgebra (k ^ 2 - 4) (imoConic_discr_mod_four k)) :
        QuadraticAlgebra ℚ ((k ^ 2 - 4 : ℤ) : ℚ) 0).im := by
  have h := congrArg (fun β :
      {β : TauCeti.QuadraticOrder.toSubalgebra (k ^ 2 - 4) (imoConic_discr_mod_four k) //
        _root_.Algebra.norm ℤ β = k} ↦
      ((β : TauCeti.QuadraticOrder.toSubalgebra (k ^ 2 - 4) (imoConic_discr_mod_four k)) :
        QuadraticAlgebra ℚ ((k ^ 2 - 4 : ℤ) : ℚ) 0).im)
    ((imoConicEquivOrderNorm k).apply_symm_apply α)
  rw [coe_imoConicEquivOrderNorm_apply] at h; dsimp only at h; linarith

/-- Multiplicative action of `normOneUnits (k ^ 2 - 4)` on $\mathcal{C}_k(\mathbb{Z})$. -/
noncomputable instance instMulActionNormOneUnitsImoConic (k : ℤ) :
    MulAction (TauCeti.QuadraticOrder.normOneUnits (k ^ 2 - 4) (imoConic_discr_mod_four k))
      {z : ℤ × ℤ // imoConic k z.1 z.2} where
  smul u z :=
    (imoConicEquivOrderNorm k).symm
      ⟨((u : (TauCeti.QuadraticOrder.toSubalgebra (k ^ 2 - 4)
            (imoConic_discr_mod_four k))ˣ) :
          TauCeti.QuadraticOrder.toSubalgebra (k ^ 2 - 4) (imoConic_discr_mod_four k)) *
          (imoConicEquivOrderNorm k z).1,
        by
          rw [map_mul, (TauCeti.QuadraticOrder.mem_normOneUnits_iff _ _ _).mp u.2, one_mul,
            (imoConicEquivOrderNorm k z).2]⟩
  one_smul z := by
    change (imoConicEquivOrderNorm k).symm ⟨1 * (imoConicEquivOrderNorm k z).1, _⟩ = z; simp
  mul_smul u v z := by
    apply (imoConicEquivOrderNorm k).injective
    dsimp only [HSMul.hSMul, SMul.smul]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply Subtype.ext
    dsimp only
    rw [Equiv.apply_symm_apply]
    set O := TauCeti.QuadraticOrder.toSubalgebra (k ^ 2 - 4) (imoConic_discr_mod_four k)
    change ((u * v : Oˣ) : O) * (imoConicEquivOrderNorm k z).1 =
      ((u : Oˣ) : O) * (((v : Oˣ) : O) * (imoConicEquivOrderNorm k z).1)
    simp [mul_assoc]

@[simp]
theorem coe_normOneUnits_smul_imoConic (k : ℤ)
    (u : TauCeti.QuadraticOrder.normOneUnits (k ^ 2 - 4) (imoConic_discr_mod_four k))
    (z : {z : ℤ × ℤ // imoConic k z.1 z.2}) :
    (imoConicEquivOrderNorm k (u • z) :
        TauCeti.QuadraticOrder.toSubalgebra (k ^ 2 - 4) (imoConic_discr_mod_four k)) =
      ((u : (TauCeti.QuadraticOrder.toSubalgebra (k ^ 2 - 4)
            (imoConic_discr_mod_four k))ˣ) :
          TauCeti.QuadraticOrder.toSubalgebra (k ^ 2 - 4) (imoConic_discr_mod_four k)) *
        (imoConicEquivOrderNorm k z).1 := by
  change (imoConicEquivOrderNorm k ((imoConicEquivOrderNorm k).symm _)).1 = _
  rw [Equiv.apply_symm_apply]

/-- Multiplicative action of `Pell.PosPellFourGroup (k ^ 2 - 4)` on
$\mathcal{C}_k(\mathbb{Z})$. -/
noncomputable instance instMulActionPosPellFourImoConic (k : ℤ) :
    MulAction (Pell.PosPellFourGroup (k ^ 2 - 4)) {z : ℤ × ℤ // imoConic k z.1 z.2} where
  smul p z :=
    (TauCeti.QuadraticOrder.posPellFourMulEquivNormOneUnits (k ^ 2 - 4)
      (imoConic_discr_mod_four k) p) • z
  one_smul z := by
    change (TauCeti.QuadraticOrder.posPellFourMulEquivNormOneUnits (k ^ 2 - 4)
      (imoConic_discr_mod_four k) 1) • z = z
    rw [map_one, one_smul]
  mul_smul p q z := by
    change (TauCeti.QuadraticOrder.posPellFourMulEquivNormOneUnits (k ^ 2 - 4)
      (imoConic_discr_mod_four k) (p * q)) • z = _
    rw [map_mul, mul_smul]; rfl

theorem posPellFour_smul_eq (k : ℤ) (p : Pell.PosPellFourGroup (k ^ 2 - 4))
    (z : {z : ℤ × ℤ // imoConic k z.1 z.2}) :
    p • z =
      (TauCeti.QuadraticOrder.posPellFourMulEquivNormOneUnits (k ^ 2 - 4)
        (imoConic_discr_mod_four k) p) • z := rfl

/-- For $k \neq 0$, the action of norm-one units on $\mathcal{C}_k(\mathbb{Z})$ is free. -/
theorem normOneUnits_smul_eq_self_imp_eq_one {k : ℤ} (hk : k ≠ 0)
    (u : TauCeti.QuadraticOrder.normOneUnits (k ^ 2 - 4) (imoConic_discr_mod_four k))
    (z : {z : ℤ × ℤ // imoConic k z.1 z.2}) (h : u • z = z) : u = 1 := by
  set D : ℤ := k ^ 2 - 4
  have hD := imoConic_discr_mod_four k
  set α : TauCeti.QuadraticOrder.toSubalgebra D hD := (imoConicEquivOrderNorm k z).1
  set u0 : TauCeti.QuadraticOrder.toSubalgebra D hD :=
    ((u : (TauCeti.QuadraticOrder.toSubalgebra D hD)ˣ) : TauCeti.QuadraticOrder.toSubalgebra D hD)
  have hmul : u0 * α = α := by
    have h' := congrArg (fun w : {z : ℤ × ℤ // imoConic k z.1 z.2} ↦
      (imoConicEquivOrderNorm k w : TauCeti.QuadraticOrder.toSubalgebra D hD)) h
    simpa [coe_normOneUnits_smul_imoConic] using h'
  have hmulQ :
      (u0 : QuadraticAlgebra ℚ (D : ℚ) 0) * (α : QuadraticAlgebra ℚ (D : ℚ) 0) =
        (α : QuadraticAlgebra ℚ (D : ℚ) 0) := by exact_mod_cast hmul
  have hstar := congrArg (· * star (α : QuadraticAlgebra ℚ (D : ℚ) 0)) hmulQ
  rw [mul_assoc, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
    TauCeti.QuadraticOrder.norm_coe, (imoConicEquivOrderNorm k z).2] at hstar
  have hkQ : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hre := congrArg QuadraticAlgebra.re hstar
  have him := congrArg QuadraticAlgebra.im hstar
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re,
    QuadraticAlgebra.algebraMap_im, mul_zero, zero_mul, add_zero] at hre him
  have hu_re : (u0 : QuadraticAlgebra ℚ (D : ℚ) 0).re = 1 := mul_right_cancel₀ hkQ (by linarith)
  have hu_im : (u0 : QuadraticAlgebra ℚ (D : ℚ) 0).im = 0 := mul_right_cancel₀ hkQ (by linarith)
  have hu_eq : (u0 : QuadraticAlgebra ℚ (D : ℚ) 0) = 1 := by ext <;> [exact hu_re; exact hu_im]
  exact Subtype.ext (Units.ext (Subtype.ext hu_eq))

/-- For $k \neq 0$, the action of `Pell.PosPellFourGroup (k ^ 2 - 4)` on
$\mathcal{C}_k(\mathbb{Z})$ is free. -/
theorem posPellFour_smul_eq_self_imp_eq_one {k : ℤ} (hk : k ≠ 0)
    (p : Pell.PosPellFourGroup (k ^ 2 - 4)) (z : {z : ℤ × ℤ // imoConic k z.1 z.2})
    (h : p • z = z) : p = 1 :=
  (TauCeti.QuadraticOrder.posPellFourMulEquivNormOneUnits (k ^ 2 - 4)
    (imoConic_discr_mod_four k)).injective <|
    (normOneUnits_smul_eq_self_imp_eq_one hk _ z h).trans (map_one _).symm

/-- Coordinate formula for the `Pell.PosPellFourGroup (k ^ 2 - 4)` action on
$\mathcal{C}_k(\mathbb{Z})$. -/
theorem posPellFour_smul_coords (k : ℤ) (p : Pell.PosPellFourGroup (k ^ 2 - 4))
    (z : {z : ℤ × ℤ // imoConic k z.1 z.2}) :
    (p • z).1 =
      ((p.1.1 + k * p.1.2) / 2 * z.1.1 - p.1.2 * z.1.2,
        p.1.2 * z.1.1 + (p.1.1 - k * p.1.2) / 2 * z.1.2) := by
  have hp := Pell.isPosSignedPellFourSol_iff.mp p.2
  have hdvd_sub : (2 : ℤ) ∣ p.1.1 - k * p.1.2 := by
    have hsq : (p.1.1 - k * p.1.2) ^ 2 =
        4 * (1 - p.1.2 ^ 2) + 2 * k * p.1.2 * (k * p.1.2 - p.1.1) := by linear_combination hp
    rcases Int.emod_two_eq_zero_or_one (p.1.1 - k * p.1.2) with h | h
    · exact Int.dvd_of_emod_eq_zero h
    · exfalso
      have hmod := congrArg (· % 2) hsq
      rw [show p.1.1 - k * p.1.2 = 2 * ((p.1.1 - k * p.1.2) / 2) + 1 by omega] at hmod
      ring_nf at hmod; omega
  have hdvd_add : (2 : ℤ) ∣ p.1.1 + k * p.1.2 :=
    ⟨(p.1.1 - k * p.1.2) / 2 + k * p.1.2, by linarith [Int.mul_ediv_cancel' hdvd_sub]⟩
  have hsubQ : (((p.1.1 - k * p.1.2) / 2 : ℤ) : ℚ) = ((p.1.1 : ℚ) - (k : ℚ) * (p.1.2 : ℚ)) / 2 := by
    have h := congrArg (Int.cast (R := ℚ)) (Int.mul_ediv_cancel' hdvd_sub)
    push_cast at h; linarith
  have haddQ : (((p.1.1 + k * p.1.2) / 2 : ℤ) : ℚ) = ((p.1.1 : ℚ) + (k : ℚ) * (p.1.2 : ℚ)) / 2 := by
    have h := congrArg (Int.cast (R := ℚ)) (Int.mul_ediv_cancel' hdvd_add)
    push_cast at h; linarith
  set O := TauCeti.QuadraticOrder.toSubalgebra (k ^ 2 - 4) (imoConic_discr_mod_four k)
  have hre_im :
      ((imoConicEquivOrderNorm k (p • z) : O) : QuadraticAlgebra ℚ ((k ^ 2 - 4 : ℤ) : ℚ) 0) =
        (((TauCeti.QuadraticOrder.posPellFourMulEquivNormOneUnits (k ^ 2 - 4)
            (imoConic_discr_mod_four k) p : Oˣ) : O) :
            QuadraticAlgebra ℚ ((k ^ 2 - 4 : ℤ) : ℚ) 0) *
          ((imoConicEquivOrderNorm k z : O) : QuadraticAlgebra ℚ ((k ^ 2 - 4 : ℤ) : ℚ) 0) := by
    rw [posPellFour_smul_eq, coe_normOneUnits_smul_imoConic]; rfl
  rw [coe_imoConicEquivOrderNorm_apply,
    TauCeti.QuadraticOrder.coe_posPellFourMulEquivNormOneUnits_apply,
    coe_imoConicEquivOrderNorm_apply] at hre_im
  have hre := congrArg QuadraticAlgebra.re hre_im
  have him := congrArg QuadraticAlgebra.im hre_im
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Int.cast_sub, Int.cast_pow,
    Int.cast_ofNat, zero_mul, add_zero] at hre him
  have hfstQ : ((p • z).1.1 : ℚ) =
      (((p.1.1 + k * p.1.2) / 2 * z.1.1 - p.1.2 * z.1.2 : ℤ) : ℚ) := by
    push_cast
    linear_combination hre + (k : ℚ) * him - (z.1.1 : ℚ) * haddQ
  have hsndQ : ((p • z).1.2 : ℚ) =
      ((p.1.2 * z.1.1 + (p.1.1 - k * p.1.2) / 2 * z.1.2 : ℤ) : ℚ) := by
    push_cast
    linear_combination 2 * him - (z.1.2 : ℚ) * hsubQ
  exact Prod.ext (Int.cast_injective (α := ℚ) hfstQ) (Int.cast_injective (α := ℚ) hsndQ)

/-- Distinguished `+4`-Pell unit $(k, 1)$ for discriminant $k^2 - 4$. -/
def pellFourUnitGen (k : ℤ) : Pell.PosPellFourGroup (k ^ 2 - 4) :=
  ⟨(k, 1), by rw [Pell.isPosSignedPellFourSol_iff]; ring⟩

@[simp, grind =] theorem pellFourUnitGen_fst (k : ℤ) : (pellFourUnitGen k).1.1 = k := rfl
@[simp, grind =] theorem pellFourUnitGen_snd (k : ℤ) : (pellFourUnitGen k).1.2 = 1 := rfl

/-- Explicit shift formula `(pellFourUnitGen k • z).1 = (k * z.1.1 - z.1.2, z.1.1)` (line 539). -/
@[simp]
theorem pellFourUnitGen_smul (k : ℤ) (z : {z : ℤ × ℤ // imoConic k z.1 z.2}) :
    (pellFourUnitGen k • z).1 = (k * z.1.1 - z.1.2, z.1.1) := by
  rw [posPellFour_smul_coords, pellFourUnitGen_fst, pellFourUnitGen_snd,
    show (k + k * 1) / 2 = k by omega, show (k - k * 1) / 2 = 0 by omega]
  ext <;> ring

@[simp]
theorem pellFourUnitGen_inv_smul (k : ℤ) (z : {z : ℤ × ℤ // imoConic k z.1 z.2}) :
    ((pellFourUnitGen k)⁻¹ • z).1 = (z.1.2, k * z.1.2 - z.1.1) := by
  rw [posPellFour_smul_coords, Pell.PosPellFourGroup.fst_inv, Pell.PosPellFourGroup.snd_inv,
    pellFourUnitGen_fst, pellFourUnitGen_snd, show (k + k * -1) / 2 = 0 by omega,
    show (k - k * -1) / 2 = k by omega]
  ext <;> ring

/-- Canonical embedding of `Pell.Solution₁ 3` into `Pell.PosPellFourGroup (4 ^ 2 - 4)`. -/
def pellThreeToPosPellFour : Pell.Solution₁ 3 →* Pell.PosPellFourGroup (4 ^ 2 - 4) where
  toFun p := ⟨(2 * p.x, p.y), by
    rw [Pell.isPosSignedPellFourSol_iff]; linear_combination 4 * p.prop⟩
  map_one' := by ext <;> simp
  map_mul' p q := by
    ext
    · change 2 * (p * q).x = (2 * p.x * (2 * q.x) + (4 ^ 2 - 4) * p.y * q.y) / 2
      rw [Pell.Solution₁.x_mul, show 2 * p.x * (2 * q.x) + (4 ^ 2 - 4) * p.y * q.y =
        2 * (2 * (p.x * q.x + 3 * (p.y * q.y))) by ring]
      omega
    · change (p * q).y = (2 * p.x * q.y + 2 * q.x * p.y) / 2
      rw [Pell.Solution₁.y_mul, show 2 * p.x * q.y + 2 * q.x * p.y =
        2 * (p.x * q.y + p.y * q.x) by ring]
      omega

/-- Action of `Pell.Solution₁ 3` on $\mathcal{C}_4(\mathbb{Z})$ via `pellThreeToPosPellFour`. -/
noncomputable instance instMulActionPellThreeImoConicFour :
    MulAction (Pell.Solution₁ 3) {z : ℤ × ℤ // imoConic 4 z.1 z.2} where
  smul p z := pellThreeToPosPellFour p • z
  one_smul z := by change pellThreeToPosPellFour 1 • z = z; rw [map_one, one_smul]
  mul_smul p q z := by change pellThreeToPosPellFour (p * q) • z = _; rw [map_mul, mul_smul]; rfl

/-- Remark (`k = 4`, lines 546–557): `pellThreeFund` sends $(x, y) \in \mathcal{C}_4(\mathbb{Z})$
to $(4x - y, x)$. -/
theorem pellThreeFund_smul (z : {z : ℤ × ℤ // imoConic 4 z.1 z.2}) :
    (pellThreeFund • z).1 = (4 * z.1.1 - z.1.2, z.1.1) := by
  have hgen : pellThreeToPosPellFour pellThreeFund = pellFourUnitGen 4 := by ext <;> rfl
  change (pellThreeToPosPellFour pellThreeFund • z).1 = _
  rw [hgen, pellFourUnitGen_smul]

/-- Remark (`k = 4`, line 557): `pellThreeFund` maps $(2, 0) \in \mathcal{C}_4(\mathbb{Z})$ to
$(8, 2)$. -/
theorem pellThreeFund_smul_two_zero :
    (pellThreeFund • (⟨(2, 0), by decide⟩ : {z : ℤ × ℤ // imoConic 4 z.1 z.2})).1 = (8, 2) := by
  rw [pellThreeFund_smul]; decide

/-- Equivariance of `imoConicFourEquivPellThree` under the `Pell.Solution₁ 3` action. -/
theorem imoConicFourEquivPellThree_smul (p : Pell.Solution₁ 3)
    (z : {z : ℤ × ℤ // imoConic 4 z.1 z.2}) :
    imoConicFourEquivPellThree (p • z) = p * imoConicFourEquivPellThree z := by
  have hsmul : (p • z).1 = (pellThreeToPosPellFour p • z).1 := rfl
  rw [posPellFour_smul_coords] at hsmul
  change _ = ((((2 * p.x + 4 * p.y) / 2) * z.1.1 - p.y * z.1.2,
    p.y * z.1.1 + ((2 * p.x - 4 * p.y) / 2) * z.1.2)) at hsmul
  rw [show (2 * p.x + 4 * p.y) / 2 = p.x + 2 * p.y by omega,
    show (2 * p.x - 4 * p.y) / 2 = p.x - 2 * p.y by omega] at hsmul
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := imoConic_four_even z.2
  have hA' : z.1.1 / 2 = A := by omega
  have hB' : z.1.2 / 2 = B := by omega
  have hfst : (p • z).1.1 = 2 * ((p.x + 2 * p.y) * A - p.y * B) := by
    rw [congrArg Prod.fst hsmul, hA, hB]; ring
  have hsnd : (p • z).1.2 = 2 * (p.y * A + (p.x - 2 * p.y) * B) := by
    rw [congrArg Prod.snd hsmul, hA, hB]; ring
  apply Pell.Solution₁.ext
  · simp only [imoConicFourEquivPellThree_apply_x, Pell.Solution₁.x_mul,
      imoConicFourEquivPellThree_apply_y, hfst, hsnd, hA', hB]
    have h2ne : (2 : ℤ) ≠ 0 := by decide
    simp only [Int.mul_ediv_cancel_left _ h2ne]; ring
  · simp only [imoConicFourEquivPellThree_apply_y, Pell.Solution₁.y_mul,
      imoConicFourEquivPellThree_apply_x, hsnd, hA', hB']
    rw [hB, Int.mul_ediv_cancel_left _ (by decide)]; ring

/-- For $k = 3$ (discriminant $3^2 - 4 = 5$), the norm-$1$ unit corresponding to
`pellFourUnitGen 3` is the square of the golden-ratio unit $\varphi = (1 + \sqrt{5})/2$ of
norm $-1$ in the quadratic order $\mathcal{O}_5$, showing that `pellFourUnitGen k` is not always
the fundamental unit of $\mathbb{Q}(\sqrt{k^2 - 4})$. -/
theorem pellFourUnitGen_three_eq_sq :
    ∃ φ : (TauCeti.QuadraticOrder.toSubalgebra (3 ^ 2 - 4) (imoConic_discr_mod_four 3))ˣ,
      ((φ : TauCeti.QuadraticOrder.toSubalgebra (3 ^ 2 - 4) (imoConic_discr_mod_four 3)) :
          QuadraticAlgebra ℚ ((3 ^ 2 - 4 : ℤ) : ℚ) 0) = ⟨1 / 2, 1 / 2⟩ ∧
      _root_.Algebra.norm ℤ (φ : TauCeti.QuadraticOrder.toSubalgebra (3 ^ 2 - 4)
        (imoConic_discr_mod_four 3)) = -1 ∧
      φ ≠ 1 ∧ φ ≠ -1 ∧
      (TauCeti.QuadraticOrder.posPellFourMulEquivNormOneUnits (3 ^ 2 - 4)
        (imoConic_discr_mod_four 3) (pellFourUnitGen 3) :
        (TauCeti.QuadraticOrder.toSubalgebra (3 ^ 2 - 4) (imoConic_discr_mod_four 3))ˣ) =
        φ ^ 2 := by
  let pφ : Pell.PellFourGroup (3 ^ 2 - 4) :=
    ⟨(1, 1), by rw [Pell.isSignedPellFourSol_iff]; right; ring⟩
  let φ :=
    TauCeti.QuadraticOrder.pellFourMulEquivOrderUnits (3 ^ 2 - 4) (imoConic_discr_mod_four 3) pφ
  have hcoe : ((φ : TauCeti.QuadraticOrder.toSubalgebra (3 ^ 2 - 4) (imoConic_discr_mod_four 3)) :
      QuadraticAlgebra ℚ ((3 ^ 2 - 4 : ℤ) : ℚ) 0) = ⟨1 / 2, 1 / 2⟩ := by
    simpa [φ, pφ] using TauCeti.QuadraticOrder.coe_pellFourMulEquivOrderUnits_apply
      (3 ^ 2 - 4) (imoConic_discr_mod_four 3) pφ
  have hnorm : _root_.Algebra.norm ℤ (φ : TauCeti.QuadraticOrder.toSubalgebra (3 ^ 2 - 4)
      (imoConic_discr_mod_four 3)) = -1 := by
    rw [TauCeti.QuadraticOrder.norm_pellFourMulEquivOrderUnits_apply]
    decide
  have hne1 : φ ≠ 1 := by
    intro h
    have h' := congrArg QuadraticAlgebra.im hcoe
    rw [h] at h'
    simp [QuadraticAlgebra.im_one] at h'
  have hnem1 : φ ≠ -1 := by
    intro h
    have h' := congrArg QuadraticAlgebra.im hcoe
    rw [h] at h'
    simp [QuadraticAlgebra.im_one] at h'
  refine ⟨φ, hcoe, hnorm, hne1, hnem1, ?_⟩
  apply Units.ext
  apply Subtype.ext
  rw [TauCeti.QuadraticOrder.coe_posPellFourMulEquivNormOneUnits_apply]
  change (⟨((pellFourUnitGen 3).1.1 : ℚ) / 2, ((pellFourUnitGen 3).1.2 : ℚ) / 2⟩ :
      QuadraticAlgebra ℚ ((3 ^ 2 - 4 : ℤ) : ℚ) 0) =
    (((φ : TauCeti.QuadraticOrder.toSubalgebra (3 ^ 2 - 4) (imoConic_discr_mod_four 3)) :
      QuadraticAlgebra ℚ ((3 ^ 2 - 4 : ℤ) : ℚ) 0)) ^ 2
  rw [hcoe, pow_two (⟨1 / 2, 1 / 2⟩ : QuadraticAlgebra ℚ ((3 ^ 2 - 4 : ℤ) : ℚ) 0)]
  ext
  · simp only [pellFourUnitGen_fst, QuadraticAlgebra.re_mul]
    norm_num
  · simp only [pellFourUnitGen_snd, QuadraticAlgebra.im_mul]
    norm_num

/-! ### Negative-discriminant Pell equations -/

/-- Exact 4-element classification of integer solutions to `vietaConic 0 1 x y` ($x^2 + y^2 = 1$).
-/
theorem vietaConic_zero_one_iff {x y : ℤ} :
    vietaConic 0 1 x y ↔
      (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1) := by
  rw [vietaConic_iff]
  constructor
  · intro h
    have hx : x ^ 2 ≤ 1 := by linarith [sq_nonneg y]
    have hxb : -1 ≤ x ∧ x ≤ 1 := ⟨by nlinarith only [hx], by nlinarith only [hx]⟩
    rcases (by omega : x = -1 ∨ x = 0 ∨ x = 1) with rfl | rfl | rfl
    · right; left; exact ⟨rfl, by nlinarith only [h]⟩
    · rcases sq_eq_one_iff.mp (by linarith : y ^ 2 = 1) with rfl | rfl
      · right; right; left; exact ⟨rfl, rfl⟩
      · right; right; right; exact ⟨rfl, rfl⟩
    · left; exact ⟨rfl, by nlinarith only [h]⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

/-- Exact 4-element classification of integer solutions to $x^2 + y^2 = 1$. -/
theorem sq_add_sq_eq_one_iff {x y : ℤ} :
    x ^ 2 + y ^ 2 = 1 ↔
      (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1) := by
  simpa [vietaConic_iff] using vietaConic_zero_one_iff (x := x) (y := y)

/-- The circle $x^2 + y^2 = 1$ has exactly $4$ integer points. -/
theorem card_vietaConic_zero_one : Nat.card {z : ℤ × ℤ // vietaConic 0 1 z.1 z.2} = 4 := by
  let e : {z : ℤ × ℤ // vietaConic 0 1 z.1 z.2} ≃ Fin 4 :=
    { toFun z :=
        if z.1 = (1, 0) then 0 else if z.1 = (-1, 0) then 1 else if z.1 = (0, 1) then 2 else 3
      invFun :=
        ![⟨(1, 0), by decide⟩, ⟨(-1, 0), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(0, -1), by decide⟩]
      left_inv z := by
        rcases vietaConic_zero_one_iff.mp z.2 with
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact Subtype.ext (by have hz : z.1 = (_, _) := Prod.ext h1 h2; simp [hz])
      right_inv i := by fin_cases i <;> rfl }
  exact (Nat.card_congr e).trans (Nat.card_fin 4)

private lemma posPellFour_neg_four_even {p : Pell.PosPellFourGroup (-4)} : 2 ∣ p.1.1 := by
  have h := Pell.isPosSignedPellFourSol_iff.mp p.2
  rcases Int.emod_two_eq_zero_or_one p.1.1 with hm | hm
  · exact Int.dvd_of_emod_eq_zero hm
  · exfalso
    have hp2 : p.1.1 ^ 2 = 4 * (1 - p.1.2 ^ 2) := by linarith
    rw [show p.1.1 = 2 * (p.1.1 / 2) + 1 by omega] at hp2; ring_nf at hp2; omega

/-- Bijection between integer points on $x^2 + y^2 = 1$ and units of the quadratic order of
discriminant $-4$. -/
noncomputable def vietaConicZeroOneEquivOrderUnits :
    {z : ℤ × ℤ // vietaConic 0 1 z.1 z.2} ≃
      (TauCeti.QuadraticOrder.toSubalgebra (-4) (by decide))ˣ :=
  let e1 : {z : ℤ × ℤ // vietaConic 0 1 z.1 z.2} ≃ Pell.PosPellFourGroup (-4) :=
    { toFun z := ⟨(2 * z.1.1, z.1.2), by
        rw [Pell.isPosSignedPellFourSol_iff]; linarith [vietaConic_iff.mp z.2]⟩
      invFun p := ⟨(p.1.1 / 2, p.1.2), by
        rw [vietaConic_iff]
        have h := Pell.isPosSignedPellFourSol_iff.mp p.2
        have hx2 := Int.mul_ediv_cancel' (posPellFour_neg_four_even (p := p))
        have h4 : 4 * ((p.1.1 / 2) ^ 2 + p.1.2 ^ 2) = 4 := by
          linear_combination (p.1.1 + 2 * (p.1.1 / 2)) * hx2 + h
        linarith [(by omega : (p.1.1 / 2) ^ 2 + p.1.2 ^ 2 = 1)]⟩
      left_inv z := Subtype.ext (Prod.ext (by dsimp only; omega) rfl)
      right_inv p := Pell.PosPellFourGroup.ext
        (by dsimp only; exact Int.mul_ediv_cancel' posPellFour_neg_four_even) rfl }
  let e2 := (TauCeti.QuadraticOrder.posPellFourMulEquivNormOneUnits (-4) (by decide)).toEquiv
  let e3 : TauCeti.QuadraticOrder.normOneUnits (-4) (by decide) ≃
      (TauCeti.QuadraticOrder.toSubalgebra (-4) (by decide))ˣ :=
    { toFun u := u.1
      invFun u :=
        ⟨u, (TauCeti.QuadraticOrder.mem_normOneUnits_iff _ _ u).mpr
          (TauCeti.QuadraticOrder.norm_unit_eq_one_of_neg (-4) (by decide) (by decide) u)⟩
      left_inv _ := Subtype.ext rfl
      right_inv _ := rfl }
  e1.trans (e2.trans e3)

theorem coe_vietaConicZeroOneEquivOrderUnits_apply
    (z : {z : ℤ × ℤ // vietaConic 0 1 z.1 z.2}) :
    (((vietaConicZeroOneEquivOrderUnits z :
        TauCeti.QuadraticOrder.toSubalgebra (-4) (by decide)) :
        QuadraticAlgebra ℚ ((-4 : ℤ) : ℚ) 0)) =
      ⟨(z.1.1 : ℚ), (z.1.2 : ℚ) / 2⟩ := by
  exact (TauCeti.QuadraticOrder.coe_posPellFourMulEquivNormOneUnits_apply (-4) (by decide)
    ⟨(2 * z.1.1, z.1.2), by
      rw [Pell.isPosSignedPellFourSol_iff]; linarith [vietaConic_iff.mp z.2]⟩).trans
    (by ext <;> simp)

/-- Bijection between integer points on $x^2 + y^2 = 1$ and `GaussianIntˣ`. -/
def vietaConicZeroOneEquivGaussianIntUnits :
    {z : ℤ × ℤ // vietaConic 0 1 z.1 z.2} ≃ GaussianIntˣ where
  toFun z :=
    { val := ⟨z.1.1, z.1.2⟩
      inv := ⟨z.1.1, -z.1.2⟩
      val_inv := by
        have h := vietaConic_iff.mp z.2
        ext
        · simp only [Zsqrtd.re_mul, Zsqrtd.re_one]; linarith
        · simp only [Zsqrtd.im_mul, Zsqrtd.im_one]; ring
      inv_val := by
        have h := vietaConic_iff.mp z.2
        ext
        · simp only [Zsqrtd.re_mul, Zsqrtd.re_one]; linarith
        · simp only [Zsqrtd.im_mul, Zsqrtd.im_one]; ring }
  invFun u :=
    ⟨((u : GaussianInt).re, (u : GaussianInt).im), by
      rw [vietaConic_iff]
      have hn := (Zsqrtd.norm_eq_one_iff' (d := -1) (by decide) (u : GaussianInt)).mpr u.isUnit
      rw [Zsqrtd.norm_def] at hn; linarith⟩
  left_inv _ := Subtype.ext (Prod.ext rfl rfl)
  right_inv _ := Units.ext (Zsqrtd.ext rfl rfl)

@[simp, grind =] theorem coe_vietaConicZeroOneEquivGaussianIntUnits_apply
    (z : {z : ℤ × ℤ // vietaConic 0 1 z.1 z.2}) :
    (vietaConicZeroOneEquivGaussianIntUnits z : GaussianInt) = ⟨z.1.1, z.1.2⟩ := rfl
@[simp, grind =] theorem vietaConicZeroOneEquivGaussianIntUnits_symm_apply (u : GaussianIntˣ) :
    (vietaConicZeroOneEquivGaussianIntUnits.symm u).1 =
      ((u : GaussianInt).re, (u : GaussianInt).im) := rfl

/-- Exact 6-element classification of integer solutions to $x^2 - xy + y^2 = 1$. -/
theorem vietaConic_one_one_six_iff {x y : ℤ} :
    vietaConic 1 1 x y ↔
      (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 1) ∨ (x = 0 ∧ y = 1) ∨
        (x = 0 ∧ y = -1) ∨ (x = -1 ∧ y = -1) ∨ (x = -1 ∧ y = 0) := by
  rw [vietaConic_iff]
  constructor
  · intro h
    have hy : 3 * y ^ 2 ≤ 4 := by linarith [sq_nonneg (2 * x - y)]
    have hyb : -1 ≤ y ∧ y ≤ 1 := ⟨by nlinarith only [hy], by nlinarith only [hy]⟩
    rcases (by omega : y = -1 ∨ y = 0 ∨ y = 1) with rfl | rfl | rfl
    · rcases mul_eq_zero.mp (by linarith : x * (x + 1) = 0) with rfl | hx1
      · right; right; right; left; exact ⟨rfl, rfl⟩
      · right; right; right; right; left; exact ⟨by omega, rfl⟩
    · rcases sq_eq_one_iff.mp (by linarith : x ^ 2 = 1) with rfl | rfl
      · left; exact ⟨rfl, rfl⟩
      · right; right; right; right; right; exact ⟨rfl, rfl⟩
    · rcases mul_eq_zero.mp (by linarith : x * (x - 1) = 0) with rfl | hx1
      · right; right; left; exact ⟨rfl, rfl⟩
      · right; left; exact ⟨by omega, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

/-- The ellipse $x^2 - xy + y^2 = 1$ has exactly $6$ integer points. -/
theorem card_vietaConic_one_one : Nat.card {z : ℤ × ℤ // vietaConic 1 1 z.1 z.2} = 6 := by
  let e : {z : ℤ × ℤ // vietaConic 1 1 z.1 z.2} ≃ Fin 6 :=
    { toFun z :=
        if z.1 = (1, 0) then 0 else if z.1 = (1, 1) then 1 else if z.1 = (0, 1) then 2 else
          if z.1 = (0, -1) then 3 else if z.1 = (-1, -1) then 4 else 5
      invFun :=
        ![⟨(1, 0), by decide⟩, ⟨(1, 1), by decide⟩, ⟨(0, 1), by decide⟩,
          ⟨(0, -1), by decide⟩, ⟨(-1, -1), by decide⟩, ⟨(-1, 0), by decide⟩]
      left_inv z := by
        rcases vietaConic_one_one_six_iff.mp z.2 with
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact Subtype.ext (by have hz : z.1 = (_, _) := Prod.ext h1 h2; simp [hz])
      right_inv i := by fin_cases i <;> rfl }
  exact (Nat.card_congr e).trans (Nat.card_fin 6)

/-- Bijection between integer points on $x^2 - xy + y^2 = 1$ and norm-one units of the
quadratic order of discriminant $-3$. -/
noncomputable def vietaConicOneOneEquivNormOneUnits :
    {z : ℤ × ℤ // vietaConic 1 1 z.1 z.2} ≃
      TauCeti.QuadraticOrder.normOneUnits (-3) (by decide) where
  toFun z :=
    let w : QuadraticAlgebra ℤ (((-3 : ℤ) - (-3 : ℤ) ^ 2) / 4) (-3) := ⟨z.1.1 + z.1.2, z.1.2⟩
    have hw : w.norm = 1 := by
      have h4 := TauCeti.QuadraticOrder.four_mul_norm_eq_trace_sq_sub (-3) (by decide) w
      have hc := vietaConic_iff.mp z.2
      dsimp only [w] at h4; linarith
    ⟨⟨TauCeti.QuadraticOrder.equivToSubalgebra (-3) (by decide) w,
        TauCeti.QuadraticOrder.equivToSubalgebra (-3) (by decide) (star w),
        by rw [← map_mul, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hw, map_one, map_one],
        by rw [mul_comm, ← map_mul, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hw,
          map_one, map_one]⟩,
      by
        rw [TauCeti.QuadraticOrder.mem_normOneUnits_iff]
        change _root_.Algebra.norm ℤ (TauCeti.QuadraticOrder.equivToSubalgebra (-3) _ w) = 1
        rw [TauCeti.QuadraticOrder.norm_equivToSubalgebra, hw]⟩
  invFun u :=
    let w := (TauCeti.QuadraticOrder.equivToSubalgebra (-3) (by decide)).symm
      (u : (TauCeti.QuadraticOrder.toSubalgebra (-3) (by decide))ˣ)
    ⟨(w.re - w.im, w.im), by
      rw [vietaConic_iff]
      have hw : w.norm = 1 := by
        rw [← TauCeti.QuadraticOrder.norm_equivToSubalgebra, AlgEquiv.apply_symm_apply]
        exact (TauCeti.QuadraticOrder.mem_normOneUnits_iff _ _ _).mp u.2
      have h4 := TauCeti.QuadraticOrder.four_mul_norm_eq_trace_sq_sub (-3) (by decide) w
      linarith⟩
  left_inv z := by ext <;> dsimp only <;> rw [AlgEquiv.symm_apply_apply]; simp
  right_inv u := by
    apply Subtype.ext; apply Units.ext; apply Subtype.ext; dsimp only
    set w := (TauCeti.QuadraticOrder.equivToSubalgebra (-3) (by decide)).symm
      (u : (TauCeti.QuadraticOrder.toSubalgebra (-3) (by decide))ˣ)
    have hw : (⟨w.re - w.im + w.im, w.im⟩ :
        QuadraticAlgebra ℤ (((-3 : ℤ) - (-3 : ℤ) ^ 2) / 4) (-3)) = w := by ext <;> simp
    rw [hw, AlgEquiv.apply_symm_apply]

theorem coe_vietaConicOneOneEquivNormOneUnits_apply
    (z : {z : ℤ × ℤ // vietaConic 1 1 z.1 z.2}) :
    (((vietaConicOneOneEquivNormOneUnits z :
        (TauCeti.QuadraticOrder.toSubalgebra (-3) (by decide))ˣ) :
        TauCeti.QuadraticOrder.toSubalgebra (-3) (by decide)) :
        QuadraticAlgebra ℚ ((-3 : ℤ) : ℚ) 0) =
      ⟨(z.1.1 : ℚ) - (z.1.2 : ℚ) / 2, (z.1.2 : ℚ) / 2⟩ := by
  change (TauCeti.QuadraticOrder.equivToSubalgebra (-3) (by decide) ⟨z.1.1 + z.1.2, z.1.2⟩ :
      QuadraticAlgebra ℚ ((-3 : ℤ) : ℚ) 0) = _
  rw [TauCeti.QuadraticOrder.coe_equivToSubalgebra_apply, TauCeti.QuadraticOrder.lift_apply,
    zsmul_eq_mul, zsmul_eq_mul]
  ext
  · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast,
      QuadraticAlgebra.im_intCast, TauCeti.QuadraticOrder.generator_re,
      TauCeti.QuadraticOrder.generator_im, mul_one, mul_zero, zero_mul, add_zero]
    push_cast; ring
  · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
      QuadraticAlgebra.im_intCast, TauCeti.QuadraticOrder.generator_re,
      TauCeti.QuadraticOrder.generator_im, mul_one, mul_zero, zero_mul, add_zero, zero_add]
    ring

/-- Alternating `vietaSharp 1` and `vietaFlat 1` cycle connecting all $6$ integer points on
$x^2 - xy + y^2 = 1$ (Fig. `\label{AEll}`). -/
theorem vietaConic_one_one_six_cycle :
    vietaSharp 1 (1, 0) = (1, 1) ∧ vietaFlat 1 (1, 1) = (0, 1) ∧
      vietaSharp 1 (0, 1) = (0, -1) ∧ vietaFlat 1 (0, -1) = (-1, -1) ∧
      vietaSharp 1 (-1, -1) = (-1, 0) ∧ vietaFlat 1 (-1, 0) = (1, 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp

/-- For any negative discriminant $d \le -2$, Pell's equation $x^2 - d y^2 = 1$ has only $\pm 1$. -/
theorem pell_solution_of_d_le_neg_two {d : ℤ} (hd : d ≤ -2) (a : Pell.Solution₁ d) :
    a = 1 ∨ a = -1 := by
  rw [Pell.Solution₁.eq_one_or_neg_one_iff_y_eq_zero]
  rcases a.eq_zero_of_d_neg (by omega) with hx | hy
  · exfalso
    have hprop := a.prop
    rw [hx, zero_pow two_ne_zero, zero_sub] at hprop
    have hy0 : a.y ≠ 0 := by intro h0; rw [h0] at hprop; norm_num at hprop
    have hy1 : 1 ≤ a.y ^ 2 := by have := sq_pos_of_ne_zero hy0; omega
    have hge := mul_le_mul_of_nonneg_right (by omega : (2 : ℤ) ≤ -d) (sq_nonneg a.y)
    linarith
  · exact hy

end Papers.arxiv_2601_15229
