module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Quang Ham, Dung The Tran,
   "Erdős--Falconer distance conjecture from an analytic perspective", arXiv:2607.05926,
   https://arxiv.org/abs/2607.05926. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05926.KloostermanMoments
public import PaperLib.FieldTheory.Finite.QuadraticInvolution

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cubic-Moment $q^{-1/3}$ Bound, Unconditional Thresholds, and Concrete Witnesses

Section 4.4 and Corollary 1.4 of `arXiv:2607.05926` (Le Quang Ham and Dung The Tran,
*Erdős--Falconer distance conjecture from an analytic perspective*), together with concrete
intended-domain witnesses over `ZMod 5` and `ZMod 7`:

- `kloostermanMatrix`, `kloostermanMatrix_mulVec_one`, `kloostermanMatrix_sq`: the `K^× × K^×`
  Kloosterman matrix `K`, with `K 1 = 1`
  and `K^2 = q^2 I - (q + 1) J`.
- `abs_sum_kloosterman_cube_le`: elementary cubic
  correlation bound `|∑_{s ∈ K^×} K(s t₁) K(s t₂) K(s t₃)| ≤ (q + 1)^2`.
- `centered_cubic_lower_bound`: one-sided centered
  cubic-moment inequality.
- `prop_theta_third_exact`, `prop_theta_third`:
  unconditional `q^{-1/3}` lower bound for `0 < α < 1/2`.
- `cor_unconditional_half`, `cor_unconditional_third`:
  unconditional two-set distance thresholds `q^{m + 1/2}` (`0 < α < 1`) and `q^{m + 1/3}`
  (`0 < α < 1/2`).
- `witness_zmod_five_balanced_gram`, `witness_zmod_seven_coset_and_matrix`: non-vacuity and
  intended-domain witnesses over `ZMod 5` and `ZMod 7`.

## Main declarations

- `Papers.arxiv_2607_05926.kloostermanMatrix`
- `Papers.arxiv_2607_05926.kloostermanMatrix_mulVec_one`
- `Papers.arxiv_2607_05926.kloostermanMatrix_sq`
- `Papers.arxiv_2607_05926.abs_sum_kloosterman_cube_le`
- `Papers.arxiv_2607_05926.centered_cubic_lower_bound`
- `Papers.arxiv_2607_05926.prop_theta_third_exact`
- `Papers.arxiv_2607_05926.prop_theta_third`
- `Papers.arxiv_2607_05926.cor_unconditional_half`
- `Papers.arxiv_2607_05926.cor_unconditional_third`
- `Papers.arxiv_2607_05926.witness_zmod_five_balanced_gram`
- `Papers.arxiv_2607_05926.witness_zmod_seven_coset_and_matrix`

## Source correspondence

- `Erdos--Falconer_distance_conjecture_from_an_analytic_perspective.tex` (`arXiv:2607.05926`):
  - Section 4.4:
    `kloostermanMatrix_sq`, `abs_sum_kloosterman_cube_le`, `centered_cubic_lower_bound`,
    `prop_theta_third_exact`, `prop_theta_third`.
  - Section 1: `cor_unconditional_half`,
    `cor_unconditional_third`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_05926

open Filter PaperLib.FiniteFieldDistance Matrix

/-! ### Unconditional `q^{-1/3}` lower bound via cubic moment -/

section ThetaThird

/-- The real `K^× × K^×` Kloosterman matrix `K(s t)` (`s, t ∈ K^×`). -/
noncomputable def kloostermanMatrix {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (e : AddChar K ℂ) : Matrix Kˣ Kˣ ℝ :=
  Matrix.of fun s t ↦ (AddChar.kloostermanSum e 1 ((s : K) * (t : K))).re

theorem kloostermanMatrix_apply {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (e : AddChar K ℂ) (s t : Kˣ) :
    kloostermanMatrix e s t = (AddChar.kloostermanSum e 1 ((s : K) * (t : K))).re := rfl

/-- The Kloosterman matrix fixes the all-ones vector: `K 1 = 1`. -/
theorem kloostermanMatrix_mulVec_one {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {e : AddChar K ℂ} (he : e ≠ 1) :
    (kloostermanMatrix e).mulVec (fun _ ↦ 1) = fun _ ↦ 1 := by
  ext s
  simp only [Matrix.mulVec, dotProduct, kloostermanMatrix_apply, mul_one]
  have hsum : ∑ t : Kˣ, AddChar.kloostermanSum e 1 ((s : K) * (t : K)) = 1 := by
    have hbi :
        ∑ t : Kˣ, AddChar.kloostermanSum e 1 ((s : K) * (t : K)) =
          ∑ x : Kˣ, AddChar.kloostermanSum e 1 (x : K) :=
      Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun _ ↦ rfl
    rw [hbi, AddChar.sum_unit_kloostermanSum_right he one_ne_zero]
  simpa [Complex.re_sum] using congrArg Complex.re hsum

/-- Square identity for the Kloosterman matrix: `K^2 = q^2 I - (q + 1) J`. -/
theorem kloostermanMatrix_sq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {e : AddChar K ℂ} (he : e ≠ 1) :
    kloostermanMatrix e * kloostermanMatrix e =
      ((Fintype.card K : ℝ) ^ 2) • (1 : Matrix Kˣ Kˣ ℝ) -
        ((Fintype.card K : ℝ) + 1) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  ext t u
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, smul_eq_mul, kloostermanMatrix_apply]
  have hbi :
      ∑ s : Kˣ,
          (AddChar.kloostermanSum e 1 ((t : K) * (s : K))).re *
            (AddChar.kloostermanSum e 1 ((s : K) * (u : K))).re =
        ∑ s ∈ Finset.univ.erase (0 : K),
          (AddChar.kloostermanSum e 1 (s * (t : K))).re *
            (AddChar.kloostermanSum e 1 (s * (u : K))).re := by
    refine Finset.sum_bij (s := Finset.univ) (t := Finset.univ.erase (0 : K))
      (fun s _ ↦ (s : K))
      (fun s _ ↦ Finset.mem_erase.mpr ⟨s.ne_zero, Finset.mem_univ _⟩)
      (fun s₁ _ s₂ _ h ↦ Units.ext h)
      (fun x hx ↦ ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩)
      (fun s _ ↦ by rw [mul_comm (t : K) (s : K)])
  rw [hbi, sum_erase_zero_kloosterman_mul_eq he t.ne_zero u.ne_zero]
  by_cases htu : t = u
  · simp only [htu, ↓reduceIte]
    ring
  · have htu' : (t : K) ≠ (u : K) := fun h ↦ htu (Units.ext h)
    simp only [htu, htu', ↓reduceIte]
    ring

private def cubicS0 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (t₁ t₂ t₃ : Kˣ) : Finset (Kˣ × Kˣ) :=
  Finset.univ.filter (fun p ↦ (t₁ : K) * ↑p.1⁻¹ + (t₂ : K) * ↑p.2⁻¹ + (t₃ : K) = 0)

private def cubicS1 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (t₁ t₂ t₃ : Kˣ) : Finset (Kˣ × Kˣ) :=
  (cubicS0 t₁ t₂ t₃).filter (fun p ↦ (p.1 : K) + (p.2 : K) + 1 = 0)

private lemma card_cubicS0 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (t₁ t₂ t₃ : Kˣ) :
    (cubicS0 t₁ t₂ t₃).card = Fintype.card K - 2 := by
  let bad : Kˣ := -(t₁ * t₃⁻¹)
  have hbi : (cubicS0 t₁ t₂ t₃).card = ((Finset.univ : Finset Kˣ).erase bad).card := by
    refine Finset.card_bij (fun p _ ↦ p.1)
      (fun p hp ↦ Finset.mem_erase.mpr ⟨fun hbad ↦ ?_, Finset.mem_univ _⟩)
      (fun p₁ hp₁ p₂ hp₂ ha ↦ by
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        rw [ha] at h1
        have hb : (t₂ : K) * ↑p₁.2⁻¹ = (t₂ : K) * ↑p₂.2⁻¹ := by linear_combination h1 - h2
        exact Prod.ext ha (inv_inj.mp (Units.ext (mul_left_cancel₀ t₂.ne_zero hb))))
      (fun a ha ↦ ?_)
    · have hmem := (Finset.mem_filter.mp hp).2
      rw [hbad] at hmem
      have hzero : (t₁ : K) * ↑bad⁻¹ + (t₃ : K) = 0 := by
        simp only [bad, inv_neg, _root_.mul_inv_rev, Units.val_neg, Units.val_mul,
          Units.val_inv_eq_inv_val]
        field_simp [t₁.ne_zero, t₃.ne_zero]; ring
      have ht2 : (t₂ : K) * ↑p.2⁻¹ = 0 := by linear_combination hmem - hzero
      exact mul_ne_zero t₂.ne_zero (p.2⁻¹).ne_zero ht2
    · have hne : (t₁ : K) * ↑a⁻¹ + (t₃ : K) ≠ 0 := by
        intro hzero
        apply (Finset.mem_erase.mp ha).1
        apply Units.ext
        have h' : (t₁ : K) * (a : K)⁻¹ + (t₃ : K) = 0 := by
          simpa [Units.val_inv_eq_inv_val] using hzero
        have hmul : (a : K) = -((t₁ : K) * (t₃ : K)⁻¹) := by
          field_simp [a.ne_zero, t₃.ne_zero] at h' ⊢; linear_combination h'
        simpa [bad, Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val] using hmul
      let rhs : Kˣ := Units.mk0 ((t₁ : K) * ↑a⁻¹ + (t₃ : K)) hne
      let b : Kˣ := -(t₂ * rhs⁻¹)
      refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simp only [b, inv_neg, _root_.mul_inv_rev, Units.val_neg, Units.val_mul,
        Units.val_inv_eq_inv_val, rhs, Units.val_mk0]
      field_simp [t₂.ne_zero, hne]; ring
  rw [hbi, Finset.card_erase_of_mem (Finset.mem_univ bad), Finset.card_univ,
    ← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card]
  omega

private lemma card_cubicS1_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (t₁ t₂ t₃ : Kˣ) :
    (cubicS1 t₁ t₂ t₃).card ≤ 2 := by
  let P : Polynomial K :=
    Polynomial.C (t₃ : K) * Polynomial.X ^ 2 +
      Polynomial.C ((t₁ : K) - (t₂ : K) + (t₃ : K)) * Polynomial.X + Polynomial.C (t₁ : K)
  have hP_ne : P ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero, zero_add, Polynomial.eval_zero] at hev
    exact t₁.ne_zero hev
  have hP_deg : P.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans
      (max_le ?_ ((Polynomial.natDegree_C _).le.trans (by norm_num)))
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 2)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_X_le.trans (by norm_num))
  have hmap : (cubicS1 t₁ t₂ t₃).card ≤ P.roots.toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ (p.1 : K)) ?_ ?_
    · intro p hp
      have hpS₁ := Finset.mem_filter.mp hp
      have hpS₀ := Finset.mem_filter.mp hpS₁.1
      have hb : (p.2 : K) = -1 - (p.1 : K) := by linear_combination hpS₁.2
      have hmul' :
          ((p.1 : K) * (p.2 : K)) *
            ((t₁ : K) * (p.1 : K)⁻¹ + (t₂ : K) * (p.2 : K)⁻¹ + (t₃ : K)) = 0 := by
        simpa [Units.val_inv_eq_inv_val] using congrArg (((p.1 : K) * (p.2 : K)) * ·) hpS₀.2
      have h1 : (t₁ : K) * (p.2 : K) + (t₂ : K) * (p.1 : K) +
          (t₃ : K) * (p.1 : K) * (p.2 : K) = 0 := by
        field_simp [p.1.ne_zero, p.2.ne_zero] at hmul'
        linear_combination hmul'
      rw [hb] at h1
      have hpoly : P.eval (p.1 : K) = 0 := by
        simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        linear_combination -h1
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hpoly)
    · intro p₁ hp₁ p₂ hp₂ ha
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext (Units.ext ha) (Units.ext (by linear_combination h1 - h2 - ha))
  exact hmap.trans
    ((Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans hP_deg))

private lemma sum_kloosterman_cube_expand {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {e : AddChar K ℂ} (he : e ≠ 1) (t₁ t₂ t₃ : Kˣ) :
    ∑ s : Kˣ, AddChar.kloostermanSum e 1 ((s : K) * t₁) *
        AddChar.kloostermanSum e 1 ((s : K) * t₂) * AddChar.kloostermanSum e 1 ((s : K) * t₃) =
      1 + (Fintype.card K : ℂ) * ∑ a : Kˣ, ∑ b : Kˣ,
        if (t₁ : K) * ↑a⁻¹ + (t₂ : K) * ↑b⁻¹ + (t₃ : K) = 0 then
          ∑ z : Kˣ, e (((a : K) + (b : K) + 1) * (z : K))
        else 0 := by
  let qC : ℂ := (Fintype.card K : ℂ)
  have hbi_s :
      ∑ s : Kˣ, AddChar.kloostermanSum e 1 ((s : K) * t₁) *
          AddChar.kloostermanSum e 1 ((s : K) * t₂) * AddChar.kloostermanSum e 1 ((s : K) * t₃) =
        ∑ s ∈ Finset.univ.erase (0 : K), AddChar.kloostermanSum e 1 (s * t₁) *
          AddChar.kloostermanSum e 1 (s * t₂) * AddChar.kloostermanSum e 1 (s * t₃) :=
    Finset.sum_bij (s := Finset.univ) (t := Finset.univ.erase (0 : K)) (fun s _ ↦ (s : K))
      (fun s _ ↦ Finset.mem_erase.mpr ⟨s.ne_zero, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Units.ext h)
      (fun x hx ↦ ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hexpand :
      ∑ s ∈ Finset.univ.erase (0 : K), AddChar.kloostermanSum e 1 (s * t₁) *
          AddChar.kloostermanSum e 1 (s * t₂) * AddChar.kloostermanSum e 1 (s * t₃) =
        ∑ x : Kˣ, ∑ y : Kˣ, ∑ z : Kˣ, e ((x : K) + (y : K) + (z : K)) *
          ∑ s ∈ Finset.univ.erase (0 : K),
            e (s * ((t₁ : K) * ↑x⁻¹ + (t₂ : K) * ↑y⁻¹ + (t₃ : K) * ↑z⁻¹)) := by
    simp_rw [AddChar.kloostermanSum_def, one_mul]
    have hterm (s : K) :
        (∑ x : Kˣ, e ((x : K) + s * t₁ * ↑x⁻¹)) * (∑ y : Kˣ, e ((y : K) + s * t₂ * ↑y⁻¹)) *
            (∑ z : Kˣ, e ((z : K) + s * t₃ * ↑z⁻¹)) =
          ∑ x : Kˣ, ∑ y : Kˣ, ∑ z : Kˣ, e ((x : K) + (y : K) + (z : K)) *
            e (s * ((t₁ : K) * ↑x⁻¹ + (t₂ : K) * ↑y⁻¹ + (t₃ : K) * ↑z⁻¹)) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← e.map_add_eq_mul, ← e.map_add_eq_mul, ← e.map_add_eq_mul]; congr 1; ring
    simp_rw [hterm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum ..).symm
  have h1 : ∑ r : Kˣ, e (r : K) = -1 := by simpa using sum_units_addChar_mul he (1 : K)
  have hconst : ∑ x : Kˣ, ∑ y : Kˣ, ∑ z : Kˣ, e ((x : K) + (y : K) + (z : K)) = -1 := by
    have hterm (x y z : Kˣ) :
        e ((x : K) + (y : K) + (z : K)) = e (x : K) * e (y : K) * e (z : K) := by
      rw [e.map_add_eq_mul, e.map_add_eq_mul]
    simp_rw [hterm]
    calc ∑ x : Kˣ, ∑ y : Kˣ, ∑ z : Kˣ, e (x : K) * e (y : K) * e (z : K)
        = ∑ x : Kˣ, ∑ y : Kˣ, (e (x : K) * e (y : K)) * ∑ z : Kˣ, e (z : K) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          exact (Finset.mul_sum ..).symm
      _ = (∑ x : Kˣ, ∑ y : Kˣ, e (x : K) * e (y : K)) * ∑ z : Kˣ, e (z : K) := by
          simp_rw [← Finset.sum_mul]
      _ = (∑ x : Kˣ, e (x : K)) * (∑ y : Kˣ, e (y : K)) * (∑ z : Kˣ, e (z : K)) := by
          congr 1
          calc ∑ x : Kˣ, ∑ y : Kˣ, e (x : K) * e (y : K)
              = ∑ x : Kˣ, e (x : K) * ∑ y : Kˣ, e (y : K) :=
                Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum ..).symm
            _ = (∑ x : Kˣ, e (x : K)) * ∑ y : Kˣ, e (y : K) := (Finset.sum_mul ..).symm
      _ = (-1) * (-1) * (-1) := by rw [h1]
      _ = -1 := by ring
  have hswap :
      ∑ x : Kˣ, ∑ y : Kˣ, ∑ z : Kˣ, e ((x : K) + (y : K) + (z : K)) *
          (if (t₁ : K) * ↑x⁻¹ + (t₂ : K) * ↑y⁻¹ + (t₃ : K) * ↑z⁻¹ = 0 then qC else 0) =
        ∑ z : Kˣ, ∑ a : Kˣ, ∑ b : Kˣ, e (((a : K) + (b : K) + 1) * (z : K)) *
          (if (t₁ : K) * ↑a⁻¹ + (t₂ : K) * ↑b⁻¹ + (t₃ : K) = 0 then qC else 0) := by
    have hcomm1 :
        ∑ x : Kˣ, ∑ y : Kˣ, ∑ z : Kˣ, e ((x : K) + (y : K) + (z : K)) *
            (if (t₁ : K) * ↑x⁻¹ + (t₂ : K) * ↑y⁻¹ + (t₃ : K) * ↑z⁻¹ = 0 then qC else 0) =
          ∑ z : Kˣ, ∑ x : Kˣ, ∑ y : Kˣ, e ((x : K) + (y : K) + (z : K)) *
            (if (t₁ : K) * ↑x⁻¹ + (t₂ : K) * ↑y⁻¹ + (t₃ : K) * ↑z⁻¹ = 0 then qC else 0) := by
      calc ∑ x : Kˣ, ∑ y : Kˣ, ∑ z : Kˣ, e ((x : K) + (y : K) + (z : K)) *
              (if (t₁ : K) * ↑x⁻¹ + (t₂ : K) * ↑y⁻¹ + (t₃ : K) * ↑z⁻¹ = 0 then qC else 0)
          = ∑ x : Kˣ, ∑ z : Kˣ, ∑ y : Kˣ, e ((x : K) + (y : K) + (z : K)) *
              (if (t₁ : K) * ↑x⁻¹ + (t₂ : K) * ↑y⁻¹ + (t₃ : K) * ↑z⁻¹ = 0 then qC else 0) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ z : Kˣ, ∑ x : Kˣ, ∑ y : Kˣ, e ((x : K) + (y : K) + (z : K)) *
              (if (t₁ : K) * ↑x⁻¹ + (t₂ : K) * ↑y⁻¹ + (t₃ : K) * ↑z⁻¹ = 0 then qC else 0) :=
            Finset.sum_comm
    rw [hcomm1]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    refine (Fintype.sum_equiv (Equiv.mulRight z) _ _ fun a ↦ ?_).symm
    refine Fintype.sum_equiv (Equiv.mulRight z) _ _ fun b ↦ ?_
    have heq :
        (t₁ : K) * ↑((Equiv.mulRight z) a)⁻¹ + (t₂ : K) * ↑((Equiv.mulRight z) b)⁻¹ +
            (t₃ : K) * ↑z⁻¹ =
          (z⁻¹ : Kˣ) * ((t₁ : K) * ↑a⁻¹ + (t₂ : K) * ↑b⁻¹ + (t₃ : K)) := by
      simp only [Equiv.coe_mulRight, _root_.mul_inv_rev, Units.val_mul, Units.val_inv_eq_inv_val]
      ring
    have hcond :
        ((t₁ : K) * ↑((Equiv.mulRight z) a)⁻¹ + (t₂ : K) * ↑((Equiv.mulRight z) b)⁻¹ +
            (t₃ : K) * ↑z⁻¹ = 0) ↔
          ((t₁ : K) * ↑a⁻¹ + (t₂ : K) * ↑b⁻¹ + (t₃ : K) = 0) := by
      rw [heq, mul_eq_zero, or_iff_right (Units.ne_zero z⁻¹)]
    by_cases hcz :
        (t₁ : K) * ↑((Equiv.mulRight z) a)⁻¹ + (t₂ : K) * ↑((Equiv.mulRight z) b)⁻¹ +
          (t₃ : K) * ↑z⁻¹ = 0
    · simp only [hcz, hcond.mp hcz, ↓reduceIte]
      congr 2; simp only [Equiv.coe_mulRight, Units.val_mul]; ring
    · simp only [hcz, mt hcond.mpr hcz, ↓reduceIte, mul_zero]
  have hproj :
      ∑ x : Kˣ, ∑ y : Kˣ, ∑ z : Kˣ, e ((x : K) + (y : K) + (z : K)) *
          (if (t₁ : K) * ↑x⁻¹ + (t₂ : K) * ↑y⁻¹ + (t₃ : K) * ↑z⁻¹ = 0 then qC else 0) =
        qC * ∑ a : Kˣ, ∑ b : Kˣ,
          if (t₁ : K) * ↑a⁻¹ + (t₂ : K) * ↑b⁻¹ + (t₃ : K) = 0 then
            ∑ z : Kˣ, e (((a : K) + (b : K) + 1) * (z : K))
          else 0 := by
    rw [hswap, Finset.sum_comm]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs with hcond
    · rw [← Finset.sum_mul, mul_comm _ qC]
    · simp
  rw [hbi_s, hexpand]
  simp_rw [sum_erase_zero_addChar_mul he, mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [hconst, hproj, sub_neg_eq_add, add_comm]

/-- Elementary cubic Kloosterman correlation bound: for every `t₁, t₂, t₃ ∈ K^×`,
`|∑_{s ∈ K^×} K(s t₁) K(s t₂) K(s t₃)| ≤ (q + 1)^2`. -/
theorem abs_sum_kloosterman_cube_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {e : AddChar K ℂ} (he : e ≠ 1) (t₁ t₂ t₃ : Kˣ) :
    |∑ s : Kˣ,
        (AddChar.kloostermanSum e 1 ((s : K) * t₁)).re *
          (AddChar.kloostermanSum e 1 ((s : K) * t₂)).re *
          (AddChar.kloostermanSum e 1 ((s : K) * t₃)).re| ≤
      ((Fintype.card K : ℝ) + 1) ^ 2 := by
  let qC : ℂ := (Fintype.card K : ℂ)
  let qR : ℝ := (Fintype.card K : ℝ)
  let S₀ := cubicS0 t₁ t₂ t₃
  let S₁ := cubicS1 t₁ t₂ t₃
  have hS₁_sub : S₁ ⊆ S₀ := Finset.filter_subset _ _
  have hsum_exact :
      ∑ s : Kˣ, AddChar.kloostermanSum e 1 ((s : K) * t₁) *
          AddChar.kloostermanSum e 1 ((s : K) * t₂) * AddChar.kloostermanSum e 1 ((s : K) * t₃) =
        qC * ((S₁.card : ℂ) * (qC - 1) - ((S₀.card - S₁.card : ℕ) : ℂ)) + 1 := by
    rw [sum_kloosterman_cube_expand he t₁ t₂ t₃]
    have hS₀_sum :
        ∑ p : Kˣ × Kˣ,
            (if (t₁ : K) * ↑p.1⁻¹ + (t₂ : K) * ↑p.2⁻¹ + (t₃ : K) = 0 then
              ∑ z : Kˣ, e (((p.1 : K) + (p.2 : K) + 1) * (z : K))
            else 0) =
          ∑ p ∈ S₀, ∑ z : Kˣ, e (((p.1 : K) + (p.2 : K) + 1) * (z : K)) := by
      rw [← Finset.sum_filter]; rfl
    have hS₀_prod :
        ∑ a : Kˣ, ∑ b : Kˣ,
            (if (t₁ : K) * ↑a⁻¹ + (t₂ : K) * ↑b⁻¹ + (t₃ : K) = 0 then
              ∑ z : Kˣ, e (((a : K) + (b : K) + 1) * (z : K))
            else 0) =
          ∑ p ∈ S₀, ∑ z : Kˣ, e (((p.1 : K) + (p.2 : K) + 1) * (z : K)) := by
      rw [← hS₀_sum]
      exact (Fintype.sum_prod_type (fun p : Kˣ × Kˣ ↦
        if (t₁ : K) * ↑p.1⁻¹ + (t₂ : K) * ↑p.2⁻¹ + (t₃ : K) = 0 then
          ∑ z : Kˣ, e (((p.1 : K) + (p.2 : K) + 1) * (z : K))
        else 0)).symm
    rw [hS₀_prod, ← Finset.sum_sdiff hS₁_sub
      (f := fun p : Kˣ × Kˣ ↦ ∑ z : Kˣ, e (((p.1 : K) + (p.2 : K) + 1) * (z : K)))]
    have h1_sum : ∑ p ∈ S₁, ∑ z : Kˣ, e (((p.1 : K) + (p.2 : K) + 1) * (z : K)) =
        (S₁.card : ℂ) * (qC - 1) := by
      have hconst1 : ∀ p ∈ S₁, ∑ z : Kˣ, e (((p.1 : K) + (p.2 : K) + 1) * (z : K)) = qC - 1 := by
        intro p hp
        have hz : (p.1 : K) + (p.2 : K) + 1 = 0 := (Finset.mem_filter.mp hp).2
        rw [sum_units_addChar_mul he]; simp only [hz, ↓reduceIte, qC]
      rw [Finset.sum_congr rfl hconst1, Finset.sum_const, nsmul_eq_mul]
    have h2_sum : ∑ p ∈ S₀ \ S₁, ∑ z : Kˣ, e (((p.1 : K) + (p.2 : K) + 1) * (z : K)) =
        -((S₀.card - S₁.card : ℕ) : ℂ) := by
      have hconst2 : ∀ p ∈ S₀ \ S₁,
          ∑ z : Kˣ, e (((p.1 : K) + (p.2 : K) + 1) * (z : K)) = -1 := by
        intro p hp
        have hne : (p.1 : K) + (p.2 : K) + 1 ≠ 0 := fun h0 ↦
          (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, h0⟩)
        rw [sum_units_addChar_mul he]; simp only [hne, ↓reduceIte]
      rw [Finset.sum_congr rfl hconst2, Finset.sum_const, Finset.card_sdiff_of_subset hS₁_sub,
        nsmul_eq_mul, mul_neg_one]
    rw [h1_sum, h2_sum]; change 1 + qC * _ = _; ring
  have hre_exact :
      ∑ s : Kˣ, (AddChar.kloostermanSum e 1 ((s : K) * t₁)).re *
          (AddChar.kloostermanSum e 1 ((s : K) * t₂)).re *
          (AddChar.kloostermanSum e 1 ((s : K) * t₃)).re =
        ((S₁.card : ℝ) - 1) * qR ^ 2 + 2 * qR + 1 := by
    have hre := congrArg Complex.re hsum_exact
    have hlhs :
        (∑ s : Kˣ, AddChar.kloostermanSum e 1 ((s : K) * t₁) *
            AddChar.kloostermanSum e 1 ((s : K) * t₂) *
            AddChar.kloostermanSum e 1 ((s : K) * t₃)).re =
          ∑ s : Kˣ, (AddChar.kloostermanSum e 1 ((s : K) * t₁)).re *
            (AddChar.kloostermanSum e 1 ((s : K) * t₂)).re *
            (AddChar.kloostermanSum e 1 ((s : K) * t₃)).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [Complex.mul_re, AddChar.im_kloostermanSum_eq_zero]
    rw [hlhs] at hre
    have hrhs_re :
        (qC * ((S₁.card : ℂ) * (qC - 1) - ((S₀.card - S₁.card : ℕ) : ℂ)) + 1).re =
          qR * ((S₁.card : ℝ) * (qR - 1) - ((S₀.card - S₁.card : ℕ) : ℝ)) + 1 := by
      simp [qC, qR]
    rw [hrhs_re] at hre
    have hS₀_ge : S₁.card ≤ S₀.card := Finset.card_le_card hS₁_sub
    have hq2 : 2 ≤ Fintype.card K := by have := Fintype.one_lt_card (α := K); omega
    have hS₀_r : (S₀.card : ℝ) = qR - 2 := by
      rw [card_cubicS0 t₁ t₂ t₃, Nat.cast_sub hq2]; simp [qR]
    rw [Nat.cast_sub hS₀_ge, hS₀_r] at hre
    linarith [hre]
  rw [hre_exact, abs_le]
  have hq2_r : (2 : ℝ) ≤ qR := by
    have : 2 ≤ Fintype.card K := by have := Fintype.one_lt_card (α := K); omega
    dsimp only [qR]; exact_mod_cast this
  have hS₁_le : S₁.card ≤ 2 := card_cubicS1_le t₁ t₂ t₃
  change -((qR + 1) ^ 2) ≤ ((S₁.card : ℝ) - 1) * qR ^ 2 + 2 * qR + 1 ∧
    ((S₁.card : ℝ) - 1) * qR ^ 2 + 2 * qR + 1 ≤ (qR + 1) ^ 2
  rcases (by omega : S₁.card = 0 ∨ S₁.card = 1 ∨ S₁.card = 2) with hk | hk | hk <;>
    simp [hk] <;> constructor <;> nlinarith

/-- One-sided centered cubic-moment lower bound for zero-mean functions `X : Ω → ℝ` bounded
below by `-A` and attaining `-A` on at least `(1 - α) |Ω|` points (`0 < α < 1/2`). -/
theorem centered_cubic_lower_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω] {α A : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 2) (hA : 0 ≤ A) {X : Ω → ℝ}
    (hmean : (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, X ω = 0)
    (hge : ∀ ω : Ω, -A ≤ X ω)
    (hcount : (1 - α) * (Fintype.card Ω : ℝ) ≤
      ((Finset.univ.filter (fun ω : Ω ↦ X ω = -A)).card : ℝ)) :
    A ^ 3 * ((1 - α) * (1 - 2 * α) / α ^ 2) ≤ (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, X ω ^ 3 := by
  classical
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_zero : ∑ ω : Ω, X ω = 0 :=
    (mul_eq_zero.mp hmean).resolve_left (inv_ne_zero hΩ_pos.ne')
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · simp only [zero_pow (by norm_num : 3 ≠ 0), zero_mul, neg_zero] at hge ⊢
    have hX_zero : ∀ ω : Ω, X ω = 0 := fun ω ↦ by
      by_contra hne
      have hpos : 0 < X ω := lt_of_le_of_ne (hge ω) (Ne.symm hne)
      have hsum_pos : 0 < ∑ ω' : Ω, X ω' :=
        Finset.sum_pos' (fun ω' _ ↦ hge ω') ⟨ω, Finset.mem_univ ω, hpos⟩
      linarith
    simp [hX_zero]
  let Ω₀ : Finset Ω := Finset.univ.filter (fun ω ↦ X ω = -A)
  let Ω₁ : Finset Ω := Finset.univ \ Ω₀
  have hΩ₁_ne : Ω₁.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have hΩ₀_univ : Ω₀ = Finset.univ := Finset.Subset.antisymm (Finset.filter_subset _ _)
      (Finset.sdiff_eq_empty_iff_subset.mp hem)
    have hall : ∀ ω : Ω, X ω = -A := fun ω ↦ by
      have hmem : ω ∈ Ω₀ := hΩ₀_univ ▸ Finset.mem_univ ω
      exact (Finset.mem_filter.mp hmem).2
    have hsum_neg : ∑ ω : Ω, X ω = -(Fintype.card Ω : ℝ) * A := by
      simp [hall]
    have : -(Fintype.card Ω : ℝ) * A = 0 := hsum_neg.symm.trans hsum_zero
    nlinarith
  have hΩ₁_pos : (0 : ℝ) < (Ω₁.card : ℝ) := Nat.cast_pos.mpr hΩ₁_ne.card_pos
  let p : ℝ := (Ω₁.card : ℝ) / (Fintype.card Ω : ℝ)
  have hp_pos : 0 < p := div_pos hΩ₁_pos hΩ_pos
  have hcard_split : Ω₀.card + Ω₁.card = Fintype.card Ω := by
    dsimp only [Ω₁]
    rw [add_comm, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ]
    exact Nat.sub_add_cancel (Finset.card_filter_le _ _)
  have hp_le_α : p ≤ α := by
    have h1 : (Ω₁.card : ℝ) = (Fintype.card Ω : ℝ) - (Ω₀.card : ℝ) := by
      have : (Ω₀.card : ℝ) + (Ω₁.card : ℝ) = (Fintype.card Ω : ℝ) := by exact_mod_cast hcard_split
      linarith
    have h2 : (Ω₁.card : ℝ) ≤ α * (Fintype.card Ω : ℝ) := by linarith
    exact (div_le_iff₀ hΩ_pos).mpr h2
  have hp_lt_half : p < 1 / 2 := hp_le_α.trans_lt hα1
  let μ : ℝ := A / p
  have h2μ_ge : 0 ≤ 2 * μ - 3 * A := by
    have h2 : 2 * A < μ := by
      rw [lt_div_iff₀ hp_pos]
      nlinarith [hA_pos, hp_lt_half]
    linarith
  have hpt_ineq (ω : Ω) :
      (μ - A) ^ 3 + 3 * (μ - A) ^ 2 * (X ω + A - μ) ≤ X ω ^ 3 := by
    let y : ℝ := X ω + A
    have hy_nn : 0 ≤ y := by dsimp only [y]; linarith [hge ω]
    have hid : X ω ^ 3 - ((μ - A) ^ 3 + 3 * (μ - A) ^ 2 * (y - μ)) =
        (y - μ) ^ 2 * (y + (2 * μ - 3 * A)) := by
      have hX : X ω = y - A := by dsimp only [y]; ring
      rw [hX]
      ring
    have hdiff_nn : 0 ≤ (y - μ) ^ 2 * (y + (2 * μ - 3 * A)) :=
      mul_nonneg (sq_nonneg _) (add_nonneg hy_nn h2μ_ge)
    linarith [hid, hdiff_nn]
  have hsum_Y₁ : ∑ ω ∈ Ω₁, (X ω + A) = (Fintype.card Ω : ℝ) * A := by
    have hsum0 : ∑ ω ∈ Ω₀, (X ω + A) = 0 :=
      Finset.sum_eq_zero fun ω hω ↦ by linarith [(Finset.mem_filter.mp hω).2]
    have hsplit : ∑ ω : Ω, (X ω + A) = ∑ ω ∈ Ω₁, (X ω + A) + ∑ ω ∈ Ω₀, (X ω + A) := by
      rw [← Finset.sum_sdiff (Finset.filter_subset (fun ω : Ω ↦ X ω = -A) Finset.univ)]
    have htot : ∑ ω : Ω, (X ω + A) = (Fintype.card Ω : ℝ) * A := by
      rw [Finset.sum_add_distrib, hsum_zero, zero_add, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    linarith
  have hsum_diff₁ : ∑ ω ∈ Ω₁, (X ω + A - μ) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_Y₁, Finset.sum_const, nsmul_eq_mul]
    have hmul : (Ω₁.card : ℝ) * μ = (Fintype.card Ω : ℝ) * A := by
      dsimp only [μ, p]
      field_simp [hΩ_pos.ne', hΩ₁_pos.ne']
    linarith
  have hΩ₁_cube : (Ω₁.card : ℝ) * (μ - A) ^ 3 ≤ ∑ ω ∈ Ω₁, X ω ^ 3 := by
    have hle := Finset.sum_le_sum (s := Ω₁) fun ω _ ↦ hpt_ineq ω
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hsum_diff₁,
      mul_zero, add_zero] at hle
    exact hle
  have hΩ₀_cube : ∑ ω ∈ Ω₀, X ω ^ 3 = -(Ω₀.card : ℝ) * A ^ 3 := by
    have hconst : ∀ ω ∈ Ω₀, X ω ^ 3 = -A ^ 3 := fun ω hω ↦ by
      rw [(Finset.mem_filter.mp hω).2]; ring
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    ring
  have htot_cube :
      (Fintype.card Ω : ℝ) * (A ^ 3 * ((1 - p) * (1 - 2 * p) / p ^ 2)) ≤ ∑ ω : Ω, X ω ^ 3 := by
    have hsplit : ∑ ω : Ω, X ω ^ 3 = ∑ ω ∈ Ω₁, X ω ^ 3 + ∑ ω ∈ Ω₀, X ω ^ 3 := by
      rw [← Finset.sum_sdiff (Finset.filter_subset (fun ω : Ω ↦ X ω = -A) Finset.univ)]
    have hΩ₀_eq : (Ω₀.card : ℝ) = (1 - p) * (Fintype.card Ω : ℝ) := by
      have : (Ω₀.card : ℝ) + (Ω₁.card : ℝ) = (Fintype.card Ω : ℝ) := by exact_mod_cast hcard_split
      dsimp only [p]
      field_simp [hΩ_pos.ne']
      linarith
    have hid : (Ω₁.card : ℝ) * (μ - A) ^ 3 - (Ω₀.card : ℝ) * A ^ 3 =
        (Fintype.card Ω : ℝ) * (A ^ 3 * ((1 - p) * (1 - 2 * p) / p ^ 2)) := by
      rw [hΩ₀_eq]
      have hΩ₁_eq : (Ω₁.card : ℝ) = p * (Fintype.card Ω : ℝ) := by
        dsimp only [p]; field_simp [hΩ_pos.ne']
      rw [hΩ₁_eq]
      dsimp only [μ]
      field_simp [hp_pos.ne']
      ring
    linarith only [hsplit, hΩ₁_cube, hΩ₀_cube, hid]
  have hmono : (1 - α) * (1 - 2 * α) / α ^ 2 ≤ (1 - p) * (1 - 2 * p) / p ^ 2 := by
    have hnum : (1 - α) * (1 - 2 * α) ≤ (1 - p) * (1 - 2 * p) := by
      nlinarith [hα0, hα1, hp_pos, hp_le_α]
    have hden : p ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ hp_pos.le hp_le_α 2
    exact div_le_div₀ (by nlinarith [hα0, hα1]) hnum (sq_pos_of_pos hp_pos) hden
  have hfinal :
      (Fintype.card Ω : ℝ) * (A ^ 3 * ((1 - α) * (1 - 2 * α) / α ^ 2)) ≤ ∑ ω : Ω, X ω ^ 3 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (pow_nonneg hA 3)) hΩ_pos.le).trans
      htot_cube
  exact (le_inv_mul_iff₀ hΩ_pos).mpr hfinal

private lemma kloostermanMatrix_mulVec_sq_eval {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {e : AddChar K ℂ} (he : e ≠ 1) {T : Finset K} (h0 : (0 : K) ∉ T) {lam : K → ℝ}
    (hlam : IsProbOn T lam) :
    (kloostermanMatrix e).mulVec ((kloostermanMatrix e).mulVec (fun t : Kˣ ↦ lam (t : K))) =
      fun t : Kˣ ↦ (Fintype.card K : ℝ) ^ 2 * lam (t : K) - ((Fintype.card K : ℝ) + 1) := by
  have hsum_lamU : ∑ t : Kˣ, lam (t : K) = 1 := by
    have hbij : ∑ t : Kˣ, lam (t : K) = ∑ t ∈ Finset.univ.erase (0 : K), lam t :=
      Finset.sum_bij (s := Finset.univ) (t := Finset.univ.erase (0 : K)) (fun t _ ↦ (t : K))
        (fun t _ ↦ Finset.mem_erase.mpr ⟨t.ne_zero, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Units.ext h)
        (fun x hx ↦ ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, ← hlam.2.2]
    refine (Finset.sum_subset (fun t ht ↦ Finset.mem_erase.mpr
      ⟨fun (h : t = 0) ↦ h0 (h ▸ ht), Finset.mem_univ t⟩) fun t _ htT ↦ hlam.2.1 t htT).symm
  rw [Matrix.mulVec_mulVec, kloostermanMatrix_sq he, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  ext t
  simp [Matrix.mulVec, dotProduct, hsum_lamU]

private lemma abs_sum_mulVec_cube_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {e : AddChar K ℂ} (he : e ≠ 1) (R : Kˣ → ℝ) :
    |∑ t : Kˣ, ((kloostermanMatrix e).mulVec R t) ^ 3| ≤
      ((Fintype.card K : ℝ) + 1) ^ 2 * (∑ s : Kˣ, |R s|) ^ 3 := by
  let q : ℝ := (Fintype.card K : ℝ)
  let S : ℝ := ∑ s : Kˣ, |R s|
  have hexp :
      ∑ t : Kˣ, ((kloostermanMatrix e).mulVec R t) ^ 3 =
        ∑ s₁ : Kˣ, ∑ s₂ : Kˣ, ∑ s₃ : Kˣ, R s₁ * R s₂ * R s₃ *
          ∑ t : Kˣ, (AddChar.kloostermanSum e 1 ((t : K) * s₁)).re *
            (AddChar.kloostermanSum e 1 ((t : K) * s₂)).re *
            (AddChar.kloostermanSum e 1 ((t : K) * s₃)).re := by
    have hterm (t : Kˣ) :
        ((kloostermanMatrix e).mulVec R t) ^ 3 =
          ∑ s₁ : Kˣ, ∑ s₂ : Kˣ, ∑ s₃ : Kˣ, R s₁ * R s₂ * R s₃ *
            ((AddChar.kloostermanSum e 1 ((t : K) * s₁)).re *
              (AddChar.kloostermanSum e 1 ((t : K) * s₂)).re *
              (AddChar.kloostermanSum e 1 ((t : K) * s₃)).re) := by
      simp only [Matrix.mulVec, dotProduct, kloostermanMatrix_apply, pow_three]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
      refine Finset.sum_congr rfl fun s₃ _ ↦ ?_
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₃ _ ↦ (Finset.mul_sum ..).symm
  have hS3 : ∑ s₁ : Kˣ, ∑ s₂ : Kˣ, ∑ s₃ : Kˣ, |R s₁| * |R s₂| * |R s₃| = S ^ 3 := by
    dsimp only [S]
    simp_rw [pow_three, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₂ _ ↦ Finset.sum_congr rfl fun s₃ _ ↦ ?_
    ring
  rw [hexp]
  calc |∑ s₁ : Kˣ, ∑ s₂ : Kˣ, ∑ s₃ : Kˣ, R s₁ * R s₂ * R s₃ *
          ∑ t : Kˣ, (AddChar.kloostermanSum e 1 ((t : K) * s₁)).re *
            (AddChar.kloostermanSum e 1 ((t : K) * s₂)).re *
            (AddChar.kloostermanSum e 1 ((t : K) * s₃)).re|
      ≤ ∑ s₁ : Kˣ, |∑ s₂ : Kˣ, ∑ s₃ : Kˣ, R s₁ * R s₂ * R s₃ *
          ∑ t : Kˣ, (AddChar.kloostermanSum e 1 ((t : K) * s₁)).re *
            (AddChar.kloostermanSum e 1 ((t : K) * s₂)).re *
            (AddChar.kloostermanSum e 1 ((t : K) * s₃)).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s₁ : Kˣ, ∑ s₂ : Kˣ, |∑ s₃ : Kˣ, R s₁ * R s₂ * R s₃ *
          ∑ t : Kˣ, (AddChar.kloostermanSum e 1 ((t : K) * s₁)).re *
            (AddChar.kloostermanSum e 1 ((t : K) * s₂)).re *
            (AddChar.kloostermanSum e 1 ((t : K) * s₃)).re| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s₁ : Kˣ, ∑ s₂ : Kˣ, ∑ s₃ : Kˣ, |R s₁ * R s₂ * R s₃ *
          ∑ t : Kˣ, (AddChar.kloostermanSum e 1 ((t : K) * s₁)).re *
            (AddChar.kloostermanSum e 1 ((t : K) * s₂)).re *
            (AddChar.kloostermanSum e 1 ((t : K) * s₃)).re| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s₁ : Kˣ, ∑ s₂ : Kˣ, ∑ s₃ : Kˣ, (|R s₁| * |R s₂| * |R s₃|) * (q + 1) ^ 2 := by
        refine Finset.sum_le_sum fun s₁ _ ↦ Finset.sum_le_sum fun s₂ _ ↦
          Finset.sum_le_sum fun s₃ _ ↦ ?_
        rw [abs_mul, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_sum_kloosterman_cube_le he s₁ s₂ s₃) (by positivity)
    _ = (q + 1) ^ 2 * S ^ 3 := by simp_rw [← Finset.sum_mul, mul_comm _ ((q + 1) ^ 2), hS3]

private lemma sum_shift_cube_lower_bound {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) {T : Finset K} (h0 : (0 : K) ∉ T)
    (hTcard : (T.card : ℝ) ≤ α * ((Fintype.card K : ℝ) - 1)) {lam : K → ℝ}
    (hlam : IsProbOn T lam) (hsum_lamU : ∑ t : Kˣ, lam (t : K) = 1) :
    ((Fintype.card K : ℝ) - 1) * ((1 - α) * (1 - 2 * α) / α ^ 2) ≤
      ∑ t : Kˣ, ((Fintype.card K : ℝ) ^ 2 / ((Fintype.card K : ℝ) + 1) * lam (t : K) - 1) ^ 3 := by
  let q : ℝ := (Fintype.card K : ℝ)
  let N : ℝ := q - 1
  have hq2 : 2 ≤ Fintype.card K := by
    have := Fintype.one_lt_card (α := K)
    omega
  have hq_pos : 0 < q := by
    have hq_ge : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq2
    linarith
  have hN_pos : 0 < N := by
    have hq_ge : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq2
    linarith
  have hN_card : Fintype.card Kˣ = Fintype.card K - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card]
  have hN_cast : (Fintype.card Kˣ : ℝ) = N := by
    rw [hN_card, Nat.cast_sub (by omega : 1 ≤ Fintype.card K), Nat.cast_one]
  let dα : ℝ := (1 - α) * (1 - 2 * α) / α ^ 2
  have hdα_pos : 0 < dα := by
    have h1 : 0 < 1 - α := by linarith
    have h2 : 0 < 1 - 2 * α := by linarith
    positivity
  let a : ℝ := q ^ 2 / (q + 1)
  let u : Kˣ → ℝ := fun t ↦ a * lam (t : K)
  let ρ : ℝ := a / N
  have hρ_gt : 1 < ρ := by
    dsimp only [ρ, a]; rw [div_div, one_lt_div (mul_pos (by linarith) hN_pos)]
    dsimp only [N]; nlinarith [hq_pos]
  let X : Kˣ → ℝ := fun t ↦ u t - ρ
  have hmean_X : (Fintype.card Kˣ : ℝ)⁻¹ * ∑ t : Kˣ, X t = 0 := by
    rw [hN_cast]
    simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN_cast]
    have hsum_u : ∑ t : Kˣ, u t = N * ρ := by
      dsimp only [u, ρ]; rw [← Finset.mul_sum, hsum_lamU, mul_one]; field_simp [hN_pos.ne']
    rw [hsum_u]; ring
  have hge_X : ∀ t : Kˣ, -ρ ≤ X t := fun t ↦ by
    have hnn : 0 ≤ u t := mul_nonneg (by positivity) (hlam.1 (t : K))
    dsimp only [X]; linarith
  have hcount_X : (1 - α) * (Fintype.card Kˣ : ℝ) ≤
      ((Finset.univ.filter (fun t : Kˣ ↦ X t = -ρ)).card : ℝ) := by
    have hsub :
        ((Finset.univ : Finset Kˣ).filter (fun t : Kˣ ↦ (t : K) ∉ T)).card ≤
          ((Finset.univ : Finset Kˣ).filter (fun t : Kˣ ↦ X t = -ρ)).card := by
      refine Finset.card_le_card fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩
      simp [X, u, hlam.2.1 (t : K) (Finset.mem_filter.mp ht).2]
    have hT_map : ((Finset.univ : Finset Kˣ).filter (fun t : Kˣ ↦ (t : K) ∈ T)).card = T.card :=
      Finset.card_bij (fun t _ ↦ (t : K)) (fun _ ht ↦ (Finset.mem_filter.mp ht).2)
        (fun _ _ _ _ h ↦ Units.ext h)
        (fun x hx ↦ ⟨Units.mk0 x (fun h ↦ h0 (h ▸ hx)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
    have hcard_compl :
        ((Finset.univ : Finset Kˣ).filter (fun t : Kˣ ↦ (t : K) ∉ T)).card + T.card =
          Fintype.card Kˣ := by
      rw [← hT_map, add_comm,
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Kˣ))
          (p := fun t : Kˣ ↦ (t : K) ∈ T), Finset.card_univ]
    have h1 : (Fintype.card Kˣ : ℝ) - (T.card : ℝ) ≤
        ((Finset.univ.filter (fun t : Kˣ ↦ X t = -ρ)).card : ℝ) := by
      have hcast : (((Finset.univ : Finset Kˣ).filter (fun t : Kˣ ↦ (t : K) ∉ T)).card : ℝ) +
          (T.card : ℝ) = (Fintype.card Kˣ : ℝ) := by exact_mod_cast hcard_compl
      have hsub_r : (((Finset.univ : Finset Kˣ).filter (fun t : Kˣ ↦ (t : K) ∉ T)).card : ℝ) ≤
          ((Finset.univ.filter (fun t : Kˣ ↦ X t = -ρ)).card : ℝ) := by exact_mod_cast hsub
      linarith
    have hT_le : (T.card : ℝ) ≤ α * (Fintype.card Kˣ : ℝ) := by rwa [hN_cast]
    linarith
  have hcubic_X : N * dα ≤ ∑ t : Kˣ, X t ^ 3 := by
    have hc := centered_cubic_lower_bound hα0 hα1 (by positivity : 0 ≤ ρ) hmean_X hge_X hcount_X
    rw [hN_cast] at hc
    have hmul : N * (ρ ^ 3 * dα) ≤ ∑ t : Kˣ, X t ^ 3 := (le_inv_mul_iff₀ hN_pos).mp hc
    have hNd : N * dα ≤ N * (ρ ^ 3 * dα) := by
      calc N * dα = N * (1 * dα) := by ring
        _ ≤ N * (ρ ^ 3 * dα) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (one_le_pow₀ hρ_gt.le) hdα_pos.le) hN_pos.le
    exact hNd.trans hmul
  have hsum_X : ∑ t : Kˣ, X t = 0 :=
    (mul_eq_zero.mp hmean_X).resolve_left (inv_ne_zero (Nat.cast_pos.mpr Fintype.card_pos).ne')
  have hexp : ∑ t : Kˣ, (u t - 1) ^ 3 =
      ∑ t : Kˣ, X t ^ 3 + 3 * (ρ - 1) * ∑ t : Kˣ, X t ^ 2 +
        (Fintype.card Kˣ : ℝ) * (ρ - 1) ^ 3 := by
    have hpt (t : Kˣ) : (u t - 1) ^ 3 =
        X t ^ 3 + 3 * (ρ - 1) * X t ^ 2 + (ρ - 1) ^ 3 + 3 * (ρ - 1) ^ 2 * X t := by
      dsimp only [X]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_X, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : 0 ≤ 3 * (ρ - 1) * ∑ t : Kˣ, X t ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h3 : 0 ≤ (Fintype.card Kˣ : ℝ) * (ρ - 1) ^ 3 :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) 3)
  change N * dα ≤ ∑ t : Kˣ, (u t - 1) ^ 3
  linarith [hcubic_X, hexp, h2, h3]

/-- Exact cubic-moment lower bound: for `0 < α < 1/2`, finite field `K`, `e ≠ 1`,
nonempty `T ⊆ K^×` with `|T| ≤ α(q - 1)`, and `λ ∈ P(T)`,
`Φ_T(λ) ≥ d_α^{1/3} ((q + 1) / (q - 1)^2)^{1/3}`. -/
theorem prop_theta_third_exact {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    {e : AddChar K ℂ} (he : e ≠ 1) {T : Finset K} (hT : T.Nonempty) (h0 : (0 : K) ∉ T)
    (hTcard : (T.card : ℝ) ≤ α * ((Fintype.card K : ℝ) - 1))
    {lam : K → ℝ} (hlam : IsProbOn T lam) :
    ((1 - α) * (1 - 2 * α) / α ^ 2) ^ (1 / 3 : ℝ) *
        (((Fintype.card K : ℝ) + 1) / ((Fintype.card K : ℝ) - 1) ^ 2) ^ (1 / 3 : ℝ) ≤
      kloostermanL1Avg e T lam := by
  let q : ℝ := (Fintype.card K : ℝ)
  let N : ℝ := q - 1
  have hq2 : 2 ≤ Fintype.card K := by
    obtain ⟨t₀, ht₀⟩ := hT
    have ht₀_ne : t₀ ≠ 0 := fun h ↦ h0 (h ▸ ht₀)
    exact Finset.one_lt_card.mpr ⟨0, Finset.mem_univ _, t₀, Finset.mem_univ _, ht₀_ne.symm⟩
  have hq_pos : 0 < q := by
    have hq_ge : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq2
    linarith
  have hN_pos : 0 < N := by
    have hq_ge : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq2
    linarith
  let dα : ℝ := (1 - α) * (1 - 2 * α) / α ^ 2
  have hdα_pos : 0 < dα := by
    have h1 : 0 < 1 - α := by linarith
    have h2 : 0 < 1 - 2 * α := by linarith
    positivity
  let lamU : Kˣ → ℝ := fun t ↦ lam (t : K)
  let R : Kˣ → ℝ := (kloostermanMatrix e).mulVec lamU
  let S : ℝ := ∑ s : Kˣ, |R s|
  have hR_eq (s : Kˣ) : R s = ∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 ((s : K) * t)).re := by
    dsimp only [R, Matrix.mulVec, dotProduct, kloostermanMatrix_apply, lamU]
    have hbij :
        ∑ t : Kˣ, (AddChar.kloostermanSum e 1 ((s : K) * (t : K))).re * lam (t : K) =
          ∑ t ∈ Finset.univ.erase (0 : K), lam t * (AddChar.kloostermanSum e 1 ((s : K) * t)).re :=
      Finset.sum_bij (s := Finset.univ) (t := Finset.univ.erase (0 : K)) (fun t _ ↦ (t : K))
        (fun t _ ↦ Finset.mem_erase.mpr ⟨t.ne_zero, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Units.ext h)
        (fun x hx ↦ ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ mul_comm _ _)
    rw [hbij]
    refine (Finset.sum_subset (fun t ht ↦ Finset.mem_erase.mpr
      ⟨fun (h : t = 0) ↦ h0 (h ▸ ht), Finset.mem_univ t⟩) fun t _ htT ↦ ?_).symm
    rw [hlam.2.1 t htT, zero_mul]
  have hS_eq : S / N = kloostermanL1Avg e T lam := by
    rw [kloostermanL1Avg_eq_abs_re]
    have hbij :
        ∑ s : Kˣ, |R s| =
          ∑ s ∈ Finset.univ.erase (0 : K),
            |∑ t ∈ T, lam t * (AddChar.kloostermanSum e 1 (s * t)).re| :=
      Finset.sum_bij (s := Finset.univ) (t := Finset.univ.erase (0 : K)) (fun s _ ↦ (s : K))
        (fun s _ ↦ Finset.mem_erase.mpr ⟨s.ne_zero, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Units.ext h)
        (fun x hx ↦ ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩)
        (fun s _ ↦ by rw [hR_eq s])
    dsimp only [S]; rw [hbij, div_eq_inv_mul]
  have hsum_lamU : ∑ t : Kˣ, lamU t = 1 := by
    have hbij : ∑ t : Kˣ, lamU t = ∑ t ∈ Finset.univ.erase (0 : K), lam t :=
      Finset.sum_bij (s := Finset.univ) (t := Finset.univ.erase (0 : K)) (fun t _ ↦ (t : K))
        (fun t _ ↦ Finset.mem_erase.mpr ⟨t.ne_zero, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Units.ext h)
        (fun x hx ↦ ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, ← hlam.2.2]
    refine (Finset.sum_subset (fun t ht ↦ Finset.mem_erase.mpr
      ⟨fun (h : t = 0) ↦ h0 (h ▸ ht), Finset.mem_univ t⟩) fun t _ htT ↦ hlam.2.1 t htT).symm
  have hKR := kloostermanMatrix_mulVec_sq_eval he h0 hlam
  let a : ℝ := q ^ 2 / (q + 1)
  let u : Kˣ → ℝ := fun t ↦ a * lamU t
  have hKR_u (t : Kˣ) : (kloostermanMatrix e).mulVec R t = (q + 1) * (u t - 1) := by
    change (kloostermanMatrix e).mulVec ((kloostermanMatrix e).mulVec lamU) t = _
    rw [hKR]
    dsimp only [u, a, lamU, q]
    have hq1_ne : (Fintype.card K : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hq1_ne]
  have hcubic_u : N * dα ≤ ∑ t : Kˣ, (u t - 1) ^ 3 :=
    sum_shift_cube_lower_bound hα0 hα1 h0 hTcard hlam hsum_lamU
  have hKR_lower : (q + 1) ^ 3 * N * dα ≤ ∑ t : Kˣ, ((kloostermanMatrix e).mulVec R t) ^ 3 := by
    have hpt :
        ∑ t : Kˣ, ((kloostermanMatrix e).mulVec R t) ^ 3 =
          (q + 1) ^ 3 * ∑ t : Kˣ, (u t - 1) ^ 3 := by
      have ht (t : Kˣ) : ((kloostermanMatrix e).mulVec R t) ^ 3 = (q + 1) ^ 3 * (u t - 1) ^ 3 := by
        rw [hKR_u t, mul_pow]
      simp_rw [ht, ← Finset.mul_sum]
    rw [hpt]
    linarith [mul_le_mul_of_nonneg_left hcubic_u (pow_nonneg (by positivity : 0 ≤ q + 1) 3)]
  have hS_cube : (q + 1) * N * dα ≤ S ^ 3 := by
    have h1 : (q + 1) ^ 3 * N * dα ≤ (q + 1) ^ 2 * S ^ 3 :=
      hKR_lower.trans ((le_abs_self _).trans (abs_sum_mulVec_cube_le he R))
    have hq1_pos : 0 < (q + 1) ^ 2 := by positivity
    nlinarith [hq1_pos]
  have hPhi_cube : dα * ((q + 1) / N ^ 2) ≤ kloostermanL1Avg e T lam ^ 3 := by
    rw [← hS_eq, div_pow, le_div_iff₀ (pow_pos hN_pos 3)]
    have hid : dα * ((q + 1) / N ^ 2) * N ^ 3 = (q + 1) * N * dα := by field_simp [hN_pos.ne']
    exact hid.symm ▸ hS_cube
  have hrpow :
      (dα * ((q + 1) / N ^ 2)) ^ (1 / 3 : ℝ) = dα ^ (1 / 3 : ℝ) * ((q + 1) / N ^ 2) ^ (1 / 3 : ℝ) :=
    Real.mul_rpow hdα_pos.le (div_nonneg (by linarith) (sq_nonneg N))
  rw [← hrpow]
  have hle_rpow := Real.rpow_le_rpow
    (mul_nonneg hdα_pos.le (div_nonneg (by linarith) (sq_nonneg N))) hPhi_cube
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hpow_3 : (kloostermanL1Avg e T lam ^ 3) ^ (1 / 3 : ℝ) = kloostermanL1Avg e T lam := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (kloostermanL1Avg_nonneg e T lam)]; norm_num
  exact hpow_3 ▸ hle_rpow

/-- Unconditional cubic-moment lower bound: for `0 < α < 1/2`, finite field `K`, `e ≠ 1`,
nonempty `T ⊆ K^×` with `|T| ≤ α(q - 1)`, and `λ ∈ P(T)`,
`Φ_T(λ) ≥ ((1 - α)(1 - 2α) / α^2)^{1/3} q^{-1/3}`. -/
theorem prop_theta_third {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    {e : AddChar K ℂ} (he : e ≠ 1) {T : Finset K} (hT : T.Nonempty) (h0 : (0 : K) ∉ T)
    (hTcard : (T.card : ℝ) ≤ α * ((Fintype.card K : ℝ) - 1))
    {lam : K → ℝ} (hlam : IsProbOn T lam) :
    ((1 - α) * (1 - 2 * α) / α ^ 2) ^ (1 / 3 : ℝ) * (Fintype.card K : ℝ) ^ (-(1 / 3 : ℝ)) ≤
      kloostermanL1Avg e T lam := by
  let q : ℝ := (Fintype.card K : ℝ)
  have hq2 : 2 ≤ Fintype.card K := by
    have := Fintype.one_lt_card (α := K); omega
  have hq_ge : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq2
  have hq_pos : 0 < q := by linarith
  have hN_pos : 0 < q - 1 := by linarith
  have hq_cmp : q ^ (-1 : ℝ) ≤ (q + 1) / (q - 1) ^ 2 := by
    rw [Real.rpow_neg_one, inv_eq_one_div, div_le_div_iff₀ hq_pos (sq_pos_of_pos hN_pos)]
    nlinarith [hq_ge]
  have hrpow : q ^ (-(1 / 3 : ℝ)) ≤ ((q + 1) / (q - 1) ^ 2) ^ (1 / 3 : ℝ) := by
    have heq : q ^ (-(1 / 3 : ℝ)) = (q ^ (-1 : ℝ)) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_mul hq_pos.le]; norm_num
    rw [heq]
    exact Real.rpow_le_rpow (by positivity) hq_cmp (by norm_num)
  have hd_pos : 0 ≤ (1 - α) * (1 - 2 * α) / α ^ 2 := by
    have h1 : 0 ≤ 1 - α := by linarith
    have h2 : 0 ≤ 1 - 2 * α := by linarith
    positivity
  have hd_nn : 0 ≤ ((1 - α) * (1 - 2 * α) / α ^ 2) ^ (1 / 3 : ℝ) :=
    Real.rpow_nonneg hd_pos _
  exact (mul_le_mul_of_nonneg_left hrpow hd_nn).trans
    (prop_theta_third_exact hα0 hα1 K he hT h0 hTcard hlam)

end ThetaThird

/-! ### Unconditional two-set distance thresholds -/

section UnconditionalBaseline

/-- Unconditional `q^{m + 1/2}` two-set distance threshold: for `m ≥ 1` and `0 < α < 1`, there
exists `C > 0` such that `min |E| |F| ≥ C q^{m + 1/2}` implies `|Δ_Q^×(E, F)| > α(q - 1)` for all
`E, F ⊂ K^{2m}` in odd characteristic. -/
theorem cor_unconditional_half {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      ringChar K ≠ 2 → ∀ (E F : Finset (Fin (2 * m) → K)),
      C * (Fintype.card K : ℝ) ^ ((m : ℝ) + 1 / 2) ≤ min (E.card : ℝ) (F.card : ℝ) →
      α * ((Fintype.card K : ℝ) - 1) < ((nonzeroDistanceSet (2 * m) E F).card : ℝ) :=
  quantitative_transfer hm (by norm_num) (by norm_num)
    (div_pos (sub_pos.mpr hα1) (mul_pos two_pos hα0))
    (fun K _ _ _ _ e he T hT h0 hTcard lam hlam ↦
      prop_theta_half hα0 hα1 K he hT h0 hTcard hlam)

/-- Unconditional `q^{m + 1/3}` two-set distance threshold: for `m ≥ 1` and `0 < α < 1/2`, there
exists `C > 0` such that `min |E| |F| ≥ C q^{m + 1/3}` implies `|Δ_Q^×(E, F)| > α(q - 1)` for all
`E, F ⊂ K^{2m}` in odd characteristic. -/
theorem cor_unconditional_third {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    ∃ C > 0, ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      ringChar K ≠ 2 → ∀ (E F : Finset (Fin (2 * m) → K)),
      C * (Fintype.card K : ℝ) ^ ((m : ℝ) + 1 / 3) ≤ min (E.card : ℝ) (F.card : ℝ) →
      α * ((Fintype.card K : ℝ) - 1) < ((nonzeroDistanceSet (2 * m) E F).card : ℝ) := by
  have hd_pos : 0 < (1 - α) * (1 - 2 * α) / α ^ 2 := by
    have h1 : 0 < 1 - α := by linarith
    have h2 : 0 < 1 - 2 * α := by linarith
    positivity
  exact quantitative_transfer hm (by norm_num) (by norm_num)
    (Real.rpow_pos_of_pos hd_pos (1 / 3))
    (fun K _ _ _ _ e he T hT h0 hTcard lam hlam ↦
      prop_theta_third hα0 hα1 K he hT h0 hTcard hlam)

end UnconditionalBaseline

/-! ### Non-vacuity and intended-domain witnesses (`ZMod 5` and `ZMod 7`) -/

section Witnesses

open scoped ComplexOrder

/-- Concrete 4-element subset `E₀ ⊂ (ZMod 5)^4` paired with `witnessF₀` to give nonzero
cross-distances `{1}`. -/
def witnessE₀ : Finset (Fin 4 → ZMod 5) :=
  {![0, 0, 0, 0], ![1, 2, 0, 0], ![2, 4, 0, 0], ![3, 1, 0, 0]}

/-- Concrete 4-element subset `F₀ ⊂ (ZMod 5)^4` paired with `witnessE₀`. -/
def witnessF₀ : Finset (Fin 4 → ZMod 5) :=
  {![0, 0, 1, 0], ![1, 2, 1, 0], ![2, 4, 1, 0], ![3, 1, 1, 0]}

/-- Target nonzero distance set `T₀ = {1, 4} ⊆ (ZMod 5)^×` of density `1/2`. -/
def witnessT₀ : Finset (ZMod 5) := {1, 4}

/-- Order-`3` subgroup `{x ∈ (ZMod 7)ˣ : x^3 = 1}` of index `2`. -/
def witnessH7 : Subgroup (ZMod 7)ˣ where
  carrier := { x : (ZMod 7)ˣ | x ^ 3 = 1 }
  one_mem' := by simp
  mul_mem' := fun hx hy ↦ by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢; rw [mul_pow, hx, hy, one_mul]
  inv_mem' := fun hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢; rw [inv_pow, hx, inv_one]

/-- Decidable membership predicate for the finite subgroup `witnessH7`. -/
instance instDecidablePredMemWitnessH7 : DecidablePred (· ∈ witnessH7) :=
  fun x ↦ inferInstanceAs (Decidable (x ^ 3 = 1))

/-- Concrete balanced pair `E₀, F₀ ⊆ (ZMod 5)^4` (`m = 2`) with `|E₀| = |F₀| = 4`,
`nonzeroDistanceSet 4 E₀ F₀ = {1} ⊆ {1, 4}` (`|T₀| = 2 ≤ (1/2)(5 - 1)`), and positive
semidefinite frequency-shell Gram matrix `freqGramMatrix`. -/
theorem witness_zmod_five_balanced_gram :
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    witnessE₀.card = witnessF₀.card ∧ witnessE₀.card = 4 ∧ (0 : ZMod 5) ∉ witnessT₀ ∧
      (witnessT₀.card : ℝ) ≤ (1 / 2 : ℝ) * ((Fintype.card (ZMod 5) : ℝ) - 1) ∧
      nonzeroDistanceSet 4 witnessE₀ witnessF₀ = {1} ∧
      nonzeroDistanceSet 4 witnessE₀ witnessF₀ ⊆ witnessT₀ ∧
      (freqGramMatrix 2 (AddChar.FiniteField.stdAddChar (ZMod 5))
        witnessE₀ witnessF₀ 1).PosSemidef := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcard : witnessE₀.card = witnessF₀.card := by decide
  have h4 : witnessE₀.card = 4 := by decide
  have h0 : (0 : ZMod 5) ∉ witnessT₀ := by decide
  have hTcard : (witnessT₀.card : ℝ) ≤ (1 / 2 : ℝ) * ((Fintype.card (ZMod 5) : ℝ) - 1) := by
    have hTc : witnessT₀.card = 2 := by decide
    rw [hTc, ZMod.card]
    norm_num
  have hdist : nonzeroDistanceSet 4 witnessE₀ witnessF₀ = {1} := by decide
  have hsub : nonzeroDistanceSet 4 witnessE₀ witnessF₀ ⊆ witnessT₀ := by decide
  have hpsd := freqGramMatrix_posSemidef 2 (AddChar.FiniteField.stdAddChar (ZMod 5))
    hcard (1 : ZMod 5)
  exact ⟨hcard, h4, h0, hTcard, hdist, hsub, hpsd⟩

/-- Concrete coset-union and Kloosterman-matrix witness over `ZMod 7`: the order-`3` subgroup
`H = {x : x^3 = 1} ≤ (ZMod 7)ˣ` has index `2`, `U = cosetUnion (ZMod 7) H {1}` (`r = 1 < 2`)
satisfies `Φ_U(λ) ≥ √(1 / 2)`, and `kloostermanMatrix` satisfies `K^2 = 7^2 I - 8 J`. -/
theorem witness_zmod_seven_coset_and_matrix :
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    let S : Finset ((ZMod 7)ˣ ⧸ witnessH7) := {QuotientGroup.mk 1}
    let e := AddChar.FiniteField.stdAddChar (ZMod 7)
    witnessH7.index = 2 ∧ S.card = 1 ∧ (0 : ZMod 7) ∉ cosetUnion (ZMod 7) witnessH7 S ∧
      Real.sqrt (1 / 2 : ℝ) ≤
        kloostermanL1Avg e (cosetUnion (ZMod 7) witnessH7 S)
          (uniformWeight (cosetUnion (ZMod 7) witnessH7 S)) ∧
      kloostermanMatrix e * kloostermanMatrix e =
        (49 : ℝ) • (1 : Matrix (ZMod 7)ˣ (ZMod 7)ˣ ℝ) -
          (8 : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let S : Finset ((ZMod 7)ˣ ⧸ witnessH7) := {QuotientGroup.mk 1}
  let e := AddChar.FiniteField.stdAddChar (ZMod 7)
  have he : e ≠ 1 := AddChar.FiniteField.stdAddChar_ne_one (ZMod 7)
  have hH_card : Fintype.card witnessH7 = 3 := by
    have hset : Fintype.card witnessH7 =
        ((Finset.univ : Finset (ZMod 7)ˣ).filter (fun x ↦ x ^ 3 = 1)).card := by
      rw [Fintype.card_of_subtype ((Finset.univ : Finset (ZMod 7)ˣ).filter (fun x ↦ x ^ 3 = 1))
        (fun x ↦ by simp [witnessH7])]
    rw [hset]
    decide
  have hidx_mul : witnessH7.index * Fintype.card witnessH7 = 6 := by
    have hnat := witnessH7.index_mul_card
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card_units] at hnat
    norm_num at hnat
    exact hnat
  have hidx : witnessH7.index = 2 := by
    rw [hH_card] at hidx_mul
    omega
  have hScard : S.card = 1 := Finset.card_singleton _
  have h0 : (0 : ZMod 7) ∉ cosetUnion (ZMod 7) witnessH7 S := zero_notMem_cosetUnion witnessH7 S
  have hcos := prop_coset_unions he witnessH7 (by omega : 1 ≤ S.card)
    (by omega : S.card < witnessH7.index)
  have hhalf :
      ((witnessH7.index : ℝ) - (S.card : ℝ)) / ((S.card : ℝ) * (witnessH7.index : ℝ)) = 1 / 2 := by
    rw [hidx, hScard]
    norm_num
  rw [hhalf] at hcos
  have hsq := kloostermanMatrix_sq he
  rw [ZMod.card] at hsq
  norm_num at hsq
  exact ⟨hidx, hScard, h0, hcos, hsq⟩

end Witnesses

end Papers.arxiv_2607_05926
