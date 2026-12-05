module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yue, "Linear hereditary
   quasirandomness", arXiv:2610.39317, https://arxiv.org/abs/2610.39317. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39317.Defs

/-!
# Finite-Size Discrepancy Lower Bound

Rademacher second- and fourth-moment lower bound (`lem:finitecut` in Section 4) for finite
simple graphs, from Jun Yue's *"Linear hereditary quasirandomness"* (`arXiv:2610.39317`).

## Main declarations

* `Papers.«arxiv-2610.39317».lemma_finitecut`: Rademacher second- and fourth-moment lower bound
  `\mathrm{disc}_p(G) \ge \min(p, 1-p) / (4 \sqrt{3n})`.

## Source correspondence

Lemma `lem:finitecut` in Section 4 of
`linear_quasirandomness_clean.tex`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_39317

open MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits

private def radVal (b : Bool) : ℝ := if b then 1 else -1

private lemma radVal_sq (b : Bool) : radVal b ^ 2 = 1 := by cases b <;> norm_num [radVal]

private lemma radVal_not (b : Bool) : radVal (!b) = -radVal b := by
  cases b <;> simp [radVal]

private lemma rad_pair_sum_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (x y : V) (hxy : x ≠ y) :
    ∑ σ : V → Bool, radVal (σ x) * radVal (σ y) = 0 := by
  have hbij : ∑ σ : V → Bool, radVal (σ x) * radVal (σ y) =
      -∑ σ : V → Bool, radVal (σ x) * radVal (σ y) := by
    let e : (V → Bool) ≃ (V → Bool) :=
      { toFun := fun σ ↦ Function.update σ x (!σ x)
        invFun := fun σ ↦ Function.update σ x (!σ x)
        left_inv := fun σ ↦ by ext w; by_cases hw : w = x <;> simp [hw]
        right_inv := fun σ ↦ by ext w; by_cases hw : w = x <;> simp [hw] }
    have h1 : ∑ σ : V → Bool, radVal (σ x) * radVal (σ y) =
        ∑ σ : V → Bool, radVal (Function.update σ x (!σ x) x) *
          radVal (Function.update σ x (!σ x) y) := by
      exact (Equiv.sum_comp e (fun σ ↦ radVal (σ x) * radVal (σ y))).symm
    have h2 : ∑ σ : V → Bool, radVal (Function.update σ x (!σ x) x) *
          radVal (Function.update σ x (!σ x) y) =
        -∑ σ : V → Bool, radVal (σ x) * radVal (σ y) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Function.update_self, Function.update_of_ne hxy.symm, radVal_not]
      ring
    exact h1.trans h2
  linarith

private lemma rademacher_second_moment {V : Type*} [Fintype V] [DecidableEq V] (c : V → ℝ) :
    ((2 : ℝ) ^ Fintype.card V)⁻¹ *
        (∑ σ : V → Bool, (∑ y : V, c y * radVal (σ y)) ^ 2) =
      ∑ y : V, c y ^ 2 := by
  have hcard : (Fintype.card (V → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card V := by
    rw [Fintype.card_fun, Fintype.card_bool]
    push_cast
    rfl
  have hexp : ∑ σ : V → Bool, (∑ y : V, c y * radVal (σ y)) ^ 2 =
      ∑ y : V, ∑ z : V, c y * c z * ∑ σ : V → Bool, radVal (σ y) * radVal (σ z) := by
    calc ∑ σ : V → Bool, (∑ y : V, c y * radVal (σ y)) ^ 2
        = ∑ σ : V → Bool, ∑ y : V, ∑ z : V, (c y * radVal (σ y)) * (c z * radVal (σ z)) := by
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [sq, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
      _ = ∑ y : V, ∑ σ : V → Bool, ∑ z : V, (c y * radVal (σ y)) * (c z * radVal (σ z)) :=
            Finset.sum_comm
      _ = ∑ y : V, ∑ z : V, ∑ σ : V → Bool, (c y * radVal (σ y)) * (c z * radVal (σ z)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ y : V, ∑ z : V, c y * c z * ∑ σ : V → Bool, radVal (σ y) * radVal (σ z) := by
            refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ ↦ by ring
  have horth : ∀ y z : V,
      ∑ σ : V → Bool, radVal (σ y) * radVal (σ z) =
        if y = z then (2 : ℝ) ^ Fintype.card V else 0 := by
    intro y z
    by_cases hyz : y = z
    · subst hyz
      simp only [↓reduceIte]
      have h1 : ∀ σ : V → Bool, radVal (σ y) * radVal (σ y) = 1 := fun σ ↦ by
        rw [← sq, radVal_sq]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
    · simp only [hyz, ↓reduceIte]
      exact rad_pair_sum_eq_zero y z hyz
  rw [hexp]
  simp_rw [horth]
  have hsum : ∑ y : V, ∑ z : V, c y * c z * (if y = z then (2 : ℝ) ^ Fintype.card V else 0) =
      (2 : ℝ) ^ Fintype.card V * ∑ y : V, c y ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [sq, mul_comm, mul_assoc]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]

private lemma rademacher_fourth_moment_le {V : Type*} [Fintype V] [DecidableEq V] (c : V → ℝ) :
    ((2 : ℝ) ^ Fintype.card V)⁻¹ *
        (∑ σ : V → Bool, (∑ y : V, c y * radVal (σ y)) ^ 4) ≤
      3 * (∑ y : V, c y ^ 2) ^ 2 := by
  have hcard : (Fintype.card (V → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card V := by
    rw [Fintype.card_fun, Fintype.card_bool]
    push_cast
    rfl
  have hexp : ∑ σ : V → Bool, (∑ y : V, c y * radVal (σ y)) ^ 4 =
      ∑ a : V, ∑ b : V, ∑ d : V, ∑ e : V,
        c a * c b * c d * c e *
          ∑ σ : V → Bool, radVal (σ a) * radVal (σ b) * radVal (σ d) * radVal (σ e) := by
    have h4 : ∀ f : V → ℝ, (∑ y : V, f y) ^ 4 =
        ∑ a : V, ∑ b : V, ∑ d : V, ∑ e : V, f a * f b * f d * f e := by
      intro f
      calc (∑ y : V, f y) ^ 4
          = (∑ y : V, f y) * (∑ y : V, f y) * (∑ y : V, f y) * (∑ y : V, f y) := by ring
        _ = (∑ a : V, ∑ b : V, f a * f b) * (∑ y : V, f y) * (∑ y : V, f y) := by
            congr 2; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
        _ = (∑ a : V, ∑ b : V, ∑ d : V, f a * f b * f d) * (∑ y : V, f y) := by
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ ↦ Finset.mul_sum _ _ _
        _ = ∑ a : V, ∑ b : V, ∑ d : V, ∑ e : V, f a * f b * f d * f e := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun d _ ↦ Finset.mul_sum _ _ _
    calc ∑ σ : V → Bool, (∑ y : V, c y * radVal (σ y)) ^ 4
        = ∑ σ : V → Bool, ∑ a : V, ∑ b : V, ∑ d : V, ∑ e : V,
            (c a * radVal (σ a)) * (c b * radVal (σ b)) *
              (c d * radVal (σ d)) * (c e * radVal (σ e)) :=
            Finset.sum_congr rfl fun σ _ ↦ h4 (fun y ↦ c y * radVal (σ y))
      _ = ∑ a : V, ∑ σ : V → Bool, ∑ b : V, ∑ d : V, ∑ e : V,
            (c a * radVal (σ a)) * (c b * radVal (σ b)) *
              (c d * radVal (σ d)) * (c e * radVal (σ e)) := Finset.sum_comm
      _ = ∑ a : V, ∑ b : V, ∑ σ : V → Bool, ∑ d : V, ∑ e : V,
            (c a * radVal (σ a)) * (c b * radVal (σ b)) *
              (c d * radVal (σ d)) * (c e * radVal (σ e)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a : V, ∑ b : V, ∑ d : V, ∑ σ : V → Bool, ∑ e : V,
            (c a * radVal (σ a)) * (c b * radVal (σ b)) *
              (c d * radVal (σ d)) * (c e * radVal (σ e)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a : V, ∑ b : V, ∑ d : V, ∑ e : V, ∑ σ : V → Bool,
            (c a * radVal (σ a)) * (c b * radVal (σ b)) *
              (c d * radVal (σ d)) * (c e * radVal (σ e)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a : V, ∑ b : V, ∑ d : V, ∑ e : V,
            c a * c b * c d * c e *
              ∑ σ : V → Bool, radVal (σ a) * radVal (σ b) * radVal (σ d) * radVal (σ e) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
              Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ ↦ by ring
  have hkill4 : ∀ a b d e : V, a ≠ b → a ≠ d → a ≠ e →
      ∑ σ : V → Bool, radVal (σ a) * radVal (σ b) * radVal (σ d) * radVal (σ e) = 0 := by
    intro a b d e hab had hae
    have hbij : ∑ σ : V → Bool, radVal (σ a) * radVal (σ b) * radVal (σ d) * radVal (σ e) =
        -∑ σ : V → Bool, radVal (σ a) * radVal (σ b) * radVal (σ d) * radVal (σ e) := by
      let ev : (V → Bool) ≃ (V → Bool) :=
        { toFun := fun σ ↦ Function.update σ a (!σ a)
          invFun := fun σ ↦ Function.update σ a (!σ a)
          left_inv := fun σ ↦ by ext w; by_cases hw : w = a <;> simp [hw]
          right_inv := fun σ ↦ by ext w; by_cases hw : w = a <;> simp [hw] }
      have h1 :
          ∑ σ : V → Bool, radVal (σ a) * radVal (σ b) * radVal (σ d) * radVal (σ e) =
            ∑ σ : V → Bool, radVal (Function.update σ a (!σ a) a) *
              radVal (Function.update σ a (!σ a) b) *
              radVal (Function.update σ a (!σ a) d) *
              radVal (Function.update σ a (!σ a) e) :=
        (Equiv.sum_comp ev
          (fun σ ↦ radVal (σ a) * radVal (σ b) * radVal (σ d) * radVal (σ e))).symm
      have h2 :
          ∑ σ : V → Bool, radVal (Function.update σ a (!σ a) a) *
              radVal (Function.update σ a (!σ a) b) *
              radVal (Function.update σ a (!σ a) d) *
              radVal (Function.update σ a (!σ a) e) =
            -∑ σ : V → Bool, radVal (σ a) * radVal (σ b) * radVal (σ d) * radVal (σ e) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Function.update_self, Function.update_of_ne hab.symm,
          Function.update_of_ne had.symm, Function.update_of_ne hae.symm, radVal_not]
        ring
      exact h1.trans h2
    linarith
  have hfull : ∀ a d : V,
      ∑ σ : V → Bool, radVal (σ a) * radVal (σ a) * radVal (σ d) * radVal (σ d) =
        (2 : ℝ) ^ Fintype.card V := by
    intro a d
    have hterm : ∀ σ : V → Bool,
        radVal (σ a) * radVal (σ a) * radVal (σ d) * radVal (σ d) = 1 := fun σ ↦ by
      have ha := radVal_sq (σ a)
      have hd := radVal_sq (σ d)
      nlinarith
    simp [hterm]
  have hquad : ∀ a b d e : V,
      c a * c b * c d * c e *
          ∑ σ : V → Bool, radVal (σ a) * radVal (σ b) * radVal (σ d) * radVal (σ e) ≤
        ((2 : ℝ) ^ Fintype.card V) *
          ((if a = b ∧ d = e then c a ^ 2 * c d ^ 2 else 0) +
           (if a = d ∧ b = e then c a ^ 2 * c b ^ 2 else 0) +
           (if a = e ∧ b = d then c a ^ 2 * c b ^ 2 else 0)) := by
    intro a b d e
    have hit1 : (if a = b ∧ d = e then c a ^ 2 * c d ^ 2 else 0) ≥ 0 := by
      split_ifs <;> positivity
    have hit2 : (if a = d ∧ b = e then c a ^ 2 * c b ^ 2 else 0) ≥ 0 := by
      split_ifs <;> positivity
    have hit3 : (if a = e ∧ b = d then c a ^ 2 * c b ^ 2 else 0) ≥ 0 := by
      split_ifs <;> positivity
    by_cases hab : a = b
    · subst hab
      by_cases hde : d = e
      · subst hde
        rw [hfull a d]
        have hcoeff : c a * c a * c d * c d = c a ^ 2 * c d ^ 2 := by ring
        rw [hcoeff, mul_comm (c a ^ 2 * c d ^ 2) ((2 : ℝ) ^ Fintype.card V)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hpos1 : (if a = a ∧ d = d then c a ^ 2 * c d ^ 2 else 0) = c a ^ 2 * c d ^ 2 := by
          simp
        linarith
      · have hsum0 : ∑ σ : V → Bool, radVal (σ a) * radVal (σ a) * radVal (σ d) * radVal (σ e) =
            0 := by
          have ha2 : ∀ σ : V → Bool,
              radVal (σ a) * radVal (σ a) * radVal (σ d) * radVal (σ e) =
                radVal (σ d) * radVal (σ e) := fun σ ↦ by
            have ha := radVal_sq (σ a)
            calc radVal (σ a) * radVal (σ a) * radVal (σ d) * radVal (σ e)
                = radVal (σ a) ^ 2 * (radVal (σ d) * radVal (σ e)) := by ring
              _ = radVal (σ d) * radVal (σ e) := by rw [ha, one_mul]
          simp_rw [ha2, rad_pair_sum_eq_zero d e hde]
        rw [hsum0, mul_zero]
        exact mul_nonneg (by positivity) (by linarith)
    · by_cases had : a = d
      · subst had
        by_cases hbe : b = e
        · subst hbe
          have hreorder :
              ∑ σ : V → Bool, radVal (σ a) * radVal (σ b) * radVal (σ a) * radVal (σ b) =
                (2 : ℝ) ^ Fintype.card V := by
            calc ∑ σ : V → Bool, radVal (σ a) * radVal (σ b) * radVal (σ a) * radVal (σ b)
                = ∑ σ : V → Bool, radVal (σ a) * radVal (σ a) * radVal (σ b) * radVal (σ b) :=
                    Finset.sum_congr rfl fun σ _ ↦ by ring
              _ = (2 : ℝ) ^ Fintype.card V := hfull a b
          rw [hreorder]
          have hcoeff : c a * c b * c a * c b = c a ^ 2 * c b ^ 2 := by ring
          rw [hcoeff, mul_comm (c a ^ 2 * c b ^ 2) ((2 : ℝ) ^ Fintype.card V)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hpos2 : (if a = a ∧ b = b then c a ^ 2 * c b ^ 2 else 0) = c a ^ 2 * c b ^ 2 := by
            simp
          linarith
        · have hsum0 : ∑ σ : V → Bool, radVal (σ a) * radVal (σ b) * radVal (σ a) * radVal (σ e) =
              0 := by
            have ha2 : ∀ σ : V → Bool,
                radVal (σ a) * radVal (σ b) * radVal (σ a) * radVal (σ e) =
                  radVal (σ b) * radVal (σ e) := fun σ ↦ by
              have ha := radVal_sq (σ a)
              calc radVal (σ a) * radVal (σ b) * radVal (σ a) * radVal (σ e)
                  = radVal (σ a) ^ 2 * (radVal (σ b) * radVal (σ e)) := by ring
                _ = radVal (σ b) * radVal (σ e) := by rw [ha, one_mul]
            simp_rw [ha2, rad_pair_sum_eq_zero b e hbe]
          rw [hsum0, mul_zero]
          exact mul_nonneg (by positivity) (by linarith)
      · by_cases hae : a = e
        · subst hae
          by_cases hbd : b = d
          · subst hbd
            have hreorder :
                ∑ σ : V → Bool, radVal (σ a) * radVal (σ b) * radVal (σ b) * radVal (σ a) =
                  (2 : ℝ) ^ Fintype.card V := by
              calc ∑ σ : V → Bool, radVal (σ a) * radVal (σ b) * radVal (σ b) * radVal (σ a)
                  = ∑ σ : V → Bool, radVal (σ a) * radVal (σ a) * radVal (σ b) * radVal (σ b) :=
                      Finset.sum_congr rfl fun σ _ ↦ by ring
                _ = (2 : ℝ) ^ Fintype.card V := hfull a b
            rw [hreorder]
            have hcoeff : c a * c b * c b * c a = c a ^ 2 * c b ^ 2 := by ring
            rw [hcoeff, mul_comm (c a ^ 2 * c b ^ 2) ((2 : ℝ) ^ Fintype.card V)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hpos3 : (if a = a ∧ b = b then c a ^ 2 * c b ^ 2 else 0) =
                c a ^ 2 * c b ^ 2 := by
              simp
            linarith
          · have hsum0 : ∑ σ : V → Bool,
                radVal (σ a) * radVal (σ b) * radVal (σ d) * radVal (σ a) = 0 := by
              have ha2 : ∀ σ : V → Bool,
                  radVal (σ a) * radVal (σ b) * radVal (σ d) * radVal (σ a) =
                    radVal (σ b) * radVal (σ d) := fun σ ↦ by
                have ha := radVal_sq (σ a)
                calc radVal (σ a) * radVal (σ b) * radVal (σ d) * radVal (σ a)
                    = radVal (σ a) ^ 2 * (radVal (σ b) * radVal (σ d)) := by ring
                  _ = radVal (σ b) * radVal (σ d) := by rw [ha, one_mul]
              simp_rw [ha2, rad_pair_sum_eq_zero b d hbd]
            rw [hsum0, mul_zero]
            exact mul_nonneg (by positivity) (by linarith)
        · rw [hkill4 a b d e hab had hae, mul_zero]
          exact mul_nonneg (by positivity) (by linarith)
  have hsum_pair : ∀ (f : V → V → ℝ),
      (∑ a : V, ∑ b : V, if a = b then f a b else 0) = ∑ a : V, f a a := fun f ↦ by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp
  have hs_sq : (∑ a : V, ∑ d : V, c a ^ 2 * c d ^ 2) = (∑ y : V, c y ^ 2) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.mul_sum]
  calc ((2 : ℝ) ^ Fintype.card V)⁻¹ *
          (∑ σ : V → Bool, (∑ y : V, c y * radVal (σ y)) ^ 4)
      = ((2 : ℝ) ^ Fintype.card V)⁻¹ * ∑ a : V, ∑ b : V, ∑ d : V, ∑ e : V,
          c a * c b * c d * c e *
            ∑ σ : V → Bool, radVal (σ a) * radVal (σ b) * radVal (σ d) * radVal (σ e) := by
          rw [hexp]
    _ ≤ ((2 : ℝ) ^ Fintype.card V)⁻¹ * ∑ a : V, ∑ b : V, ∑ d : V, ∑ e : V,
          ((2 : ℝ) ^ Fintype.card V) *
            ((if a = b ∧ d = e then c a ^ 2 * c d ^ 2 else 0) +
             (if a = d ∧ b = e then c a ^ 2 * c b ^ 2 else 0) +
             (if a = e ∧ b = d then c a ^ 2 * c b ^ 2 else 0)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
            Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun e _ ↦ hquad a b d e
    _ = 3 * (∑ y : V, c y ^ 2) ^ 2 := by
          simp_rw [← Finset.mul_sum]
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
          simp_rw [Finset.sum_add_distrib]
          have hs1 : (∑ a : V, ∑ b : V, ∑ d : V, ∑ e : V,
              if a = b ∧ d = e then c a ^ 2 * c d ^ 2 else 0) = (∑ y : V, c y ^ 2) ^ 2 := by
            have h1 : ∀ a b : V,
                (∑ d : V, ∑ e : V, if a = b ∧ d = e then c a ^ 2 * c d ^ 2 else 0) =
                  if a = b then ∑ d : V, c a ^ 2 * c d ^ 2 else 0 := by
              intro a b
              by_cases hab : a = b
              · subst hab; simp
              · simp [hab]
            simp_rw [h1]
            rw [hsum_pair]
            exact hs_sq
          have hs2 : (∑ a : V, ∑ b : V, ∑ d : V, ∑ e : V,
              if a = d ∧ b = e then c a ^ 2 * c b ^ 2 else 0) = (∑ y : V, c y ^ 2) ^ 2 := by
            have h1 : ∀ a : V,
                (∑ b : V, ∑ d : V, ∑ e : V, if a = d ∧ b = e then c a ^ 2 * c b ^ 2 else 0) =
                  ∑ d : V, ∑ b : V, ∑ e : V, if a = d ∧ b = e then c a ^ 2 * c b ^ 2 else 0 :=
              fun a ↦ Finset.sum_comm
            simp_rw [h1]
            have h2 : ∀ a d : V,
                (∑ b : V, ∑ e : V, if a = d ∧ b = e then c a ^ 2 * c b ^ 2 else 0) =
                  if a = d then ∑ b : V, c a ^ 2 * c b ^ 2 else 0 := by
              intro a d
              by_cases had : a = d
              · subst had; simp
              · simp [had]
            simp_rw [h2]
            rw [hsum_pair]
            exact hs_sq
          have hs3 : (∑ a : V, ∑ b : V, ∑ d : V, ∑ e : V,
              if a = e ∧ b = d then c a ^ 2 * c b ^ 2 else 0) = (∑ y : V, c y ^ 2) ^ 2 := by
            have h1 : ∀ a : V,
              (∑ b : V, ∑ d : V, ∑ e : V, if a = e ∧ b = d then c a ^ 2 * c b ^ 2 else 0) =
                ∑ e : V, ∑ b : V, ∑ d : V, if a = e ∧ b = d then c a ^ 2 * c b ^ 2 else 0 := by
              intro a
              calc ∑ b : V, ∑ d : V, ∑ e : V,
                      (if a = e ∧ b = d then c a ^ 2 * c b ^ 2 else 0)
                  = ∑ b : V, ∑ e : V, ∑ d : V,
                      (if a = e ∧ b = d then c a ^ 2 * c b ^ 2 else 0) :=
                      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                _ = ∑ e : V, ∑ b : V, ∑ d : V,
                      (if a = e ∧ b = d then c a ^ 2 * c b ^ 2 else 0) := Finset.sum_comm
            simp_rw [h1]
            have h2 : ∀ a e : V,
                (∑ b : V, ∑ d : V, if a = e ∧ b = d then c a ^ 2 * c b ^ 2 else 0) =
                  if a = e then ∑ b : V, c a ^ 2 * c b ^ 2 else 0 := by
              intro a e
              by_cases hae : a = e
              · subst hae; simp
              · simp [hae]
            simp_rw [h2]
            rw [hsum_pair]
            exact hs_sq
          rw [hs1, hs2, hs3]
          ring

/-- Finite-size discrepancy lower bound
`\mathrm{disc}_p(G) \ge \min(p, 1 - p) / (4 \sqrt{3 n})`. -/
theorem lemma_finitecut {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    min p (1 - p) / (4 * Real.sqrt (3 * (Fintype.card V : ℝ))) ≤ edgeDiscrepancy G p := by
  classical
  let _instM : MeasurableSpace V := ⊤
  let _instMS : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set αp : ℝ := min p (1 - p)
  have hα_pos : 0 < αp := lt_min hp.1 (sub_pos.mpr hp.2)
  set U : V → V → ℝ := fun x y ↦ (if G.Adj x y then (1 : ℝ) else 0) - p
  have hU_lb : ∀ x y, αp ≤ |U x y| := by
    intro x y
    by_cases hxy : G.Adj x y
    · simp only [U, hxy, ↓reduceIte]
      rw [abs_of_nonneg (by linarith [hp.2])]
      exact min_le_right _ _
    · simp only [U, hxy, ↓reduceIte, zero_sub, abs_neg]
      rw [abs_of_pos hp.1]
      exact min_le_left _ _
  have hZx : ∀ x : V, αp * Real.sqrt (n / 3) ≤
      ((2 : ℝ) ^ n)⁻¹ * ∑ σ : V → Bool, |∑ y : V, U x y * radVal (σ y)| := by
    intro x
    set Z : (V → Bool) → ℝ := fun σ ↦ ∑ y : V, U x y * radVal (σ y)
    set v : ℝ := ∑ y : V, U x y ^ 2
    have hv_lb : n * αp ^ 2 ≤ v := by
      calc (n : ℝ) * αp ^ 2
          = ∑ _y : V, αp ^ 2 := by simp [n]
        _ ≤ ∑ y : V, U x y ^ 2 := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            rw [← sq_abs (U x y)]
            gcongr
            exact hU_lb x y
    have hv_pos : 0 < v := lt_of_lt_of_le (by positivity) hv_lb
    have hE2 : ((2 : ℝ) ^ n)⁻¹ * ∑ σ : V → Bool, Z σ ^ 2 = v :=
      rademacher_second_moment (U x)
    have hE4 : ((2 : ℝ) ^ n)⁻¹ * ∑ σ : V → Bool, Z σ ^ 4 ≤ 3 * v ^ 2 :=
      rademacher_fourth_moment_le (U x)
    have hCS1 : (∑ σ : V → Bool, Z σ ^ 2) ^ 2 ≤
        (∑ σ : V → Bool, |Z σ|) * (∑ σ : V → Bool, |Z σ| ^ 3) := by
      have hsq : ∀ σ : V → Bool, Z σ ^ 2 = Real.sqrt |Z σ| * Real.sqrt (|Z σ| ^ 3) := by
        intro σ
        rw [← Real.sqrt_mul (abs_nonneg _)]
        have h4 : |Z σ| * |Z σ| ^ 3 = (Z σ ^ 2) ^ 2 := by
          have ha2 : |Z σ| ^ 2 = Z σ ^ 2 := sq_abs _
          calc |Z σ| * |Z σ| ^ 3 = (|Z σ| ^ 2) ^ 2 := by ring
            _ = (Z σ ^ 2) ^ 2 := by rw [ha2]
        rw [h4, Real.sqrt_sq (sq_nonneg _)]
      simp_rw [hsq]
      calc (∑ σ : V → Bool, Real.sqrt |Z σ| * Real.sqrt (|Z σ| ^ 3)) ^ 2
          ≤ (∑ σ : V → Bool, (Real.sqrt |Z σ|) ^ 2) *
              (∑ σ : V → Bool, (Real.sqrt (|Z σ| ^ 3)) ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = (∑ σ : V → Bool, |Z σ|) * (∑ σ : V → Bool, |Z σ| ^ 3) := by
              congr 1
              · refine Finset.sum_congr rfl fun σ _ ↦ Real.sq_sqrt (abs_nonneg _)
              · refine Finset.sum_congr rfl fun σ _ ↦ Real.sq_sqrt (pow_nonneg (abs_nonneg _) 3)
    have hCS2 : (∑ σ : V → Bool, |Z σ| ^ 3) ^ 2 ≤
        (∑ σ : V → Bool, Z σ ^ 2) * (∑ σ : V → Bool, Z σ ^ 4) := by
      have h3 : ∀ σ : V → Bool, |Z σ| ^ 3 = |Z σ| * Z σ ^ 2 := fun σ ↦ by
        rw [← sq_abs (Z σ)]
        ring
      simp_rw [h3]
      calc (∑ σ : V → Bool, |Z σ| * Z σ ^ 2) ^ 2
          ≤ (∑ σ : V → Bool, |Z σ| ^ 2) * (∑ σ : V → Bool, (Z σ ^ 2) ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = (∑ σ : V → Bool, Z σ ^ 2) * (∑ σ : V → Bool, Z σ ^ 4) := by
              congr 1
              · simp_rw [sq_abs]
              · refine Finset.sum_congr rfl fun σ _ ↦ by ring
    set E1 : ℝ := ((2 : ℝ) ^ n)⁻¹ * ∑ σ : V → Bool, |Z σ|
    set E2 : ℝ := ((2 : ℝ) ^ n)⁻¹ * ∑ σ : V → Bool, Z σ ^ 2
    set E3 : ℝ := ((2 : ℝ) ^ n)⁻¹ * ∑ σ : V → Bool, |Z σ| ^ 3
    set E4 : ℝ := ((2 : ℝ) ^ n)⁻¹ * ∑ σ : V → Bool, Z σ ^ 4
    have hCS1' : E2 ^ 2 ≤ E1 * E3 := by
      calc E2 ^ 2 = (((2 : ℝ) ^ n)⁻¹) ^ 2 * (∑ σ : V → Bool, Z σ ^ 2) ^ 2 := by ring
        _ ≤ (((2 : ℝ) ^ n)⁻¹) ^ 2 * ((∑ σ : V → Bool, |Z σ|) * (∑ σ : V → Bool, |Z σ| ^ 3)) :=
            mul_le_mul_of_nonneg_left hCS1 (by positivity)
        _ = E1 * E3 := by ring
    have hCS2' : E3 ^ 2 ≤ E2 * E4 := by
      have hinv2 : (0 : ℝ) ≤ (((2 : ℝ) ^ n)⁻¹) ^ 2 := sq_nonneg _
      calc E3 ^ 2 = (((2 : ℝ) ^ n)⁻¹) ^ 2 * (∑ σ : V → Bool, |Z σ| ^ 3) ^ 2 := by ring
        _ ≤ (((2 : ℝ) ^ n)⁻¹) ^ 2 * ((∑ σ : V → Bool, Z σ ^ 2) * (∑ σ : V → Bool, Z σ ^ 4)) :=
            mul_le_mul_of_nonneg_left hCS2 hinv2
        _ = E2 * E4 := by ring
    have hE2_pos : 0 < E2 := by rw [hE2]; exact hv_pos
    have hE1_nonneg : 0 ≤ E1 :=
      mul_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num) _))
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hE2_4 : E2 ^ 4 ≤ E1 ^ 2 * (E2 * E4) := by
      calc E2 ^ 4 = (E2 ^ 2) ^ 2 := by ring
        _ ≤ (E1 * E3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hCS1' 2
        _ = E1 ^ 2 * E3 ^ 2 := by ring
        _ ≤ E1 ^ 2 * (E2 * E4) := mul_le_mul_of_nonneg_left hCS2' (sq_nonneg _)
    have hE2_3 : E2 ^ 3 ≤ E1 ^ 2 * E4 := by
      have h : E2 * E2 ^ 3 ≤ E2 * (E1 ^ 2 * E4) := by
        calc E2 * E2 ^ 3 = E2 ^ 4 := by ring
          _ ≤ E1 ^ 2 * (E2 * E4) := hE2_4
          _ = E2 * (E1 ^ 2 * E4) := by ring
      exact le_of_mul_le_mul_left h hE2_pos
    have h_v3 : v ^ 3 ≤ E1 ^ 2 * (3 * v ^ 2) := by
      have hE4' : E4 ≤ 3 * E2 ^ 2 := by rw [hE2]; exact hE4
      have h1 : E2 ^ 3 ≤ E1 ^ 2 * (3 * E2 ^ 2) :=
        hE2_3.trans (mul_le_mul_of_nonneg_left hE4' (sq_nonneg _))
      simpa [hE2] using h1
    have h_v3' : (v / 3) * v ^ 2 ≤ E1 ^ 2 * v ^ 2 := by
      linarith
    have hv_div : v / 3 ≤ E1 ^ 2 := le_of_mul_le_mul_right h_v3' (pow_pos hv_pos 2)
    have h_nα : (αp * Real.sqrt (n / 3)) ^ 2 ≤ E1 ^ 2 := by
      calc (αp * Real.sqrt (n / 3)) ^ 2
          = αp ^ 2 * (n / 3) := by rw [mul_pow, Real.sq_sqrt (by positivity)]
        _ = (n * αp ^ 2) / 3 := by ring
        _ ≤ v / 3 := div_le_div_of_nonneg_right hv_lb (by norm_num)
        _ ≤ E1 ^ 2 := hv_div
    have hsqrt_nn : 0 ≤ αp * Real.sqrt (n / 3) := mul_nonneg hα_pos.le (Real.sqrt_nonneg _)
    exact (abs_of_nonneg hsqrt_nn ▸ abs_of_nonneg hE1_nonneg ▸ sq_le_sq.mp h_nα)
  have hdisc_σ : ∀ σ : V → Bool,
      ((n : ℝ) ^ 2)⁻¹ * (∑ x : V, |∑ y : V, U x y * radVal (σ y)|) ≤
        4 * edgeDiscrepancy G p := by
    intro σ
    set Apos : Finset V := Finset.univ.filter fun x ↦ 0 ≤ ∑ y : V, U x y * radVal (σ y)
    set Aneg : Finset V := Finset.univ.filter fun x ↦ ∑ y : V, U x y * radVal (σ y) < 0
    set Bpos : Finset V := Finset.univ.filter fun y ↦ σ y = true
    set Bneg : Finset V := Finset.univ.filter fun y ↦ σ y = false
    have hrect : ∀ A B : Finset V,
        |∑ x ∈ A, ∑ y ∈ B, U x y| ≤ (n : ℝ) ^ 2 * edgeDiscrepancy G p := by
      intro A B
      have hU_sum : ∑ x ∈ A, ∑ y ∈ B, U x y =
          (edgePairCount G A B : ℝ) - p * (A.card : ℝ) * (B.card : ℝ) := by
        simp only [U, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have hadj : (∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then (1 : ℝ) else 0) =
            (edgePairCount G A B : ℝ) := by
          rw [edgePairCount_def]
          have hcard : Nat.card {q : V × V // q.1 ∈ A ∧ q.2 ∈ B ∧ G.Adj q.1 q.2} =
              ((A ×ˢ B).filter (fun q : V × V ↦ G.Adj q.1 q.2)).card := by
            rw [Nat.card_eq_fintype_card]
            refine Fintype.card_of_subtype ((A ×ˢ B).filter fun q : V × V ↦ G.Adj q.1 q.2)
              fun q ↦ by simp [Finset.mem_filter, Finset.mem_product, and_assoc]
          rw [hcard, Finset.card_filter, Nat.cast_sum, Finset.sum_product]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          split_ifs <;> simp
        rw [hadj]
        ring
      rw [hU_sum, edgeDiscrepancy_def]
      have hzpow : ((Finset.univ : Finset V).card : ℝ) ^ (-2 : ℤ) =
          ((n : ℝ) ^ 2)⁻¹ := by
        simp [n, zpow_neg]
      rw [hzpow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hn_ne), one_mul]
      refine le_trans ?_ (le_ciSup (f := fun A' : Finset V ↦
        ⨆ B' : Finset V, |(edgePairCount G A' B' : ℝ) - p * (A'.card : ℝ) * (B'.card : ℝ)|)
        (Set.Finite.bddAbove (Set.finite_range _)) A)
      exact le_ciSup (f := fun B' : Finset V ↦
        |(edgePairCount G A B' : ℝ) - p * (A.card : ℝ) * (B'.card : ℝ)|)
        (Set.Finite.bddAbove (Set.finite_range _)) B
    have hsplit_x : ∑ x : V, |∑ y : V, U x y * radVal (σ y)| =
        (∑ x ∈ Apos, ∑ y : V, U x y * radVal (σ y)) -
          ∑ x ∈ Aneg, ∑ y : V, U x y * radVal (σ y) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x : V ↦ 0 ≤ ∑ y : V, U x y * radVal (σ y))]
      have hAneg :
          (Finset.univ.filter fun x : V ↦ ¬ (0 ≤ ∑ y : V, U x y * radVal (σ y))) = Aneg := by
        ext x; simp [Aneg, not_le]
      rw [hAneg]
      have hp1 : ∑ x ∈ Apos, |∑ y : V, U x y * radVal (σ y)| =
          ∑ x ∈ Apos, ∑ y : V, U x y * radVal (σ y) :=
        Finset.sum_congr rfl fun x hx ↦ abs_of_nonneg (Finset.mem_filter.mp hx).2
      have hp2 : ∑ x ∈ Aneg, |∑ y : V, U x y * radVal (σ y)| =
          -∑ x ∈ Aneg, ∑ y : V, U x y * radVal (σ y) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x hx ↦ abs_of_neg (Finset.mem_filter.mp hx).2
      rw [hp1, hp2]
      ring
    have hsplit_y : ∀ A : Finset V,
        ∑ x ∈ A, ∑ y : V, U x y * radVal (σ y) =
          (∑ x ∈ A, ∑ y ∈ Bpos, U x y) - ∑ x ∈ A, ∑ y ∈ Bneg, U x y := by
      intro A
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : V ↦ σ y = true)]
      have hBneg : (Finset.univ.filter fun y : V ↦ ¬ (σ y = true)) = Bneg := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bneg]
        cases σ y <;> simp
      rw [hBneg]
      have h1 : ∑ y ∈ Bpos, U x y * radVal (σ y) = ∑ y ∈ Bpos, U x y :=
        Finset.sum_congr rfl fun y hy ↦ by
          simp [(Finset.mem_filter.mp hy).2, radVal]
      have h2 : ∑ y ∈ Bneg, U x y * radVal (σ y) = -∑ y ∈ Bneg, U x y := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y hy ↦ by
          simp [(Finset.mem_filter.mp hy).2, radVal]
      rw [h1, h2]
      ring
    rw [hsplit_x, hsplit_y Apos, hsplit_y Aneg]
    calc ((n : ℝ) ^ 2)⁻¹ *
            ((∑ x ∈ Apos, ∑ y ∈ Bpos, U x y - ∑ x ∈ Apos, ∑ y ∈ Bneg, U x y) -
              (∑ x ∈ Aneg, ∑ y ∈ Bpos, U x y - ∑ x ∈ Aneg, ∑ y ∈ Bneg, U x y))
        ≤ ((n : ℝ) ^ 2)⁻¹ *
            (|∑ x ∈ Apos, ∑ y ∈ Bpos, U x y| + |∑ x ∈ Apos, ∑ y ∈ Bneg, U x y| +
             |∑ x ∈ Aneg, ∑ y ∈ Bpos, U x y| + |∑ x ∈ Aneg, ∑ y ∈ Bneg, U x y|) := by
            gcongr
            linarith [le_abs_self (∑ x ∈ Apos, ∑ y ∈ Bpos, U x y),
              neg_le_abs (∑ x ∈ Apos, ∑ y ∈ Bneg, U x y),
              neg_le_abs (∑ x ∈ Aneg, ∑ y ∈ Bpos, U x y),
              le_abs_self (∑ x ∈ Aneg, ∑ y ∈ Bneg, U x y)]
      _ ≤ ((n : ℝ) ^ 2)⁻¹ * (4 * ((n : ℝ) ^ 2 * edgeDiscrepancy G p)) := by
            gcongr
            linarith [hrect Apos Bpos, hrect Apos Bneg, hrect Aneg Bpos, hrect Aneg Bneg]
      _ = 4 * edgeDiscrepancy G p := by
            field_simp [hn_ne]
  have havg_Z : αp * Real.sqrt (n / 3) / n ≤ 4 * edgeDiscrepancy G p := by
    calc αp * Real.sqrt (n / 3) / n
        = ((n : ℝ) ^ 2)⁻¹ * ∑ _x : V, αp * Real.sqrt (n / 3) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
            field_simp [hn_ne]
      _ ≤ ((n : ℝ) ^ 2)⁻¹ * ∑ x : V, ((2 : ℝ) ^ n)⁻¹ *
            ∑ σ : V → Bool, |∑ y : V, U x y * radVal (σ y)| := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hZx x) (by positivity)
      _ = ((2 : ℝ) ^ n)⁻¹ * ∑ σ : V → Bool, ((n : ℝ) ^ 2)⁻¹ *
            ∑ x : V, |∑ y : V, U x y * radVal (σ y)| := by
            rw [Finset.mul_sum, Finset.mul_sum]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
      _ ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ _σ : V → Bool, 4 * edgeDiscrepancy G p := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hdisc_σ σ)
              (by positivity)
      _ = 4 * edgeDiscrepancy G p := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              nsmul_eq_mul, n]
            rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
              inv_mul_cancel₀ (pow_ne_zero n two_ne_zero), one_mul]
  have hsqrt_id : Real.sqrt (n / 3) / n = (Real.sqrt (3 * n))⁻¹ := by
    have hmul : Real.sqrt (n / 3) * Real.sqrt (3 * n) = n := by
      rw [← Real.sqrt_mul (by positivity)]
      have heq : (n : ℝ) / 3 * (3 * n) = (n : ℝ) ^ 2 := by ring
      rw [heq, Real.sqrt_sq hn_pos.le]
    have hpos3n : 0 < Real.sqrt (3 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    calc Real.sqrt (n / 3) / n
        = (Real.sqrt (n / 3) / n) * (Real.sqrt (3 * n) * (Real.sqrt (3 * n))⁻¹) := by
            rw [mul_inv_cancel₀ hpos3n.ne', mul_one]
      _ = (Real.sqrt (n / 3) * Real.sqrt (3 * n)) / n * (Real.sqrt (3 * n))⁻¹ := by ring
      _ = (Real.sqrt (3 * n))⁻¹ := by rw [hmul, div_self hn_ne, one_mul]
  have hrew : αp * Real.sqrt (n / 3) / n = αp / Real.sqrt (3 * n) := by
    rw [mul_div_assoc, hsqrt_id, div_eq_mul_inv]
  rw [hrew] at havg_Z
  linarith [show αp / (4 * Real.sqrt (3 * n)) = (αp / Real.sqrt (3 * n)) / 4 by ring]

end Papers.arxiv_2610_39317

end
