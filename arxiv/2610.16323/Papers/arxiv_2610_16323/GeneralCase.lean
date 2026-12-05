module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "A Lean formalisation of the
   disproof of Ramaekers's conjecture", arXiv:2610.16323 (v1), https://arxiv.org/abs/2610.16323v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2610_16323.GeneralCaseCoprime

/-!
# General-Arity Disproof of Ramaekers's Conjecture for $n \ge 6$

This module completes Section 4.2 of Jeremy Tan, *A Lean formalisation of
the disproof of Ramaekers's conjecture* (`arXiv:2610.16323v1`), proving the eventual strong subsum
property, eventual membership in `DiophantineQuality.factorFreeTuples F (n + 6)`, Hölzl, Kleine,
and Stephan's general lower bound $\mathrm{quality}(U(F, n)) \ge 5 / 4$ for every arity $n \ge 6$
and forbidden-factor finset $F \subseteq \mathbb{N}$ disjoint from $\{0, 1, 2\}$, and the resulting
disproof of `DiophantineQuality.RamaekersConjecture n` for all $n \ge 6$.

## Main declarations

* `Papers.arxiv_2610_16323.GeneralCase.eventually_strongSSC_tup`,
  `Papers.arxiv_2610_16323.GeneralCase.eventually_tup_mem_factorFreeTuples`: eventual strong
  subsum condition and eventual membership in `DiophantineQuality.factorFreeTuples F (n + 6)`.
* `Papers.arxiv_2610_16323.GeneralCase.not_coprime_strongN_choice`: concrete arithmetic witness
  showing that $101$ divides both $101 (11! \cdot 190)^2$ and $10 (11! \cdot 190) - 1$, motivating
  the explicit factor $101 \mid 33330$ in `GeneralCase.Y`.
* `Papers.arxiv_2610_16323.quality_factorFreeTuples_ge`,
  `Papers.arxiv_2610_16323.not_ramaekersConjecture_of_six_le`:
  $\mathrm{quality}(U(F, n)) \ge 5 / 4$ for all $n \ge 6$ and $F$ disjoint from $\{0, 1, 2\}$,
  refuting `DiophantineQuality.RamaekersConjecture n` for all $n \ge 6$.

## Source correspondence

* Section 4.2 (`\label{generalcase}`, lines 587–610 of `main.tex`,
  `arXiv:2610.16323v1`):
  * Eventual strong subsum condition and `factorFreeTuples` membership (lines 587–593):
    `Papers.arxiv_2610_16323.GeneralCase.eventually_strongSSC_tup`,
    `Papers.arxiv_2610_16323.GeneralCase.eventually_tup_mem_factorFreeTuples`.
  * Theorem `quality_factorFreeTuples_ge` and disproof for $n \ge 6$ (lines 595–607):
    `Papers.arxiv_2610_16323.quality_factorFreeTuples_ge`,
    `Papers.arxiv_2610_16323.not_ramaekersConjecture_of_six_le`.
  * Remark on $\ell = 11, t = 190$ and the factor $101 \mid 33330$ (line 609):
    `Papers.arxiv_2610_16323.GeneralCase.not_coprime_strongN_choice`.

## Formalization Notes

None.
-/

public section

open DiophantineQuality UniqueFactorizationMonoid

namespace Papers.arxiv_2610_16323

namespace GeneralCase

/-! ### 1. Eventual Strong Subsum Condition and `factorFreeTuples` Membership -/

@[simp] private lemma signType_cast_zero : (SignType.zero : ℤ) = 0 := rfl
@[simp] private lemma signType_cast_pos : (SignType.pos : ℤ) = 1 := rfl
@[simp] private lemma signType_cast_neg : (SignType.neg : ℤ) = -1 := rfl

private lemma poly_head_dominates_of_both_pos {x y : ℤ} (hy : 33330 ≤ y)
    (hx : 10 * y ^ 3 ≤ x) (b0 b1 : SignType) (hnot : ¬(b0 = 1 ∧ b1 = 1)) :
    x ^ 4 ≤
      ((b0 : ℤ) * (x ^ 2 + 10 * y ^ 3) ^ 2 + (b1 : ℤ) * ((10 * y - 1) * x ^ 4) +
        (x - y) ^ 5 + -(x + y) ^ 5).natAbs := by
  have hy2 : 1 ≤ y ^ 2 := by nlinarith
  have hy3 : y ≤ y ^ 3 := by
    have hp : y ^ 3 = y * y ^ 2 := by ring
    nlinarith
  have hx1 : 1 ≤ x := by linarith
  have hx2 : 10 * y ^ 3 ≤ x ^ 2 := by nlinarith
  have hc0_pos : 0 ≤ (x ^ 2 + 10 * y ^ 3) ^ 2 := sq_nonneg _
  have hc0_le : (x ^ 2 + 10 * y ^ 3) ^ 2 ≤ 4 * x ^ 4 := by
    have hle2 : x ^ 2 + 10 * y ^ 3 ≤ 2 * x ^ 2 := by linarith
    calc (x ^ 2 + 10 * y ^ 3) ^ 2 ≤ (2 * x ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hle2 2
      _ = 4 * x ^ 4 := by ring
  have hsum23 : (x - y) ^ 5 + -(x + y) ^ 5 = -10 * y * x ^ 4 - 20 * x ^ 2 * y ^ 3 - 2 * y ^ 5 := by
    ring
  have hextra_nonneg : 0 ≤ 20 * x ^ 2 * y ^ 3 + 2 * y ^ 5 := by positivity
  have hx4_nonneg : 0 ≤ x ^ 4 := by positivity
  have hb0_le : (b0 : ℤ) * (x ^ 2 + 10 * y ^ 3) ^ 2 ≤ 4 * x ^ 4 := by
    cases b0 <;> simp only [signType_cast_zero, signType_cast_pos, signType_cast_neg] <;> linarith
  have hneg_bound :
      (b0 : ℤ) * (x ^ 2 + 10 * y ^ 3) ^ 2 + (b1 : ℤ) * ((10 * y - 1) * x ^ 4) +
        (x - y) ^ 5 + -(x + y) ^ 5 ≤ -(x ^ 4) := by
    rw [add_assoc ((b0 : ℤ) * _ + _), hsum23]
    cases hb1 : b1
    · simp only [signType_cast_zero, zero_mul, add_zero]
      nlinarith
    · simp only [signType_cast_neg, neg_one_mul]
      nlinarith
    · have hb0_nonpos : (b0 : ℤ) * (x ^ 2 + 10 * y ^ 3) ^ 2 ≤ 0 := by
        cases hb0 : b0
        · simp only [signType_cast_zero, zero_mul, le_refl]
        · simp only [signType_cast_neg, neg_one_mul]
          linarith
        · exact (hnot ⟨hb0, hb1⟩).elim
      simp only [signType_cast_pos, one_mul]
      linarith
  omega

private lemma poly_head_natAbs_ge {x y : ℤ} (hy : 33330 ≤ y) (hx : 10 * y ^ 3 ≤ x)
    (b : Fin 4 → SignType) (hnb : ¬∃ d, ∀ j, b j = d) :
    (x ^ 4).natAbs ≤
      (∑ j : Fin 4,
        (b j : ℤ) *
          ![(x ^ 2 + 10 * y ^ 3) ^ 2, (10 * y - 1) * x ^ 4,
            (x - y) ^ 5, -(x + y) ^ 5] j).natAbs := by
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
  have hy2 : 2 ≤ y ^ 2 := by nlinarith
  have hy3 : 2 * y ≤ y ^ 3 := by
    have hp : y ^ 3 = y * y ^ 2 := by ring
    nlinarith
  have hx4_nonneg : 0 ≤ x ^ 4 := by positivity
  have hx4_abs : ((x ^ 4).natAbs : ℤ) = x ^ 4 := Int.natAbs_of_nonneg hx4_nonneg
  have hx20 : 20 * y ≤ x := by linarith
  have hc2_ge : 12 * y * x ^ 4 ≤ (x - y) ^ 5 := by
    set d : ℤ := x - 20 * y
    have hd : 0 ≤ d := by simp [d]; linarith
    have hx_eq : x = 20 * y + d := by simp [d]
    have hxy_eq : x - y = 19 * y + d := by simp [d]; ring
    have hdiff : (19 * y + d) ^ 5 - 12 * y * (20 * y + d) ^ 4 =
        556099 * y ^ 5 + 267605 * y ^ 4 * d + 39790 * y ^ 3 * d ^ 2 +
          2650 * y ^ 2 * d ^ 3 + 83 * y * d ^ 4 + d ^ 5 := by
      ring
    have hnonneg : 0 ≤ (19 * y + d) ^ 5 - 12 * y * (20 * y + d) ^ 4 := by
      rw [hdiff]
      positivity
    rw [hxy_eq, hx_eq]
    linarith
  have hc3_ge : 12 * y * x ^ 4 ≤ (x + y) ^ 5 := by
    have hle : (x - y) ^ 5 ≤ (x + y) ^ 5 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 5
    exact hc2_ge.trans hle
  have hc0_ge : x ^ 4 ≤ (x ^ 2 + 10 * y ^ 3) ^ 2 := by
    have h1 : 0 ≤ 20 * x ^ 2 * y ^ 3 + 100 * y ^ 6 := by positivity
    linarith [show (x ^ 2 + 10 * y ^ 3) ^ 2 = x ^ 4 + 20 * x ^ 2 * y ^ 3 + 100 * y ^ 6 by ring]
  have hc0_le : (x ^ 2 + 10 * y ^ 3) ^ 2 ≤ 4 * x ^ 4 := by
    have hx1 : 1 ≤ x := by linarith
    have hx2 : 10 * y ^ 3 ≤ x ^ 2 := by nlinarith
    have hle2 : x ^ 2 + 10 * y ^ 3 ≤ 2 * x ^ 2 := by linarith
    calc (x ^ 2 + 10 * y ^ 3) ^ 2 ≤ (2 * x ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hle2 2
      _ = 4 * x ^ 4 := by ring
  have hb0_abs : -(4 * x ^ 4) ≤ (b 0 : ℤ) * (x ^ 2 + 10 * y ^ 3) ^ 2 ∧
      (b 0 : ℤ) * (x ^ 2 + 10 * y ^ 3) ^ 2 ≤ 4 * x ^ 4 := by
    cases b 0 <;> simp only [signType_cast_zero, signType_cast_pos, signType_cast_neg] <;>
      constructor <;> linarith
  have hb1_abs : -((10 * y - 1) * x ^ 4) ≤ (b 1 : ℤ) * ((10 * y - 1) * x ^ 4) ∧
      (b 1 : ℤ) * ((10 * y - 1) * x ^ 4) ≤ (10 * y - 1) * x ^ 4 := by
    have hc1_nonneg : 0 ≤ (10 * y - 1) * x ^ 4 := mul_nonneg (by linarith) hx4_nonneg
    cases b 1 <;> simp only [signType_cast_zero, signType_cast_pos, signType_cast_neg] <;>
      constructor <;> linarith
  have hb01_bound :
      ((b 0 : ℤ) * (x ^ 2 + 10 * y ^ 3) ^ 2 + (b 1 : ℤ) * ((10 * y - 1) * x ^ 4)).natAbs ≤
        (11 * y * x ^ 4).natAbs := by
    have hsum_le :
        (b 0 : ℤ) * (x ^ 2 + 10 * y ^ 3) ^ 2 + (b 1 : ℤ) * ((10 * y - 1) * x ^ 4) ≤
          11 * y * x ^ 4 := by nlinarith
    have hsum_ge :
        -(11 * y * x ^ 4) ≤
          (b 0 : ℤ) * (x ^ 2 + 10 * y ^ 3) ^ 2 + (b 1 : ℤ) * ((10 * y - 1) * x ^ 4) := by
      nlinarith
    omega
  by_cases h23 : b 2 = b 3
  · cases hb2 : b 2
    · have hb3 : b 3 = 0 := h23.symm.trans hb2
      rw [hb3]
      simp only [signType_cast_zero, SignType.coe_zero, zero_mul, add_zero]
      have hnot00 : ¬(b 0 = 0 ∧ b 1 = 0) := fun ⟨h0, h1⟩ ↦
        hnb ⟨0, fun j ↦ by
          rcases j with ⟨_ | _ | _ | _ | j, hj⟩
          · exact h0
          · exact h1
          · exact hb2
          · exact hb3
          · omega⟩
      cases hb1 : b 1
      · have hb0_ne : b 0 ≠ 0 := fun h0 ↦ hnot00 ⟨h0, hb1⟩
        cases hb0 : b 0
        · exact (hb0_ne hb0).elim
        · simp only [signType_cast_zero, signType_cast_neg, zero_mul, add_zero, neg_one_mul]
          omega
        · simp only [signType_cast_zero, signType_cast_pos, zero_mul, add_zero, one_mul]
          omega
      · simp only [signType_cast_neg, neg_one_mul]
        have hlt : (b 0 : ℤ) * (x ^ 2 + 10 * y ^ 3) ^ 2 + -((10 * y - 1) * x ^ 4) ≤ -(x ^ 4) := by
          nlinarith [hb0_abs.2]
        omega
      · simp only [signType_cast_pos, one_mul]
        have hgt : x ^ 4 ≤ (b 0 : ℤ) * (x ^ 2 + 10 * y ^ 3) ^ 2 + (10 * y - 1) * x ^ 4 := by
          nlinarith [hb0_abs.1]
        omega
    · have hb3 : b 3 = -1 := by simpa [SignType.neg_eq_neg_one] using h23.symm.trans hb2
      have hnot_neg : ¬(-b 0 = 1 ∧ -b 1 = 1) := fun ⟨h0, h1⟩ ↦
        hnb ⟨-1, fun j ↦ by
          rcases j with ⟨_ | _ | _ | _ | j, hj⟩
          · exact neg_eq_iff_eq_neg.mp h0
          · exact neg_eq_iff_eq_neg.mp h1
          · exact hb2
          · exact hb3
          · omega⟩
      have hdom := poly_head_dominates_of_both_pos hy hx (-b 0) (-b 1) hnot_neg
      rw [hb3]
      simp only [signType_cast_neg, SignType.coe_neg_one]
      have hneg_eq :
          ((-b 0 : SignType) : ℤ) * (x ^ 2 + 10 * y ^ 3) ^ 2 +
            ((-b 1 : SignType) : ℤ) * ((10 * y - 1) * x ^ 4) +
            (x - y) ^ 5 + -(x + y) ^ 5 =
          -((b 0 : ℤ) * (x ^ 2 + 10 * y ^ 3) ^ 2 +
            (b 1 : ℤ) * ((10 * y - 1) * x ^ 4) +
            (-1) * (x - y) ^ 5 + (-1) * -(x + y) ^ 5) := by
        simp only [SignType.coe_neg]
        ring
      rw [hneg_eq, Int.natAbs_neg] at hdom
      omega
    · have hb3 : b 3 = 1 := by simpa [SignType.pos_eq_one] using h23.symm.trans hb2
      have hnot_pos : ¬(b 0 = 1 ∧ b 1 = 1) := fun ⟨h0, h1⟩ ↦
        hnb ⟨1, fun j ↦ by
          rcases j with ⟨_ | _ | _ | _ | j, hj⟩
          · exact h0
          · exact h1
          · exact hb2
          · exact hb3
          · omega⟩
      have hdom := poly_head_dominates_of_both_pos hy hx (b 0) (b 1) hnot_pos
      rw [hb3]
      simp only [signType_cast_pos, SignType.coe_one, one_mul]
      omega
  · have h23_dom : (12 * y * x ^ 4).natAbs ≤
        ((b 2 : ℤ) * (x - y) ^ 5 + (b 3 : ℤ) * -(x + y) ^ 5).natAbs := by
      have hpos : 0 ≤ 12 * y * x ^ 4 := by positivity
      cases hb2 : b 2 <;> cases hb3 : b 3
      · exact (h23 (hb2.trans hb3.symm)).elim
      · simp only [signType_cast_zero, signType_cast_neg]; omega
      · simp only [signType_cast_zero, signType_cast_pos]; omega
      · simp only [signType_cast_neg, signType_cast_zero]; omega
      · exact (h23 (hb2.trans hb3.symm)).elim
      · simp only [signType_cast_neg, signType_cast_pos]; omega
      · simp only [signType_cast_pos, signType_cast_zero]; omega
      · simp only [signType_cast_pos, signType_cast_neg]; omega
      · exact (h23 (hb2.trans hb3.symm)).elim
    set A := (b 0 : ℤ) * (x ^ 2 + 10 * y ^ 3) ^ 2 + (b 1 : ℤ) * ((10 * y - 1) * x ^ 4)
    set B := (b 2 : ℤ) * (x - y) ^ 5 + (b 3 : ℤ) * -(x + y) ^ 5
    have htri : B.natAbs ≤ (A + B).natAbs + A.natAbs := by
      have heq : B = (A + B) + (-A) := by ring
      calc B.natAbs = ((A + B) + (-A)).natAbs := congrArg Int.natAbs heq
        _ ≤ (A + B).natAbs + (-A).natAbs := Int.natAbs_add_le _ _
        _ = (A + B).natAbs + A.natAbs := by rw [Int.natAbs_neg]
    have h11 : (11 * y * x ^ 4).natAbs + (x ^ 4).natAbs ≤ (12 * y * x ^ 4).natAbs := by
      have h11_pos : 0 ≤ 11 * y * x ^ 4 := by positivity
      have h12_pos : 0 ≤ 12 * y * x ^ 4 := by positivity
      have hle : 11 * y * x ^ 4 + x ^ 4 ≤ 12 * y * x ^ 4 := by nlinarith
      omega
    rw [show (b 0 : ℤ) * (x ^ 2 + 10 * y ^ 3) ^ 2 + (b 1 : ℤ) * ((10 * y - 1) * x ^ 4) +
        (b 2 : ℤ) * (x - y) ^ 5 + (b 3 : ℤ) * -(x + y) ^ 5 = A + B by ring]
    omega

private lemma fin4_cases (r : Fin 4) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
  rcases r with ⟨_ | _ | _ | _ | r, hr⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · omega

private lemma fin3_cases (r : Fin 3) :
    r = 0 ∨ r = 1 ∨ r = 2 := by
  rcases r with ⟨_ | _ | _ | r, hr⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma fin6_cases (r : Fin 6) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by
  rcases r with ⟨_ | _ | _ | _ | _ | _ | r, hr⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · omega

private def congrVWPair {u₁ u₂ m : ℕ} (hu : u₁ = u₂) (P : VWPair u₁ m) : VWPair u₂ m where
  v := P.v
  w := P.w
  eq_add := hu ▸ P.eq_add
  m_lt_v := P.m_lt_v
  w_odd := P.w_odd
  not_dvd := P.not_dvd

/-- For sufficiently large $h$, `tup n F h` satisfies the strong subsum condition. -/
theorem eventually_strongSSC_tup (n : ℕ) (F : Finset ℕ) :
    ∀ᶠ h in Filter.atTop, StrongSSC (tup n F h) := by
  let initSum : ℕ :=
    (∑ j ∈ Finset.range n, primeChain (100 * Y F ^ 6) j) + (VW n F).v + (VW n F).w
  let H₀ : ℕ := max (10 * Y F ^ 3) (initSum + 1)
  refine Filter.eventually_atTop.mpr ⟨H₀, fun h hh ↦ ?_⟩
  have hXH : H₀ < X F h := lt_of_le_of_lt hh (lt_X F h)
  have hx10 : 10 * (Y F : ℤ) ^ 3 ≤ (X F h : ℤ) := by
    have h1 : 10 * Y F ^ 3 ≤ X F h := (le_max_left _ _).trans hXH.le
    exact_mod_cast h1
  have hinit_lt : initSum < (X F h) ^ 4 := by
    have h1 : initSum + 1 ≤ X F h := (le_max_right _ _).trans hXH.le
    have hpow : X F h ≤ (X F h) ^ 4 := Nat.le_self_pow (by decide) _
    omega
  let headInit : Fin (n + 2) → ℤ :=
    Fin.addCases (fun j : Fin n ↦ (primeChain (100 * Y F ^ 6) j.1 : ℤ))
      ![((VW n F).v : ℤ), -((VW n F).w : ℤ)]
  let polyHead : Fin 4 → ℤ :=
    ![((X F h : ℤ) ^ 2 + 10 * (Y F : ℤ) ^ 3) ^ 2,
      (10 * (Y F : ℤ) - 1) * (X F h : ℤ) ^ 4,
      ((X F h : ℤ) - Y F) ^ 5,
      -((X F h : ℤ) + Y F) ^ 5]
  let e : Fin ((n + 2) + 4) ≃ Fin (n + 6) := finCongr (Nat.add_assoc n 2 4)
  have htup_eq : tup n F h ∘ e = Fin.addCases headInit polyHead := by
    ext idx
    refine Fin.addCases (fun i ↦ ?_) (fun r ↦ ?_) idx
    · refine Fin.addCases (fun j ↦ ?_) (fun s ↦ ?_) i
      · have hcast : e (Fin.castAdd 4 (Fin.castAdd 2 j)) = Fin.castAdd 6 j := by
          ext
          rfl
        rw [Function.comp_apply, hcast]
        simp [headInit]
      · rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl
        · have hcast : e (Fin.castAdd 4 (Fin.natAdd n (0 : Fin 2))) = Fin.natAdd n 0 := by
            ext
            simp [e]
          rw [Function.comp_apply, hcast]
          simp [headInit]
        · have hcast : e (Fin.castAdd 4 (Fin.natAdd n (1 : Fin 2))) = Fin.natAdd n 1 := by
            ext
            simp [e]
          rw [Function.comp_apply, hcast]
          simp [headInit]
    · rcases fin4_cases r with rfl | rfl | rfl | rfl
      · have hcast : e (Fin.natAdd (n + 2) (0 : Fin 4)) = Fin.natAdd n 2 := by
          ext
          simp [e]
        rw [Function.comp_apply, hcast]
        simp [polyHead]
      · have hcast : e (Fin.natAdd (n + 2) (1 : Fin 4)) = Fin.natAdd n 3 := by
          ext
          simp [e]
        rw [Function.comp_apply, hcast]
        simp [polyHead]
      · have hcast : e (Fin.natAdd (n + 2) (2 : Fin 4)) = Fin.natAdd n 4 := by
          ext
          simp [e]
        rw [Function.comp_apply, hcast]
        simp [polyHead]
      · have hcast : e (Fin.natAdd (n + 2) (3 : Fin 4)) = Fin.natAdd n 5 := by
          ext
          simp [e]
        rw [Function.comp_apply, hcast]
        simp [polyHead]
  have hheadInit_sum : ∑ i : Fin (n + 2), (headInit i).natAbs = initSum := by
    rw [Fin.sum_univ_add, Fin.sum_univ_two]
    simp only [headInit, Fin.addCases_left, Fin.addCases_right, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.natAbs_natCast, Int.natAbs_neg]
    rw [Fin.sum_univ_eq_sum_range (primeChain (100 * Y F ^ 6)) n]
    simp only [initSum, add_assoc]
  have hblock : IsSubsumBlock (Fin.addCases headInit polyHead)
      (Finset.univ.map (Fin.natAddEmb (n + 2))) := by
    refine IsSubsumBlock.of_sum_natAbs_lt fun b hnb ↦ ?_
    rw [hheadInit_sum]
    have hy_int : (33330 : ℤ) ≤ (Y F : ℤ) := by exact_mod_cast le_Y F
    have hdom := poly_head_natAbs_ge hy_int hx10 b hnb
    have hx4_nat : (((X F h : ℤ) ^ 4)).natAbs = (X F h) ^ 4 := by
      rw [← Nat.cast_pow, Int.natAbs_natCast]
    rw [hx4_nat] at hdom
    exact lt_of_lt_of_le hinit_lt hdom
  let Pvw :
      VWPair ((100 * Y F - 2) * Y F ^ 5 + ∑ k ∈ Finset.range n, primeChain (100 * Y F ^ 6) k)
        (U n F) :=
    congrVWPair (U_def n F) (VW n F)
  let e' : Fin (n + 3) ≃ Fin ((n + 2) + 1) := finCongr (Nat.add_assoc n 2 1).symm
  have hsnoc_eq : Fin.snoc headInit (∑ r : Fin 4, polyHead r) ∘ e' =
      vwTup n ((100 * Y F - 2) * Y F ^ 5) (100 * Y F ^ 6) (U n F) Pvw := by
    have hpoly_sum : ∑ r : Fin 4, polyHead r = (((100 * Y F - 2) * Y F ^ 5 : ℕ) : ℤ) := by
      rw [Fin.sum_univ_four, headConst_cast F]
      change ((X F h : ℤ) ^ 2 + 10 * (Y F : ℤ) ^ 3) ^ 2 +
        (10 * (Y F : ℤ) - 1) * (X F h : ℤ) ^ 4 +
        ((X F h : ℤ) - Y F) ^ 5 + -((X F h : ℤ) + Y F) ^ 5 =
        (100 * (Y F : ℤ) - 2) * (Y F : ℤ) ^ 5
      ring
    rw [hpoly_sum]
    ext idx
    refine Fin.addCases (m := n) (n := 3) (fun j ↦ ?_) (fun r ↦ ?_) idx
    · have hcast : e' (Fin.castAdd 3 j) = (Fin.castAdd 2 j).castSucc := by
        ext
        rfl
      rw [Function.comp_apply, hcast, vwTup_castAdd]
      simp [headInit]
    · rcases fin3_cases r with rfl | rfl | rfl
      · have hcast : e' (Fin.natAdd n (0 : Fin 3)) = (Fin.natAdd n (0 : Fin 2)).castSucc := by
          ext
          simp [e']
        rw [Function.comp_apply, hcast, Fin.snoc_castSucc, vwTup_natAdd_zero]
        simp [headInit, Pvw, congrVWPair]
      · have hcast : e' (Fin.natAdd n (1 : Fin 3)) = (Fin.natAdd n (1 : Fin 2)).castSucc := by
          ext
          simp [e']
        rw [Function.comp_apply, hcast, Fin.snoc_castSucc, vwTup_natAdd_one]
        simp [headInit, Pvw, congrVWPair]
      · have hcast : e' (Fin.natAdd n (2 : Fin 3)) = Fin.last (n + 2) := by
          ext
          simp [e']
        rw [Function.comp_apply, hcast, vwTup_natAdd_two]
        simp
  rw [← strongSSC_comp_equiv_iff e, htup_eq]
  apply strongSSC_addCases_of_isSubsumBlock hblock
  rw [← strongSSC_comp_equiv_iff e', hsnoc_eq]
  exact strongSSC_vwTup (headConst_pos F) (headConst_le_seed F) (U_def n F).symm.le Pvw

/-- Whenever $F$ is disjoint from $\{0, 1, 2\}$, `tup n F h` eventually lies in
`DiophantineQuality.factorFreeTuples F (n + 6)`. -/
theorem eventually_tup_mem_factorFreeTuples {n : ℕ} {F : Finset ℕ} (hF : Disjoint F {0, 1, 2}) :
    ∀ᶠ h in Filter.atTop, tup n F h ∈ factorFreeTuples F (n + 6) := by
  filter_upwards [eventually_strongSSC_tup n F, eventually_pairwiseCoprime_tup n F] with h hssc hpc
  rw [mem_factorFreeTuples_iff]
  exact ⟨sum_tup n F h, hssc, hpc, fun f hf i ↦ not_dvd_tup hF h hf i⟩

/-- Concrete witness for the coprimality oversight noted in Section 4.2: at $\ell = 11$ and
$t = 190$, the prime $101$ divides both $101 (11! \cdot 190)^2$ and $10 (11! \cdot 190) - 1$, so
the two numbers are not coprime. -/
theorem not_coprime_strongN_choice :
    ¬Nat.Coprime (101 * (Nat.factorial 11 * 190) ^ 2) (10 * (Nat.factorial 11 * 190) - 1) := by
  rw [Nat.Coprime]
  intro hgcd
  have hd1 : 101 ∣ 101 * (Nat.factorial 11 * 190) ^ 2 := dvd_mul_right 101 _
  have hd2 : 101 ∣ 10 * (Nat.factorial 11 * 190) - 1 := by decide
  have hd_gcd : 101 ∣
      Nat.gcd (101 * (Nat.factorial 11 * 190) ^ 2) (10 * (Nat.factorial 11 * 190) - 1) :=
    Nat.dvd_gcd hd1 hd2
  rw [hgcd] at hd_gcd
  exact absurd hd_gcd (by decide)

end GeneralCase

/-! ### 2. Quality Lower Bound $\ge 5 / 4$ and Disproof for $n \ge 6$ -/

private lemma one_lt_prod_tup_natAbs (m : ℕ) (F : Finset ℕ) (h : ℕ) :
    1 < (∏ i, GeneralCase.tup m F h i).natAbs := by
  have hY := GeneralCase.le_Y F
  have hXY := GeneralCase.Y_lt_X F h
  have hpos_all : ∀ i : Fin (m + 6), 1 ≤ (GeneralCase.tup m F h i).natAbs := by
    intro i
    refine Int.natAbs_pos.mpr ?_
    refine Fin.addCases (fun j ↦ ?_) (fun r ↦ ?_) i
    · simp only [GeneralCase.tup_castAdd]
      exact Int.natCast_ne_zero.mpr (primeChain_pos _ j.1).ne'
    · rcases GeneralCase.fin6_cases r with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [GeneralCase.tup_natAdd_zero]
        exact Int.natCast_ne_zero.mpr (GeneralCase.VW m F).v_pos.ne'
      · simp only [GeneralCase.tup_natAdd_one, ne_eq, neg_eq_zero]
        exact Int.natCast_ne_zero.mpr (GeneralCase.VW m F).w_pos.ne'
      · simp only [GeneralCase.tup_natAdd_two]
        positivity
      · simp only [GeneralCase.tup_natAdd_three]
        have h10 : (0 : ℤ) < 10 * (GeneralCase.Y F : ℤ) - 1 := by omega
        have hx : (0 : ℤ) < (GeneralCase.X F h : ℤ) ^ 4 :=
          pow_pos (Int.natCast_pos.mpr (GeneralCase.X_pos F h)) 4
        exact (mul_pos h10 hx).ne'
      · simp only [GeneralCase.tup_natAdd_four]
        have hsub : (0 : ℤ) < (GeneralCase.X F h : ℤ) - GeneralCase.Y F := by omega
        exact (pow_pos hsub 5).ne'
      · simp only [GeneralCase.tup_natAdd_five, ne_eq, neg_eq_zero]
        have hadd : (0 : ℤ) < (GeneralCase.X F h : ℤ) + GeneralCase.Y F := by omega
        exact (pow_pos hadd 5).ne'
  let i₅ : Fin (m + 6) := Fin.natAdd m 5
  have hi5_gt : 1 < (GeneralCase.tup m F h i₅).natAbs := by
    simp only [i₅, GeneralCase.tup_natAdd_five, Int.natAbs_neg]
    have hcast : ((GeneralCase.X F h : ℤ) + GeneralCase.Y F) ^ 5 =
        (((GeneralCase.X F h + GeneralCase.Y F) ^ 5 : ℕ) : ℤ) := by
      push_cast
      rfl
    rw [hcast, Int.natAbs_natCast]
    have hbase : 2 ≤ GeneralCase.X F h + GeneralCase.Y F := by omega
    calc 1 < 2 ^ 5 := by decide
      _ ≤ (GeneralCase.X F h + GeneralCase.Y F) ^ 5 := Nat.pow_le_pow_left hbase 5
  have hprod_natAbs : ∀ s : Finset (Fin (m + 6)),
      (∏ i ∈ s, GeneralCase.tup m F h i).natAbs = ∏ i ∈ s, (GeneralCase.tup m F h i).natAbs := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert x t hxt ih => rw [Finset.prod_insert hxt, Finset.prod_insert hxt, Int.natAbs_mul, ih]
  rw [hprod_natAbs Finset.univ, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₅)]
  have herase : 1 ≤ ∏ i ∈ Finset.univ.erase i₅, (GeneralCase.tup m F h i).natAbs :=
    Nat.one_le_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      have h1 := hpos_all i
      omega
  nlinarith

private lemma radical_prod_tup_le (m : ℕ) (F : Finset ℕ) {h : ℕ}
    (hx : 10 * (GeneralCase.Y F : ℤ) ^ 3 ≤ (GeneralCase.X F h : ℤ)) :
    let Pconst : ℤ :=
      (∏ j : Fin m, (primeChain (100 * GeneralCase.Y F ^ 6) j.1 : ℤ)) *
        (GeneralCase.VW m F).v * -((GeneralCase.VW m F).w : ℤ)
    (radical (∏ i, GeneralCase.tup m F h i) : ℤ) ≤
      (2 * radical Pconst * radical (10 * (GeneralCase.Y F : ℤ) - 1) *
        radical ((GeneralCase.Y F + 1 : ℤ))) * (GeneralCase.X F h : ℤ) ^ 4 := by
  intro Pconst
  set x : ℤ := (GeneralCase.X F h : ℤ)
  set y : ℤ := (GeneralCase.Y F : ℤ)
  have hy : (33330 : ℤ) ≤ y := by
    change (33330 : ℤ) ≤ (GeneralCase.Y F : ℤ)
    exact_mod_cast GeneralCase.le_Y F
  have hy2 : (1 : ℤ) ≤ y ^ 2 := by nlinarith
  have hy3 : y ≤ y ^ 3 := by
    have hp : y ^ 3 = y * y ^ 2 := by ring
    nlinarith
  have hx_pos : 0 < x := by linarith
  have hprod_eq : ∏ i, GeneralCase.tup m F h i =
      Pconst * (((x ^ 2 + 10 * y ^ 3) ^ 2 * ((10 * y - 1) * x ^ 4)) *
        ((x - y) ^ 5 * -(x + y) ^ 5)) := by
    rw [Fin.prod_univ_add, Fin.prod_univ_six]
    simp only [GeneralCase.tup_castAdd, GeneralCase.tup_natAdd_zero, GeneralCase.tup_natAdd_one,
      GeneralCase.tup_natAdd_two, GeneralCase.tup_natAdd_three, GeneralCase.tup_natAdd_four,
      GeneralCase.tup_natAdd_five, Pconst, x, y]
    ring
  rw [hprod_eq]
  have hr_2 : (radical ((x ^ 2 + 10 * y ^ 3) ^ 2) : ℤ) ≤ 2 * x ^ 2 := by
    rw [Int.radical_pow_eq _ (by decide)]
    have hle := Int.radical_le_natAbs (show x ^ 2 + 10 * y ^ 3 ≠ 0 by positivity)
    have hnat : ((x ^ 2 + 10 * y ^ 3).natAbs : ℤ) = x ^ 2 + 10 * y ^ 3 :=
      Int.natAbs_of_nonneg (by positivity)
    have hx1 : 1 ≤ x := by linarith
    have hx2 : 10 * y ^ 3 ≤ x ^ 2 := by nlinarith
    linarith
  have hr_x4 : radical (x ^ 4) = radical ((GeneralCase.Y F + 1 : ℤ)) := by
    have hx4_eq : x ^ 4 = ((GeneralCase.Y F + 1 : ℤ)) ^ (4 * h.factorial) := by
      simp only [x, GeneralCase.X_def, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      rw [← pow_mul, mul_comm]
    have hne : 4 * h.factorial ≠ 0 := Nat.mul_ne_zero (by decide) (Nat.factorial_ne_zero h)
    rw [hx4_eq, Int.radical_pow_eq _ hne]
  have hr_3 : (radical ((10 * y - 1) * x ^ 4) : ℤ) ≤
      radical (10 * y - 1) * radical ((GeneralCase.Y F + 1 : ℤ)) := by
    rw [← hr_x4]
    exact Int.radical_mul_le _ _
  have hr_45 : (radical ((x - y) ^ 5 * -(x + y) ^ 5) : ℤ) ≤ x ^ 2 := by
    have hneg_eq : (x - y) ^ 5 * -(x + y) ^ 5 = -(((x - y) * (x + y)) ^ 5) := by ring
    have hxy_pos : 0 < (x - y) * (x + y) := by
      have hxy : y < x := by linarith
      exact mul_pos (by linarith) (by linarith)
    rw [hneg_eq, ← Int.radical_natAbs_eq_radical, Int.natAbs_neg, Int.radical_natAbs_eq_radical,
      Int.radical_pow_eq _ (by decide)]
    have hle := Int.radical_le_natAbs hxy_pos.ne'
    have hnat : (((x - y) * (x + y)).natAbs : ℤ) = x ^ 2 - y ^ 2 := by
      rw [Int.natAbs_of_nonneg hxy_pos.le]
      ring
    nlinarith
  have hsub1 := Int.radical_mul_le Pconst
    (((x ^ 2 + 10 * y ^ 3) ^ 2 * ((10 * y - 1) * x ^ 4)) * ((x - y) ^ 5 * -(x + y) ^ 5))
  have hsub2 := Int.radical_mul_le
    ((x ^ 2 + 10 * y ^ 3) ^ 2 * ((10 * y - 1) * x ^ 4)) ((x - y) ^ 5 * -(x + y) ^ 5)
  have hsub3 := Int.radical_mul_le ((x ^ 2 + 10 * y ^ 3) ^ 2) ((10 * y - 1) * x ^ 4)
  have hpP : (0 : ℤ) ≤ radical Pconst := (Int.radical_pos _).le
  have hp45 : (0 : ℤ) ≤ radical ((x - y) ^ 5 * -(x + y) ^ 5) := (Int.radical_pos _).le
  have hp3 : (0 : ℤ) ≤ radical ((10 * y - 1) * x ^ 4) := (Int.radical_pos _).le
  have hp10 : (0 : ℤ) ≤ radical (10 * y - 1) := (Int.radical_pos _).le
  have hpY1 : (0 : ℤ) ≤ radical ((GeneralCase.Y F + 1 : ℤ)) := (Int.radical_pos _).le
  have h2x2_nonneg : (0 : ℤ) ≤ 2 * x ^ 2 := by positivity
  have h23_bound : (radical ((x ^ 2 + 10 * y ^ 3) ^ 2 * ((10 * y - 1) * x ^ 4)) : ℤ) ≤
      (2 * x ^ 2) * (radical (10 * y - 1) * radical ((GeneralCase.Y F + 1 : ℤ))) :=
    hsub3.trans (mul_le_mul hr_2 hr_3 hp3 h2x2_nonneg)
  have h2345_bound :
      (radical (((x ^ 2 + 10 * y ^ 3) ^ 2 * ((10 * y - 1) * x ^ 4)) *
        ((x - y) ^ 5 * -(x + y) ^ 5)) : ℤ) ≤
      ((2 * x ^ 2) * (radical (10 * y - 1) * radical ((GeneralCase.Y F + 1 : ℤ)))) * x ^ 2 :=
    hsub2.trans (mul_le_mul h23_bound hr_45 hp45
      (mul_nonneg h2x2_nonneg (mul_nonneg hp10 hpY1)))
  calc (radical (Pconst * (((x ^ 2 + 10 * y ^ 3) ^ 2 * ((10 * y - 1) * x ^ 4)) *
          ((x - y) ^ 5 * -(x + y) ^ 5))) : ℤ)
      ≤ radical Pconst *
          (((2 * x ^ 2) * (radical (10 * y - 1) * radical ((GeneralCase.Y F + 1 : ℤ)))) *
            x ^ 2) :=
        hsub1.trans (mul_le_mul_of_nonneg_left h2345_bound hpP)
    _ = (2 * radical Pconst * radical (10 * y - 1) *
          radical ((GeneralCase.Y F + 1 : ℤ))) * x ^ 4 := by ring

/-- **Hölzl–Kleine–Stephan general lower bound** (Theorem 1.14): for every arity $n \ge 6$ and
every finite set $F \subseteq \mathbb{N}$ disjoint from $\{0, 1, 2\}$, the factor-free set
`DiophantineQuality.factorFreeTuples F n` has quality at least $5 / 4$. -/
theorem quality_factorFreeTuples_ge {n : ℕ} {F : Finset ℕ} (hn6 : 6 ≤ n)
    (hF : Disjoint F {0, 1, 2}) :
    (5 / 4 : ENNReal) ≤ quality (factorFreeTuples F n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn6
  let xR : ℕ → ℝ := fun h ↦ (GeneralCase.X F h : ℝ)
  have hx_tendsto : Filter.Tendsto xR Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun h : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
    change (h : ℝ) ≤ (GeneralCase.X F h : ℝ)
    exact_mod_cast (GeneralCase.lt_X F h).le
  let Pconst : ℤ :=
    (∏ j : Fin m, (primeChain (100 * GeneralCase.Y F ^ 6) j.1 : ℤ)) *
      (GeneralCase.VW m F).v * -((GeneralCase.VW m F).w : ℤ)
  let Cint : ℤ :=
    2 * radical Pconst * radical (10 * (GeneralCase.Y F : ℤ) - 1) *
      radical ((GeneralCase.Y F + 1 : ℤ))
  have hC_pos : 0 < (Cint : ℝ) := by
    have h1 := Int.radical_pos Pconst
    have h2 := Int.radical_pos (10 * (GeneralCase.Y F : ℤ) - 1)
    have h3 := Int.radical_pos ((GeneralCase.Y F + 1 : ℤ))
    exact Int.cast_pos.mpr (mul_pos (mul_pos (mul_pos (by decide) h1) h2) h3)
  have hmem : ∀ᶠ h in Filter.atTop, GeneralCase.tup m F h ∈ factorFreeTuples F (m + 6) :=
    GeneralCase.eventually_tup_mem_factorFreeTuples hF
  have hprod : ∀ᶠ h in Filter.atTop, 1 < (∏ i, GeneralCase.tup m F h i).natAbs :=
    Filter.Eventually.of_forall (one_lt_prod_tup_natAbs m F)
  have hmax : ∀ᶠ h in Filter.atTop,
      xR h ^ (5 : ℝ) ≤ (maxAbs (GeneralCase.tup m F h) : ℝ) := by
    refine Filter.Eventually.of_forall fun h ↦ ?_
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    let i₅ : Fin (m + 6) := Fin.natAdd m 5
    have hi5 : GeneralCase.X F h ^ 5 ≤ (GeneralCase.tup m F h i₅).natAbs := by
      simp only [i₅, GeneralCase.tup_natAdd_five, Int.natAbs_neg]
      have hcast : ((GeneralCase.X F h : ℤ) + GeneralCase.Y F) ^ 5 =
          (((GeneralCase.X F h + GeneralCase.Y F) ^ 5 : ℕ) : ℤ) := by
        push_cast
        rfl
      rw [hcast, Int.natAbs_natCast]
      exact Nat.pow_le_pow_left (Nat.le_add_right _ _) 5
    have hle : GeneralCase.X F h ^ 5 ≤ maxAbs (GeneralCase.tup m F h) :=
      hi5.trans (natAbs_le_maxAbs (GeneralCase.tup m F h) i₅)
    change (GeneralCase.X F h : ℝ) ^ 5 ≤ (maxAbs (GeneralCase.tup m F h) : ℝ)
    exact_mod_cast hle
  have hrad : ∀ᶠ h in Filter.atTop,
      ((radical (∏ i, GeneralCase.tup m F h i) : ℤ) : ℝ) ≤ (Cint : ℝ) * xR h ^ (4 : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨10 * GeneralCase.Y F ^ 3, fun h hh ↦ ?_⟩
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hx10 : 10 * (GeneralCase.Y F : ℤ) ^ 3 ≤ (GeneralCase.X F h : ℤ) := by
      have hnat : 10 * GeneralCase.Y F ^ 3 ≤ GeneralCase.X F h :=
        hh.trans (GeneralCase.lt_X F h).le
      exact_mod_cast hnat
    have hbound : (radical (∏ i, GeneralCase.tup m F h i) : ℤ) ≤
        Cint * (GeneralCase.X F h : ℤ) ^ 4 :=
      radical_prod_tup_le m F hx10
    change ((radical (∏ i, GeneralCase.tup m F h i) : ℤ) : ℝ) ≤
      (Cint : ℝ) * (GeneralCase.X F h : ℝ) ^ 4
    exact_mod_cast hbound
  have hseq := div_le_quality_of_seq_bound (GeneralCase.tup m F) xR hx_tendsto
    (c := 5) (d := 4) (C := (Cint : ℝ)) (by norm_num) (by norm_num) hC_pos
    hmem hprod hmax hrad
  have hofReal : ENNReal.ofReal ((5 : ℝ) / 4) = (5 / 4 : ENNReal) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  rwa [hofReal] at hseq

/-- **Disproof of Ramaekers's conjecture for $n \ge 6$**: for every integer $n \ge 6$,
`DiophantineQuality.RamaekersConjecture n` is false. -/
theorem not_ramaekersConjecture_of_six_le {n : ℕ} (hn6 : 6 ≤ n) : ¬RamaekersConjecture n := by
  intro hR
  rw [ramaekersConjecture_def] at hR
  have hge : (5 / 4 : ENNReal) ≤ quality (factorFreeTuples ∅ n) :=
    quality_factorFreeTuples_ge hn6 (by simp)
  have hle : quality (factorFreeTuples ∅ n) ≤ quality (ramaekersTuples n) :=
    quality_factorFreeTuples_le_ramaekersTuples ∅ n
  have h54 : (5 / 4 : ENNReal) ≤ 1 := (hge.trans hle).trans_eq hR
  have hfalse : ¬((5 / 4 : ENNReal) ≤ 1) := by
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num), one_mul]
    norm_num
  exact hfalse h54

end Papers.arxiv_2610_16323
