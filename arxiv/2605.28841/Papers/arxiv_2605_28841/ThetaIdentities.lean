module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipika Sarkar, S. N. Fathima, "On
   Ramanujan's $q$-Continued Fractions of Order Thirty-Four and Sixty-Eight", arXiv:2605.28841,
   https://arxiv.org/abs/2605.28841. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28841.Defs
public import PaperLib.Analysis.QCalculus.QGauss

/-!
# Theta-Function Identities for Order-34 and Order-68 Continued Fractions

Formalizes Section 2 of Sarkar--Fathima (arXiv:2605.28841) and the theta-function quotient
representations in Eqs. (1.10)--(1.25), entirely under standard Lean axioms:

* Ramanujan's general theta identities from Entry 30 (ii)--(vi) (`ramanujanF_eq_add_shift`,
  `ramanujanF_mul_neg`, `ramanujanF_sq`).
* Theta-function quotient forms and nonvanishing for $X_i^*$, $X_i$, $Y_i^*$, and $Y_i$ on the
  punctured open unit disk (`XStar_eq_ramanujanF`, `XVal_eq_ramanujanF`, `YStar_eq_ramanujanF`,
  `YVal_eq_ramanujanF`, and nonvanishing lemmas).
* Theorem 2.1 (uniform `theorem_2_1_add`/`theorem_2_1_sub` and all 16 parts `theorem_2_1_a`
  through `theorem_2_1_p`) and Theorem 2.2 (uniform `theorem_2_2_add`/`theorem_2_2_sub` and all
  16 parts `theorem_2_2_a` through `theorem_2_2_p`).
* Theorem 2.3: exact product formulas (`theorem_2_3_actual_product_even_idx`,
  `theorem_2_3_actual_product_odd_idx`), disproof on $(0, 1)$ (`theorem_2_3_disproof_real`),
  public refutation of the literal claim (`theorem_2_3_disproof`), and a non-vacuity witness
  (`theorem_2_3_standing_hypotheses_nonempty`).
* Theorem 2.4: sharp repaired identity (`theorem_2_4_repaired`), confirmation for odd indices
  $Y_1, Y_3, Y_5, Y_7$ (`theorem_2_4_odd_indices`), and counterexample / refutation for even
  indices $Y_2, Y_4, Y_6, Y_8$ (`theorem_2_4_counterexample`, `theorem_2_4_literal_false`).
-/

public section

namespace Papers.arxiv_2605_28841

open QSeries QCalculus TauCeti Filter Topology

/-! ### 1. Private arithmetic, norm, and series helpers -/

private lemma norm_pow_lt_one_of_pos {z : ℂ} (hz : ‖z‖ < 1) {n : ℕ} (hn : 0 < n) :
    ‖z ^ n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) hz hn.ne'

private lemma norm_neg_pow_lt_one_of_pos {z : ℂ} (hz : ‖z‖ < 1) {n : ℕ} (hn : 0 < n) :
    ‖-(z ^ n)‖ < 1 := by
  rw [norm_neg]
  exact norm_pow_lt_one_of_pos hz hn

private lemma qPochhammerInf_sq_pow {q : ℂ} (hq : ‖q‖ < 1) (a b : ℕ) (hb : 0 < b) :
    qPochhammerInf ((q ^ 2) ^ a) ((q ^ 2) ^ b) =
      qPochhammerInf (q ^ a) (q ^ b) * qPochhammerInf (-q ^ a) (q ^ b) := by
  have ha : (q ^ 2) ^ a = (q ^ a) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hb' : (q ^ 2) ^ b = (q ^ b) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [ha, hb']
  exact qPochhammerInf_sq_eq_mul_neg (q ^ a) (norm_pow_lt_one_of_pos hq hb)

private def intTriEquiv : ℕ ⊕ ℕ ≃ ℤ where
  toFun := Sum.elim (fun n : ℕ ↦ (n : ℤ)) (fun n : ℕ ↦ -((n : ℤ) + 1))
  invFun j := if 0 ≤ j then Sum.inl j.toNat else Sum.inr (-j - 1).toNat
  left_inv x := by
    cases x with
    | inl n => simp
    | inr n =>
      have h : ¬ (0 : ℤ) ≤ -((n : ℤ) + 1) := by omega
      simp only [Sum.elim_inr, h, ↓reduceIte, Sum.inr.injEq]
      omega
  right_inv j := by
    by_cases h : 0 ≤ j
    · simp only [h, ↓reduceIte, Sum.elim_inl]; omega
    · simp only [h, ↓reduceIte, Sum.elim_inr]; omega

private lemma int_tri_inl (n : ℕ) :
    ((n : ℤ) * ((n : ℤ) + 1) / 2) = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
  rw [Int.natCast_ediv]; push_cast; rfl

private lemma int_tri_inr (n : ℕ) :
    (-((n : ℤ) + 1) * (-((n : ℤ) + 1) + 1) / 2) = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
  rw [show -((n : ℤ) + 1) * (-((n : ℤ) + 1) + 1) = (n : ℤ) * ((n : ℤ) + 1) by ring]
  exact int_tri_inl n

private lemma summable_norm_int_tri {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun j : ℤ ↦ ‖q ^ (j * (j + 1) / 2)‖ := by
  rw [← intTriEquiv.summable_iff]
  have hpsi := summable_norm_ramanujanPsiAnalytic hq
  refine Summable.sum _ ?_ ?_
  · refine hpsi.congr fun n ↦ ?_
    change ‖q ^ (n * (n + 1) / 2)‖ = ‖q ^ ((n : ℤ) * ((n : ℤ) + 1) / 2)‖
    rw [int_tri_inl, zpow_natCast]
  · refine hpsi.congr fun n ↦ ?_
    change ‖q ^ (n * (n + 1) / 2)‖ = ‖q ^ (-((n : ℤ) + 1) * (-((n : ℤ) + 1) + 1) / 2)‖
    rw [int_tri_inr, zpow_natCast]

private lemma intTriEquiv_inl (n : ℕ) : intTriEquiv (Sum.inl n) = (n : ℤ) := rfl

private lemma intTriEquiv_inr (n : ℕ) : intTriEquiv (Sum.inr n) = -((n : ℤ) + 1) := rfl

private lemma tsum_int_tri_eq_two_mul_psi {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' j : ℤ, q ^ (j * (j + 1) / 2)) = 2 * ramanujanPsiAnalytic q := by
  let g : ℤ → ℂ := fun j ↦ q ^ (j * (j + 1) / 2)
  have hpsi := summable_ramanujanPsiAnalytic hq
  have h1 : Summable (fun n : ℕ ↦ g (intTriEquiv (Sum.inl n))) := by
    refine hpsi.congr fun n ↦ ?_
    simp only [g, intTriEquiv_inl]
    rw [int_tri_inl, zpow_natCast]
  have h2 : Summable (fun n : ℕ ↦ g (intTriEquiv (Sum.inr n))) := by
    refine hpsi.congr fun n ↦ ?_
    simp only [g, intTriEquiv_inr]
    rw [int_tri_inr, zpow_natCast]
  have heq : (∑' j : ℤ, g j) =
      (∑' n : ℕ, g (intTriEquiv (Sum.inl n))) + (∑' n : ℕ, g (intTriEquiv (Sum.inr n))) := by
    rw [← intTriEquiv.tsum_eq g]
    exact Summable.tsum_sum h1 h2
  have hs1 : (∑' n : ℕ, g (intTriEquiv (Sum.inl n))) = ramanujanPsiAnalytic q := by
    rw [ramanujanPsiAnalytic_def]
    refine tsum_congr fun n ↦ ?_
    simp only [g, intTriEquiv_inl]
    rw [int_tri_inl, zpow_natCast]
  have hs2 : (∑' n : ℕ, g (intTriEquiv (Sum.inr n))) = ramanujanPsiAnalytic q := by
    rw [ramanujanPsiAnalytic_def]
    refine tsum_congr fun n ↦ ?_
    simp only [g, intTriEquiv_inr]
    rw [int_tri_inr, zpow_natCast]
  change (∑' j : ℤ, g j) = 2 * ramanujanPsiAnalytic q
  rw [heq, hs1, hs2, two_mul]

private def paritySplitEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun := Sum.elim (fun p ↦ (p.1 + p.2, p.1 - p.2)) (fun p ↦ (p.2 - p.1 + 1, -p.1 - p.2))
  invFun p :=
    if (p.1 + p.2) % 2 = 0 then Sum.inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
    else Sum.inr (-((p.1 + p.2 - 1) / 2), (p.1 - p.2 - 1) / 2)
  left_inv x := by
    cases x with
    | inl p =>
      rcases p with ⟨k, j⟩
      have hev : (k + j + (k - j)) % 2 = 0 := by omega
      simp only [Sum.elim_inl, hev, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq]
      omega
    | inr p =>
      rcases p with ⟨r, j⟩
      have hodd : (j - r + 1 + (-r - j)) % 2 ≠ 0 := by omega
      simp only [Sum.elim_inr, hodd, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq]
      omega
  right_inv p := by
    rcases p with ⟨m, n⟩
    by_cases h : (m + n) % 2 = 0
    · simp only [h, ↓reduceIte, Sum.elim_inl, Prod.mk.injEq]; omega
    · simp only [h, ↓reduceIte, Sum.elim_inr, Prod.mk.injEq]; omega

private lemma int_two_mul_ediv_mul_succ (n : ℤ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  refine Int.mul_ediv_cancel' ?_
  rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (m + m + 1), by ring⟩
  · exact ⟨(2 * m + 1) * (m + 1), by ring⟩

private lemma int_two_mul_ediv_mul_pred (n : ℤ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  have h := int_two_mul_ediv_mul_succ (n - 1)
  have heq : (n - 1) * (n - 1 + 1) = n * (n - 1) := by ring
  rwa [heq] at h

private lemma even_split_exp_a (k j : ℤ) :
    (k + j) * (k + j + 1) / 2 + (k - j) * (k - j + 1) / 2 =
      2 * (k * (k + 1) / 2) + (j * (j + 1) / 2 + j * (j - 1) / 2) := by
  have halg : (k + j) * (k + j + 1) + (k - j) * (k - j + 1) =
      2 * (k * (k + 1)) + (j * (j + 1) + j * (j - 1)) := by ring
  linarith [int_two_mul_ediv_mul_succ (k + j), int_two_mul_ediv_mul_succ (k - j),
    int_two_mul_ediv_mul_succ k, int_two_mul_ediv_mul_succ j, int_two_mul_ediv_mul_pred j]

private lemma even_split_exp_b (k j : ℤ) :
    (k + j) * (k + j - 1) / 2 + (k - j) * (k - j - 1) / 2 =
      2 * (k * (k - 1) / 2) + (j * (j + 1) / 2 + j * (j - 1) / 2) := by
  have halg : (k + j) * (k + j - 1) + (k - j) * (k - j - 1) =
      2 * (k * (k - 1)) + (j * (j + 1) + j * (j - 1)) := by ring
  linarith [int_two_mul_ediv_mul_pred (k + j), int_two_mul_ediv_mul_pred (k - j),
    int_two_mul_ediv_mul_pred k, int_two_mul_ediv_mul_succ j, int_two_mul_ediv_mul_pred j]

private lemma odd_split_exp_a (r j : ℤ) :
    (j - r + 1) * (j - r + 1 + 1) / 2 + (-r - j) * (-r - j + 1) / 2 =
      1 + (-(r * (r + 1) / 2) + 3 * (r * (r - 1) / 2)) + 2 * (j * (j + 1) / 2) := by
  have halg : (j - r + 1) * (j - r + 1 + 1) + (-r - j) * (-r - j + 1) =
      2 + (-(r * (r + 1)) + 3 * (r * (r - 1))) + 2 * (j * (j + 1)) := by ring
  linarith [int_two_mul_ediv_mul_succ (j - r + 1), int_two_mul_ediv_mul_succ (-r - j),
    int_two_mul_ediv_mul_succ r, int_two_mul_ediv_mul_pred r, int_two_mul_ediv_mul_succ j]

private lemma odd_split_exp_b (r j : ℤ) :
    (j - r + 1) * (j - r + 1 - 1) / 2 + (-r - j) * (-r - j - 1) / 2 =
      (r * (r + 1) / 2 + r * (r - 1) / 2) + 2 * (j * (j + 1) / 2) := by
  have halg : (j - r + 1) * (j - r + 1 - 1) + (-r - j) * (-r - j - 1) =
      (r * (r + 1) + r * (r - 1)) + 2 * (j * (j + 1)) := by ring
  linarith [int_two_mul_ediv_mul_pred (j - r + 1), int_two_mul_ediv_mul_pred (-r - j),
    int_two_mul_ediv_mul_succ r, int_two_mul_ediv_mul_pred r, int_two_mul_ediv_mul_succ j]

/-! ### 2. Ramanujan Entry 30 (ii)--(vi) identities (Eqs. (2.2), (2.9), (2.13)) -/

/-- Ramanujan's Entry 30 (ii)+(iii) splitting identity for `ramanujanF`. -/
theorem ramanujanF_eq_add_shift {a b : ℂ} (hab : ‖a * b‖ < 1) (ha : a ≠ 0) :
    ramanujanF a b =
      ramanujanF (a ^ 3 * b) (a * b ^ 3) + a * ramanujanF (b / a) (a ^ 5 * b ^ 3) := by
  have h1 := ramanujanF_add_neg hab
  have h2 := ramanujanF_sub_neg hab ha
  linear_combination (h1 + h2) / 2

/-- Ramanujan's Entry 30 (iv) sign-product identity for `ramanujanF`. -/
theorem ramanujanF_mul_neg {a b : ℂ} (hab : ‖a * b‖ < 1) :
    ramanujanF a b * ramanujanF (-a) (-b) =
      ramanujanF (-a ^ 2) (-b ^ 2) * ramanujanPhi (-a * b) := by
  have hneg : ‖(-a) * (-b)‖ < 1 := by simpa [neg_mul_neg] using hab
  have hsq : ‖(-a ^ 2) * (-b ^ 2)‖ < 1 := by
    rw [show (-a ^ 2) * (-b ^ 2) = (a * b) ^ 2 by ring, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hab (by norm_num)
  have hphi : ‖(-a * b) * (-a * b)‖ < 1 := by
    rw [show (-a * b) * (-a * b) = (a * b) ^ 2 by ring, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hab (by norm_num)
  rw [ramanujanPhi_def, ramanujanF_eq_qPochhammerInf hab, ramanujanF_eq_qPochhammerInf hneg,
    ramanujanF_eq_qPochhammerInf hsq, ramanujanF_eq_qPochhammerInf hphi]
  have h1 := qPochhammerInf_sq_eq_mul_neg a hab
  have h2 := qPochhammerInf_sq_eq_mul_neg b hab
  have h3 := qPochhammerInf_eq_mul_even_odd (a * b) hab
  rw [show (-a) * (-b) = a * b by ring, show (-a ^ 2) * (-b ^ 2) = (a * b) ^ 2 by ring,
    show (-a * b) * (-a * b) = (a * b) ^ 2 by ring, show -(-a ^ 2) = a ^ 2 by ring,
    show -(-b ^ 2) = b ^ 2 by ring, show -(-a * b) = a * b by ring, neg_neg, neg_neg, h1, h2]
  rw [show (a * b) * (a * b) = (a * b) ^ 2 by ring] at h3
  rw [h3]
  ring

/-- Ramanujan's Entry 30 (v)+(vi) squaring identity for `ramanujanF`. -/
theorem ramanujanF_sq {a b : ℂ} (hab : ‖a * b‖ < 1) (ha : a ≠ 0) :
    ramanujanF a b ^ 2 =
      ramanujanF (a ^ 2) (b ^ 2) * ramanujanPhi (a * b) +
        2 * a * ramanujanF (b / a) (a ^ 3 * b) * ramanujanPsiAnalytic (a ^ 2 * b ^ 2) := by
  by_cases hb : b = 0
  · subst hb
    simp [ramanujanF_zero_right, ramanujanPhi_def, ramanujanPsiAnalytic_zero]
    ring
  have hab2 : ‖a ^ 2 * b ^ 2‖ < 1 := by
    rw [show a ^ 2 * b ^ 2 = (a * b) ^ 2 by ring, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hab (by norm_num)
  have hphi : ‖(a * b) * (a * b)‖ < 1 := by
    rwa [show (a * b) * (a * b) = a ^ 2 * b ^ 2 by ring]
  have hba : ‖(b / a) * (a ^ 3 * b)‖ < 1 := by
    rwa [show (b / a) * (a ^ 3 * b) = a ^ 2 * b ^ 2 by field_simp [ha]]
  let f : ℤ → ℂ := fun n ↦ a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2)
  have hf_norm : Summable fun n : ℤ ↦ ‖f n‖ := summable_norm_ramanujanF hab
  have hsq : ramanujanF a b ^ 2 = ∑' p : ℤ × ℤ, f p.1 * f p.2 := by
    rw [pow_two, ramanujanF_def, tsum_mul_tsum_of_summable_norm hf_norm hf_norm]
  rw [hsq, ← paritySplitEquiv.tsum_eq]
  have hprod_norm : Summable fun p : ℤ × ℤ ↦ ‖f p.1 * f p.2‖ :=
    (hf_norm.mul_of_nonneg hf_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr
      fun p ↦ (norm_mul _ _).symm
  have hsplit_sum : Summable fun x : (ℤ × ℤ) ⊕ (ℤ × ℤ) ↦
      f (paritySplitEquiv x).1 * f (paritySplitEquiv x).2 :=
    (paritySplitEquiv.summable_iff.mpr hprod_norm).of_norm
  rw [Summable.tsum_sum (hsplit_sum.comp_injective Sum.inl_injective)
    (hsplit_sum.comp_injective Sum.inr_injective)]
  have heven_term : ∀ p : ℤ × ℤ,
      f (paritySplitEquiv (Sum.inl p)).1 * f (paritySplitEquiv (Sum.inl p)).2 =
        ((a ^ 2) ^ (p.1 * (p.1 + 1) / 2) * (b ^ 2) ^ (p.1 * (p.1 - 1) / 2)) *
          ((a * b) ^ (p.2 * (p.2 + 1) / 2) * (a * b) ^ (p.2 * (p.2 - 1) / 2)) := by
    rintro ⟨k, j⟩
    simp only [f, paritySplitEquiv, Equiv.coe_fn_mk, Sum.elim_inl]
    have ha_lhs : a ^ ((k + j) * (k + j + 1) / 2) * a ^ ((k - j) * (k - j + 1) / 2) =
        a ^ (2 * (k * (k + 1) / 2) + (j * (j + 1) / 2 + j * (j - 1) / 2)) := by
      rw [← zpow_add₀ ha, even_split_exp_a k j]
    have hb_lhs : b ^ ((k + j) * (k + j - 1) / 2) * b ^ ((k - j) * (k - j - 1) / 2) =
        b ^ (2 * (k * (k - 1) / 2) + (j * (j + 1) / 2 + j * (j - 1) / 2)) := by
      rw [← zpow_add₀ hb, even_split_exp_b k j]
    calc (a ^ ((k + j) * (k + j + 1) / 2) * b ^ ((k + j) * (k + j - 1) / 2)) *
          (a ^ ((k - j) * (k - j + 1) / 2) * b ^ ((k - j) * (k - j - 1) / 2))
        = (a ^ ((k + j) * (k + j + 1) / 2) * a ^ ((k - j) * (k - j + 1) / 2)) *
          (b ^ ((k + j) * (k + j - 1) / 2) * b ^ ((k - j) * (k - j - 1) / 2)) := by ring
      _ = a ^ (2 * (k * (k + 1) / 2) + (j * (j + 1) / 2 + j * (j - 1) / 2)) *
          b ^ (2 * (k * (k - 1) / 2) + (j * (j + 1) / 2 + j * (j - 1) / 2)) := by
            rw [ha_lhs, hb_lhs]
      _ = ((a ^ 2) ^ (k * (k + 1) / 2) * (b ^ 2) ^ (k * (k - 1) / 2)) *
          ((a * b) ^ (j * (j + 1) / 2) * (a * b) ^ (j * (j - 1) / 2)) := by
            rw [zpow_add₀ ha, zpow_add₀ ha, zpow_add₀ hb, zpow_add₀ hb,
              mul_zpow, mul_zpow, ← zpow_natCast a 2, ← zpow_natCast b 2,
              ← zpow_mul, ← zpow_mul]
            simp only [Nat.cast_ofNat]
            ring
  have hodd_term : ∀ p : ℤ × ℤ,
      f (paritySplitEquiv (Sum.inr p)).1 * f (paritySplitEquiv (Sum.inr p)).2 =
        (a * ((b / a) ^ (p.1 * (p.1 + 1) / 2) * (a ^ 3 * b) ^ (p.1 * (p.1 - 1) / 2))) *
          (a ^ 2 * b ^ 2) ^ (p.2 * (p.2 + 1) / 2) := by
    rintro ⟨r, j⟩
    simp only [f, paritySplitEquiv, Equiv.coe_fn_mk, Sum.elim_inr]
    have ha_lhs : a ^ ((j - r + 1) * (j - r + 1 + 1) / 2) * a ^ ((-r - j) * (-r - j + 1) / 2) =
        a ^ (1 + (-(r * (r + 1) / 2) + 3 * (r * (r - 1) / 2)) + 2 * (j * (j + 1) / 2)) := by
      rw [← zpow_add₀ ha, odd_split_exp_a r j]
    have hb_lhs : b ^ ((j - r + 1) * (j - r + 1 - 1) / 2) * b ^ ((-r - j) * (-r - j - 1) / 2) =
        b ^ ((r * (r + 1) / 2 + r * (r - 1) / 2) + 2 * (j * (j + 1) / 2)) := by
      rw [← zpow_add₀ hb, odd_split_exp_b r j]
    calc (a ^ ((j - r + 1) * (j - r + 1 + 1) / 2) * b ^ ((j - r + 1) * (j - r + 1 - 1) / 2)) *
          (a ^ ((-r - j) * (-r - j + 1) / 2) * b ^ ((-r - j) * (-r - j - 1) / 2))
        = (a ^ ((j - r + 1) * (j - r + 1 + 1) / 2) * a ^ ((-r - j) * (-r - j + 1) / 2)) *
          (b ^ ((j - r + 1) * (j - r + 1 - 1) / 2) * b ^ ((-r - j) * (-r - j - 1) / 2)) := by ring
      _ = a ^ (1 + (-(r * (r + 1) / 2) + 3 * (r * (r - 1) / 2)) + 2 * (j * (j + 1) / 2)) *
          b ^ ((r * (r + 1) / 2 + r * (r - 1) / 2) + 2 * (j * (j + 1) / 2)) := by
            rw [ha_lhs, hb_lhs]
      _ = (a * ((b / a) ^ (r * (r + 1) / 2) * (a ^ 3 * b) ^ (r * (r - 1) / 2))) *
          (a ^ 2 * b ^ 2) ^ (j * (j + 1) / 2) := by
            rw [zpow_add₀ ha, zpow_add₀ ha, zpow_add₀ ha, zpow_one, zpow_neg,
              zpow_add₀ hb, zpow_add₀ hb, div_zpow, mul_zpow, mul_zpow,
              ← zpow_natCast a 3, ← zpow_natCast a 2, ← zpow_natCast b 2,
              ← zpow_mul, ← zpow_mul, ← zpow_mul]
            simp only [Nat.cast_ofNat, div_eq_mul_inv]
            ring
  have hfirst : (∑' p : ℤ × ℤ,
      f (paritySplitEquiv (Sum.inl p)).1 * f (paritySplitEquiv (Sum.inl p)).2) =
      ramanujanF (a ^ 2) (b ^ 2) * ramanujanPhi (a * b) := by
    rw [tsum_congr heven_term, ramanujanPhi_def, ramanujanF_def, ramanujanF_def,
      tsum_mul_tsum_of_summable_norm (summable_norm_ramanujanF hab2)
        (summable_norm_ramanujanF hphi)]
  have hsecond : (∑' p : ℤ × ℤ,
      f (paritySplitEquiv (Sum.inr p)).1 * f (paritySplitEquiv (Sum.inr p)).2) =
      2 * a * ramanujanF (b / a) (a ^ 3 * b) * ramanujanPsiAnalytic (a ^ 2 * b ^ 2) := by
    have hnorm1 : Summable fun r : ℤ ↦
        ‖a * ((b / a) ^ (r * (r + 1) / 2) * (a ^ 3 * b) ^ (r * (r - 1) / 2))‖ :=
      ((summable_norm_ramanujanF hba).mul_left ‖a‖).congr fun r ↦ (norm_mul _ _).symm
    rw [tsum_congr hodd_term,
      ← tsum_mul_tsum_of_summable_norm hnorm1 (summable_norm_int_tri hab2),
      tsum_mul_left, ← ramanujanF_def, tsum_int_tri_eq_two_mul_psi hab2]
    ring
  rw [hfirst, hsecond]

/-! ### 3. Theta-function quotient representations and nonvanishing (Eqs. (1.10)--(1.25)) -/

/-- Theta-function quotient representation of $X_{i+1}^*(q)$ for `i : Fin 8`. -/
theorem XStar_eq_ramanujanF (i : Fin 8) {q : ℂ} (hq : ‖q‖ < 1) :
    XStar i q =
      ramanujanF (-q ^ (8 - i.val)) (-q ^ (26 + i.val)) /
        ramanujanF (-q ^ (9 + i.val)) (-q ^ (25 - i.val)) := by
  have hi : i.val < 8 := i.isLt
  have hmul1 : (-q ^ (8 - i.val)) * (-q ^ (26 + i.val)) = q ^ 34 := by
    rw [neg_mul_neg, ← pow_add]; congr 1; omega
  have hmul2 : (-q ^ (9 + i.val)) * (-q ^ (25 - i.val)) = q ^ 34 := by
    rw [neg_mul_neg, ← pow_add]; congr 1; omega
  have hq34 : ‖q ^ 34‖ < 1 := norm_pow_lt_one_of_pos hq (by norm_num)
  have h1 : ‖(-q ^ (8 - i.val)) * (-q ^ (26 + i.val))‖ < 1 := by rwa [hmul1]
  have h2 : ‖(-q ^ (9 + i.val)) * (-q ^ (25 - i.val))‖ < 1 := by rwa [hmul2]
  have hne : qPochhammerInf (q ^ 34) (q ^ 34) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq34 hq34
  rw [XStar_def, ramanujanF_eq_qPochhammerInf h1, ramanujanF_eq_qPochhammerInf h2,
    hmul1, hmul2, neg_neg, neg_neg, neg_neg, neg_neg]
  exact (mul_div_mul_right _ _ hne).symm

/-- Theta-function quotient representation of $X_{i+1}(u^4)$ for `i : Fin 8`. -/
theorem XVal_eq_ramanujanF (i : Fin 8) {u : ℂ} (hu : ‖u‖ < 1) :
    XVal i u =
      u ^ (2 * i.val + 1) *
        (ramanujanF (-(u ^ 4) ^ (8 - i.val)) (-(u ^ 4) ^ (26 + i.val)) /
          ramanujanF (-(u ^ 4) ^ (9 + i.val)) (-(u ^ 4) ^ (25 - i.val))) := by
  rw [XVal_def, XStar_eq_ramanujanF i (norm_pow_lt_one_of_pos hu (by norm_num))]

/-- Theta-function quotient representation of $Y_{i+1}^*(q)$ for `i : Fin 8`. -/
theorem YStar_eq_ramanujanF (i : Fin 8) {q : ℂ} (hq : ‖q‖ < 1) :
    YStar i q =
      ramanujanF (-q ^ (15 - 2 * i.val)) (-q ^ (53 + 2 * i.val)) /
        ramanujanF (-q ^ (19 + 2 * i.val)) (-q ^ (49 - 2 * i.val)) := by
  have hi : i.val < 8 := i.isLt
  have hmul1 : (-q ^ (15 - 2 * i.val)) * (-q ^ (53 + 2 * i.val)) = q ^ 68 := by
    rw [neg_mul_neg, ← pow_add]; congr 1; omega
  have hmul2 : (-q ^ (19 + 2 * i.val)) * (-q ^ (49 - 2 * i.val)) = q ^ 68 := by
    rw [neg_mul_neg, ← pow_add]; congr 1; omega
  have hq68 : ‖q ^ 68‖ < 1 := norm_pow_lt_one_of_pos hq (by norm_num)
  have h1 : ‖(-q ^ (15 - 2 * i.val)) * (-q ^ (53 + 2 * i.val))‖ < 1 := by rwa [hmul1]
  have h2 : ‖(-q ^ (19 + 2 * i.val)) * (-q ^ (49 - 2 * i.val))‖ < 1 := by rwa [hmul2]
  have hne : qPochhammerInf (q ^ 68) (q ^ 68) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq68 hq68
  rw [YStar_def, ramanujanF_eq_qPochhammerInf h1, ramanujanF_eq_qPochhammerInf h2,
    hmul1, hmul2, neg_neg, neg_neg, neg_neg, neg_neg]
  exact (mul_div_mul_right _ _ hne).symm

/-- Theta-function quotient representation of $Y_{i+1}(q)$ for `i : Fin 8`. -/
theorem YVal_eq_ramanujanF (i : Fin 8) {q : ℂ} (hq : ‖q‖ < 1) :
    YVal i q =
      q ^ (i.val + 1) *
        (ramanujanF (-q ^ (15 - 2 * i.val)) (-q ^ (53 + 2 * i.val)) /
          ramanujanF (-q ^ (19 + 2 * i.val)) (-q ^ (49 - 2 * i.val))) := by
  rw [YVal_def, YStar_eq_ramanujanF i hq]

/-- Nonvanishing of $X_{i+1}^*(q)$ on the open unit disk. -/
theorem XStar_ne_zero (i : Fin 8) {q : ℂ} (hq : ‖q‖ < 1) : XStar i q ≠ 0 := by
  have hi : i.val < 8 := i.isLt
  have hq34 : ‖q ^ 34‖ < 1 := norm_pow_lt_one_of_pos hq (by norm_num)
  rw [XStar_def]
  exact div_ne_zero
    (mul_ne_zero
      (qPochhammerInf_ne_zero_of_norm_lt_one hq34 (norm_pow_lt_one_of_pos hq (by omega)))
      (qPochhammerInf_ne_zero_of_norm_lt_one hq34 (norm_pow_lt_one_of_pos hq (by omega))))
    (mul_ne_zero
      (qPochhammerInf_ne_zero_of_norm_lt_one hq34 (norm_pow_lt_one_of_pos hq (by omega)))
      (qPochhammerInf_ne_zero_of_norm_lt_one hq34 (norm_pow_lt_one_of_pos hq (by omega))))

/-- Nonvanishing of $X_{i+1}(u^4)$ on the punctured open unit disk. -/
theorem XVal_ne_zero (i : Fin 8) {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) : XVal i u ≠ 0 := by
  rw [XVal_def]
  exact mul_ne_zero (pow_ne_zero _ hu0)
    (XStar_ne_zero i (norm_pow_lt_one_of_pos hu1 (by norm_num)))

/-- Nonvanishing of $Y_{i+1}^*(q)$ on the open unit disk. -/
theorem YStar_ne_zero (i : Fin 8) {q : ℂ} (hq : ‖q‖ < 1) : YStar i q ≠ 0 := by
  have hi : i.val < 8 := i.isLt
  have hq68 : ‖q ^ 68‖ < 1 := norm_pow_lt_one_of_pos hq (by norm_num)
  rw [YStar_def]
  exact div_ne_zero
    (mul_ne_zero
      (qPochhammerInf_ne_zero_of_norm_lt_one hq68 (norm_pow_lt_one_of_pos hq (by omega)))
      (qPochhammerInf_ne_zero_of_norm_lt_one hq68 (norm_pow_lt_one_of_pos hq (by omega))))
    (mul_ne_zero
      (qPochhammerInf_ne_zero_of_norm_lt_one hq68 (norm_pow_lt_one_of_pos hq (by omega)))
      (qPochhammerInf_ne_zero_of_norm_lt_one hq68 (norm_pow_lt_one_of_pos hq (by omega))))

/-- Nonvanishing of $Y_{i+1}(q)$ on the punctured open unit disk. -/
theorem YVal_ne_zero (i : Fin 8) {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) : YVal i q ≠ 0 := by
  rw [YVal_def]
  exact mul_ne_zero (pow_ne_zero _ hq0) (YStar_ne_zero i hq1)

/-! ### 4. Uniform Entry 30 reduction for $1/Z \pm Z$ -/

private lemma prod_shift_ramanujanF {a b : ℂ} (hab : ‖a * b‖ < 1) (ha : a ≠ 0) :
    ramanujanF (b / a) (a ^ 5 * b ^ 3) * ramanujanF (a ^ 3 * b) (a * b ^ 3) =
      ramanujanF (b / a) (a ^ 3 * b) * ramanujanPsiAnalytic (a ^ 2 * b ^ 2) := by
  have hxy : (b / a) * (a ^ 3 * b) = a ^ 2 * b ^ 2 := by field_simp [ha]
  have hnorm : ‖(b / a) * (a ^ 3 * b)‖ < 1 := by
    rw [hxy, show a ^ 2 * b ^ 2 = (a * b) ^ 2 by ring, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hab (by norm_num)
  have hmain := ramanujanF_mul_ramanujanF_eq_mul_psi hnorm
  have h1 : (b / a) * (a ^ 3 * b) ^ 2 = a ^ 5 * b ^ 3 := by field_simp [ha]
  have h2 : (b / a) ^ 2 * (a ^ 3 * b) = a * b ^ 3 := by field_simp [ha]
  rwa [h1, h2, hxy] at hmain

private lemma inv_add_and_sub_of_ramanujanF {a b : ℂ} (hab : ‖a * b‖ < 1) (ha : a ≠ 0)
    (hA : ramanujanF (a ^ 3 * b) (a * b ^ 3) ≠ 0)
    (hB : ramanujanF (b / a) (a ^ 5 * b ^ 3) ≠ 0) :
    let Z := a * (ramanujanF (b / a) (a ^ 5 * b ^ 3) / ramanujanF (a ^ 3 * b) (a * b ^ 3))
    1 / Z + Z =
      (ramanujanPhi (a * b) * ramanujanF (a ^ 2) (b ^ 2)) /
        (a * ramanujanPsiAnalytic (a ^ 2 * b ^ 2) * ramanujanF (b / a) (a ^ 3 * b)) ∧
    1 / Z - Z =
      (ramanujanPhi (-a * b) * ramanujanF (-a ^ 2) (-b ^ 2)) /
        (a * ramanujanPsiAnalytic (a ^ 2 * b ^ 2) * ramanujanF (b / a) (a ^ 3 * b)) := by
  intro Z
  set A := ramanujanF (a ^ 3 * b) (a * b ^ 3)
  set B := a * ramanujanF (b / a) (a ^ 5 * b ^ 3)
  have hB' : B ≠ 0 := mul_ne_zero ha hB
  have hAB : A * B = a * ramanujanPsiAnalytic (a ^ 2 * b ^ 2) * ramanujanF (b / a) (a ^ 3 * b) := by
    have hp := prod_shift_ramanujanF hab ha
    calc A * B = a * (ramanujanF (b / a) (a ^ 5 * b ^ 3) * ramanujanF (a ^ 3 * b) (a * b ^ 3)) := by
          simp only [A, B]; ring
      _ = a * (ramanujanF (b / a) (a ^ 3 * b) * ramanujanPsiAnalytic (a ^ 2 * b ^ 2)) := by rw [hp]
      _ = a * ramanujanPsiAnalytic (a ^ 2 * b ^ 2) * ramanujanF (b / a) (a ^ 3 * b) := by ring
  have hZ : Z = B / A := by simp only [Z, A, B]; ring
  have hsum : A + B = ramanujanF a b := (ramanujanF_eq_add_shift hab ha).symm
  have hdiff : A - B = ramanujanF (-a) (-b) := (ramanujanF_neg_eq_sub hab ha).symm
  have hAB_ne : A * B ≠ 0 := mul_ne_zero hA hB'
  rw [hZ, ← hAB]
  refine ⟨?_, ?_⟩
  · have hsq : ramanujanF a b ^ 2 =
        ramanujanPhi (a * b) * ramanujanF (a ^ 2) (b ^ 2) + 2 * (A * B) := by
      rw [ramanujanF_sq hab ha, hAB]; ring
    calc 1 / (B / A) + B / A = (A + B) ^ 2 / (A * B) - 2 := by field_simp [hA, hB']; ring
      _ = ramanujanF a b ^ 2 / (A * B) - 2 := by rw [hsum]
      _ = (ramanujanPhi (a * b) * ramanujanF (a ^ 2) (b ^ 2) + 2 * (A * B)) / (A * B) - 2 := by
            rw [hsq]
      _ = (ramanujanPhi (a * b) * ramanujanF (a ^ 2) (b ^ 2)) / (A * B) := by
            field_simp [hAB_ne]; ring
  · calc 1 / (B / A) - B / A = ((A + B) * (A - B)) / (A * B) := by field_simp [hA, hB']; ring
      _ = (ramanujanF a b * ramanujanF (-a) (-b)) / (A * B) := by rw [hsum, hdiff]
      _ = (ramanujanPhi (-a * b) * ramanujanF (-a ^ 2) (-b ^ 2)) / (A * B) := by
            rw [ramanujanF_mul_neg hab, mul_comm]

/-! ### 5. Theorem 2.1: Theta-function identities for $X_1, \dots, X_8$ -/

private lemma theorem_2_1_both (i : Fin 8) {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    1 / XVal i u + XVal i u =
      (ramanujanPhi (-u ^ 34) *
          ramanujanF (u ^ (2 * (2 * i.val + 1))) (u ^ (2 * (33 - 2 * i.val)))) /
        (u ^ (2 * i.val + 1) * ramanujanPsiAnalytic (u ^ 68) *
          ramanujanF (-u ^ (4 * (8 - i.val))) (-u ^ (4 * (9 + i.val)))) ∧
    1 / XVal i u - XVal i u =
      (ramanujanPhi (u ^ 34) *
          ramanujanF (-u ^ (2 * (2 * i.val + 1))) (-u ^ (2 * (33 - 2 * i.val)))) /
        (u ^ (2 * i.val + 1) * ramanujanPsiAnalytic (u ^ 68) *
          ramanujanF (-u ^ (4 * (8 - i.val))) (-u ^ (4 * (9 + i.val)))) := by
  have hi : i.val < 8 := i.isLt
  set a : ℂ := u ^ (2 * i.val + 1)
  set b : ℂ := -u ^ (33 - 2 * i.val)
  have ha : a ≠ 0 := pow_ne_zero _ hu0
  have hab_eq : a * b = -u ^ 34 := by simp only [a, b, mul_neg, ← pow_add]; congr 2; omega
  have hneg_ab : -a * b = u ^ 34 := by rw [neg_mul, hab_eq, neg_neg]
  have hab : ‖a * b‖ < 1 := by rw [hab_eq]; exact norm_neg_pow_lt_one_of_pos hu1 (by norm_num)
  have ha3b : a ^ 3 * b = -u ^ (4 * (9 + i.val)) := by
    simp only [a, b, mul_neg, ← pow_mul, ← pow_add]; congr 2; omega
  have hb3 : b ^ 3 = -u ^ (3 * (33 - 2 * i.val)) := by
    simp only [b]
    rw [show (-u ^ (33 - 2 * i.val)) ^ 3 = -((u ^ (33 - 2 * i.val)) ^ 3) by ring, ← pow_mul]
    ring
  have hab3 : a * b ^ 3 = -u ^ (4 * (25 - i.val)) := by
    rw [hb3]; simp only [a, mul_neg, ← pow_add]; congr 2; omega
  have hba : b / a = -u ^ (4 * (8 - i.val)) := by
    simp only [a, b]
    rw [neg_div, div_eq_mul_inv, ← pow_sub₀ u hu0 (by omega : 2 * i.val + 1 ≤ 33 - 2 * i.val)]
    congr 2; omega
  have ha5b3 : a ^ 5 * b ^ 3 = -u ^ (4 * (26 + i.val)) := by
    rw [hb3]; simp only [a, mul_neg, ← pow_mul, ← pow_add]; congr 2; omega
  have ha2 : a ^ 2 = u ^ (2 * (2 * i.val + 1)) := by simp only [a, ← pow_mul, mul_comm]
  have hb2 : b ^ 2 = u ^ (2 * (33 - 2 * i.val)) := by simp only [b, neg_sq, ← pow_mul, mul_comm]
  have hab2 : a ^ 2 * b ^ 2 = u ^ 68 := by rw [ha2, hb2, ← pow_add]; congr 1; omega
  have hA : ramanujanF (a ^ 3 * b) (a * b ^ 3) ≠ 0 := by
    rw [ha3b, hab3]
    exact ramanujanF_ne_zero_of_norm_lt_one
      (norm_neg_pow_lt_one_of_pos hu1 (by omega)) (norm_neg_pow_lt_one_of_pos hu1 (by omega))
  have hB : ramanujanF (b / a) (a ^ 5 * b ^ 3) ≠ 0 := by
    rw [hba, ha5b3]
    exact ramanujanF_ne_zero_of_norm_lt_one
      (norm_neg_pow_lt_one_of_pos hu1 (by omega)) (norm_neg_pow_lt_one_of_pos hu1 (by omega))
  have hX : XVal i u =
      a * (ramanujanF (b / a) (a ^ 5 * b ^ 3) / ramanujanF (a ^ 3 * b) (a * b ^ 3)) := by
    rw [XVal_eq_ramanujanF i hu1, hba, ha5b3, ha3b, hab3]
    simp only [a, ← pow_mul]
  have hmain := inv_add_and_sub_of_ramanujanF hab ha hA hB
  rw [← hX, hab_eq, hneg_ab, hab2, ha2, hb2, hba, ha3b] at hmain
  exact hmain

/-- Uniform additive identity for $1 / X_{i+1}(u^4) + X_{i+1}(u^4)$ across all `i : Fin 8`. -/
theorem theorem_2_1_add (i : Fin 8) {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    1 / XVal i u + XVal i u =
      (ramanujanPhi (-u ^ 34) *
          ramanujanF (u ^ (2 * (2 * i.val + 1))) (u ^ (2 * (33 - 2 * i.val)))) /
        (u ^ (2 * i.val + 1) * ramanujanPsiAnalytic (u ^ 68) *
          ramanujanF (-u ^ (4 * (8 - i.val))) (-u ^ (4 * (9 + i.val)))) :=
  (theorem_2_1_both i hu0 hu1).1

/-- Uniform subtractive identity for $1 / X_{i+1}(u^4) - X_{i+1}(u^4)$ across all `i : Fin 8`. -/
theorem theorem_2_1_sub (i : Fin 8) {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    1 / XVal i u - XVal i u =
      (ramanujanPhi (u ^ 34) *
          ramanujanF (-u ^ (2 * (2 * i.val + 1))) (-u ^ (2 * (33 - 2 * i.val)))) /
        (u ^ (2 * i.val + 1) * ramanujanPsiAnalytic (u ^ 68) *
          ramanujanF (-u ^ (4 * (8 - i.val))) (-u ^ (4 * (9 + i.val)))) :=
  (theorem_2_1_both i hu0 hu1).2

/-- Theta-function additive identity for $X_1$. -/
theorem theorem_2_1_a {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    1 / X1 u + X1 u = (ramanujanPhi (-u ^ 34) * ramanujanF (u ^ 2) (u ^ 66)) /
      (u * ramanujanPsiAnalytic (u ^ 68) * ramanujanF (-u ^ 32) (-u ^ 36)) := by
  simpa using theorem_2_1_add 0 hu0 hu1

/-- Theta-function subtractive identity for $X_1$. -/
theorem theorem_2_1_b {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    1 / X1 u - X1 u = (ramanujanPhi (u ^ 34) * ramanujanF (-u ^ 2) (-u ^ 66)) /
      (u * ramanujanPsiAnalytic (u ^ 68) * ramanujanF (-u ^ 32) (-u ^ 36)) := by
  simpa using theorem_2_1_sub 0 hu0 hu1

/-- Theta-function additive identity for $X_2$. -/
theorem theorem_2_1_c {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    1 / X2 u + X2 u = (ramanujanPhi (-u ^ 34) * ramanujanF (u ^ 6) (u ^ 62)) /
      (u ^ 3 * ramanujanPsiAnalytic (u ^ 68) * ramanujanF (-u ^ 28) (-u ^ 40)) := by
  simpa using theorem_2_1_add 1 hu0 hu1

/-- Theta-function subtractive identity for $X_2$. -/
theorem theorem_2_1_d {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    1 / X2 u - X2 u = (ramanujanPhi (u ^ 34) * ramanujanF (-u ^ 6) (-u ^ 62)) /
      (u ^ 3 * ramanujanPsiAnalytic (u ^ 68) * ramanujanF (-u ^ 28) (-u ^ 40)) := by
  simpa using theorem_2_1_sub 1 hu0 hu1

/-- Theta-function additive identity for $X_3$. -/
theorem theorem_2_1_e {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    1 / X3 u + X3 u = (ramanujanPhi (-u ^ 34) * ramanujanF (u ^ 10) (u ^ 58)) /
      (u ^ 5 * ramanujanPsiAnalytic (u ^ 68) * ramanujanF (-u ^ 24) (-u ^ 44)) := by
  simpa using theorem_2_1_add 2 hu0 hu1

/-- Theta-function subtractive identity for $X_3$. -/
theorem theorem_2_1_f {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    1 / X3 u - X3 u = (ramanujanPhi (u ^ 34) * ramanujanF (-u ^ 10) (-u ^ 58)) /
      (u ^ 5 * ramanujanPsiAnalytic (u ^ 68) * ramanujanF (-u ^ 24) (-u ^ 44)) := by
  simpa using theorem_2_1_sub 2 hu0 hu1

/-- Theta-function additive identity for $X_4$. -/
theorem theorem_2_1_g {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    1 / X4 u + X4 u = (ramanujanPhi (-u ^ 34) * ramanujanF (u ^ 14) (u ^ 54)) /
      (u ^ 7 * ramanujanPsiAnalytic (u ^ 68) * ramanujanF (-u ^ 20) (-u ^ 48)) := by
  simpa using theorem_2_1_add 3 hu0 hu1

/-- Theta-function subtractive identity for $X_4$. -/
theorem theorem_2_1_h {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    1 / X4 u - X4 u = (ramanujanPhi (u ^ 34) * ramanujanF (-u ^ 14) (-u ^ 54)) /
      (u ^ 7 * ramanujanPsiAnalytic (u ^ 68) * ramanujanF (-u ^ 20) (-u ^ 48)) := by
  simpa using theorem_2_1_sub 3 hu0 hu1

/-- Theta-function additive identity for $X_5$. -/
theorem theorem_2_1_i {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    1 / X5 u + X5 u = (ramanujanPhi (-u ^ 34) * ramanujanF (u ^ 18) (u ^ 50)) /
      (u ^ 9 * ramanujanPsiAnalytic (u ^ 68) * ramanujanF (-u ^ 16) (-u ^ 52)) := by
  simpa using theorem_2_1_add 4 hu0 hu1

/-- Theta-function subtractive identity for $X_5$. -/
theorem theorem_2_1_j {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    1 / X5 u - X5 u = (ramanujanPhi (u ^ 34) * ramanujanF (-u ^ 18) (-u ^ 50)) /
      (u ^ 9 * ramanujanPsiAnalytic (u ^ 68) * ramanujanF (-u ^ 16) (-u ^ 52)) := by
  simpa using theorem_2_1_sub 4 hu0 hu1

/-- Theta-function additive identity for $X_6$. -/
theorem theorem_2_1_k {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    1 / X6 u + X6 u = (ramanujanPhi (-u ^ 34) * ramanujanF (u ^ 22) (u ^ 46)) /
      (u ^ 11 * ramanujanPsiAnalytic (u ^ 68) * ramanujanF (-u ^ 12) (-u ^ 56)) := by
  simpa using theorem_2_1_add 5 hu0 hu1

/-- Theta-function subtractive identity for $X_6$. -/
theorem theorem_2_1_l {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    1 / X6 u - X6 u = (ramanujanPhi (u ^ 34) * ramanujanF (-u ^ 22) (-u ^ 46)) /
      (u ^ 11 * ramanujanPsiAnalytic (u ^ 68) * ramanujanF (-u ^ 12) (-u ^ 56)) := by
  simpa using theorem_2_1_sub 5 hu0 hu1

/-- Theta-function additive identity for $X_7$. -/
theorem theorem_2_1_m {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    1 / X7 u + X7 u = (ramanujanPhi (-u ^ 34) * ramanujanF (u ^ 26) (u ^ 42)) /
      (u ^ 13 * ramanujanPsiAnalytic (u ^ 68) * ramanujanF (-u ^ 8) (-u ^ 60)) := by
  simpa using theorem_2_1_add 6 hu0 hu1

/-- Theta-function subtractive identity for $X_7$. -/
theorem theorem_2_1_n {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    1 / X7 u - X7 u = (ramanujanPhi (u ^ 34) * ramanujanF (-u ^ 26) (-u ^ 42)) /
      (u ^ 13 * ramanujanPsiAnalytic (u ^ 68) * ramanujanF (-u ^ 8) (-u ^ 60)) := by
  simpa using theorem_2_1_sub 6 hu0 hu1

/-- Theta-function additive identity for $X_8$. -/
theorem theorem_2_1_o {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    1 / X8 u + X8 u = (ramanujanPhi (-u ^ 34) * ramanujanF (u ^ 30) (u ^ 38)) /
      (u ^ 15 * ramanujanPsiAnalytic (u ^ 68) * ramanujanF (-u ^ 4) (-u ^ 64)) := by
  simpa using theorem_2_1_add 7 hu0 hu1

/-- Theta-function subtractive identity for $X_8$. -/
theorem theorem_2_1_p {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    1 / X8 u - X8 u = (ramanujanPhi (u ^ 34) * ramanujanF (-u ^ 30) (-u ^ 38)) /
      (u ^ 15 * ramanujanPsiAnalytic (u ^ 68) * ramanujanF (-u ^ 4) (-u ^ 64)) := by
  simpa using theorem_2_1_sub 7 hu0 hu1

/-! ### 6. Theorem 2.2: Theta-function identities for $Y_1, \dots, Y_8$ -/

private lemma theorem_2_2_both (i : Fin 8) {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    1 / YVal i q + YVal i q =
      (ramanujanPhi (-q ^ 17) *
          ramanujanF (q ^ (2 * (i.val + 1))) (q ^ (34 - 2 * (i.val + 1)))) /
        (q ^ (i.val + 1) * ramanujanPsiAnalytic (q ^ 34) *
          ramanujanF (-q ^ (15 - 2 * i.val)) (-q ^ (19 + 2 * i.val))) ∧
    1 / YVal i q - YVal i q =
      (ramanujanPhi (q ^ 17) *
          ramanujanF (-q ^ (2 * (i.val + 1))) (-q ^ (34 - 2 * (i.val + 1)))) /
        (q ^ (i.val + 1) * ramanujanPsiAnalytic (q ^ 34) *
          ramanujanF (-q ^ (15 - 2 * i.val)) (-q ^ (19 + 2 * i.val))) := by
  have hi : i.val < 8 := i.isLt
  set a : ℂ := q ^ (i.val + 1)
  set b : ℂ := -q ^ (16 - i.val)
  have ha : a ≠ 0 := pow_ne_zero _ hq0
  have hab_eq : a * b = -q ^ 17 := by simp only [a, b, mul_neg, ← pow_add]; congr 2; omega
  have hneg_ab : -a * b = q ^ 17 := by rw [neg_mul, hab_eq, neg_neg]
  have hab : ‖a * b‖ < 1 := by rw [hab_eq]; exact norm_neg_pow_lt_one_of_pos hq1 (by norm_num)
  have ha3b : a ^ 3 * b = -q ^ (19 + 2 * i.val) := by
    simp only [a, b, mul_neg, ← pow_mul, ← pow_add]; congr 2; omega
  have hb3 : b ^ 3 = -q ^ (3 * (16 - i.val)) := by
    simp only [b]
    rw [show (-q ^ (16 - i.val)) ^ 3 = -((q ^ (16 - i.val)) ^ 3) by ring, ← pow_mul]
    ring
  have hab3 : a * b ^ 3 = -q ^ (49 - 2 * i.val) := by
    rw [hb3]; simp only [a, mul_neg, ← pow_add]; congr 2; omega
  have hba : b / a = -q ^ (15 - 2 * i.val) := by
    simp only [a, b]
    rw [neg_div, div_eq_mul_inv, ← pow_sub₀ q hq0 (by omega : i.val + 1 ≤ 16 - i.val)]
    congr 2; omega
  have ha5b3 : a ^ 5 * b ^ 3 = -q ^ (53 + 2 * i.val) := by
    rw [hb3]; simp only [a, mul_neg, ← pow_mul, ← pow_add]; congr 2; omega
  have ha2 : a ^ 2 = q ^ (2 * (i.val + 1)) := by simp only [a, ← pow_mul, mul_comm]
  have hb2 : b ^ 2 = q ^ (34 - 2 * (i.val + 1)) := by
    simp only [b, neg_sq, ← pow_mul]; congr 1; omega
  have hab2 : a ^ 2 * b ^ 2 = q ^ 34 := by rw [ha2, hb2, ← pow_add]; congr 1; omega
  have hA : ramanujanF (a ^ 3 * b) (a * b ^ 3) ≠ 0 := by
    rw [ha3b, hab3]
    exact ramanujanF_ne_zero_of_norm_lt_one
      (norm_neg_pow_lt_one_of_pos hq1 (by omega)) (norm_neg_pow_lt_one_of_pos hq1 (by omega))
  have hB : ramanujanF (b / a) (a ^ 5 * b ^ 3) ≠ 0 := by
    rw [hba, ha5b3]
    exact ramanujanF_ne_zero_of_norm_lt_one
      (norm_neg_pow_lt_one_of_pos hq1 (by omega)) (norm_neg_pow_lt_one_of_pos hq1 (by omega))
  have hY : YVal i q =
      a * (ramanujanF (b / a) (a ^ 5 * b ^ 3) / ramanujanF (a ^ 3 * b) (a * b ^ 3)) := by
    rw [YVal_eq_ramanujanF i hq1, hba, ha5b3, ha3b, hab3]
  have hmain := inv_add_and_sub_of_ramanujanF hab ha hA hB
  rw [← hY, hab_eq, hneg_ab, hab2, ha2, hb2, hba, ha3b] at hmain
  exact hmain

/-- Uniform additive identity for $1 / Y_{i+1}(q) + Y_{i+1}(q)$ across all `i : Fin 8`. -/
theorem theorem_2_2_add (i : Fin 8) {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    1 / YVal i q + YVal i q =
      (ramanujanPhi (-q ^ 17) *
          ramanujanF (q ^ (2 * (i.val + 1))) (q ^ (34 - 2 * (i.val + 1)))) /
        (q ^ (i.val + 1) * ramanujanPsiAnalytic (q ^ 34) *
          ramanujanF (-q ^ (15 - 2 * i.val)) (-q ^ (19 + 2 * i.val))) :=
  (theorem_2_2_both i hq0 hq1).1

/-- Uniform subtractive identity for $1 / Y_{i+1}(q) - Y_{i+1}(q)$ across all `i : Fin 8`. -/
theorem theorem_2_2_sub (i : Fin 8) {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    1 / YVal i q - YVal i q =
      (ramanujanPhi (q ^ 17) *
          ramanujanF (-q ^ (2 * (i.val + 1))) (-q ^ (34 - 2 * (i.val + 1)))) /
        (q ^ (i.val + 1) * ramanujanPsiAnalytic (q ^ 34) *
          ramanujanF (-q ^ (15 - 2 * i.val)) (-q ^ (19 + 2 * i.val))) :=
  (theorem_2_2_both i hq0 hq1).2

/-- Theta-function additive identity for $Y_1$. -/
theorem theorem_2_2_a {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    1 / Y1 q + Y1 q = (ramanujanPhi (-q ^ 17) * ramanujanF (q ^ 2) (q ^ 32)) /
      (q * ramanujanPsiAnalytic (q ^ 34) * ramanujanF (-q ^ 15) (-q ^ 19)) := by
  simpa using theorem_2_2_add 0 hq0 hq1

/-- Theta-function subtractive identity for $Y_1$. -/
theorem theorem_2_2_b {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    1 / Y1 q - Y1 q = (ramanujanPhi (q ^ 17) * ramanujanF (-q ^ 2) (-q ^ 32)) /
      (q * ramanujanPsiAnalytic (q ^ 34) * ramanujanF (-q ^ 15) (-q ^ 19)) := by
  simpa using theorem_2_2_sub 0 hq0 hq1

/-- Theta-function additive identity for $Y_2$. -/
theorem theorem_2_2_c {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    1 / Y2 q + Y2 q = (ramanujanPhi (-q ^ 17) * ramanujanF (q ^ 4) (q ^ 30)) /
      (q ^ 2 * ramanujanPsiAnalytic (q ^ 34) * ramanujanF (-q ^ 13) (-q ^ 21)) := by
  simpa using theorem_2_2_add 1 hq0 hq1

/-- Theta-function subtractive identity for $Y_2$. -/
theorem theorem_2_2_d {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    1 / Y2 q - Y2 q = (ramanujanPhi (q ^ 17) * ramanujanF (-q ^ 4) (-q ^ 30)) /
      (q ^ 2 * ramanujanPsiAnalytic (q ^ 34) * ramanujanF (-q ^ 13) (-q ^ 21)) := by
  simpa using theorem_2_2_sub 1 hq0 hq1

/-- Theta-function additive identity for $Y_3$. -/
theorem theorem_2_2_e {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    1 / Y3 q + Y3 q = (ramanujanPhi (-q ^ 17) * ramanujanF (q ^ 6) (q ^ 28)) /
      (q ^ 3 * ramanujanPsiAnalytic (q ^ 34) * ramanujanF (-q ^ 11) (-q ^ 23)) := by
  simpa using theorem_2_2_add 2 hq0 hq1

/-- Theta-function subtractive identity for $Y_3$. -/
theorem theorem_2_2_f {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    1 / Y3 q - Y3 q = (ramanujanPhi (q ^ 17) * ramanujanF (-q ^ 6) (-q ^ 28)) /
      (q ^ 3 * ramanujanPsiAnalytic (q ^ 34) * ramanujanF (-q ^ 11) (-q ^ 23)) := by
  simpa using theorem_2_2_sub 2 hq0 hq1

/-- Theta-function additive identity for $Y_4$. -/
theorem theorem_2_2_g {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    1 / Y4 q + Y4 q = (ramanujanPhi (-q ^ 17) * ramanujanF (q ^ 8) (q ^ 26)) /
      (q ^ 4 * ramanujanPsiAnalytic (q ^ 34) * ramanujanF (-q ^ 9) (-q ^ 25)) := by
  simpa using theorem_2_2_add 3 hq0 hq1

/-- Theta-function subtractive identity for $Y_4$. -/
theorem theorem_2_2_h {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    1 / Y4 q - Y4 q = (ramanujanPhi (q ^ 17) * ramanujanF (-q ^ 8) (-q ^ 26)) /
      (q ^ 4 * ramanujanPsiAnalytic (q ^ 34) * ramanujanF (-q ^ 9) (-q ^ 25)) := by
  simpa using theorem_2_2_sub 3 hq0 hq1

/-- Theta-function additive identity for $Y_5$. -/
theorem theorem_2_2_i {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    1 / Y5 q + Y5 q = (ramanujanPhi (-q ^ 17) * ramanujanF (q ^ 10) (q ^ 24)) /
      (q ^ 5 * ramanujanPsiAnalytic (q ^ 34) * ramanujanF (-q ^ 7) (-q ^ 27)) := by
  simpa using theorem_2_2_add 4 hq0 hq1

/-- Theta-function subtractive identity for $Y_5$. -/
theorem theorem_2_2_j {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    1 / Y5 q - Y5 q = (ramanujanPhi (q ^ 17) * ramanujanF (-q ^ 10) (-q ^ 24)) /
      (q ^ 5 * ramanujanPsiAnalytic (q ^ 34) * ramanujanF (-q ^ 7) (-q ^ 27)) := by
  simpa using theorem_2_2_sub 4 hq0 hq1

/-- Theta-function additive identity for $Y_6$. -/
theorem theorem_2_2_k {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    1 / Y6 q + Y6 q = (ramanujanPhi (-q ^ 17) * ramanujanF (q ^ 12) (q ^ 22)) /
      (q ^ 6 * ramanujanPsiAnalytic (q ^ 34) * ramanujanF (-q ^ 5) (-q ^ 29)) := by
  simpa using theorem_2_2_add 5 hq0 hq1

/-- Theta-function subtractive identity for $Y_6$. -/
theorem theorem_2_2_l {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    1 / Y6 q - Y6 q = (ramanujanPhi (q ^ 17) * ramanujanF (-q ^ 12) (-q ^ 22)) /
      (q ^ 6 * ramanujanPsiAnalytic (q ^ 34) * ramanujanF (-q ^ 5) (-q ^ 29)) := by
  simpa using theorem_2_2_sub 5 hq0 hq1

/-- Theta-function additive identity for $Y_7$. -/
theorem theorem_2_2_m {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    1 / Y7 q + Y7 q = (ramanujanPhi (-q ^ 17) * ramanujanF (q ^ 14) (q ^ 20)) /
      (q ^ 7 * ramanujanPsiAnalytic (q ^ 34) * ramanujanF (-q ^ 3) (-q ^ 31)) := by
  simpa using theorem_2_2_add 6 hq0 hq1

/-- Theta-function subtractive identity for $Y_7$. -/
theorem theorem_2_2_n {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    1 / Y7 q - Y7 q = (ramanujanPhi (q ^ 17) * ramanujanF (-q ^ 14) (-q ^ 20)) /
      (q ^ 7 * ramanujanPsiAnalytic (q ^ 34) * ramanujanF (-q ^ 3) (-q ^ 31)) := by
  simpa using theorem_2_2_sub 6 hq0 hq1

/-- Theta-function additive identity for $Y_8$. -/
theorem theorem_2_2_o {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    1 / Y8 q + Y8 q = (ramanujanPhi (-q ^ 17) * ramanujanF (q ^ 16) (q ^ 18)) /
      (q ^ 8 * ramanujanPsiAnalytic (q ^ 34) * ramanujanF (-q) (-q ^ 33)) := by
  simpa using theorem_2_2_add 7 hq0 hq1

/-- Theta-function subtractive identity for $Y_8$. -/
theorem theorem_2_2_p {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    1 / Y8 q - Y8 q = (ramanujanPhi (q ^ 17) * ramanujanF (-q ^ 16) (-q ^ 18)) /
      (q ^ 8 * ramanujanPsiAnalytic (q ^ 34) * ramanujanF (-q) (-q ^ 33)) := by
  simpa using theorem_2_2_sub 7 hq0 hq1

/-! ### 7. Theorem 2.3: Exact product formulas, real disproof, and non-vacuity witness -/

private lemma qPochhammerInf_ofReal (a q : ℝ) (hq : |q| < 1) :
    qPochhammerInf (a : ℂ) (q : ℂ) = Complex.ofReal (qPochhammerInf a q) := by
  have hqR : ‖q‖ < 1 := by simpa [Real.norm_eq_abs] using hq
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hq
  have hR : Tendsto (fun m ↦ Complex.ofReal (qPochhammer a q m)) atTop
      (nhds (Complex.ofReal (qPochhammerInf a q))) :=
    (Complex.continuous_ofReal.tendsto _).comp (tendsto_qPochhammer hqR a)
  have hC : Tendsto (fun m ↦ Complex.ofReal (qPochhammer a q m)) atTop
      (nhds (qPochhammerInf (a : ℂ) (q : ℂ))) := by
    refine (tendsto_qPochhammer hqC (a : ℂ)).congr fun m ↦ ?_
    exact (map_qPochhammer Complex.ofRealHom a q m).symm
  exact tendsto_nhds_unique hC hR

private lemma qPochhammer_le_one_of_nonneg {a q : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : ∀ m : ℕ, qPochhammer a q m ≤ 1
  | 0 => by rw [qPochhammer_zero]
  | m + 1 => by
    rw [qPochhammer_succ]
    have hm_pos : 0 < qPochhammer a q m := qPochhammer_pos ha1 hq0 hq1 m
    have hm_le : qPochhammer a q m ≤ 1 := qPochhammer_le_one_of_nonneg ha0 ha1 hq0 hq1 m
    have hfac : 1 - a * q ^ m ≤ 1 := by nlinarith [pow_nonneg hq0 m]
    nlinarith

private lemma one_le_qPochhammer_neg {a q : ℝ} (ha0 : 0 ≤ a) (hq0 : 0 ≤ q) :
    ∀ m : ℕ, 1 ≤ qPochhammer (-a) q m
  | 0 => by rw [qPochhammer_zero]
  | m + 1 => by
    rw [qPochhammer_succ]
    have hm : 1 ≤ qPochhammer (-a) q m := one_le_qPochhammer_neg ha0 hq0 m
    have hfac : 1 ≤ 1 - (-a) * q ^ m := by nlinarith [pow_nonneg hq0 m]
    nlinarith

private lemma qPochhammerInf_pos_lt_one {a q : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1) : 0 < qPochhammerInf a q ∧ qPochhammerInf a q < 1 := by
  have hqnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  have hanorm : ‖a‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos ha0]; exact ha1
  have htend := tendsto_qPochhammer hqnorm a
  have hnonneg : 0 ≤ qPochhammerInf a q :=
    ge_of_tendsto' htend fun m ↦ (qPochhammer_pos ha1 hq0 hq1.le m).le
  have hpos : 0 < qPochhammerInf a q :=
    lt_of_le_of_ne hnonneg (qPochhammerInf_ne_zero_of_norm_lt_one hqnorm hanorm).symm
  have hle : qPochhammerInf a q ≤ 1 - a := by
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [qPochhammer_succ_left]
    have hkle : qPochhammer (a * q) q k ≤ 1 :=
      qPochhammer_le_one_of_nonneg (mul_nonneg ha0.le hq0) (by nlinarith) hq0 hq1.le k
    nlinarith
  exact ⟨hpos, by linarith⟩

private lemma one_lt_qPochhammerInf_neg {a q : ℝ} (ha0 : 0 < a) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    1 < qPochhammerInf (-a) q := by
  have hqnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  have hge : 1 + a ≤ qPochhammerInf (-a) q := by
    refine ge_of_tendsto (tendsto_qPochhammer hqnorm (-a)) ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [qPochhammer_succ_left, show -a * q = -(a * q) by ring]
    have hkge : 1 ≤ qPochhammer (-(a * q)) q k :=
      one_le_qPochhammer_neg (mul_nonneg ha0.le hq0) hq0 k
    nlinarith
  linarith

private lemma XPowFour_mul_neg_of_XStar (i : Fin 8) (k : ℕ) {q c : ℂ}
    (hstar : XStar i q * XStar i (-q) = XStar i (q ^ 2) * c) :
    XPowFour i q ^ k * XPowFour i (-q) ^ k =
      (-1 : ℂ) ^ k * XPowFour i (q ^ 2) ^ k * c ^ (4 * k) := by
  have hqodd : q ^ (2 * i.val + 1) * (-q) ^ (2 * i.val + 1) =
      (-1 : ℂ) * (q ^ 2) ^ (2 * i.val + 1) := by
    rw [Odd.neg_pow ⟨i.val, rfl⟩, ← pow_mul, mul_comm 2 (2 * i.val + 1), pow_mul, pow_two]
    ring
  have hpow4 : XPowFour i q * XPowFour i (-q) = (-1 : ℂ) * XPowFour i (q ^ 2) * c ^ 4 := by
    rw [XPowFour_def, XPowFour_def, XPowFour_def]
    calc (q ^ (2 * i.val + 1) * XStar i q ^ 4) * ((-q) ^ (2 * i.val + 1) * XStar i (-q) ^ 4)
        = (q ^ (2 * i.val + 1) * (-q) ^ (2 * i.val + 1)) * (XStar i q * XStar i (-q)) ^ 4 := by ring
      _ = ((-1 : ℂ) * (q ^ 2) ^ (2 * i.val + 1)) * (XStar i (q ^ 2) * c) ^ 4 := by rw [hqodd, hstar]
      _ = (-1 : ℂ) * ((q ^ 2) ^ (2 * i.val + 1) * XStar i (q ^ 2) ^ 4) * c ^ 4 := by ring
  calc XPowFour i q ^ k * XPowFour i (-q) ^ k
      = (XPowFour i q * XPowFour i (-q)) ^ k := (mul_pow _ _ k).symm
    _ = ((-1 : ℂ) * XPowFour i (q ^ 2) * c ^ 4) ^ k := by rw [hpow4]
    _ = (-1 : ℂ) ^ k * XPowFour i (q ^ 2) ^ k * c ^ (4 * k) := by rw [mul_pow, mul_pow, ← pow_mul]

/-- Exact product formula for $X_{i+1}^{4k}(q) X_{i+1}^{4k}(-q)$ when `Even i.val`
($X_1, X_3, X_5, X_7$), exposing the non-trivial correction factor missed in Theorem 2.3. -/
theorem theorem_2_3_actual_product_even_idx (i : Fin 8) (he : Even i.val) (k : ℕ) {q : ℂ}
    (hq : ‖q‖ < 1) :
    XPowFour i q ^ k * XPowFour i (-q) ^ k =
      (-1 : ℂ) ^ k * XPowFour i (q ^ 2) ^ k *
        ((qPochhammerInf (q ^ (8 - i.val)) (q ^ 34) *
            qPochhammerInf (q ^ (26 + i.val)) (q ^ 34)) /
          (qPochhammerInf (-q ^ (8 - i.val)) (q ^ 34) *
            qPochhammerInf (-q ^ (26 + i.val)) (q ^ 34))) ^ (4 * k) := by
  have hi : i.val < 8 := i.isLt
  have hq34 : ‖q ^ 34‖ < 1 := norm_pow_lt_one_of_pos hq (by norm_num)
  have he8 : Even (8 - i.val) := by obtain ⟨m, hm⟩ := he; exact ⟨4 - m, by omega⟩
  have he26 : Even (26 + i.val) := by obtain ⟨m, hm⟩ := he; exact ⟨13 + m, by omega⟩
  have ho9 : Odd (9 + i.val) := by obtain ⟨m, hm⟩ := he; exact ⟨4 + m, by omega⟩
  have ho25 : Odd (25 - i.val) := by obtain ⟨m, hm⟩ := he; exact ⟨12 - m, by omega⟩
  have hne_neg8 : qPochhammerInf (-q ^ (8 - i.val)) (q ^ 34) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq34 (norm_neg_pow_lt_one_of_pos hq (by omega))
  have hne_neg26 : qPochhammerInf (-q ^ (26 + i.val)) (q ^ 34) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq34 (norm_neg_pow_lt_one_of_pos hq (by omega))
  refine XPowFour_mul_neg_of_XStar i k ?_
  rw [XStar_def, XStar_def, XStar_def, Even.neg_pow (by decide : Even 34) q,
    he8.neg_pow, he26.neg_pow, ho9.neg_pow, ho25.neg_pow,
    qPochhammerInf_sq_pow hq (8 - i.val) 34 (by norm_num),
    qPochhammerInf_sq_pow hq (26 + i.val) 34 (by norm_num),
    qPochhammerInf_sq_pow hq (9 + i.val) 34 (by norm_num),
    qPochhammerInf_sq_pow hq (25 - i.val) 34 (by norm_num)]
  field_simp [hne_neg8, hne_neg26]

/-- Exact product formula for $X_{i+1}^{4k}(q) X_{i+1}^{4k}(-q)$ when `Odd i.val`
($X_2, X_4, X_6, X_8$), exposing the non-trivial correction factor missed in Theorem 2.3. -/
theorem theorem_2_3_actual_product_odd_idx (i : Fin 8) (ho : Odd i.val) (k : ℕ) {q : ℂ}
    (hq : ‖q‖ < 1) :
    XPowFour i q ^ k * XPowFour i (-q) ^ k =
      (-1 : ℂ) ^ k * XPowFour i (q ^ 2) ^ k *
        ((qPochhammerInf (-q ^ (9 + i.val)) (q ^ 34) *
            qPochhammerInf (-q ^ (25 - i.val)) (q ^ 34)) /
          (qPochhammerInf (q ^ (9 + i.val)) (q ^ 34) *
            qPochhammerInf (q ^ (25 - i.val)) (q ^ 34))) ^ (4 * k) := by
  have hi : i.val < 8 := i.isLt
  have hq34 : ‖q ^ 34‖ < 1 := norm_pow_lt_one_of_pos hq (by norm_num)
  have ho8 : Odd (8 - i.val) := by obtain ⟨m, hm⟩ := ho; exact ⟨3 - m, by omega⟩
  have ho26 : Odd (26 + i.val) := by obtain ⟨m, hm⟩ := ho; exact ⟨13 + m, by omega⟩
  have he9 : Even (9 + i.val) := by obtain ⟨m, hm⟩ := ho; exact ⟨5 + m, by omega⟩
  have he25 : Even (25 - i.val) := by obtain ⟨m, hm⟩ := ho; exact ⟨12 - m, by omega⟩
  have hne_neg9 : qPochhammerInf (-q ^ (9 + i.val)) (q ^ 34) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq34 (norm_neg_pow_lt_one_of_pos hq (by omega))
  have hne_neg25 : qPochhammerInf (-q ^ (25 - i.val)) (q ^ 34) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq34 (norm_neg_pow_lt_one_of_pos hq (by omega))
  have hne_pos9 : qPochhammerInf (q ^ (9 + i.val)) (q ^ 34) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq34 (norm_pow_lt_one_of_pos hq (by omega))
  have hne_pos25 : qPochhammerInf (q ^ (25 - i.val)) (q ^ 34) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq34 (norm_pow_lt_one_of_pos hq (by omega))
  refine XPowFour_mul_neg_of_XStar i k ?_
  rw [XStar_def, XStar_def, XStar_def, Even.neg_pow (by decide : Even 34) q,
    ho8.neg_pow, ho26.neg_pow, he9.neg_pow, he25.neg_pow,
    qPochhammerInf_sq_pow hq (8 - i.val) 34 (by norm_num),
    qPochhammerInf_sq_pow hq (26 + i.val) 34 (by norm_num),
    qPochhammerInf_sq_pow hq (9 + i.val) 34 (by norm_num),
    qPochhammerInf_sq_pow hq (25 - i.val) 34 (by norm_num)]
  field_simp [hne_neg9, hne_neg25, hne_pos9, hne_pos25]

private lemma real_ratio_pow_ne_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {a b k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    ((qPochhammerInf ((r : ℂ) ^ a) ((r : ℂ) ^ 34) *
        qPochhammerInf ((r : ℂ) ^ b) ((r : ℂ) ^ 34)) /
      (qPochhammerInf (-(r : ℂ) ^ a) ((r : ℂ) ^ 34) *
        qPochhammerInf (-(r : ℂ) ^ b) ((r : ℂ) ^ 34))) ^ (4 * k) ≠ 1 ∧
    ((qPochhammerInf (-(r : ℂ) ^ a) ((r : ℂ) ^ 34) *
        qPochhammerInf (-(r : ℂ) ^ b) ((r : ℂ) ^ 34)) /
      (qPochhammerInf ((r : ℂ) ^ a) ((r : ℂ) ^ 34) *
        qPochhammerInf ((r : ℂ) ^ b) ((r : ℂ) ^ 34))) ^ (4 * k) ≠ 1 := by
  have hr34_0 : 0 ≤ r ^ 34 := pow_nonneg hr0.le 34
  have hr34_1 : r ^ 34 < 1 := pow_lt_one₀ hr0.le hr1 (by norm_num)
  have hr34_abs : |r ^ 34| < 1 := by rwa [abs_of_nonneg hr34_0]
  have h1 := qPochhammerInf_pos_lt_one (pow_pos hr0 a) (pow_lt_one₀ hr0.le hr1 ha.ne') hr34_0 hr34_1
  have h2 := qPochhammerInf_pos_lt_one (pow_pos hr0 b) (pow_lt_one₀ hr0.le hr1 hb.ne') hr34_0 hr34_1
  have h3 := one_lt_qPochhammerInf_neg (pow_pos hr0 a) hr34_0 hr34_1
  have h4 := one_lt_qPochhammerInf_neg (pow_pos hr0 b) hr34_0 hr34_1
  have hpos_prod : 0 < qPochhammerInf (r ^ a) (r ^ 34) * qPochhammerInf (r ^ b) (r ^ 34) :=
    mul_pos h1.1 h2.1
  have hlt_prod : qPochhammerInf (r ^ a) (r ^ 34) * qPochhammerInf (r ^ b) (r ^ 34) < 1 := by
    nlinarith
  have hgt_prod : 1 < qPochhammerInf (-r ^ a) (r ^ 34) * qPochhammerInf (-r ^ b) (r ^ 34) := by
    nlinarith
  have hc_pos (n : ℕ) : qPochhammerInf ((r : ℂ) ^ n) ((r : ℂ) ^ 34) =
      Complex.ofReal (qPochhammerInf (r ^ n) (r ^ 34)) := by
    have h := qPochhammerInf_ofReal (r ^ n) (r ^ 34) hr34_abs
    push_cast at h; exact h
  have hc_neg (n : ℕ) : qPochhammerInf (-(r : ℂ) ^ n) ((r : ℂ) ^ 34) =
      Complex.ofReal (qPochhammerInf (-r ^ n) (r ^ 34)) := by
    have h := qPochhammerInf_ofReal (-r ^ n) (r ^ 34) hr34_abs
    push_cast at h; exact h
  rw [hc_pos a, hc_pos b, hc_neg a, hc_neg b]
  refine ⟨?_, ?_⟩
  · intro heq
    have hR : ((qPochhammerInf (r ^ a) (r ^ 34) * qPochhammerInf (r ^ b) (r ^ 34)) /
        (qPochhammerInf (-r ^ a) (r ^ 34) * qPochhammerInf (-r ^ b) (r ^ 34))) ^ (4 * k) = 1 :=
      Complex.ofReal_injective (by push_cast; exact heq)
    have hrat_lt : (qPochhammerInf (r ^ a) (r ^ 34) * qPochhammerInf (r ^ b) (r ^ 34)) /
        (qPochhammerInf (-r ^ a) (r ^ 34) * qPochhammerInf (-r ^ b) (r ^ 34)) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    have hlt := pow_lt_one₀ (div_nonneg hpos_prod.le (by linarith)) hrat_lt (by omega : 4 * k ≠ 0)
    linarith
  · intro heq
    have hR : ((qPochhammerInf (-r ^ a) (r ^ 34) * qPochhammerInf (-r ^ b) (r ^ 34)) /
        (qPochhammerInf (r ^ a) (r ^ 34) * qPochhammerInf (r ^ b) (r ^ 34))) ^ (4 * k) = 1 :=
      Complex.ofReal_injective (by push_cast; exact heq)
    have hrat_gt : 1 < (qPochhammerInf (-r ^ a) (r ^ 34) * qPochhammerInf (-r ^ b) (r ^ 34)) /
        (qPochhammerInf (r ^ a) (r ^ 34) * qPochhammerInf (r ^ b) (r ^ 34)) := by
      rw [one_lt_div hpos_prod]; linarith
    have hgt := one_lt_pow₀ hrat_gt (by omega : 4 * k ≠ 0)
    linarith

/-- Disproof of Theorem 2.3 on all real $r \in (0, 1)$, all `i : Fin 8`, and all `0 < k`. -/
theorem theorem_2_3_disproof_real (i : Fin 8) {k : ℕ} (hk : 0 < k) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    XPowFour i (r : ℂ) ^ k * XPowFour i (-(r : ℂ)) ^ k ≠
      (-1 : ℂ) ^ k * XPowFour i ((r : ℂ) ^ 2) ^ k := by
  have hi : i.val < 8 := i.isLt
  have hrc : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
  have hr2c : ‖(r : ℂ) ^ 2‖ < 1 := norm_pow_lt_one_of_pos hrc (by norm_num)
  have hbase_ne : (-1 : ℂ) ^ k * XPowFour i ((r : ℂ) ^ 2) ^ k ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero k (by norm_num)) (pow_ne_zero k ?_)
    rw [XPowFour_def]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr0.ne')))
      (pow_ne_zero 4 (XStar_ne_zero i hr2c))
  rcases Nat.even_or_odd i.val with he | ho
  · rw [theorem_2_3_actual_product_even_idx i he k hrc]
    intro heq
    have hrat_one := mul_left_cancel₀ hbase_ne (heq.trans (mul_one _).symm)
    exact (real_ratio_pow_ne_one hr0 hr1 (by omega : 0 < 8 - i.val)
      (by omega : 0 < 26 + i.val) hk).1 hrat_one
  · rw [theorem_2_3_actual_product_odd_idx i ho k hrc]
    intro heq
    have hrat_one := mul_left_cancel₀ hbase_ne (heq.trans (mul_one _).symm)
    exact (real_ratio_pow_ne_one hr0 hr1 (by omega : 0 < 9 + i.val)
      (by omega : 0 < 25 - i.val) hk).2 hrat_one

/-- Public refutation of the literal universally quantified claim of Theorem 2.3 under all
standing hypotheses. -/
theorem theorem_2_3_disproof :
    ¬ (∀ (i : Fin 8) (k : ℕ) (q : ℂ), 0 < ‖q‖ → ‖q‖ < 1 →
        XPowFour i q ^ k * XPowFour i (-q) ^ k = (-1 : ℂ) ^ k * XPowFour i (q ^ 2) ^ k) := by
  intro hall
  have hnorm : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have h0 : 0 < ‖((1 / 2 : ℝ) : ℂ)‖ := by rw [hnorm]; norm_num
  have h1 : ‖((1 / 2 : ℝ) : ℂ)‖ < 1 := by rw [hnorm]; norm_num
  exact theorem_2_3_disproof_real 0 (by norm_num : 0 < 1) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (hall 0 1 ((1 / 2 : ℝ) : ℂ) h0 h1)

/-- Public non-vacuity witness showing that the standing hypotheses of Theorem 2.3 are jointly
inhabited on a non-degenerate complex parameter $q = 1/2$ where both sides are nonzero and
distinct. -/
theorem theorem_2_3_standing_hypotheses_nonempty :
    ∃ (i : Fin 8) (k : ℕ) (q : ℂ), 0 < k ∧ 0 < ‖q‖ ∧ ‖q‖ < 1 ∧
      XPowFour i q ^ k ≠ 0 ∧ XPowFour i (q ^ 2) ^ k ≠ 0 ∧
      XPowFour i q ^ k * XPowFour i (-q) ^ k ≠ (-1 : ℂ) ^ k * XPowFour i (q ^ 2) ^ k := by
  refine ⟨0, 1, ((1 / 2 : ℝ) : ℂ), by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
  · have hq : ‖((1 / 2 : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
    rw [pow_one, XPowFour_def]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero 4 (XStar_ne_zero 0 hq))
  · have hq : ‖((1 / 2 : ℝ) : ℂ) ^ 2‖ < 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
    rw [pow_one, XPowFour_def]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 (by norm_num)))
      (pow_ne_zero 4 (XStar_ne_zero 0 hq))
  · exact theorem_2_3_disproof_real 0 (by norm_num : 0 < 1) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)

/-! ### 8. Theorem 2.4: Sharp repair, confirmation on odd indices, and counterexample -/

/-- Sharp repaired version of Theorem 2.4 valid for all `i : Fin 8`, all `n : ℕ`, and all
`q : ℂ` with `‖q‖ < 1`. -/
theorem theorem_2_4_repaired (i : Fin 8) (n : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    YVal i q ^ n * YVal i (-q) ^ n = (-1 : ℂ) ^ ((i.val + 1) * n) * YVal i (q ^ 2) ^ n := by
  have hi : i.val < 8 := i.isLt
  have ho15 : Odd (15 - 2 * i.val) := ⟨7 - i.val, by omega⟩
  have ho53 : Odd (53 + 2 * i.val) := ⟨26 + i.val, by omega⟩
  have ho19 : Odd (19 + 2 * i.val) := ⟨9 + i.val, by omega⟩
  have ho49 : Odd (49 - 2 * i.val) := ⟨24 - i.val, by omega⟩
  have hstar : YStar i q * YStar i (-q) = YStar i (q ^ 2) := by
    rw [YStar_def, YStar_def, YStar_def, Even.neg_pow (by decide : Even 68) q,
      ho15.neg_pow, ho53.neg_pow, ho19.neg_pow, ho49.neg_pow,
      qPochhammerInf_sq_pow hq (15 - 2 * i.val) 68 (by norm_num),
      qPochhammerInf_sq_pow hq (53 + 2 * i.val) 68 (by norm_num),
      qPochhammerInf_sq_pow hq (19 + 2 * i.val) 68 (by norm_num),
      qPochhammerInf_sq_pow hq (49 - 2 * i.val) 68 (by norm_num)]
    ring
  have hbase : YVal i q * YVal i (-q) = (-1 : ℂ) ^ (i.val + 1) * YVal i (q ^ 2) := by
    rw [YVal_def, YVal_def, YVal_def]
    have hqpow : q ^ (i.val + 1) * (-q) ^ (i.val + 1) =
        (-1 : ℂ) ^ (i.val + 1) * (q ^ 2) ^ (i.val + 1) := by
      rw [neg_eq_neg_one_mul q, mul_pow, ← pow_mul, mul_comm 2 (i.val + 1), pow_mul, pow_two]
      ring
    calc (q ^ (i.val + 1) * YStar i q) * ((-q) ^ (i.val + 1) * YStar i (-q))
        = (q ^ (i.val + 1) * (-q) ^ (i.val + 1)) * (YStar i q * YStar i (-q)) := by ring
      _ = ((-1 : ℂ) ^ (i.val + 1) * (q ^ 2) ^ (i.val + 1)) * YStar i (q ^ 2) := by
            rw [hqpow, hstar]
      _ = (-1 : ℂ) ^ (i.val + 1) * ((q ^ 2) ^ (i.val + 1) * YStar i (q ^ 2)) := by ring
  calc YVal i q ^ n * YVal i (-q) ^ n
      = (YVal i q * YVal i (-q)) ^ n := (mul_pow _ _ n).symm
    _ = ((-1 : ℂ) ^ (i.val + 1) * YVal i (q ^ 2)) ^ n := by rw [hbase]
    _ = (-1 : ℂ) ^ ((i.val + 1) * n) * YVal i (q ^ 2) ^ n := by rw [mul_pow, ← pow_mul]

/-- Confirmation that the literal formula of Theorem 2.4 holds for odd-indexed $Y_1, Y_3, Y_5, Y_7$
(where `Even i.val`). -/
theorem theorem_2_4_odd_indices (i : Fin 8) (he : Even i.val) (n : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    YVal i q ^ n * YVal i (-q) ^ n = (-1 : ℂ) ^ n * YVal i (q ^ 2) ^ n := by
  rw [theorem_2_4_repaired i n hq, pow_mul, he.add_one.neg_one_pow]

/-- Counterexample showing that the literal formula of Theorem 2.4 fails for every even-indexed
$Y_2, Y_4, Y_6, Y_8$ (`Odd i.val`), every odd `n`, and every `q` in the punctured unit disk. -/
theorem theorem_2_4_counterexample (i : Fin 8) (ho : Odd i.val) {n : ℕ} (hn : Odd n)
    {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    YVal i q ^ n * YVal i (-q) ^ n ≠ (-1 : ℂ) ^ n * YVal i (q ^ 2) ^ n := by
  rw [theorem_2_4_repaired i n hq1, pow_mul, ho.add_one.neg_one_pow, one_pow, one_mul,
    hn.neg_one_pow]
  have hYne : YVal i (q ^ 2) ^ n ≠ 0 :=
    pow_ne_zero n (YVal_ne_zero i (pow_ne_zero 2 (norm_pos_iff.mp hq0))
      (norm_pow_lt_one_of_pos hq1 (by norm_num)))
  intro heq
  have hzero : (2 : ℂ) * YVal i (q ^ 2) ^ n = 0 := by linear_combination heq
  exact hYne ((mul_eq_zero.mp hzero).resolve_left (by norm_num))

/-- Public refutation of the literal universally quantified claim of Theorem 2.4. -/
theorem theorem_2_4_literal_false :
    ¬ (∀ (i : Fin 8) (n : ℕ) (q : ℂ), 0 < ‖q‖ → ‖q‖ < 1 →
        YVal i q ^ n * YVal i (-q) ^ n = (-1 : ℂ) ^ n * YVal i (q ^ 2) ^ n) := by
  intro hall
  have hnorm : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have h0 : 0 < ‖((1 / 2 : ℝ) : ℂ)‖ := by rw [hnorm]; norm_num
  have h1 : ‖((1 / 2 : ℝ) : ℂ)‖ < 1 := by rw [hnorm]; norm_num
  exact theorem_2_4_counterexample 1 (by decide) (by decide) h0 h1
    (hall 1 1 ((1 / 2 : ℝ) : ℂ) h0 h1)

end Papers.arxiv_2605_28841
