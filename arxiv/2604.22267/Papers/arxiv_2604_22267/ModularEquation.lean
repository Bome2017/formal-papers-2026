module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shruthi C. Bhat, B. R. Srivatsa Kumar, "On
   a new modular equation of degree five and Eisenstein series identities of associated levels",
   arXiv:2604.22267, https://arxiv.org/abs/2604.22267. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22267.LevelTenTheta
public import Papers.arxiv_2604_22267.JacobiInversion

/-!
# Legendre's Degree-3 Modular Equation and Theorem 4.1 of Degree 5

This module formalizes Legendre's modular equation of degree 3 (Section 1, L133–137), the new
degree-5 modular equation of Theorem 4.1 (Section 4, L360–384) of *On a new modular equation of
degree five and Eisenstein series identities of associated levels* (`arXiv:2604.22267`), a joint
intended-domain witness, and genuine-carrier counterexamples for all compiled errata in Lemma 2.2
and Theorem 4.1.

## Source correspondence

* Section 1 (L133–137): `phiReal_mul_phiReal_cube_sub_neg`, `legendre_modular_eq_deg3`.
* Section 4 (L362–384): `gamma1_sq_add_gamma2_sq_sub_two_mul_phi_ratio`, `deg5_theta_equation`,
  `modular_eq_deg5`, `modular_eq_deg5_witness`.
* Section 2 & Section 4 errata counterexamples: `erratum_lemma22_i_false`,
  `erratum_lemma22_ii_false`, `erratum_lemma22_iii_false`, `erratum_lemma22_iv_false`,
  `erratum_thm41_printed_false`.

## Formalization Notes

* In Lemma 2.2, `\eqref{2.1}` and `\eqref{2.2}` omit `x * y = q ^ 10` (and nonvanishing);
  `\eqref{2.3}` has `-` instead of `+` on the LHS; and `\eqref{2.4}` omits `x * y = z * w` (and
  nonvanishing). Counterexamples under all remaining hypotheses are proved in
  `erratum_lemma22_i_false` through `erratum_lemma22_iv_false`.
* In Theorem 4.1, the printed degree-5 equation contains `- 8 (1 - α)^{1/2} (1 - β)^{1/2}` on the
  LHS (instead of `- 8 (1 - β)`) and `- 2 m^2 α^{1/2} β^{1/2}` on the RHS (instead of
  `- 2 m α^{1/2} β^{1/2}`). The true identity is proved in `modular_eq_deg5`, and the falsity of
  the printed equation for every `HasModularDegree 5 α β` (witnessed at `q = 1 / 2`) is proved in
  `erratum_thm41_printed_false`.
-/

public section

namespace Papers.arxiv_2604_22267

open scoped Real

/-! ### Legendre's degree-3 modular equation -/

private lemma abs_pow_lt_one' {q : ℝ} (hq : |q| < 1) {n : ℕ} (hn : n ≠ 0) : |q ^ n| < 1 := by
  rw [abs_pow]
  exact pow_lt_one₀ (abs_nonneg q) hq hn

private lemma zero_le_mul_succ_int (k : ℤ) : 0 ≤ k * (k + 1) := by
  rcases le_or_gt 0 k with h | h
  · positivity
  · have : k + 1 ≤ 0 := by omega
    exact mul_nonneg_of_nonpos_of_nonpos h.le this

private lemma zero_le_mul_pred_int (k : ℤ) : 0 ≤ k * (k - 1) := by
  rcases le_or_gt 1 k with h | h
  · have : 0 ≤ k - 1 := by omega
    positivity
  · have h0 : k ≤ 0 := by omega
    have h1 : k - 1 ≤ 0 := by omega
    exact mul_nonneg_of_nonpos_of_nonpos h0 h1

private lemma tsum_int_eq_tsum_nat_add_tsum_neg_real {f : ℤ → ℝ} (hf : Summable f) :
    (∑' n : ℤ, f n) = (∑' k : ℕ, f k) + ∑' k : ℕ, f (-(k : ℤ) - 1) := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim (fun k ↦ (k : ℤ)) (fun k ↦ -(k : ℤ) - 1)
      invFun := fun n ↦ if 0 ≤ n then Sum.inl n.toNat else Sum.inr ((-n - 1).toNat)
      left_inv := fun x ↦ by
        rcases x with k | k
        · simp
        · simp; omega
      right_inv := fun n ↦ by
        dsimp only
        split_ifs with hn
        · simp only [Sum.elim_inl]; omega
        · simp only [Sum.elim_inr]; omega }
  rw [← e.tsum_eq, Summable.tsum_sum]
  · refine congrArg₂ (· + ·) (tsum_congr fun _ ↦ rfl) (tsum_congr fun _ ↦ rfl)
  · exact hf.comp_injective fun k₁ k₂ h ↦ by simp at h; omega
  · exact hf.comp_injective fun k₁ k₂ h ↦ by simp at h; omega

private lemma tsum_split_pred_real {α : Type*} (p : α → Prop) {f : α → ℝ} (hf : Summable f) :
    (∑' x : α, f x) =
      (∑' x : {x : α // p x}, f x.1) + ∑' x : {x : α // ¬ p x}, f x.1 := by
  classical
  have h1 : Summable fun x : {x : α // p x} ↦ f (Equiv.sumCompl p (Sum.inl x)) :=
    hf.comp_injective ((Equiv.sumCompl p).injective.comp Sum.inl_injective)
  have h2 : Summable fun x : {x : α // ¬ p x} ↦ f (Equiv.sumCompl p (Sum.inr x)) :=
    hf.comp_injective ((Equiv.sumCompl p).injective.comp Sum.inr_injective)
  rw [← (Equiv.sumCompl p).tsum_eq, Summable.tsum_sum h1 h2]
  simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]

private lemma summable_norm_phiReal_tsum {q : ℝ} (hq : |q| < 1) :
    Summable fun n : ℤ ↦ ‖q ^ n.natAbs ^ 2‖ := by
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hq
  have hq2C : ‖(q : ℂ) * (q : ℂ)‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg (q : ℂ)]
  refine (summable_norm_ramanujanF hq2C).congr fun n ↦ ?_
  by_cases hq0 : q = 0
  · subst hq0
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hpos : n.natAbs ^ 2 ≠ 0 := pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hn)
      have hor : n * (n + 1) / 2 ≠ 0 ∨ n * (n - 1) / 2 ≠ 0 := by
        rcases lt_or_gt_of_ne hn with h | h
        · right; have h2 : 2 ≤ n * (n - 1) := by nlinarith
          omega
        · left; have h2 : 2 ≤ n * (n + 1) := by nlinarith
          omega
      rcases hor with h | h <;> simp [zero_zpow _ h, zero_pow hpos]
  · have hq0C : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0
    have htri : n * (n + 1) / 2 + n * (n - 1) / 2 = n ^ 2 := by
      obtain ⟨m, hm⟩ := (Int.even_mul_pred_self n).two_dvd
      have h1 : n * (n - 1) / 2 = m := by omega
      have h2 : n * (n + 1) = 2 * (m + n) := by linear_combination hm
      have h3 : n * (n + 1) / 2 = m + n := by
        rw [h2, Int.mul_ediv_cancel_left _ (by norm_num)]
      rw [h1, h3]; linear_combination -hm
    rw [← zpow_add₀ hq0C, htri, ← Int.natAbs_sq n, ← Nat.cast_pow, zpow_natCast,
      ← Complex.ofReal_pow, Complex.norm_real]

private lemma phiReal_eq_tsum_int {q : ℝ} (hq : |q| < 1) :
    phiReal q = ∑' n : ℤ, q ^ n.natAbs ^ 2 := by
  apply Complex.ofReal_inj.mp
  rw [ofReal_phiReal hq, phi_eq_tsum, Complex.ofReal_tsum]
  simp

private lemma neg_pred_tri_div_two (n : ℕ) :
    (-(n : ℤ) - 1) * (-(n : ℤ) - 1 + 1) / 2 = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
  rw [show (-(n : ℤ) - 1) * (-(n : ℤ) - 1 + 1) = ((n * (n + 1) : ℕ) : ℤ) by push_cast; ring,
    ← Int.ofNat_two, ← Int.natCast_div]

private lemma summable_norm_psiReal_int {q : ℝ} (hq : |q| < 1) :
    Summable fun k : ℤ ↦ ‖q ^ (k * (k + 1) / 2).natAbs‖ := by
  have hnat : Summable fun n : ℕ ↦ ‖q ^ (n * (n + 1) / 2)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (abs_nonneg q) hq)
    rw [Real.norm_eq_abs, abs_pow]
    have htri : n ≤ n * (n + 1) / 2 := by
      refine (Nat.le_div_iff_mul_le two_pos).mpr ?_
      rcases n with _ | n
      · simp
      · nlinarith
    exact pow_le_pow_of_le_one (abs_nonneg q) hq.le htri
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim (fun k : ℕ ↦ (k : ℤ)) (fun k : ℕ ↦ -(k : ℤ) - 1)
      invFun := fun k ↦ if 0 ≤ k then Sum.inl k.toNat else Sum.inr ((-k - 1).toNat)
      left_inv := fun x ↦ by
        rcases x with k | k
        · simp
        · simp; omega
      right_inv := fun k ↦ by
        dsimp only
        split_ifs with hk
        · simp only [Sum.elim_inl]; omega
        · simp only [Sum.elim_inr]; omega }
  rw [← e.summable_iff]
  refine Summable.sum _ ?_ ?_
  · refine hnat.congr fun n ↦ ?_
    change ‖q ^ (n * (n + 1) / 2)‖ = ‖q ^ ((n : ℤ) * ((n : ℤ) + 1) / 2).natAbs‖
    rw [show (n : ℤ) * ((n : ℤ) + 1) / 2 = ((n * (n + 1) / 2 : ℕ) : ℤ) by
      rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_mul, ← Int.ofNat_two, ← Int.natCast_div],
      Int.natAbs_natCast]
  · refine hnat.congr fun n ↦ ?_
    change ‖q ^ (n * (n + 1) / 2)‖ = ‖q ^ ((-(n : ℤ) - 1) * (-(n : ℤ) - 1 + 1) / 2).natAbs‖
    rw [neg_pred_tri_div_two n, Int.natAbs_natCast]

private lemma two_mul_psiReal_eq_tsum_int {q : ℝ} (hq : |q| < 1) :
    2 * psiReal q = ∑' k : ℤ, q ^ (k * (k + 1) / 2).natAbs := by
  have hs := summable_norm_psiReal_int hq
  rw [tsum_int_eq_tsum_nat_add_tsum_neg_real hs.of_norm, psiReal_eq_tsum hq, two_mul]
  refine congrArg₂ (· + ·) ?_ ?_ <;> refine tsum_congr fun n ↦ ?_
  · rw [show (n : ℤ) * ((n : ℤ) + 1) / 2 = ((n * (n + 1) / 2 : ℕ) : ℤ) by
      rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_mul, ← Int.ofNat_two, ← Int.natCast_div],
      Int.natAbs_natCast]
  · rw [neg_pred_tri_div_two n, Int.natAbs_natCast]

private lemma two_mul_psiReal_sq_eq_tsum_int {q : ℝ} (hq : |q| < 1) :
    2 * psiReal (q ^ 2) = ∑' k : ℤ, q ^ (k * (k + 1)).natAbs := by
  have h := two_mul_psiReal_eq_tsum_int (abs_pow_lt_one' hq two_ne_zero)
  rw [h]
  refine tsum_congr fun k ↦ ?_
  rw [← pow_mul]
  congr 1
  obtain ⟨m, hm⟩ := (Int.even_mul_succ_self k).two_dvd
  have hk_nn : 0 ≤ k * (k + 1) := zero_le_mul_succ_int k
  have h1 : k * (k + 1) / 2 = m := by omega
  have h2 : (k * (k + 1) / 2).natAbs = m.natAbs := congrArg Int.natAbs h1
  have h3 : (k * (k + 1)).natAbs = 2 * m.natAbs := by
    rw [hm, Int.natAbs_mul]
    norm_num
  rw [h2, h3]

private lemma two_mul_psiReal_six_eq_tsum_int {q : ℝ} (hq : |q| < 1) :
    2 * psiReal (q ^ 6) = ∑' l : ℤ, q ^ (3 * (l * (l + 1)).natAbs) := by
  have hq3 : |q ^ 3| < 1 := abs_pow_lt_one' hq (by decide : 3 ≠ 0)
  have h := two_mul_psiReal_sq_eq_tsum_int hq3
  rw [show (q ^ 3) ^ 2 = q ^ 6 by ring] at h
  rw [h]
  refine tsum_congr fun l ↦ ?_
  rw [← pow_mul]

/-- Jacobi's level-6 theta identity for `|q| < 1`:
`φ(q) * φ(q³) - φ(-q) * φ(-q³) = 4 * q * ψ(q²) * ψ(q⁶)`. -/
theorem phiReal_mul_phiReal_cube_sub_neg {q : ℝ} (hq : |q| < 1) :
    phiReal q * phiReal (q ^ 3) - phiReal (-q) * phiReal (-(q ^ 3)) =
      4 * q * psiReal (q ^ 2) * psiReal (q ^ 6) := by
  have hq3 : |q ^ 3| < 1 := abs_pow_lt_one' hq (by decide : 3 ≠ 0)
  have hq_neg : |-q| < 1 := by simpa using hq
  have hq3_neg : |-(q ^ 3)| < 1 := by simpa using hq3
  have hs_phi := summable_norm_phiReal_tsum hq
  have hs_phi3 := summable_norm_phiReal_tsum hq3
  have hs_phin := summable_norm_phiReal_tsum hq_neg
  have hs_phi3n := summable_norm_phiReal_tsum hq3_neg
  let gL : ℤ × ℤ → ℝ := fun p ↦
    (1 - (-1 : ℝ) ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) *
      q ^ (p.1.natAbs ^ 2 + 3 * p.2.natAbs ^ 2)
  have hL : phiReal q * phiReal (q ^ 3) - phiReal (-q) * phiReal (-(q ^ 3)) =
      ∑' p : ℤ × ℤ, gL p := by
    rw [phiReal_eq_tsum_int hq, phiReal_eq_tsum_int hq3, phiReal_eq_tsum_int hq_neg,
      phiReal_eq_tsum_int hq3_neg, tsum_mul_tsum_of_summable_norm hs_phi hs_phi3,
      tsum_mul_tsum_of_summable_norm hs_phin hs_phi3n]
    have hprod1 : Summable fun p : ℤ × ℤ ↦ q ^ p.1.natAbs ^ 2 * (q ^ 3) ^ p.2.natAbs ^ 2 :=
      (Summable.mul_of_nonneg hs_phi hs_phi3 (fun _ ↦ norm_nonneg _)
        (fun _ ↦ norm_nonneg _)).of_norm_bounded fun p ↦ by rw [norm_mul]
    have hprod2 : Summable fun p : ℤ × ℤ ↦
        (-q) ^ p.1.natAbs ^ 2 * (-(q ^ 3)) ^ p.2.natAbs ^ 2 :=
      (Summable.mul_of_nonneg hs_phin hs_phi3n (fun _ ↦ norm_nonneg _)
        (fun _ ↦ norm_nonneg _)).of_norm_bounded fun p ↦ by rw [norm_mul]
    rw [← hprod1.tsum_sub hprod2]
    refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    have h3 : (q ^ 3) ^ n.natAbs ^ 2 = q ^ (3 * n.natAbs ^ 2) := by rw [← pow_mul]
    have hn1 : (-q) ^ m.natAbs ^ 2 = (-1 : ℝ) ^ m.natAbs ^ 2 * q ^ m.natAbs ^ 2 := by
      rw [neg_eq_neg_one_mul q, mul_pow]
    have hn2 : (-(q ^ 3)) ^ n.natAbs ^ 2 =
        (-1 : ℝ) ^ n.natAbs ^ 2 * q ^ (3 * n.natAbs ^ 2) := by
      rw [neg_eq_neg_one_mul (q ^ 3), mul_pow, h3]
    dsimp only [gL]
    rw [h3, hn1, hn2,
      show q ^ m.natAbs ^ 2 * q ^ (3 * n.natAbs ^ 2) -
          (-1 : ℝ) ^ m.natAbs ^ 2 * q ^ m.natAbs ^ 2 *
            ((-1 : ℝ) ^ n.natAbs ^ 2 * q ^ (3 * n.natAbs ^ 2)) =
          (1 - (-1 : ℝ) ^ m.natAbs ^ 2 * (-1 : ℝ) ^ n.natAbs ^ 2) *
            (q ^ m.natAbs ^ 2 * q ^ (3 * n.natAbs ^ 2)) by ring,
      ← pow_add (-1 : ℝ), ← pow_add q]
  have hs_psi2 : Summable fun k : ℤ ↦ ‖q ^ (k * (k + 1)).natAbs‖ := by
    refine (summable_norm_psiReal_int (abs_pow_lt_one' hq two_ne_zero)).congr fun k ↦ ?_
    obtain ⟨m, hm⟩ := (Int.even_mul_succ_self k).two_dvd
    have hk_nn : 0 ≤ k * (k + 1) := zero_le_mul_succ_int k
    have h1 : k * (k + 1) / 2 = m := by omega
    have h2 : (k * (k + 1) / 2).natAbs = m.natAbs := congrArg Int.natAbs h1
    have h3 : (k * (k + 1)).natAbs = 2 * m.natAbs := by rw [hm, Int.natAbs_mul]; norm_num
    rw [h2, h3, pow_mul, norm_pow, norm_pow]
  have hs_psi6 : Summable fun l : ℤ ↦ ‖q ^ (3 * (l * (l + 1)).natAbs)‖ := by
    refine Summable.of_norm_bounded hs_psi2 fun l ↦ ?_
    rw [norm_norm, norm_pow, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q)
      (by simpa [Real.norm_eq_abs] using hq.le) (by omega)
  let gR : ℤ × ℤ → ℝ := fun ab ↦
    q ^ ((ab.1 * (ab.1 + 1)).natAbs + 3 * (ab.2 * (ab.2 + 1)).natAbs + 1)
  have hR : 4 * q * psiReal (q ^ 2) * psiReal (q ^ 6) = ∑' ab : ℤ × ℤ, gR ab := by
    calc 4 * q * psiReal (q ^ 2) * psiReal (q ^ 6)
        = q * ((2 * psiReal (q ^ 2)) * (2 * psiReal (q ^ 6))) := by ring
      _ = q * ∑' ab : ℤ × ℤ,
            q ^ (ab.1 * (ab.1 + 1)).natAbs * q ^ (3 * (ab.2 * (ab.2 + 1)).natAbs) := by
          rw [two_mul_psiReal_sq_eq_tsum_int hq, two_mul_psiReal_six_eq_tsum_int hq,
            tsum_mul_tsum_of_summable_norm hs_psi2 hs_psi6]
      _ = ∑' ab : ℤ × ℤ, gR ab := by
          rw [← tsum_mul_left]
          refine tsum_congr fun ⟨a, b⟩ ↦ ?_
          dsimp only [gR]
          rw [← pow_add, pow_succ]
          ring
  have hs_gL : Summable gL := by
    have hdom : Summable fun p : ℤ × ℤ ↦
        2 * (‖q ^ p.1.natAbs ^ 2‖ * ‖(q ^ 3) ^ p.2.natAbs ^ 2‖) :=
      (Summable.mul_of_nonneg hs_phi hs_phi3 (fun _ ↦ norm_nonneg _)
        (fun _ ↦ norm_nonneg _)).mul_left 2
    refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨m, n⟩ ↦ ?_) hdom).of_norm
    dsimp only [gL]
    have h3 : (q ^ 3) ^ n.natAbs ^ 2 = q ^ (3 * n.natAbs ^ 2) := by rw [← pow_mul]
    rw [norm_mul, h3, pow_add q, norm_mul]
    have hbnd : ‖1 - (-1 : ℝ) ^ (m.natAbs ^ 2 + n.natAbs ^ 2)‖ ≤ 2 := by
      calc ‖1 - (-1 : ℝ) ^ (m.natAbs ^ 2 + n.natAbs ^ 2)‖
          ≤ ‖(1 : ℝ)‖ + ‖(-1 : ℝ) ^ (m.natAbs ^ 2 + n.natAbs ^ 2)‖ := norm_sub_le _ _
        _ = 1 + 1 := by simp
        _ = 2 := by norm_num
    exact mul_le_mul_of_nonneg_right hbnd (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hs_gR : Summable gR := by
    have hmul : Summable fun ab : ℤ × ℤ ↦
        q ^ (ab.1 * (ab.1 + 1)).natAbs * q ^ (3 * (ab.2 * (ab.2 + 1)).natAbs) :=
      (Summable.mul_of_nonneg hs_psi2 hs_psi6 (fun _ ↦ norm_nonneg _)
        (fun _ ↦ norm_nonneg _)).of_norm_bounded fun p ↦ by rw [norm_mul]
    refine (hmul.mul_left q).congr fun ⟨a, b⟩ ↦ ?_
    dsimp only [gR]
    rw [← pow_add, pow_succ]
    ring
  let P : ℤ × ℤ → Prop := fun p ↦ (p.1 + p.2) % 2 = 1
  let Q : ℤ × ℤ → Prop := fun ab ↦ (ab.1 - ab.2) % 2 = 0
  have hL_split : (∑' p : ℤ × ℤ, gL p) =
      ∑' p : {p : ℤ × ℤ // P p}, 2 * q ^ (p.1.1.natAbs ^ 2 + 3 * p.1.2.natAbs ^ 2) := by
    rw [tsum_split_pred_real P hs_gL]
    have hzero : (∑' p : {p : ℤ × ℤ // ¬ P p}, gL p.1) = 0 := by
      have hz : ∀ p : {p : ℤ × ℤ // ¬ P p}, gL p.1 = 0 := fun ⟨⟨m, n⟩, hnp⟩ ↦ by
        have hmod : (m + n) % 2 = 0 := by dsimp [P] at hnp; omega
        obtain ⟨k, hk⟩ := (Int.even_mul_pred_self (m + n)).two_dvd
        have hsq : (((m.natAbs ^ 2 + n.natAbs ^ 2 : ℕ) : ℤ)) =
            m + n + 2 * (k - m * n) := by
          rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]
          linear_combination hk
        have hev : Even (m.natAbs ^ 2 + n.natAbs ^ 2) := by
          rw [Nat.even_iff]
          omega
        simp [gL, hev.neg_one_pow]
      rw [tsum_congr hz, tsum_zero]
    rw [hzero, add_zero]
    refine tsum_congr fun ⟨⟨m, n⟩, hp⟩ ↦ ?_
    obtain ⟨k, hk⟩ := (Int.even_mul_pred_self (m + n)).two_dvd
    have hsq : (((m.natAbs ^ 2 + n.natAbs ^ 2 : ℕ) : ℤ)) = m + n + 2 * (k - m * n) := by
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]
      linear_combination hk
    have hmod : (m + n) % 2 = 1 := hp
    have hodd : Odd (m.natAbs ^ 2 + n.natAbs ^ 2) := by
      rw [Nat.odd_iff]
      omega
    dsimp only [gL]
    rw [hodd.neg_one_pow]
    ring
  let swapQ : {ab : ℤ × ℤ // Q ab} ≃ {ab : ℤ × ℤ // ¬ Q ab} :=
    { toFun := fun ⟨⟨a, b⟩, h⟩ ↦ ⟨⟨a, -b - 1⟩, by dsimp [Q] at h ⊢; omega⟩
      invFun := fun ⟨⟨a, b⟩, h⟩ ↦ ⟨⟨a, -b - 1⟩, by dsimp [Q] at h ⊢; omega⟩
      left_inv := fun ⟨⟨a, b⟩, _⟩ ↦ by ext <;> simp
      right_inv := fun ⟨⟨a, b⟩, _⟩ ↦ by ext <;> simp }
  have hR_split : (∑' ab : ℤ × ℤ, gR ab) =
      ∑' ab : {ab : ℤ × ℤ // Q ab},
        2 * q ^ ((ab.1.1 * (ab.1.1 + 1)).natAbs + 3 * (ab.1.2 * (ab.1.2 + 1)).natAbs + 1) := by
    rw [tsum_split_pred_real Q hs_gR]
    have hneg : (∑' ab : {ab : ℤ × ℤ // ¬ Q ab}, gR ab.1) =
        ∑' ab : {ab : ℤ × ℤ // Q ab}, gR ab.1 := by
      rw [← swapQ.tsum_eq]
      refine tsum_congr fun ⟨⟨a, b⟩, _⟩ ↦ ?_
      change gR (a, -b - 1) = gR (a, b)
      dsimp only [gR]
      rw [show (-b - 1) * (-b - 1 + 1) = b * (b + 1) by ring]
    rw [hneg, ← two_mul, ← tsum_mul_left]
  let e : {ab : ℤ × ℤ // Q ab} ≃ {p : ℤ × ℤ // P p} :=
    { toFun := fun ⟨⟨a, b⟩, h⟩ ↦
        ⟨((a + 3 * b + 2) / 2, (a - b) / 2), by dsimp [Q, P] at h ⊢; omega⟩
      invFun := fun ⟨⟨m, n⟩, h⟩ ↦
        ⟨((m + 3 * n - 1) / 2, (m - n - 1) / 2), by dsimp [P, Q] at h ⊢; omega⟩
      left_inv := fun ⟨⟨a, b⟩, h⟩ ↦ by
        dsimp only [Q] at h
        ext <;> dsimp only <;> omega
      right_inv := fun ⟨⟨m, n⟩, h⟩ ↦ by
        dsimp only [P] at h
        ext <;> dsimp only <;> omega }
  rw [hL, hR, hL_split, hR_split, ← e.tsum_eq]
  refine tsum_congr fun ⟨⟨a, b⟩, hq_ab⟩ ↦ ?_
  dsimp only [Q] at hq_ab
  change 2 * q ^ (((a + 3 * b + 2) / 2).natAbs ^ 2 + 3 * ((a - b) / 2).natAbs ^ 2) =
    2 * q ^ ((a * (a + 1)).natAbs + 3 * (b * (b + 1)).natAbs + 1)
  congr 2
  have hexp :
      ((((a + 3 * b + 2) / 2).natAbs ^ 2 + 3 * ((a - b) / 2).natAbs ^ 2 : ℕ) : ℤ) =
        a * (a + 1) + 3 * (b * (b + 1)) + 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]
    have h1 : 2 * ((a + 3 * b + 2) / 2) = a + 3 * b + 2 := by omega
    have h2 : 2 * ((a - b) / 2) = a - b := by omega
    have h4 : 4 * (((a + 3 * b + 2) / 2) ^ 2 + 3 * ((a - b) / 2) ^ 2) =
        4 * (a * (a + 1) + 3 * (b * (b + 1)) + 1) := by
      have h4' : 4 * (((a + 3 * b + 2) / 2) ^ 2 + 3 * ((a - b) / 2) ^ 2) =
          (2 * ((a + 3 * b + 2) / 2)) ^ 2 + 3 * (2 * ((a - b) / 2)) ^ 2 := by ring
      rw [h4', h1, h2]
      ring
    exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) h4
  have ha : 0 ≤ a * (a + 1) := zero_le_mul_succ_int a
  have hb : 0 ≤ b * (b + 1) := zero_le_mul_succ_int b
  omega

/-- **Legendre's modular equation of degree 3** (Section 1, L133–137):
if `β` has modular degree `3` over `α`, then
`(α * β)^(1/4) + ((1 - α) * (1 - β))^(1/4) = 1`. -/
theorem legendre_modular_eq_deg3 {α β : ℝ} (hdeg : HasModularDegree 3 α β) :
    (α * β) ^ (1 / 4 : ℝ) + ((1 - α) * (1 - β)) ^ (1 / 4 : ℝ) = 1 := by
  obtain ⟨q, hq, rfl, rfl⟩ := exists_nome_of_hasModularDegree (by decide : 0 < 3) hdeg
  have habs : |q| < 1 := by rw [abs_of_pos hq.1]; exact hq.2
  have hq3 : q ^ 3 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨pow_pos hq.1 3, pow_lt_one₀ hq.1.le hq.2 (by decide : 3 ≠ 0)⟩
  have hq2_abs : |q ^ 2| < 1 := abs_pow_lt_one' habs two_ne_zero
  have hq6_abs : |q ^ 6| < 1 := abs_pow_lt_one' habs (by decide : 6 ≠ 0)
  have hphi1 : 0 < phiReal q := phiReal_pos hq
  have hphi3 : 0 < phiReal (q ^ 3) := phiReal_pos hq3
  have hphin1 : 0 < phiReal (-q) := phiReal_neg_pos hq
  have hphin3 : 0 < phiReal (-(q ^ 3)) := phiReal_neg_pos hq3
  have hpsi2 : 0 < psiReal (q ^ 2) := psiReal_pos_of_abs_lt_one hq2_abs
  have hpsi6 : 0 < psiReal (q ^ 6) := psiReal_pos_of_abs_lt_one hq6_abs
  have hx :
      0 ≤ 4 * q * psiReal (q ^ 2) * psiReal (q ^ 6) / (phiReal q * phiReal (q ^ 3)) := by
    have hq0 : 0 < q := hq.1
    positivity
  have hy : 0 ≤ phiReal (-q) * phiReal (-(q ^ 3)) / (phiReal q * phiReal (q ^ 3)) := by
    positivity
  have hαβ : jacobiModulus q * jacobiModulus (q ^ 3) =
      (4 * q * psiReal (q ^ 2) * psiReal (q ^ 6) / (phiReal q * phiReal (q ^ 3))) ^ 4 := by
    rw [jacobiModulus_eq hq, jacobiModulus_eq hq3, show (q ^ 3) ^ 2 = q ^ 6 by ring]
    ring
  have hcαβ : (1 - jacobiModulus q) * (1 - jacobiModulus (q ^ 3)) =
      (phiReal (-q) * phiReal (-(q ^ 3)) / (phiReal q * phiReal (q ^ 3))) ^ 4 := by
    rw [one_sub_jacobiModulus q, one_sub_jacobiModulus (q ^ 3)]
    ring
  have hr1 : (jacobiModulus q * jacobiModulus (q ^ 3)) ^ (1 / 4 : ℝ) =
      4 * q * psiReal (q ^ 2) * psiReal (q ^ 6) / (phiReal q * phiReal (q ^ 3)) := by
    rw [hαβ, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hx,
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hr2 : ((1 - jacobiModulus q) * (1 - jacobiModulus (q ^ 3))) ^ (1 / 4 : ℝ) =
      phiReal (-q) * phiReal (-(q ^ 3)) / (phiReal q * phiReal (q ^ 3)) := by
    rw [hcαβ, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hy,
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
  rw [hr1, hr2, ← add_div, div_eq_one_iff_eq (mul_ne_zero hphi1.ne' hphi3.ne')]
  linarith [phiReal_mul_phiReal_cube_sub_neg habs]

/-! ### Section 4: Degree-5 theta identity and Theorem 4.1 -/

private lemma norm_pow_lt_one_me {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) : ‖q ^ n‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hn

private lemma phi_zero_me : phi 0 = 1 := by
  rw [phi_eq_qPochhammerInf (by norm_num), neg_zero, TauCeti.qPochhammerInf_zero_left, div_one]

private lemma gamma1_zero_me : gamma1 0 = 1 := by
  rw [gamma1_def, show (0 : ℂ) ^ 9 = 0 by norm_num, neg_zero, ← phi_def 0, phi_zero_me, div_one]

private lemma gamma2_zero_me : gamma2 0 = 1 := by
  rw [gamma2_def, show (0 : ℂ) ^ 3 = 0 by norm_num, show (0 : ℂ) ^ 7 = 0 by norm_num,
    neg_zero, ← phi_def 0, phi_zero_me, div_one]

/-- Intermediate Section 4 identity (L374–377): for `‖q‖ < 1`,
`(Γ₁(q)² + Γ₂(q)²) - 2 φ(-q⁵)² / φ(q⁵)² = 4 q ψ(q^{10})² / φ(q⁵)² * (Ω₁(q)² + Ω₂(q)²)`. -/
theorem gamma1_sq_add_gamma2_sq_sub_two_mul_phi_ratio {q : ℂ} (hq : ‖q‖ < 1) :
    (gamma1 q ^ 2 + gamma2 q ^ 2) - 2 * phi (-(q ^ 5)) ^ 2 / phi (q ^ 5) ^ 2 =
      4 * q * psi (q ^ 10) ^ 2 / phi (q ^ 5) ^ 2 * (omega1 q ^ 2 + omega2 q ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [gamma1_zero_me, gamma2_zero_me, show (0 : ℂ) ^ 5 = 0 by norm_num, neg_zero, phi_zero_me]
    ring
  · have hq10 : q * q ^ 9 = q ^ 10 := by ring
    have hq37 : q ^ 3 * q ^ 7 = q ^ 10 := by ring
    have hf1 : ramanujanF (-q) (-(q ^ 9)) ≠ 0 := by
      simpa using ramanujanF_pow_ne_zero hq (-1) (-1) (by norm_num) (by norm_num)
        (by decide : 0 < 1) (by decide : 0 < 9)
    have hf2 : ramanujanF (-(q ^ 3)) (-(q ^ 7)) ≠ 0 := by
      simpa using ramanujanF_pow_ne_zero hq (-1) (-1) (by norm_num) (by norm_num)
        (by decide : 0 < 3) (by decide : 0 < 7)
    have h1 := eq_T3_4_1 hq hq10 hq0 hf1
    have h2 := eq_T3_4_1 hq hq37 (pow_ne_zero 3 hq0) hf2
    have hd1 : q ^ 5 / q = q ^ 4 := by field_simp [hq0]
    have hd2 : q ^ 5 / q ^ 3 = q ^ 2 := by field_simp [hq0]
    rw [hq10, hd1, show q * q ^ 5 = q ^ 6 by ring] at h1
    rw [hq37, hd2, show q ^ 3 * q ^ 5 = q ^ 8 by ring] at h2
    have hsum := congrArg₂ (· + ·) h1 h2
    rw [← div_pow, ← gamma1_def] at hsum
    have hg2 : ramanujanF (q ^ 3) (q ^ 7) ^ 2 / ramanujanF (-(q ^ 3)) (-(q ^ 7)) ^ 2 =
        gamma2 q ^ 2 := by
      rw [gamma2_def, div_pow]
    rw [hg2] at hsum
    have hR1 :
        4 * q * psi (q ^ 10) ^ 2 * ramanujanF (q ^ 4) (q ^ 6) ^ 2 /
            (phi (q ^ 5) ^ 2 * ramanujanF (-q) (-(q ^ 9)) ^ 2) =
          4 * q * psi (q ^ 10) ^ 2 / phi (q ^ 5) ^ 2 * omega1 q ^ 2 := by
      rw [omega1_def]; ring
    have hR2 :
        4 * q ^ 3 * psi (q ^ 10) ^ 2 * ramanujanF (q ^ 2) (q ^ 8) ^ 2 /
            (phi (q ^ 5) ^ 2 * ramanujanF (-(q ^ 3)) (-(q ^ 7)) ^ 2) =
          4 * q * psi (q ^ 10) ^ 2 / phi (q ^ 5) ^ 2 * omega2 q ^ 2 := by
      rw [omega2_def]; ring
    rw [hR1, hR2] at hsum
    linear_combination hsum

/-- Expanded degree-5 theta identity (L378–382) obtained by substituting `TD` and `TF` into
`gamma1_sq_add_gamma2_sq_sub_two_mul_phi_ratio`. -/
theorem deg5_theta_equation {q : ℂ} (hq : ‖q‖ < 1) :
    phi q ^ 4 / (4 * phi (-(q ^ 10)) ^ 4) + phi (q ^ 5) ^ 4 / (4 * phi (-(q ^ 10)) ^ 4) -
        phi q ^ 2 * phi (q ^ 5) ^ 2 / (2 * phi (-(q ^ 10)) ^ 4) +
        2 * psi q * psi (-(q ^ 5)) / (psi (-q) * psi (q ^ 5)) -
        2 * phi (-(q ^ 5)) ^ 2 / phi (q ^ 5) ^ 2 =
      4 * q * psi (q ^ 10) ^ 2 / phi (q ^ 5) ^ 2 *
        (psi (q ^ 2) ^ 4 / psi (-(q ^ 5)) ^ 4 + q ^ 4 * psi (q ^ 10) ^ 4 / psi (-(q ^ 5)) ^ 4 -
          2 * q ^ 2 * psi (q ^ 2) ^ 2 * psi (q ^ 10) ^ 2 / psi (-(q ^ 5)) ^ 4 +
          2 * q * phi (-(q ^ 10)) * psi (-q) / (phi (-q) * psi (q ^ 5))) := by
  rw [← gamma1_sq_add_gamma2_sq hq, ← omega1_sq_add_omega2_sq hq]
  exact gamma1_sq_add_gamma2_sq_sub_two_mul_phi_ratio hq

private lemma deg5_theta_equation_real {q : ℝ} (hq : |q| < 1) :
    phiReal q ^ 4 / (4 * phiReal (-(q ^ 10)) ^ 4) +
        phiReal (q ^ 5) ^ 4 / (4 * phiReal (-(q ^ 10)) ^ 4) -
        phiReal q ^ 2 * phiReal (q ^ 5) ^ 2 / (2 * phiReal (-(q ^ 10)) ^ 4) +
        2 * psiReal q * psiReal (-(q ^ 5)) / (psiReal (-q) * psiReal (q ^ 5)) -
        2 * phiReal (-(q ^ 5)) ^ 2 / phiReal (q ^ 5) ^ 2 =
      4 * q * psiReal (q ^ 10) ^ 2 / phiReal (q ^ 5) ^ 2 *
        (psiReal (q ^ 2) ^ 4 / psiReal (-(q ^ 5)) ^ 4 +
          q ^ 4 * psiReal (q ^ 10) ^ 4 / psiReal (-(q ^ 5)) ^ 4 -
          2 * q ^ 2 * psiReal (q ^ 2) ^ 2 * psiReal (q ^ 10) ^ 2 / psiReal (-(q ^ 5)) ^ 4 +
          2 * q * phiReal (-(q ^ 10)) * psiReal (-q) / (phiReal (-q) * psiReal (q ^ 5))) := by
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hq
  have hq_neg : |-q| < 1 := by simpa using hq
  have hq2 : |q ^ 2| < 1 := abs_pow_lt_one' hq two_ne_zero
  have hq5 : |q ^ 5| < 1 := abs_pow_lt_one' hq (by decide : 5 ≠ 0)
  have hq5_neg : |-(q ^ 5)| < 1 := by simpa using hq5
  have hq10 : |q ^ 10| < 1 := abs_pow_lt_one' hq (by decide : 10 ≠ 0)
  have hq10_neg : |-(q ^ 10)| < 1 := by simpa using hq10
  have hC := deg5_theta_equation hqC
  apply Complex.ofReal_inj.mp
  push_cast
  rw [ofReal_phiReal hq, ofReal_phiReal hq_neg, ofReal_phiReal hq5, ofReal_phiReal hq5_neg,
    ofReal_phiReal hq10_neg, ofReal_psiReal hq, ofReal_psiReal hq_neg, ofReal_psiReal hq2,
    ofReal_psiReal hq5, ofReal_psiReal hq5_neg, ofReal_psiReal hq10]
  simpa using hC

private lemma rpow_eight_eq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 8 : ℝ)) ^ 8 = x := by
  rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul hx,
    show (1 / 8 : ℝ) * (8 : ℕ) = 1 by norm_num, Real.rpow_one]

private lemma rpow_eight_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 8 : ℝ)) ^ 2 = x ^ (1 / 4 : ℝ) := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx,
    show (1 / 8 : ℝ) * (2 : ℕ) = 1 / 4 by norm_num]

private lemma rpow_eight_pow_four {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 8 : ℝ)) ^ 4 = x ^ (1 / 2 : ℝ) := by
  rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hx,
    show (1 / 8 : ℝ) * (4 : ℕ) = 1 / 2 by norm_num]

/-- **Theorem 4.1 (repaired degree-5 modular equation, L362–367)**:
if `β` has modular degree `5` over `α` and `m = modularMultiplier α β`, then
`m^2 + 1 - 2 m + 8 ((1 - β)^5 / (1 - α))^(1/8) - 8 (1 - β) =`
`m^2 α + β - 2 m α^(1/2) β^(1/2) + 8 (α β^3 (1 - β)^5 / (1 - α))^(1/8)`. -/
theorem modular_eq_deg5 {α β : ℝ} (hdeg : HasModularDegree 5 α β) :
    let m : ℝ := modularMultiplier α β
    m ^ 2 + 1 - 2 * m + 8 * ((1 - β) ^ 5 / (1 - α)) ^ (1 / 8 : ℝ) - 8 * (1 - β) =
      m ^ 2 * α + β - 2 * m * α ^ (1 / 2 : ℝ) * β ^ (1 / 2 : ℝ) +
        8 * (α * β ^ 3 * (1 - β) ^ 5 / (1 - α)) ^ (1 / 8 : ℝ) := by
  obtain ⟨q, hq, rfl, rfl⟩ := exists_nome_of_hasModularDegree (by decide : 0 < 5) hdeg
  have hq5 : q ^ 5 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨pow_pos hq.1 5, pow_lt_one₀ hq.1.le hq.2 (by decide : 5 ≠ 0)⟩
  have habs : |q| < 1 := by rw [abs_of_pos hq.1]; exact hq.2
  have hθ := deg5_theta_equation_real habs
  let α : ℝ := jacobiModulus q
  let β : ℝ := jacobiModulus (q ^ 5)
  let m : ℝ := modularMultiplier α β
  let z1 : ℝ := hypergeomZ α
  let z5 : ℝ := hypergeomZ β
  let a8 : ℝ := α ^ (1 / 8 : ℝ)
  let b8 : ℝ := β ^ (1 / 8 : ℝ)
  let ac8 : ℝ := (1 - α) ^ (1 / 8 : ℝ)
  let bc8 : ℝ := (1 - β) ^ (1 / 8 : ℝ)
  let q8 : ℝ := q ^ (1 / 8 : ℝ)
  have hα0 : 0 < α := jacobiModulus_pos hq
  have hα1 : α < 1 := jacobiModulus_lt_one hq
  have hβ0 : 0 < β := jacobiModulus_pos hq5
  have hβ1 : β < 1 := jacobiModulus_lt_one hq5
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hz1 : 0 < z1 := hypergeomZ_pos hα0.le hα1
  have hz5 : 0 < z5 := hypergeomZ_pos hβ0.le hβ1
  have ha8 : 0 < a8 := Real.rpow_pos_of_pos hα0 _
  have hb8 : 0 < b8 := Real.rpow_pos_of_pos hβ0 _
  have hac8 : 0 < ac8 := Real.rpow_pos_of_pos h1α _
  have hbc8 : 0 < bc8 := Real.rpow_pos_of_pos h1β _
  have hq8 : 0 < q8 := Real.rpow_pos_of_pos hq.1 _
  have hs2 : √(2 : ℝ) ≠ 0 := by positivity
  have hsz1 : √z1 ≠ 0 := (Real.sqrt_pos.mpr hz1).ne'
  have hsz5 : √z5 ≠ 0 := (Real.sqrt_pos.mpr hz5).ne'
  have hm_eq : m = √z1 ^ 2 / √z5 ^ 2 := by
    dsimp only [m]
    rw [modularMultiplier_def, Real.sq_sqrt hz1.le, Real.sq_sqrt hz5.le]
  have hp1 : phiReal q = √z1 := phiReal_eq_sqrt_hypergeomZ hq
  have hp5 : phiReal (q ^ 5) = √z5 := phiReal_eq_sqrt_hypergeomZ hq5
  have hpn1 : phiReal (-q) = √z1 * ac8 ^ 2 := by
    rw [phiReal_neg_eq_sqrt_hypergeomZ_mul hq, rpow_eight_sq h1α.le]
  have hpn5 : phiReal (-(q ^ 5)) = √z5 * bc8 ^ 2 := by
    rw [phiReal_neg_eq_sqrt_hypergeomZ_mul hq5, rpow_eight_sq h1β.le]
  have hpn10 : phiReal (-(q ^ 10)) = √z5 * bc8 := by
    rw [show q ^ 10 = (q ^ 5) ^ 2 by ring, phiReal_neg_sq_eq_sqrt_hypergeomZ_mul hq5]
  have hs_2 : psiReal (q ^ 2) = (1 / 2) * √z1 * (a8 ^ 2 / q8 ^ 2) := by
    rw [psiReal_sq_eq_sqrt_hypergeomZ_mul hq, Real.div_rpow hα0.le hq.1.le,
      ← rpow_eight_sq hα0.le, ← rpow_eight_sq hq.1.le]
  have hs_10 : psiReal (q ^ 10) = (1 / 2) * √z5 * (b8 ^ 2 / q8 ^ 10) := by
    rw [show q ^ 10 = (q ^ 5) ^ 2 by ring, psiReal_sq_eq_sqrt_hypergeomZ_mul hq5,
      Real.div_rpow hβ0.le hq5.1.le, ← rpow_eight_sq hβ0.le,
      show (q ^ 5) ^ (1 / 4 : ℝ) = (q ^ (1 / 8 : ℝ)) ^ 10 by
        rw [← Real.rpow_natCast q 5, ← Real.rpow_mul hq.1.le, ← Real.rpow_natCast _ 10,
          ← Real.rpow_mul hq.1.le]
        norm_num]
  have hs_1 : psiReal q = (1 / √2) * √z1 * (a8 / q8) := by
    rw [psiReal_eq_sqrt_hypergeomZ_mul hq, Real.div_rpow hα0.le hq.1.le]
  have hs_5 : psiReal (q ^ 5) = (1 / √2) * √z5 * (b8 / q8 ^ 5) := by
    rw [psiReal_eq_sqrt_hypergeomZ_mul hq5, Real.div_rpow hβ0.le hq5.1.le,
      show (q ^ 5) ^ (1 / 8 : ℝ) = q8 ^ 5 by
        rw [← Real.rpow_natCast q 5, ← Real.rpow_mul hq.1.le, ← Real.rpow_natCast _ 5,
          ← Real.rpow_mul hq.1.le]
        ring_nf]
  have hs_n1 : psiReal (-q) = (1 / √2) * √z1 * (a8 * ac8 / q8) := by
    rw [psiReal_neg_eq_sqrt_hypergeomZ_mul hq, Real.div_rpow (mul_nonneg hα0.le h1α.le) hq.1.le,
      Real.mul_rpow hα0.le h1α.le]
  have hs_n5 : psiReal (-(q ^ 5)) = (1 / √2) * √z5 * (b8 * bc8 / q8 ^ 5) := by
    rw [psiReal_neg_eq_sqrt_hypergeomZ_mul hq5,
      Real.div_rpow (mul_nonneg hβ0.le h1β.le) hq5.1.le, Real.mul_rpow hβ0.le h1β.le,
      show (q ^ 5) ^ (1 / 8 : ℝ) = q8 ^ 5 by
        rw [← Real.rpow_natCast q 5, ← Real.rpow_mul hq.1.le, ← Real.rpow_natCast _ 5,
          ← Real.rpow_mul hq.1.le]
        ring_nf]
  have hq_eq : q = q8 ^ 8 := (rpow_eight_eq hq.1.le).symm
  have hα_eq : α = a8 ^ 8 := (rpow_eight_eq hα0.le).symm
  have hβ_eq : β = b8 ^ 8 := (rpow_eight_eq hβ0.le).symm
  have hα_half : α ^ (1 / 2 : ℝ) = a8 ^ 4 := (rpow_eight_pow_four hα0.le).symm
  have hβ_half : β ^ (1 / 2 : ℝ) = b8 ^ 4 := (rpow_eight_pow_four hβ0.le).symm
  have h1β_eq : 1 - β = bc8 ^ 8 := (rpow_eight_eq h1β.le).symm
  have hfrac1 : ((1 - β) ^ 5 / (1 - α)) ^ (1 / 8 : ℝ) = bc8 ^ 5 / ac8 := by
    rw [Real.div_rpow (pow_nonneg h1β.le 5) h1α.le,
      ← Real.rpow_natCast (1 - β) 5, ← Real.rpow_mul h1β.le,
      show ((5 : ℕ) : ℝ) * (1 / 8 : ℝ) = (1 / 8 : ℝ) * ((5 : ℕ) : ℝ) by ring,
      Real.rpow_mul h1β.le, Real.rpow_natCast]
  have hfrac2 : (α * β ^ 3 * (1 - β) ^ 5 / (1 - α)) ^ (1 / 8 : ℝ) =
      a8 * b8 ^ 3 * bc8 ^ 5 / ac8 := by
    rw [Real.div_rpow (mul_nonneg (mul_nonneg hα0.le (pow_nonneg hβ0.le 3))
        (pow_nonneg h1β.le 5)) h1α.le,
      Real.mul_rpow (mul_nonneg hα0.le (pow_nonneg hβ0.le 3)) (pow_nonneg h1β.le 5),
      Real.mul_rpow hα0.le (pow_nonneg hβ0.le 3),
      ← Real.rpow_natCast β 3, ← Real.rpow_mul hβ0.le,
      show ((3 : ℕ) : ℝ) * (1 / 8 : ℝ) = (1 / 8 : ℝ) * ((3 : ℕ) : ℝ) by ring,
      Real.rpow_mul hβ0.le, Real.rpow_natCast,
      ← Real.rpow_natCast (1 - β) 5, ← Real.rpow_mul h1β.le,
      show ((5 : ℕ) : ℝ) * (1 / 8 : ℝ) = (1 / 8 : ℝ) * ((5 : ℕ) : ℝ) by ring,
      Real.rpow_mul h1β.le, Real.rpow_natCast]
  rw [hp1, hp5, hpn1, hpn5, hpn10, hs_2, hs_10, hs_1, hs_5, hs_n1, hs_n5, hq_eq] at hθ
  have hθ_scaled := congrArg (· * (4 * bc8 ^ 4)) hθ
  dsimp only
  change m ^ 2 + 1 - 2 * m + 8 * ((1 - β) ^ 5 / (1 - α)) ^ (1 / 8 : ℝ) - 8 * (1 - β) =
    m ^ 2 * α + β - 2 * m * α ^ (1 / 2 : ℝ) * β ^ (1 / 2 : ℝ) +
      8 * (α * β ^ 3 * (1 - β) ^ 5 / (1 - α)) ^ (1 / 8 : ℝ)
  rw [hm_eq, hfrac1, hfrac2, hα_half, hβ_half, h1β_eq, hα_eq, hβ_eq]
  have hr2_sq : √(2 : ℝ) ^ 4 = 4 := by
    rw [show √(2 : ℝ) ^ 4 = (√(2 : ℝ) ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
    norm_num
  have ha_ne : a8 ≠ 0 := ha8.ne'
  have hb_ne : b8 ≠ 0 := hb8.ne'
  have hac_ne : ac8 ≠ 0 := hac8.ne'
  have hbc_ne : bc8 ≠ 0 := hbc8.ne'
  have hq8_ne : q8 ≠ 0 := hq8.ne'
  field_simp [hsz1, hsz5, hs2, ha_ne, hb_ne, hac_ne, hbc_ne, hq8_ne] at hθ_scaled ⊢
  rw [hr2_sq] at hθ_scaled
  linear_combination hθ_scaled / 64

/-- Joint intended-domain witness for `modular_eq_deg5` at `q = 1 / 2`,
`α = jacobiModulus (1 / 2)`, and `β = jacobiModulus ((1 / 2) ^ 5)`. -/
theorem modular_eq_deg5_witness :
    let α : ℝ := jacobiModulus (1 / 2)
    let β : ℝ := jacobiModulus ((1 / 2) ^ 5)
    let m : ℝ := modularMultiplier α β
    HasModularDegree 5 α β ∧
      m ^ 2 + 1 - 2 * m + 8 * ((1 - β) ^ 5 / (1 - α)) ^ (1 / 8 : ℝ) - 8 * (1 - β) =
        m ^ 2 * α + β - 2 * m * α ^ (1 / 2 : ℝ) * β ^ (1 / 2 : ℝ) +
          8 * (α * β ^ 3 * (1 - β) ^ 5 / (1 - α)) ^ (1 / 8 : ℝ) := by
  have hdeg : HasModularDegree 5 (jacobiModulus (1 / 2)) (jacobiModulus ((1 / 2) ^ 5)) :=
    hasModularDegree_jacobiModulus (by constructor <;> norm_num) (by decide : 0 < 5)
  exact ⟨hdeg, modular_eq_deg5 hdeg⟩

/-! ### Genuine-carrier errata counterexamples (Lemma 2.2 and Theorem 4.1) -/

private lemma tri_nat_div_two (k : ℕ) :
    ((k : ℤ) * ((k : ℤ) + 1) / 2).natAbs = k * (k + 1) / 2 := by
  rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_mul, ← Int.ofNat_two,
    ← Int.natCast_div, Int.natAbs_natCast]

private lemma ramanujanF_re_approx {r s : ℝ} (hr : |r| ≤ 1 / 2) (hs : |s| ≤ 1 / 1024) :
    |(ramanujanF (r : ℂ) (s : ℂ)).re - (1 + r)| ≤ 9 / 4096 := by
  have hrsC : ‖(r : ℂ) * (s : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg r, abs_nonneg s]
  let T : ℤ → ℝ := fun n ↦
    r ^ (n * (n + 1) / 2).natAbs * s ^ (n * (n - 1) / 2).natAbs
  have hnn_tri : ∀ n : ℤ, 0 ≤ n * (n + 1) / 2 := fun n ↦ by
    have hm : 0 ≤ n * (n + 1) := zero_le_mul_succ_int n
    omega
  have hnn_pred : ∀ n : ℤ, 0 ≤ n * (n - 1) / 2 := fun n ↦ by
    have hm : 0 ≤ n * (n - 1) := zero_le_mul_pred_int n
    omega
  have hT_complex : ∀ n : ℤ,
      (r : ℂ) ^ (n * (n + 1) / 2) * (s : ℂ) ^ (n * (n - 1) / 2) = ((T n : ℝ) : ℂ) := fun n ↦ by
    have h1 : ((n * (n + 1) / 2).natAbs : ℤ) = n * (n + 1) / 2 :=
      Int.natAbs_of_nonneg (hnn_tri n)
    have h2 : ((n * (n - 1) / 2).natAbs : ℤ) = n * (n - 1) / 2 :=
      Int.natAbs_of_nonneg (hnn_pred n)
    calc (r : ℂ) ^ (n * (n + 1) / 2) * (s : ℂ) ^ (n * (n - 1) / 2)
        = (r : ℂ) ^ ((n * (n + 1) / 2).natAbs : ℤ) *
            (s : ℂ) ^ ((n * (n - 1) / 2).natAbs : ℤ) := by rw [h1, h2]
      _ = (r : ℂ) ^ (n * (n + 1) / 2).natAbs * (s : ℂ) ^ (n * (n - 1) / 2).natAbs := by
            rw [zpow_natCast, zpow_natCast]
      _ = ((T n : ℝ) : ℂ) := by dsimp only [T]; push_cast; rfl
  have hs_norm : Summable fun n : ℤ ↦ ‖T n‖ := by
    refine (summable_norm_ramanujanF hrsC).congr fun n ↦ ?_
    rw [hT_complex n, Complex.norm_real]
  have hre_eq : (ramanujanF (r : ℂ) (s : ℂ)).re = ∑' n : ℤ, T n := by
    rw [ramanujanF_def]
    have hc : (fun n : ℤ ↦ (r : ℂ) ^ (n * (n + 1) / 2) * (s : ℂ) ^ (n * (n - 1) / 2)) =
        fun n : ℤ ↦ ((T n : ℝ) : ℂ) := funext hT_complex
    rw [hc, ← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [hre_eq, tsum_int_eq_tsum_nat_add_tsum_neg_real hs_norm.of_norm]
  have hs_pos : Summable fun k : ℕ ↦ T k :=
    hs_norm.of_norm.comp_injective fun a b h ↦ Nat.cast_injective h
  have hs_pos1 : Summable fun k : ℕ ↦ T (k + 1) := by
    refine (hs_pos.comp_injective Nat.succ_injective).congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    push_cast
    ring_nf
  have hpos_split : (∑' k : ℕ, T k) = T 0 + T 1 + ∑' k : ℕ, T (k + 2) := by
    rw [hs_pos.tsum_eq_zero_add]
    have hs_1' : Summable fun b : ℕ ↦ T ((b : ℤ) + 1) := hs_pos1
    have hshift : (∑' b : ℕ, T ((b + 1 : ℕ) : ℤ)) = T 1 + ∑' k : ℕ, T (k + 2) := by
      have hc1 : (fun b : ℕ ↦ T ((b + 1 : ℕ) : ℤ)) = fun b : ℕ ↦ T ((b : ℤ) + 1) :=
        funext fun b ↦ by push_cast; rfl
      rw [hc1, hs_1'.tsum_eq_zero_add]
      have htail : (∑' b : ℕ, T (((b + 1 : ℕ) : ℤ) + 1)) = ∑' k : ℕ, T (k + 2) := by
        refine tsum_congr fun k ↦ ?_
        push_cast; ring_nf
      rw [htail, Nat.cast_zero, zero_add]
    rw [hshift]
    simp only [Nat.cast_zero]
    ring
  have hT01 : T 0 + T 1 = 1 + r := by
    simp [T]
  rw [hpos_split, hT01]
  have hdom_pos : ∀ k : ℕ, ‖T (k + 2)‖ ≤ (1 / 8192 : ℝ) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    dsimp only [T]
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
    have he1 : (((k : ℤ) + 2) * ((k : ℤ) + 2 + 1) / 2).natAbs = (k + 2) * (k + 3) / 2 := by
      rw [show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by push_cast; rfl,
        show ((k + 2 : ℕ) : ℤ) + 1 = ((k + 3 : ℕ) : ℤ) by push_cast; ring,
        ← Nat.cast_mul, ← Int.ofNat_two, ← Int.natCast_div, Int.natAbs_natCast]
    have he2 : (((k : ℤ) + 2) * ((k : ℤ) + 2 - 1) / 2).natAbs = (k + 2) * (k + 1) / 2 := by
      rw [show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by push_cast; rfl,
        show ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
        ← Nat.cast_mul, ← Int.ofNat_two, ← Int.natCast_div, Int.natAbs_natCast]
    rw [he1, he2]
    have htri1 : k + 3 ≤ (k + 2) * (k + 3) / 2 :=
      (Nat.le_div_iff_mul_le two_pos).mpr (by nlinarith)
    have htri2 : 1 ≤ (k + 2) * (k + 1) / 2 :=
      (Nat.le_div_iff_mul_le two_pos).mpr (by nlinarith)
    have hrk : |r| ^ ((k + 2) * (k + 3) / 2) ≤ (1 / 2 : ℝ) ^ (k + 3) :=
      (pow_le_pow_of_le_one (abs_nonneg r) (by linarith) htri1).trans
        (pow_le_pow_left₀ (abs_nonneg r) hr _)
    have hsk : |s| ^ ((k + 2) * (k + 1) / 2) ≤ (1 / 1024 : ℝ) ^ 1 :=
      (pow_le_pow_of_le_one (abs_nonneg s) (by linarith) htri2).trans
        (pow_le_pow_left₀ (abs_nonneg s) hs 1)
    calc |r| ^ ((k + 2) * (k + 3) / 2) * |s| ^ ((k + 2) * (k + 1) / 2)
        ≤ (1 / 2 : ℝ) ^ (k + 3) * (1 / 1024 : ℝ) ^ 1 :=
          mul_le_mul hrk hsk (pow_nonneg (abs_nonneg s) _) (by positivity)
      _ = (1 / 8192 : ℝ) * (1 / 2 : ℝ) ^ k := by rw [pow_add]; ring
  have hs_tail1 : Summable fun k : ℕ ↦ (1 / 8192 : ℝ) * (1 / 2 : ℝ) ^ k :=
    summable_geometric_two.mul_left _
  have hnorm_tail1 := (Summable.of_norm_bounded hs_tail1 hdom_pos).norm
  have hle1 : |∑' k : ℕ, T (k + 2)| ≤ 1 / 4096 := by
    have h := (norm_tsum_le_tsum_norm hnorm_tail1).trans
      (hnorm_tail1.tsum_le_tsum hdom_pos hs_tail1)
    rw [Real.norm_eq_abs, tsum_mul_left, tsum_geometric_two] at h
    linarith
  have hdom_neg : ∀ k : ℕ, ‖T (-(k : ℤ) - 1)‖ ≤ (1 / 1024 : ℝ) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    dsimp only [T]
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
    have he1 : ((-(k : ℤ) - 1) * (-(k : ℤ) - 1 + 1) / 2).natAbs = k * (k + 1) / 2 := by
      rw [show (-(k : ℤ) - 1) * (-(k : ℤ) - 1 + 1) = (k : ℤ) * ((k : ℤ) + 1) by ring]
      exact tri_nat_div_two k
    have he2 : ((-(k : ℤ) - 1) * (-(k : ℤ) - 1 - 1) / 2).natAbs =
        (k + 1) * (k + 2) / 2 := by
      rw [show (-(k : ℤ) - 1) * (-(k : ℤ) - 1 - 1) =
        ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) + 1) by push_cast; ring]
      exact tri_nat_div_two (k + 1)
    rw [he1, he2]
    have hrk : |r| ^ (k * (k + 1) / 2) ≤ 1 := pow_le_one₀ (abs_nonneg r) (by linarith)
    have htri2 : k + 1 ≤ (k + 1) * (k + 2) / 2 :=
      (Nat.le_div_iff_mul_le two_pos).mpr (by nlinarith)
    have hsk : |s| ^ ((k + 1) * (k + 2) / 2) ≤ (1 / 1024 : ℝ) ^ (k + 1) :=
      (pow_le_pow_of_le_one (abs_nonneg s) (by linarith) htri2).trans
        (pow_le_pow_left₀ (abs_nonneg s) hs _)
    have hpow2 : (1 / 1024 : ℝ) ^ (k + 1) ≤ (1 / 1024 : ℝ) * (1 / 2 : ℝ) ^ k := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by norm_num) k)
        (by norm_num)
    calc |r| ^ (k * (k + 1) / 2) * |s| ^ ((k + 1) * (k + 2) / 2)
        ≤ 1 * (1 / 1024 : ℝ) ^ (k + 1) :=
          mul_le_mul hrk hsk (pow_nonneg (abs_nonneg s) _) zero_le_one
      _ = (1 / 1024 : ℝ) ^ (k + 1) := one_mul _
      _ ≤ (1 / 1024 : ℝ) * (1 / 2 : ℝ) ^ k := hpow2
  have hs_tail2 : Summable fun k : ℕ ↦ (1 / 1024 : ℝ) * (1 / 2 : ℝ) ^ k :=
    summable_geometric_two.mul_left _
  have hnorm_tail2 := (Summable.of_norm_bounded hs_tail2 hdom_neg).norm
  have hle2 : |∑' k : ℕ, T (-(k : ℤ) - 1)| ≤ 1 / 512 := by
    have h := (norm_tsum_le_tsum_norm hnorm_tail2).trans
      (hnorm_tail2.tsum_le_tsum hdom_neg hs_tail2)
    rw [Real.norm_eq_abs, tsum_mul_left, tsum_geometric_two] at h
    linarith
  have hsub : (1 + r + ∑' k : ℕ, T (k + 2)) + (∑' k : ℕ, T (-(k : ℤ) - 1)) - (1 + r) =
      (∑' k : ℕ, T (k + 2)) + ∑' k : ℕ, T (-(k : ℤ) - 1) := by ring
  rw [hsub]
  exact (abs_add_le _ _).trans (by linarith)

/-- Counterexample showing that printed `\eqref{2.1}` of Lemma 2.2 fails when the omitted
condition `x * y = q ^ 10` is dropped, even with `‖q‖ < 1`, `q ≠ 0`, `‖x * y‖ < 1`, `x ≠ 0`,
`y ≠ 0`, and nonvanishing denominators. -/
theorem erratum_lemma22_i_false :
    ∃ q x y : ℂ, ‖q‖ < 1 ∧ q ≠ 0 ∧ ‖x * y‖ < 1 ∧ x ≠ 0 ∧ y ≠ 0 ∧
      ramanujanF x y ≠ 0 ∧ phi (-(q ^ 5)) ≠ 0 ∧
      phi (q ^ 5) / phi (-(q ^ 5)) + ramanujanF (-x) (-y) / ramanujanF x y ≠
        2 * ramanujanF (x * q ^ 5) (y * q ^ 5) ^ 2 / (phi (-(q ^ 5)) * ramanujanF x y) := by
  let q : ℂ := (1 / 4 : ℝ)
  let x : ℂ := (3 / 4 : ℝ)
  let y : ℂ := (3 / 4 : ℝ)
  have hq : ‖q‖ < 1 := by norm_num [q]
  have hq0 : q ≠ 0 := by norm_num [q]
  have hxy : ‖x * y‖ < 1 := by norm_num [x, y]
  have hx0 : x ≠ 0 := by norm_num [x]
  have hy0 : y ≠ 0 := by norm_num [y]
  have hf : ramanujanF x y ≠ 0 := by
    rw [show x = (3 / 4 : ℂ) by norm_num [x], show y = (3 / 4 : ℂ) by norm_num [y], ← phi_def]
    exact phi_ne_zero (by norm_num)
  have hq5_norm : ‖q ^ 5‖ < 1 := norm_pow_lt_one_me hq (by decide : 5 ≠ 0)
  have hphi5n : phi (-(q ^ 5)) ≠ 0 := phi_neg_ne_zero hq5_norm
  refine ⟨q, x, y, hq, hq0, hxy, hx0, hy0, hf, hphi5n, ?_⟩
  intro hfalse
  field_simp [hphi5n, hf] at hfalse
  have hmul_re := congrArg Complex.re hfalse
  have hq5R : ((1 / 4 : ℝ) ^ 5) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hxR : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hrR : (3 / 4096 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hq5_abs : |((1 / 4 : ℝ) ^ 5)| < 1 := by norm_num
  have hx_abs : |(3 / 4 : ℝ)| < 1 := by norm_num
  have hr_abs : |(3 / 4096 : ℝ)| < 1 := by norm_num
  have hq5n_abs : |-((1 / 4 : ℝ) ^ 5)| < 1 := by norm_num
  have hxn_abs : |-(3 / 4 : ℝ)| < 1 := by norm_num
  have hLHS :
      (phi (q ^ 5) * ramanujanF x y + phi (-(q ^ 5)) * ramanujanF (-x) (-y)).re =
        phiReal ((1 / 4) ^ 5) * phiReal (3 / 4) +
          phiReal (-((1 / 4) ^ 5)) * phiReal (-(3 / 4)) := by
    have hq5nC : -(q ^ 5) = ((-((1 / 4 : ℝ) ^ 5) : ℝ) : ℂ) := by norm_num [q]
    have hq5C : q ^ 5 = (((1 / 4 : ℝ) ^ 5 : ℝ) : ℂ) := by norm_num [q]
    have hxyC : ramanujanF x y = phi ((3 / 4 : ℝ) : ℂ) := rfl
    have hnxyC : ramanujanF (-x) (-y) = phi ((-(3 / 4 : ℝ) : ℝ) : ℂ) := by
      dsimp only [x, y]
      rw [← Complex.ofReal_neg, ← phi_def]
    rw [hq5nC, hq5C, hxyC, hnxyC, ← ofReal_phiReal hq5_abs, ← ofReal_phiReal hx_abs,
      ← ofReal_phiReal hq5n_abs, ← ofReal_phiReal hxn_abs, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
  have hRHS : (2 * ramanujanF (q ^ 5 * x) (q ^ 5 * y) ^ 2).re = 2 * phiReal (3 / 4096) ^ 2 := by
    have hrC : q ^ 5 * x = ((3 / 4096 : ℝ) : ℂ) := by norm_num [x, q]
    rw [hrC, ← phi_def, ← ofReal_phiReal hr_abs, show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hLHS, hRHS] at hmul_re
  have h1 : 1 < phiReal ((1 / 4) ^ 5) := one_lt_phiReal hq5R
  have h2 : 5 / 2 < phiReal (3 / 4) := by
    rw [phiReal_eq_one_add_two_tsum hx_abs]
    have hsum : Summable fun n : ℕ ↦ (3 / 4 : ℝ) ^ ((n + 1) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1))
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
    have hle : ∑ n ∈ ({0, 1} : Finset ℕ), (3 / 4 : ℝ) ^ ((n + 1) ^ 2) ≤
        ∑' n : ℕ, (3 / 4 : ℝ) ^ ((n + 1) ^ 2) :=
      hsum.sum_le_tsum {0, 1} fun _ _ ↦ by positivity
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at hle
    norm_num at hle
    linarith
  have h3 : 0 < phiReal (-(3 / 4)) := phiReal_neg_pos hxR
  have h4 : 0 < phiReal (-((1 / 4) ^ 5)) := phiReal_neg_pos hq5R
  have h5 : phiReal (3 / 4096) ≤ 4099 / 4093 := by
    rw [phiReal_eq_one_add_two_tsum hr_abs]
    have hsum : Summable fun n : ℕ ↦ (3 / 4096 : ℝ) ^ ((n + 1) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 4096 : ℝ) < 1))
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
    have hgeom : Summable fun n : ℕ ↦ (3 / 4096 : ℝ) ^ (n + 1) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 4096 : ℝ) < 1)).mul_left
        (3 / 4096 : ℝ) |>.congr fun n ↦ by rw [pow_succ']
    have hle : (∑' n : ℕ, (3 / 4096 : ℝ) ^ ((n + 1) ^ 2)) ≤
        ∑' n : ℕ, (3 / 4096 : ℝ) ^ (n + 1) :=
      hsum.tsum_le_tsum (fun n ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith))
        hgeom
    have hval : (∑' n : ℕ, (3 / 4096 : ℝ) ^ (n + 1)) = (3 / 4096 : ℝ) / (1 - 3 / 4096) := by
      have hcon : (fun n : ℕ ↦ (3 / 4096 : ℝ) ^ (n + 1)) =
          fun n : ℕ ↦ (3 / 4096 : ℝ) * (3 / 4096 : ℝ) ^ n := funext fun n ↦ by rw [pow_succ']
      rw [hcon, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
        ← div_eq_mul_inv]
    rw [hval] at hle
    norm_num at hle
    linarith
  have h6 : 0 ≤ phiReal (3 / 4096) := (phiReal_pos hrR).le
  have hRHS_lt : 2 * phiReal (3 / 4096) ^ 2 < 5 / 2 := by
    have hsq : phiReal (3 / 4096) ^ 2 ≤ (4099 / 4093 : ℝ) ^ 2 :=
      pow_le_pow_left₀ h6 h5 2
    nlinarith
  nlinarith

/-- Counterexample showing that printed `\eqref{2.2}` of Lemma 2.2 fails when the omitted
condition `x * y = q ^ 10` is dropped, even with `‖q‖ < 1`, `q ≠ 0`, `‖x * y‖ < 1`, `x ≠ 0`,
`y ≠ 0`, and nonvanishing denominators. -/
theorem erratum_lemma22_ii_false :
    ∃ q x y : ℂ, ‖q‖ < 1 ∧ q ≠ 0 ∧ ‖x * y‖ < 1 ∧ x ≠ 0 ∧ y ≠ 0 ∧
      ramanujanF x y ≠ 0 ∧ phi (-(q ^ 5)) ≠ 0 ∧
      phi (q ^ 5) / phi (-(q ^ 5)) - ramanujanF (-x) (-y) / ramanujanF x y ≠
        2 * x * ramanujanF (y / q ^ 5) (x * q ^ 15) ^ 2 / (phi (-(q ^ 5)) * ramanujanF x y) := by
  let q : ℂ := (1 / 4 : ℝ)
  let x : ℂ := (1 / 2 : ℝ)
  let y : ℂ := (-(1 / 1024 : ℝ))
  have hq : ‖q‖ < 1 := by norm_num [q]
  have hq0 : q ≠ 0 := by norm_num [q]
  have hxy : ‖x * y‖ < 1 := by norm_num [x, y]
  have hx0 : x ≠ 0 := by norm_num [x]
  have hy0 : y ≠ 0 := by norm_num [y]
  have hf : ramanujanF x y ≠ 0 := by
    have h := ramanujanF_pow_ne_zero (q := (1 / 2 : ℂ)) (by norm_num) 1 (-1) (by norm_num)
      (by norm_num) (by decide : 0 < 1) (by decide : 0 < 10)
    have h1 : (1 : ℂ) * (1 / 2 : ℂ) ^ 1 = x := by norm_num [x]
    have h2 : (-1 : ℂ) * (1 / 2 : ℂ) ^ 10 = y := by norm_num [y]
    rwa [h1, h2] at h
  have hq5_norm : ‖q ^ 5‖ < 1 := norm_pow_lt_one_me hq (by decide : 5 ≠ 0)
  have hphi5n : phi (-(q ^ 5)) ≠ 0 := phi_neg_ne_zero hq5_norm
  refine ⟨q, x, y, hq, hq0, hxy, hx0, hy0, hf, hphi5n, ?_⟩
  intro hfalse
  have hdiv : y / q ^ 5 = -1 := by norm_num [y, q]
  have hx15 : ‖x * q ^ 15‖ < 1 := by
    have : x * q ^ 15 = ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 15 : ℝ) := by norm_num [x, q]
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    norm_num
  rw [hdiv, ramanujanF_neg_one_left hx15, sq, zero_mul, mul_zero, zero_div] at hfalse
  field_simp [hphi5n, hf] at hfalse
  rw [mul_zero] at hfalse
  have hmul_re := congrArg Complex.re hfalse
  have hq5C : q ^ 5 = ((1 / 1024 : ℝ) : ℂ) := by norm_num [q]
  have hq5nC : -(q ^ 5) = ((-(1 / 1024 : ℝ) : ℝ) : ℂ) := by norm_num [q]
  have h1 := ramanujanF_re_approx (r := 1 / 2) (s := -(1 / 1024)) (by norm_num) (by norm_num)
  have h2 := ramanujanF_re_approx (r := -(1 / 2)) (s := 1 / 1024) (by norm_num) (by norm_num)
  have h3 :=
    ramanujanF_re_approx (r := -(1 / 1024)) (s := -(1 / 1024)) (by norm_num) (by norm_num)
  have hphi5R : phiReal (1 / 1024) > 1 := one_lt_phiReal (by constructor <;> norm_num)
  have him_zero : ∀ {r s : ℝ}, |r * s| < 1 → (ramanujanF (r : ℂ) (s : ℂ)).im = 0 := by
    intro r s hrs
    rw [ramanujanF_def]
    have hc : (fun n : ℤ ↦ (r : ℂ) ^ (n * (n + 1) / 2) * (s : ℂ) ^ (n * (n - 1) / 2)) =
        fun n : ℤ ↦ (((r ^ (n * (n + 1) / 2) * s ^ (n * (n - 1) / 2) : ℝ) : ℂ)) :=
      funext fun n ↦ by push_cast; rfl
    rw [hc, ← Complex.ofReal_tsum, Complex.ofReal_im]
  have him_xy : (ramanujanF x y).im = 0 := by
    have hxC : x = ((1 / 2 : ℝ) : ℂ) := by norm_num [x]
    have hyC : y = ((-(1 / 1024 : ℝ) : ℝ) : ℂ) := by norm_num [y]
    rw [hxC, hyC]
    exact him_zero (by norm_num)
  have him_nxy : (ramanujanF (-x) (-y)).im = 0 := by
    have hnx : -x = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by norm_num [x]
    have hny : -y = ((1 / 1024 : ℝ) : ℂ) := by norm_num [y]
    rw [hnx, hny]
    exact him_zero (by norm_num)
  have him_p5 : (phi (q ^ 5)).im = 0 := by
    rw [hq5C, ← ofReal_phiReal (by norm_num : |(1 / 1024 : ℝ)| < 1), Complex.ofReal_im]
  have him_pn5 : (phi (-(q ^ 5))).im = 0 := by
    rw [hq5nC, ← ofReal_phiReal (by norm_num : |(-(1 / 1024 : ℝ))| < 1), Complex.ofReal_im]
  rw [Complex.sub_re, Complex.mul_re, Complex.mul_re, Complex.zero_re, him_p5, him_xy,
    him_nxy, him_pn5] at hmul_re
  simp only [mul_zero, sub_zero] at hmul_re
  have hre_p5 : (phi (q ^ 5)).re = phiReal (1 / 1024) := by
    rw [hq5C, ← phiReal_def]
  have hre_pn5 : (phi (-(q ^ 5))).re = (ramanujanF ((-(1 / 1024 : ℝ) : ℝ) : ℂ)
      ((-(1 / 1024 : ℝ) : ℝ) : ℂ)).re := by
    rw [hq5nC, phi_def]
  have hre_xy : (ramanujanF x y).re =
      (ramanujanF ((1 / 2 : ℝ) : ℂ) ((-(1 / 1024 : ℝ) : ℝ) : ℂ)).re := by
    have hxC : x = ((1 / 2 : ℝ) : ℂ) := by norm_num [x]
    have hyC : y = ((-(1 / 1024 : ℝ) : ℝ) : ℂ) := by norm_num [y]
    rw [hxC, hyC]
  have hre_nxy : (ramanujanF (-x) (-y)).re =
      (ramanujanF ((-(1 / 2 : ℝ) : ℝ) : ℂ) ((1 / 1024 : ℝ) : ℂ)).re := by
    have hnx : -x = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by norm_num [x]
    have hny : -y = ((1 / 1024 : ℝ) : ℂ) := by norm_num [y]
    rw [hnx, hny]
  rw [hre_p5, hre_pn5, hre_xy, hre_nxy] at hmul_re
  rw [abs_sub_le_iff] at h1 h2 h3
  have ha1 : 149 / 100 < (ramanujanF ((1 / 2 : ℝ) : ℂ) ((-(1 / 1024 : ℝ) : ℝ) : ℂ)).re := by
    linarith
  have ha2_lo : 0 < (ramanujanF ((-(1 / 2 : ℝ) : ℝ) : ℂ) ((1 / 1024 : ℝ) : ℂ)).re := by
    linarith
  have ha2_hi : (ramanujanF ((-(1 / 2 : ℝ) : ℝ) : ℂ) ((1 / 1024 : ℝ) : ℂ)).re < 51 / 100 := by
    linarith
  have ha3_lo : 0 < (ramanujanF ((-(1 / 1024 : ℝ) : ℝ) : ℂ)
      ((-(1 / 1024 : ℝ) : ℝ) : ℂ)).re := by linarith
  have ha3_hi : (ramanujanF ((-(1 / 1024 : ℝ) : ℝ) : ℂ)
      ((-(1 / 1024 : ℝ) : ℝ) : ℂ)).re < 101 / 100 := by linarith
  nlinarith

/-- Counterexample showing that printed `\eqref{2.3}` of Lemma 2.2 (with `-` instead of `+` on
the LHS) fails even when all hypotheses of `lemma22_iii` hold. -/
theorem erratum_lemma22_iii_false :
    ∃ x y : ℂ, ‖x * y‖ < 1 ∧ x ≠ 0 ∧ y ≠ 0 ∧ ramanujanF (y / x) (x ^ 3 * y) ≠ 0 ∧
      phi (x * y) ≠ 0 ∧
      2 * x * psi (x ^ 2 * y ^ 2) / phi (x * y) -
          ramanujanF (x ^ 2) (y ^ 2) / ramanujanF (y / x) (x ^ 3 * y) ≠
        ramanujanF x y ^ 2 / (phi (x * y) * ramanujanF (y / x) (x ^ 3 * y)) := by
  let x : ℂ := 1 / 2
  let y : ℂ := 1 / 4
  have hxy : ‖x * y‖ < 1 := by norm_num [x, y]
  have hx0 : x ≠ 0 := by norm_num [x]
  have hy0 : y ≠ 0 := by norm_num [y]
  have hf : ramanujanF (y / x) (x ^ 3 * y) ≠ 0 := by
    have h := ramanujanF_pow_ne_zero (q := (1 / 2 : ℂ)) (by norm_num) 1 1 (by norm_num)
      (by norm_num) (by decide : 0 < 1) (by decide : 0 < 5)
    have h1 : (1 : ℂ) * (1 / 2 : ℂ) ^ 1 = y / x := by norm_num [x, y]
    have h2 : (1 : ℂ) * (1 / 2 : ℂ) ^ 5 = x ^ 3 * y := by norm_num [x, y]
    rwa [h1, h2] at h
  have hphi : phi (x * y) ≠ 0 := phi_ne_zero hxy
  refine ⟨x, y, hxy, hx0, hy0, hf, hphi, ?_⟩
  intro hfalse
  have htrue := lemma22_iii hxy hx0 hy0 hf
  have hdiff : 2 * (ramanujanF (x ^ 2) (y ^ 2) / ramanujanF (y / x) (x ^ 3 * y)) = 0 := by
    linear_combination htrue - hfalse
  have hnum : ramanujanF (x ^ 2) (y ^ 2) ≠ 0 := by
    have h := ramanujanF_pow_ne_zero (q := (1 / 2 : ℂ)) (by norm_num) 1 1 (by norm_num)
      (by norm_num) (by decide : 0 < 2) (by decide : 0 < 4)
    have h1 : (1 : ℂ) * (1 / 2 : ℂ) ^ 2 = x ^ 2 := by norm_num [x]
    have h2 : (1 : ℂ) * (1 / 2 : ℂ) ^ 4 = y ^ 2 := by norm_num [y]
    rwa [h1, h2] at h
  exact mul_ne_zero two_ne_zero (div_ne_zero hnum hf) hdiff

/-- Counterexample showing that printed `\eqref{2.4}` of Lemma 2.2 fails when the omitted
condition `x * y = z * w` is dropped, even with `‖x * y‖ < 1`, `‖z * w‖ < 1`, nonzero inputs, and
nonvanishing denominator factors. -/
theorem erratum_lemma22_iv_false :
    ∃ x y z w n : ℂ, ‖x * y‖ < 1 ∧ ‖z * w‖ < 1 ∧
      x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ w ≠ 0 ∧ n ≠ 0 ∧
      ramanujanF (-x) (-y) * ramanujanF (-z) (-w) *
          ramanujanF (-x * n) (-y / n) * ramanujanF (-z * n) (-w / n) ≠ 0 ∧
      ramanujanF x y * ramanujanF z w *
          ramanujanF (x * n) (y / n) * ramanujanF (z * n) (w / n) /
          (ramanujanF (-x) (-y) * ramanujanF (-z) (-w) *
            ramanujanF (-x * n) (-y / n) * ramanujanF (-z * n) (-w / n)) - 1 ≠
        2 * x * ramanujanF (z / x) (x * w) * ramanujanF (w / (x * n)) (x * z * n) *
          ramanujanF n (x * y / n) * psi (x * y) /
          (ramanujanF (-x) (-y) * ramanujanF (-z) (-w) *
            ramanujanF (-x * n) (-y / n) * ramanujanF (-z * n) (-w / n)) := by
  let x : ℂ := (1 / 4 : ℝ)
  let y : ℂ := (1 / 4 : ℝ)
  let z : ℂ := (1 / 4 : ℝ)
  let w : ℂ := (-(1 / 4 : ℝ))
  let n : ℂ := 1
  have hxy : ‖x * y‖ < 1 := by norm_num [x, y]
  have hzw : ‖z * w‖ < 1 := by norm_num [z, w]
  have hx0 : x ≠ 0 := by norm_num [x]
  have hy0 : y ≠ 0 := by norm_num [y]
  have hz0 : z ≠ 0 := by norm_num [z]
  have hw0 : w ≠ 0 := by norm_num [w]
  have hn0 : n ≠ 0 := by norm_num [n]
  have hpn : ramanujanF (-x) (-y) ≠ 0 := by
    rw [show ramanujanF (-x) (-y) = phi (-((1 / 4 : ℝ) : ℂ)) by
      dsimp only [x, y]
      rw [← phi_def]]
    exact phi_neg_ne_zero (by rw [Complex.norm_real, Real.norm_eq_abs]; norm_num)
  have hzw_ne : ramanujanF (-z) (-w) ≠ 0 := by
    have h := ramanujanF_pow_ne_zero (q := (1 / 4 : ℂ)) (by norm_num) (-1) 1 (by norm_num)
      (by norm_num) (by decide : 0 < 1) (by decide : 0 < 1)
    have h1 : (-1 : ℂ) * (1 / 4 : ℂ) ^ 1 = -z := by norm_num [z]
    have h2 : (1 : ℂ) * (1 / 4 : ℂ) ^ 1 = -w := by norm_num [w]
    rwa [h1, h2] at h
  have hden : ramanujanF (-x) (-y) * ramanujanF (-z) (-w) *
      ramanujanF (-x * n) (-y / n) * ramanujanF (-z * n) (-w / n) ≠ 0 := by
    simp only [n, mul_one, div_one]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hpn hzw_ne) hpn) hzw_ne
  refine ⟨x, y, z, w, n, hxy, hzw, hx0, hy0, hz0, hw0, hn0, hden, ?_⟩
  intro hfalse
  have hneg1 : w / (x * n) = -1 := by norm_num [w, x, n]
  have hxz1 : ‖x * z * n‖ < 1 := by norm_num [x, z, n]
  rw [hneg1, ramanujanF_neg_one_left hxz1, mul_zero, zero_mul, zero_mul, zero_div] at hfalse
  have hzw_eq : ramanujanF z w = ramanujanF (-z) (-w) := by
    rw [ramanujanF_comm]
    congr 1; norm_num [z, w]
  have hn_simp1 : ramanujanF (x * n) (y / n) = ramanujanF x y := by simp [n]
  have hn_simp2 : ramanujanF (z * n) (w / n) = ramanujanF (-z) (-w) := by
    simp only [n, mul_one, div_one, hzw_eq]
  have hn_simp3 : ramanujanF (-x * n) (-y / n) = ramanujanF (-x) (-y) := by simp [n]
  have hn_simp4 : ramanujanF (-z * n) (-w / n) = ramanujanF (-z) (-w) := by simp [n]
  rw [hzw_eq, hn_simp1, hn_simp2, hn_simp3, hn_simp4] at hfalse
  have hratio : ramanujanF x y * ramanujanF (-z) (-w) * ramanujanF x y * ramanujanF (-z) (-w) /
      (ramanujanF (-x) (-y) * ramanujanF (-z) (-w) *
        ramanujanF (-x) (-y) * ramanujanF (-z) (-w)) =
      phi ((1 / 4 : ℝ) : ℂ) ^ 2 / phi (-(1 / 4 : ℝ) : ℂ) ^ 2 := by
    have hp1 : ramanujanF x y = phi ((1 / 4 : ℝ) : ℂ) := rfl
    have hp2 : ramanujanF (-x) (-y) = phi (-(1 / 4 : ℝ) : ℂ) := by
      have h1 : -x = (-(1 / 4 : ℝ) : ℂ) := by norm_num [x]
      have h2 : -y = (-(1 / 4 : ℝ) : ℂ) := by norm_num [y]
      rw [h1, h2, ← phi_def]
    rw [hp1, hp2]
    field_simp [hpn, hzw_ne]
  rw [hratio, sub_eq_zero] at hfalse
  have hqR : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have h14 : |(1 / 4 : ℝ)| < 1 := by norm_num
  have hreal : ((phiReal (1 / 4) : ℂ) ^ 2) / ((phiReal (-(1 / 4)) : ℂ) ^ 2) = 1 := by
    rw [ofReal_phiReal h14, ofReal_phiReal (by simpa using h14)]
    simpa [Complex.ofReal_neg] using hfalse
  have hreal' : phiReal (1 / 4) ^ 2 / phiReal (-(1 / 4)) ^ 2 = 1 := by
    apply Complex.ofReal_inj.mp
    push_cast
    exact hreal
  have hlt := phiReal_neg_lt_phiReal hqR
  have hpos_neg := phiReal_neg_pos hqR
  have hsq : phiReal (-(1 / 4)) ^ 2 < phiReal (1 / 4) ^ 2 := by nlinarith
  have hden_pos : 0 < phiReal (-(1 / 4)) ^ 2 := sq_pos_of_pos hpos_neg
  rw [div_eq_one_iff_eq hden_pos.ne'] at hreal'
  linarith

/-- Counterexample showing that the printed equation of Theorem 4.1 (with
`- 8 (1 - α)^{1/2} (1 - β)^{1/2}` on the LHS and `- 2 m^2 α^{1/2} β^{1/2}` on the RHS) is false
for `HasModularDegree 5 α β`, witnessed at `q = 1 / 2`. -/
theorem erratum_thm41_printed_false :
    ∃ α β : ℝ, HasModularDegree 5 α β ∧
      let m : ℝ := modularMultiplier α β
      m ^ 2 + 1 - 2 * m + 8 * ((1 - β) ^ 5 / (1 - α)) ^ (1 / 8 : ℝ) -
          8 * (1 - α) ^ (1 / 2 : ℝ) * (1 - β) ^ (1 / 2 : ℝ) ≠
        m ^ 2 * α + β - 2 * m ^ 2 * α ^ (1 / 2 : ℝ) * β ^ (1 / 2 : ℝ) +
          8 * (α * β ^ 3 * (1 - β) ^ 5 / (1 - α)) ^ (1 / 8 : ℝ) := by
  let q : ℝ := 1 / 2
  have hq : q ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num [q]
  have hq5 : q ^ 5 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨pow_pos hq.1 5, pow_lt_one₀ hq.1.le hq.2 (by decide : 5 ≠ 0)⟩
  let α : ℝ := jacobiModulus q
  let β : ℝ := jacobiModulus (q ^ 5)
  have hdeg : HasModularDegree 5 α β := hasModularDegree_jacobiModulus hq (by decide : 0 < 5)
  refine ⟨α, β, hdeg, ?_⟩
  dsimp only
  intro hprinted
  have htrue := modular_eq_deg5 hdeg
  let m : ℝ := modularMultiplier α β
  have hdiff : 8 * (1 - β) ^ (1 / 2 : ℝ) * ((1 - β) ^ (1 / 2 : ℝ) - (1 - α) ^ (1 / 2 : ℝ)) +
      2 * m * (m - 1) * α ^ (1 / 2 : ℝ) * β ^ (1 / 2 : ℝ) = 0 := by
    have hsub :
        (m ^ 2 + 1 - 2 * m + 8 * ((1 - β) ^ 5 / (1 - α)) ^ (1 / 8 : ℝ) -
            8 * (1 - α) ^ (1 / 2 : ℝ) * (1 - β) ^ (1 / 2 : ℝ)) -
          (m ^ 2 + 1 - 2 * m + 8 * ((1 - β) ^ 5 / (1 - α)) ^ (1 / 8 : ℝ) - 8 * (1 - β)) =
        (m ^ 2 * α + β - 2 * m ^ 2 * α ^ (1 / 2 : ℝ) * β ^ (1 / 2 : ℝ) +
            8 * (α * β ^ 3 * (1 - β) ^ 5 / (1 - α)) ^ (1 / 8 : ℝ)) -
          (m ^ 2 * α + β - 2 * m * α ^ (1 / 2 : ℝ) * β ^ (1 / 2 : ℝ) +
            8 * (α * β ^ 3 * (1 - β) ^ 5 / (1 - α)) ^ (1 / 8 : ℝ)) := by
      rw [hprinted, htrue]
    have h1β_sq : 1 - β = (1 - β) ^ (1 / 2 : ℝ) * (1 - β) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt (sub_nonneg.mpr (jacobiModulus_lt_one hq5).le)]
    linear_combination hsub - 8 * h1β_sq
  have hα0 : 0 < α := jacobiModulus_pos hq
  have hα1 : α < 1 := jacobiModulus_lt_one hq
  have hβ0 : 0 < β := jacobiModulus_pos hq5
  have hβ1 : β < 1 := jacobiModulus_lt_one hq5
  have hrat_pos : 0 < hypergeomZ (1 - α) / hypergeomZ α :=
    div_pos (hypergeomZ_pos (sub_nonneg.mpr hα1.le) (sub_lt_self 1 hα0))
      (hypergeomZ_pos hα0.le hα1)
  have hrat_lt : hypergeomZ (1 - α) / hypergeomZ α < hypergeomZ (1 - β) / hypergeomZ β := by
    rw [hasModularDegree_iff] at hdeg
    have hmod := hdeg.2.2.2.2
    push_cast at hmod
    linarith
  have hβα : β < α := by
    by_contra hle
    have hαβ : α ≤ β := not_lt.mp hle
    have hanti := strictAntiOn_hypergeomZ_one_sub_div.antitoneOn
      ⟨hα0, hα1⟩ ⟨hβ0, hβ1⟩ hαβ
    linarith
  have h1α_lt : 1 - α < 1 - β := by linarith
  have hsqrt_lt : (1 - α) ^ (1 / 2 : ℝ) < (1 - β) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_lt_sqrt (sub_nonneg.mpr hα1.le) h1α_lt
  have hm_lt : 1 < m := by
    have hm_eq : m = phiReal q ^ 2 / phiReal (q ^ 5) ^ 2 :=
      modularMultiplier_jacobiModulus hq (by decide : 0 < 5)
    have hsum1 : Summable fun n : ℕ ↦ q ^ ((n + 1) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        (summable_geometric_of_lt_one hq.1.le hq.2)
      exact pow_le_pow_of_le_one hq.1.le hq.2.le (by nlinarith)
    have hsum5 : Summable fun n : ℕ ↦ (q ^ 5) ^ ((n + 1) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        (summable_geometric_of_lt_one hq5.1.le hq5.2)
      exact pow_le_pow_of_le_one hq5.1.le hq5.2.le (by nlinarith)
    have hlt_tsum : (∑' n : ℕ, (q ^ 5) ^ ((n + 1) ^ 2)) < ∑' n : ℕ, q ^ ((n + 1) ^ 2) := by
      refine hsum5.tsum_lt_tsum (i := 0) (fun n ↦ ?_) (by norm_num [q]) hsum1
      exact pow_le_pow_left₀ hq5.1.le (by norm_num [q]) _
    have hphi_lt : phiReal (q ^ 5) < phiReal q := by
      rw [phiReal_eq_one_add_two_tsum (by rw [abs_of_pos hq5.1]; exact hq5.2),
        phiReal_eq_one_add_two_tsum (by rw [abs_of_pos hq.1]; exact hq.2)]
      linarith
    have hsq_lt : phiReal (q ^ 5) ^ 2 < phiReal q ^ 2 := by
      have hp5 := phiReal_pos hq5
      have hp1 := phiReal_pos hq
      nlinarith
    rw [hm_eq, one_lt_div (sq_pos_of_pos (phiReal_pos hq5))]
    exact hsq_lt
  have hterm1 : 0 < 8 * (1 - β) ^ (1 / 2 : ℝ) *
      ((1 - β) ^ (1 / 2 : ℝ) - (1 - α) ^ (1 / 2 : ℝ)) := by
    have h1β_pos : 0 < (1 - β) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (sub_pos.mpr hβ1) _
    have hsub_pos : 0 < (1 - β) ^ (1 / 2 : ℝ) - (1 - α) ^ (1 / 2 : ℝ) := sub_pos.mpr hsqrt_lt
    positivity
  have hterm2 : 0 < 2 * m * (m - 1) * α ^ (1 / 2 : ℝ) * β ^ (1 / 2 : ℝ) := by
    have hα_pos : 0 < α ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hα0 _
    have hβ_pos : 0 < β ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hβ0 _
    have hm1 : 0 < m - 1 := sub_pos.mpr hm_lt
    have hm0 : 0 < m := by linarith
    positivity
  linarith

end Papers.arxiv_2604_22267
