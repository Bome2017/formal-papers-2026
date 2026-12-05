module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taro Kimura, "Determinantal formulas for
   Sklyanin-Whittaker integrals", arXiv:2603.12438 (v1), https://arxiv.org/abs/2603.12438.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12438.LaurentVandermonde

/-!
# Rosengren--Schlosser Elliptic Vandermonde Determinant for Type $A_{n-1}$

Proposition 2.11(a) (`rosengren_schlosser_A`) of Taro Kimura, *Determinantal formulas for
Sklyanin--Whittaker integrals* (`arXiv:2603.12438v1`, eq. 2.35a).
-/

@[expose] public section

namespace Papers.arxiv_2603_12438

open Complex Filter Set Topology
open scoped BigOperators Real

/-- **Proposition 2.11(a)**: Rosengren--Schlosser type-$A_{n-1}$ elliptic Vandermonde
determinant identity (eq. 2.35a, `1 ≤ n`). -/
theorem rosengren_schlosser_A {n : ℕ} (hn : 1 ≤ n) {q t : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (ht : t ≠ 0) {x : Fin n → ℂ} (hx : ∀ i, x i ≠ 0) :
    (Matrix.of fun i j : Fin n ↦
      x i ^ j.1 * thetaQ (q ^ n) ((-1 : ℂ) ^ (n - 1) * q ^ j.1 * t * x i ^ n)).det =
      (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ n) (q ^ n)) ^ n *
        thetaQ q (t * ∏ i : Fin n, x i) * ellipticVandermondeA q x := by
  have hn₀ : n ≠ 0 := by omega
  have hqn : ‖q ^ n‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hn₀
  have hqn₀ : q ^ n ≠ 0 := pow_ne_zero n hq₀
  obtain ⟨τ, hτ, hqτ⟩ := exists_tau_of_norm_lt_one hq hq₀
  let LHS : (Fin n → ℂ) → ℂ → ℂ := fun y s ↦
    (Matrix.of fun i j : Fin n ↦
      y i ^ j.1 * thetaQ (q ^ n) ((-1 : ℂ) ^ (n - 1) * q ^ j.1 * s * y i ^ n)).det
  let RHS : (Fin n → ℂ) → ℂ → ℂ := fun y s ↦
    (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ n) (q ^ n)) ^ n *
      thetaQ q (s * ∏ i : Fin n, y i) * ellipticVandermondeA q y
  -- Step 1: Root-of-unity specialization `x₀ i = exp (2π i * i / n)` for all `s ≠ 0`
  let ζ : ℂ := cexp (2 * π * I / n)
  let x₀ : Fin n → ℂ := fun i ↦ ζ ^ i.1
  have hζ_pow (r : ℕ) : ζ ^ r = cexp (2 * π * I * r / n) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hζn : ζ ^ n = 1 := by
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀
    rw [hζ_pow, show (2 : ℂ) * π * I * n / n = 2 * π * I by field_simp [hnC],
      Complex.exp_two_pi_mul_I]
  have hx₀_ne (i : Fin n) : x₀ i ≠ 0 := pow_ne_zero _ (exp_ne_zero _)
  have hbase_all_s : ∀ s : ℂ, LHS x₀ s = RHS x₀ s := by
    intro s
    have hxn (i : Fin n) : x₀ i ^ n = 1 := by
      dsimp only [x₀]
      rw [← pow_mul, mul_comm i.1 n, pow_mul, hζn, one_pow]
    have hL : LHS x₀ s =
        thetaQ q ((-1 : ℂ) ^ (n - 1) * s) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x₀ j - x₀ i) := by
      simp only [LHS, hxn, mul_one]
      have hmat : (Matrix.of fun i j : Fin n ↦
            x₀ i ^ j.1 * thetaQ (q ^ n) ((-1 : ℂ) ^ (n - 1) * q ^ j.1 * s)) =
          Matrix.of fun i j : Fin n ↦
            thetaQ (q ^ n) ((-1 : ℂ) ^ (n - 1) * s * q ^ j.1) * Matrix.vandermonde x₀ i j := by
        ext i j
        simp only [Matrix.of_apply, Matrix.vandermonde_apply]
        rw [show (-1 : ℂ) ^ (n - 1) * q ^ j.1 * s = (-1 : ℂ) ^ (n - 1) * s * q ^ j.1 by ring,
          mul_comm]
      rw [hmat, Matrix.det_mul_row, prod_thetaQ_mul_pow hq hn, Matrix.det_vandermonde]
    have hprod_x₀ : (∏ i : Fin n, x₀ i) = (-1 : ℂ) ^ (n - 1) := by
      dsimp only [x₀]
      rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) n,
        Finset.sum_range_id, hζ_pow]
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm : 1 ≤ m := by omega
        have hdiv : (m + m) * (m + m - 1) / 2 = m * (2 * m - 1) := by
          have h1 : (m + m) * (m + m - 1) = 2 * (m * (2 * m - 1)) := by
            rw [show m + m - 1 = 2 * m - 1 by omega]; ring
          rw [h1, Nat.mul_div_right _ (by positivity)]
        rw [hdiv, show (2 : ℂ) * π * I * ↑(m * (2 * m - 1)) / ↑(m + m) =
          ((2 * m - 1 : ℕ) : ℂ) * (π * I) by
            have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            push_cast; field_simp [hmC]; ring,
          Complex.exp_nat_mul, Complex.exp_pi_mul_I, show m + m - 1 = 2 * m - 1 by omega]
      · have hdiv : (2 * m + 1) * (2 * m + 1 - 1) / 2 = (2 * m + 1) * m := by
          rw [show 2 * m + 1 - 1 = 2 * m by omega,
            show (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) by ring,
            Nat.mul_div_right _ (by positivity)]
        rw [hdiv, show (2 : ℂ) * π * I * ↑((2 * m + 1) * m) / ↑(2 * m + 1) =
          (m : ℂ) * (2 * π * I) by push_cast at hnC ⊢; field_simp [hnC],
          Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow,
          show 2 * m + 1 - 1 = 2 * m by omega, pow_mul, neg_one_sq, one_pow]
    have hW : ellipticVandermondeA q x₀ =
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x₀ j - x₀ i)) *
          (TauCeti.qPochhammerInf (q ^ n) (q ^ n) / TauCeti.qPochhammerInf q q) ^ n := by
      conv_lhs =>
        simp only [ellipticVandermondeA_def, thetaQ_def,
          TauCeti.qTheta_eq_qPochhammerInf_mul hq, TauCeti.qPochhammerInf_def]
      have hfac (i j : Fin n) :
          x₀ j * ((1 - x₀ i / x₀ j) * (∏' m, (1 - q ^ (m + 1) * (x₀ i / x₀ j))) *
            ((1 - q * (x₀ i / x₀ j)⁻¹) * ∏' m, (1 - q ^ (m + 1) * (q * (x₀ i / x₀ j)⁻¹)))) =
          (x₀ j * (1 - x₀ i / x₀ j)) *
            (TauCeti.qPochhammerInf (q * (ζ ^ i.1 / ζ ^ j.1)) q *
              TauCeti.qPochhammerInf (q * (ζ ^ j.1 / ζ ^ i.1)) q) := by
        simp only [TauCeti.qPochhammerInf_def, x₀, inv_div]
        have hs1 := (TauCeti.tprod_one_sub_pow_mul_eq hq (ζ ^ i.1 / ζ ^ j.1)).symm
        rw [← hs1]; ring
      simp_rw [hfac]
      have hsplit_all :
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (x₀ j * (1 - x₀ i / x₀ j)) *
              (TauCeti.qPochhammerInf (q * (ζ ^ i.1 / ζ ^ j.1)) q *
                TauCeti.qPochhammerInf (q * (ζ ^ j.1 / ζ ^ i.1)) q)) =
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, x₀ j * (1 - x₀ i / x₀ j)) *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              TauCeti.qPochhammerInf (q * (ζ ^ i.1 / ζ ^ j.1)) q *
                TauCeti.qPochhammerInf (q * (ζ ^ j.1 / ζ ^ i.1)) q := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_mul_distrib
      rw [hsplit_all, ← prod_Ioi_sub_symm_eq x₀ hx₀_ne]
      congr 1
      simpa only [ζ] using prod_Ioi_qPochhammer_rootOfUnity hn hq
    dsimp only [RHS]
    rw [hL, hprod_x₀, hW]
    have hqp1 : TauCeti.qPochhammerInf q q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have hqp2 : TauCeti.qPochhammerInf (q ^ n) (q ^ n) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqn hqn
    rw [mul_comm s ((-1 : ℂ) ^ (n - 1)), div_pow, div_pow]
    field_simp [hqp1, hqp2]
  -- Step 2: Generic tuples `y` via coordinate-by-coordinate elliptic Liouville
  let GenA : (Fin n → ℂ) → Prop := fun y ↦
    (∀ i, y i ≠ 0) ∧
    (∀ i j, i ≠ j → ∀ r : ℤ, y i / y j ≠ q ^ r) ∧
    (∀ i (m : Fin n), y i ≠ x₀ m → ∀ r : ℤ, y i ≠ q ^ r * x₀ m) ∧
    (∀ i (m : Fin n), i ≠ m → y i ≠ x₀ m)
  have hx₀_div_ne : ∀ a b : Fin n, a ≠ b → ∀ r : ℤ, x₀ a / x₀ b ≠ q ^ r := by
    intro a b hab r hr
    have hnorm := congrArg norm hr
    have hunit : ‖x₀ a / x₀ b‖ = 1 := by
      simp only [x₀, norm_div, norm_pow, ζ,
        show 2 * π * I / (n : ℂ) = (((2 * Real.pi / n : ℝ) : ℂ)) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_pow, div_one]
    rw [hunit, norm_zpow] at hnorm
    rcases lt_trichotomy r 0 with hr0 | rfl | hr0
    · have : 1 < ‖q‖ ^ r := one_lt_norm_zpow_of_neg hq hq₀ hr0; linarith
    · simp only [zpow_zero] at hr
      have heq : x₀ a = x₀ b := (div_eq_one_iff_eq (hx₀_ne b)).mp hr
      simp only [x₀, hζ_pow] at heq
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀
      have h2piI : (2 : ℂ) * π * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have hint : (a.1 : ℤ) - b.1 = k * n := by
        have h1 : ((a.1 : ℂ) - b.1) / n = k := by
          apply mul_left_cancel₀ h2piI; linear_combination hk
        have h2 := congrArg (· * (n : ℂ)) h1
        rw [div_mul_cancel₀ _ hnC] at h2; exact_mod_cast h2
      have ha : a.1 < n := a.2; have hb : b.1 < n := b.2
      rcases lt_trichotomy k 0 with hk0 | rfl | hk0
      · have : k * (n : ℤ) ≤ (-1) * (n : ℤ) := mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      · exact hab (Fin.ext (by omega))
      · have : 1 * (n : ℤ) ≤ k * (n : ℤ) := mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
    · have : ‖q‖ ^ r < 1 := zpow_lt_one₀ (norm_pos_iff.mpr hq₀) hq hr0; linarith
  have hx₀_ne_pow_mul : ∀ a b : Fin n, x₀ a ≠ x₀ b → ∀ r : ℤ, x₀ a ≠ q ^ r * x₀ b := by
    intro a b hab r hr
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [zpow_zero, one_mul] at hr; exact hab hr
    · have hnorm := congrArg norm hr
      have hu1 : ‖x₀ a‖ = 1 := by
        simp only [x₀, norm_pow, ζ,
          show 2 * π * I / (n : ℂ) = (((2 * Real.pi / n : ℝ) : ℂ)) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_pow]
      have hu2 : ‖x₀ b‖ = 1 := by
        simp only [x₀, norm_pow, ζ,
          show 2 * π * I / (n : ℂ) = (((2 * Real.pi / n : ℝ) : ℂ)) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_pow]
      rw [hu1, norm_mul, hu2, mul_one, norm_zpow] at hnorm
      rcases lt_trichotomy r 0 with hlt | heq0 | hgt
      · have : 1 < ‖q‖ ^ r := one_lt_norm_zpow_of_neg hq hq₀ hlt; linarith
      · exact hr0 heq0
      · have : ‖q‖ ^ r < 1 := zpow_lt_one₀ (norm_pos_iff.mpr hq₀) hq hgt; linarith
  have hx₀_gen : GenA x₀ :=
    ⟨hx₀_ne, hx₀_div_ne, hx₀_ne_pow_mul, fun a b hab h ↦
      hx₀_div_ne a b hab 0 (by rw [zpow_zero, div_eq_one_iff_eq (hx₀_ne b)]; exact h)⟩
  have hupd : ∀ (y : Fin n → ℂ) (k : Fin n), GenA y → GenA (Function.update y k (x₀ k)) := by
    intro y k hy
    refine ⟨fun i ↦ ?_, fun i j hij r hr ↦ ?_, fun i m hne r hr ↦ ?_, fun i m him h ↦ ?_⟩
    · by_cases hik : i = k
      · subst hik; simpa using hx₀_ne i
      · simp [hik, hy.1 i]
    · by_cases hik : i = k
      · subst hik
        have hjk : j ≠ i := hij.symm
        simp only [Function.update_self, Function.update_of_ne hjk] at hr
        have hyj_ne : y j ≠ x₀ i := hy.2.2.2 j i hjk
        refine hy.2.2.1 j i hyj_ne (-r) ?_
        rw [zpow_neg]
        have h1 := (div_eq_iff (hy.1 j)).mp hr
        apply mul_left_cancel₀ (zpow_ne_zero r hq₀)
        field_simp [zpow_ne_zero r hq₀]; linear_combination -h1
      · by_cases hjk : j = k
        · subst hjk
          simp only [Function.update_self, Function.update_of_ne hik] at hr
          exact hy.2.2.1 i j (hy.2.2.2 i j hik) r ((div_eq_iff (hx₀_ne j)).mp hr)
        · simp only [Function.update_of_ne hik, Function.update_of_ne hjk] at hr
          exact hy.2.1 i j hij r hr
    · by_cases hik : i = k
      · subst hik; simp only [Function.update_self] at hne hr; exact hx₀_ne_pow_mul i m hne r hr
      · simp only [Function.update_of_ne hik] at hne hr; exact hy.2.2.1 i m hne r hr
    · by_cases hik : i = k
      · subst hik; simp only [Function.update_self] at h
        exact hx₀_div_ne i m him 0 (by rw [zpow_zero, div_eq_one_iff_eq (hx₀_ne m)]; exact h)
      · simp only [Function.update_of_ne hik] at h; exact hy.2.2.2 i m him h
  have hstep : ∀ (y : Fin n → ℂ) (k : Fin n), GenA y →
      (∀ s : {s : ℂ // s ≠ 0},
        LHS (Function.update y k (x₀ k)) s.1 = RHS (Function.update y k (x₀ k)) s.1) →
      ∀ s : {s : ℂ // s ≠ 0}, LHS y s.1 = RHS y s.1 := by
    intro y k hy hbase_y
    let Pk : ℂ := ∏ m ∈ Finset.univ.erase k, y m
    have hPk : Pk ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hy.1 m
    let BadS : Set ℂ :=
      (({0} : Set ℂ) ∪
      (⋃ r : ℤ, {q ^ r / Pk}) ∪
      (⋃ r : ℤ, {q ^ r / (Pk * x₀ k)})) ∪
      (⋃ (m : Fin n) (r : ℤ), {q ^ r / (Pk * y m)})
    have hBadS_cnt : BadS.Countable :=
      ((((Set.countable_singleton 0).union
        (Set.countable_iUnion fun _ ↦ Set.countable_singleton _)).union
        (Set.countable_iUnion fun _ ↦ Set.countable_singleton _)).union
        (Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦ Set.countable_singleton _))
    have hgen_s : ∀ s : ℂ, s ∉ BadS → LHS y s = RHS y s := by
      intro s hs
      have hs₀ : s ≠ 0 := fun h ↦ hs (Or.inl (Or.inl (Or.inl h)))
      have hc_pow : ∀ r : ℤ, s * Pk ≠ q ^ r := fun r h ↦
        hs (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨r, eq_div_of_mul_eq hPk h⟩))))
      have hcx0_pow : ∀ r : ℤ, s * Pk * x₀ k ≠ q ^ r := fun r h ↦
        hs (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨r,
          eq_div_of_mul_eq (mul_ne_zero hPk (hx₀_ne k)) (by linear_combination h)⟩)))
      have hc_ym_pow : ∀ (m : Fin n) (r : ℤ), s * Pk * y m ≠ q ^ r := fun m r h ↦
        hs (Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨r,
          eq_div_of_mul_eq (mul_ne_zero hPk (hy.1 m)) (by linear_combination h)⟩⟩))
      let c : ℂ := s * Pk
      have hc₀ : c ≠ 0 := mul_ne_zero hs₀ hPk
      let w : ℂ → ℂ := fun u ↦ cexp (2 * π * I * u)
      let A : ℂ → ℂ := fun u ↦ LHS (Function.update y k (w u)) s
      let B : ℂ → ℂ := fun u ↦ RHS (Function.update y k (w u)) s
      let P : ℂ → ℂ := fun u ↦ ∏ m ∈ Finset.univ.erase k, thetaQ q (w u / y m)
      let MP : ℂ → ℂ := fun u ↦ (-1 : ℂ) ^ (n - 1) * Pk * w u ^ (-((n - 1 : ℕ) : ℤ))
      let M : ℂ → ℂ := fun u ↦ -c⁻¹ * cexp (-2 * π * I * u) * MP u
      have hA_diff : Differentiable ℂ A := by
        refine differentiable_det_updateRow _ k (fun i hik j u ↦ ?_) (fun j ↦ ?_)
        · simp only [Matrix.of_apply, Function.update_of_ne hik]
        · simp only [Matrix.of_apply, Function.update_self]
          have h1 : (fun u ↦ w u ^ j.1 *
                thetaQ (q ^ n) ((-1 : ℂ) ^ (n - 1) * q ^ j.1 * s * w u ^ n)) =
              fun u ↦ cexp (2 * π * I * (j.1 : ℂ) * u) *
                thetaQ (q ^ n) (((-1 : ℂ) ^ (n - 1) * q ^ j.1 * s) *
                  cexp (2 * π * I * ((n : ℂ) * u))) := by
            ext u
            have he1 : w u ^ j.1 = cexp (2 * π * I * (j.1 : ℂ) * u) := by
              dsimp only [w]; rw [← Complex.exp_nat_mul]; congr 1; ring
            have he2 : w u ^ n = cexp (2 * π * I * ((n : ℂ) * u)) := by
              dsimp only [w]; rw [← Complex.exp_nat_mul]; congr 1; ring
            rw [he1, he2]
          rw [h1]
          exact Differentiable.mul (by fun_prop)
            ((differentiable_thetaQ_mul_exp hqn
              (mul_ne_zero (mul_ne_zero (pow_ne_zero (n - 1) (by norm_num : (-1 : ℂ) ≠ 0))
                (pow_ne_zero j.1 hq₀)) hs₀)).comp (by fun_prop))
      have hP_diff : Differentiable ℂ P := by
        refine differentiable_finset_prod_complex _ _ fun m _ ↦ ?_
        have h1 : (fun u ↦ thetaQ q (w u / y m)) =
            fun u ↦ thetaQ q ((y m)⁻¹ * cexp (2 * π * I * u)) := by
          ext u; simp only [w, div_eq_mul_inv, mul_comm]
        rw [h1]; exact differentiable_thetaQ_mul_exp hq (inv_ne_zero (hy.1 m))
      have hMP_diff : Differentiable ℂ MP := by
        refine Differentiable.const_mul ?_ _
        exact Differentiable.zpow (by fun_prop) (Or.inl fun _ ↦ exp_ne_zero _)
      have hMP_ne (u : ℂ) : MP u ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) hPk)
          (zpow_ne_zero _ (exp_ne_zero _))
      have hM_diff : Differentiable ℂ M := by fun_prop
      have hM_ne (u : ℂ) : M u ≠ 0 :=
        mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hc₀)) (exp_ne_zero _)) (hMP_ne u)
      have hB_diff : Differentiable ℂ B := by
        have hprod_upd (u : ℂ) : (∏ i : Fin n, Function.update y k (w u) i) = Pk * w u := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self,
            mul_comm]
          congr 1
          exact Finset.prod_congr rfl fun m hm ↦
            Function.update_of_ne (Finset.ne_of_mem_erase hm) _ _
        have hW_upd (u : ℂ) : ellipticVandermondeA q (Function.update y k (w u)) =
            (∏ i ∈ Finset.univ.erase k, ∏ j ∈ (Finset.Ioi i).erase k,
              y j * thetaQ q (y i / y j)) *
            (∏ i ∈ Finset.Iio k, w u * thetaQ q (y i / w u)) *
            (∏ j ∈ Finset.Ioi k, y j * thetaQ q (w u / y j)) := by
          simp only [ellipticVandermondeA_def]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
          have h1 : (∏ j ∈ Finset.Ioi k,
                Function.update y k (w u) j * thetaQ q (w u / Function.update y k (w u) j)) =
              ∏ j ∈ Finset.Ioi k, y j * thetaQ q (w u / y j) :=
            Finset.prod_congr rfl fun j hj ↦ by
              rw [Function.update_of_ne (ne_of_gt (Finset.mem_Ioi.mp hj))]
          have h2 : (∏ i ∈ Finset.univ.erase k,
                ∏ j ∈ Finset.Ioi i, Function.update y k (w u) j *
                  thetaQ q (Function.update y k (w u) i / Function.update y k (w u) j)) =
              (∏ i ∈ Finset.univ.erase k, ∏ j ∈ (Finset.Ioi i).erase k,
                y j * thetaQ q (y i / y j)) *
              ∏ i ∈ Finset.Iio k, w u * thetaQ q (y i / w u) := by
            have hsplit (i : Fin n) (hi : i ∈ Finset.univ.erase k) :
                (∏ j ∈ Finset.Ioi i, Function.update y k (w u) j *
                  thetaQ q (Function.update y k (w u) i / Function.update y k (w u) j)) =
                (∏ j ∈ (Finset.Ioi i).erase k, y j * thetaQ q (y i / y j)) *
                  (if i < k then w u * thetaQ q (y i / w u) else 1) := by
              have hik : i ≠ k := Finset.ne_of_mem_erase hi
              by_cases hlt : i < k
              · rw [← Finset.mul_prod_erase (Finset.Ioi i) _ (Finset.mem_Ioi.mpr hlt),
                  Function.update_self, Function.update_of_ne hik, mul_comm]
                simp only [hlt, ↓reduceIte]
                congr 1
                refine Finset.prod_congr rfl fun j hj ↦ ?_
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
              · have hk_not : k ∉ Finset.Ioi i := fun h ↦ hlt (Finset.mem_Ioi.mp h)
                rw [Finset.erase_eq_of_notMem hk_not]
                simp only [hlt, ↓reduceIte, mul_one]
                refine Finset.prod_congr rfl fun j hj ↦ ?_
                have hjk : j ≠ k := fun h ↦ hk_not (h ▸ hj)
                rw [Function.update_of_ne hjk, Function.update_of_ne hik]
            rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib]
            congr 1
            have hsub : Finset.Iio k ⊆ Finset.univ.erase k := fun i hi ↦
              Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_Iio.mp hi), Finset.mem_univ _⟩
            rw [← Finset.prod_subset hsub (fun i _ hni ↦ by
              have : ¬ i < k := Finset.mem_Iio.not.mp hni
              simp [this])]
            exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_Iio.mp hi]
          rw [h1, h2]; ring
        have hBeq : B = fun u ↦
            (((TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ n) (q ^ n)) ^ n *
              ∏ i ∈ Finset.univ.erase k, ∏ j ∈ (Finset.Ioi i).erase k,
                y j * thetaQ q (y i / y j)) *
            thetaQ q (c * cexp (2 * π * I * u)) *
            (∏ i ∈ Finset.Iio k, cexp (2 * π * I * u) *
              thetaQ q (y i * cexp (-2 * π * I * u))) *
            ∏ j ∈ Finset.Ioi k, y j * thetaQ q ((y j)⁻¹ * cexp (2 * π * I * u))) := by
          ext u
          simp only [B, RHS, hprod_upd, hW_upd, c, w]
          have h1 : (∏ i ∈ Finset.Iio k,
                cexp (2 * π * I * u) * thetaQ q (y i / cexp (2 * π * I * u))) =
              ∏ i ∈ Finset.Iio k,
                cexp (2 * π * I * u) * thetaQ q (y i * cexp (-2 * π * I * u)) :=
            Finset.prod_congr rfl fun i _ ↦ by
              congr 1; congr 1
              rw [div_eq_mul_inv, ← Complex.exp_neg]
              congr 2; ring
          have h2 : (∏ j ∈ Finset.Ioi k, y j * thetaQ q (cexp (2 * π * I * u) / y j)) =
              ∏ j ∈ Finset.Ioi k, y j * thetaQ q ((y j)⁻¹ * cexp (2 * π * I * u)) :=
            Finset.prod_congr rfl fun j _ ↦ by congr 1; congr 1; rw [div_eq_mul_inv, mul_comm]
          rw [h1, h2, show s * (Pk * cexp (2 * π * I * u)) = s * Pk * cexp (2 * π * I * u) by ring]
          ring
        rw [hBeq]
        refine Differentiable.mul (Differentiable.mul
          ((differentiable_thetaQ_mul_exp hq hc₀).const_mul _)
          (differentiable_finset_prod_complex _ _ fun i _ ↦ ?_))
          (differentiable_finset_prod_complex _ _ fun j _ ↦
            (differentiable_thetaQ_mul_exp hq (inv_ne_zero (hy.1 j))).const_mul _)
        have hneg_eq : (fun u ↦ cexp (2 * π * I * u) * thetaQ q (y i * cexp (-2 * π * I * u))) =
            fun u ↦ cexp (2 * π * I * u) * thetaQ q (y i * cexp (2 * π * I * (-u))) := by
          ext u
          rw [show -2 * π * I * u = 2 * π * I * (-u) by ring]
        rw [hneg_eq]
        exact Differentiable.mul (by fun_prop)
          ((differentiable_thetaQ_mul_exp hq (hy.1 i)).comp (by fun_prop))
      have hneg_prod : (∏ m ∈ Finset.univ.erase k, -y m) = (-1 : ℂ) ^ (n - 1) * Pk := by
        conv_lhs =>
          arg 2
          ext m
          rw [neg_eq_neg_one_mul]
        rw [Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
      have hA1 (u : ℂ) : A (u + 1) = A u := by simp [A, LHS, w, exp_two_pi_I_add_one]
      have hB1 (u : ℂ) : B (u + 1) = B u := by simp [B, RHS, w, exp_two_pi_I_add_one]
      have hP1 (u : ℂ) : P (u + 1) = P u := by simp [P, w, exp_two_pi_I_add_one]
      have hPτ (u : ℂ) : P (u + τ) = MP u * P u := by
        simp only [P, w, exp_two_pi_I_add_tau hqτ]
        have hfac (m : Fin n) (hm : m ∈ Finset.univ.erase k) :
            thetaQ q (q * cexp (2 * π * I * u) / y m) =
              (-y m * (cexp (2 * π * I * u))⁻¹) * thetaQ q (cexp (2 * π * I * u) / y m) := by
          rw [show q * cexp (2 * π * I * u) / y m = q * (cexp (2 * π * I * u) / y m) by ring,
            thetaQ_def, TauCeti.qTheta_mul_left hq hq₀ (div_ne_zero (exp_ne_zero _) (hy.1 m)),
            ← thetaQ_def, inv_div]
          ring
        rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          hneg_prod]
        simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_univ, Fintype.card_fin, MP, Pk, w, zpow_neg, zpow_natCast, inv_pow]
      have hAτ (u : ℂ) : A (u + τ) = M u * A u := by
        have hmat : (Matrix.of fun i j : Fin n ↦
              Function.update y k (w (u + τ)) i ^ j.1 *
                thetaQ (q ^ n) ((-1 : ℂ) ^ (n - 1) * q ^ j.1 * s *
                  Function.update y k (w (u + τ)) i ^ n)) =
            Matrix.of fun i j : Fin n ↦
              (if i = k then M u else 1) *
                (Function.update y k (w u) i ^ j.1 *
                  thetaQ (q ^ n) ((-1 : ℂ) ^ (n - 1) * q ^ j.1 * s *
                    Function.update y k (w u) i ^ n)) := by
          ext i j
          simp only [Matrix.of_apply]
          by_cases hik : i = k
          · subst hik
            simp only [Function.update_self, ↓reduceIte, w, exp_two_pi_I_add_tau hqτ, mul_pow]
            have harg : (-1 : ℂ) ^ (n - 1) * q ^ j.1 * s * (q ^ n * cexp (2 * π * I * u) ^ n) =
                ((-1 : ℂ) ^ (n - 1) * q ^ j.1 * s * cexp (2 * π * I * u) ^ n) *
                  (q ^ n) ^ (1 : ℤ) := by
              simp only [zpow_one]; ring
            have hne0 : (-1 : ℂ) ^ (n - 1) * q ^ j.1 * s * cexp (2 * π * I * u) ^ n ≠ 0 :=
              mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0))
                (pow_ne_zero _ hq₀)) hs₀) (pow_ne_zero _ (exp_ne_zero _))
            rw [harg, thetaQ_shift hqn hqn₀ hne0 1,
              show (-((1 : ℤ) * (1 - 1) / 2)) = 0 by decide, zpow_zero, mul_one, zpow_neg_one]
            have hM_val : q ^ j.1 *
                (-((-1 : ℂ) ^ (n - 1) * q ^ j.1 * s * cexp (2 * π * I * u) ^ n))⁻¹ = M u := by
              dsimp only [M, MP, c, w]
              have h1_inv : ((-1 : ℂ) ^ (n - 1))⁻¹ = (-1 : ℂ) ^ (n - 1) := by
                rw [← inv_pow, inv_neg, inv_one]
              have hexp_inv : cexp (-2 * π * I * u) *
                  (cexp (2 * π * I * u)) ^ (-((n - 1 : ℕ) : ℤ)) =
                  (cexp (2 * π * I * u) ^ n)⁻¹ := by
                rw [show -2 * π * I * u = -(2 * π * I * u) by ring, Complex.exp_neg,
                  _root_.zpow_neg, zpow_natCast, ← mul_inv, ← pow_succ', Nat.sub_add_cancel hn]
              rw [inv_neg, mul_inv, mul_inv, mul_inv, h1_inv, mul_inv s Pk]
              calc q ^ j.1 * -((-1 : ℂ) ^ (n - 1) * (q ^ j.1)⁻¹ * s⁻¹ *
                    (cexp (2 * π * I * u) ^ n)⁻¹)
                _ = -(q ^ j.1 * (q ^ j.1)⁻¹) * (-1 : ℂ) ^ (n - 1) * s⁻¹ *
                      (cexp (2 * π * I * u) ^ n)⁻¹ := by ring
                _ = -(Pk⁻¹ * Pk) * (-1 : ℂ) ^ (n - 1) * s⁻¹ *
                      (cexp (-2 * π * I * u) *
                        (cexp (2 * π * I * u)) ^ (-((n - 1 : ℕ) : ℤ))) := by
                      rw [mul_inv_cancel₀ (pow_ne_zero j.1 hq₀), inv_mul_cancel₀ hPk, hexp_inv]
                _ = -(s⁻¹ * Pk⁻¹) * cexp (-2 * π * I * u) *
                      ((-1 : ℂ) ^ (n - 1) * Pk *
                        (cexp (2 * π * I * u)) ^ (-((n - 1 : ℕ) : ℤ))) := by ring
            linear_combination
              (cexp (2 * π * I * u) ^ j.1 *
                thetaQ (q ^ n) ((-1 : ℂ) ^ (n - 1) * q ^ j.1 * s * cexp (2 * π * I * u) ^ n)) *
              hM_val
          · simp [hik]
        simp only [A, LHS, hmat]
        have hdet := Matrix.det_mul_column (fun i : Fin n ↦ if i = k then M u else 1)
          (Matrix.of fun i j : Fin n ↦ Function.update y k (w u) i ^ j.1 *
            thetaQ (q ^ n) ((-1 : ℂ) ^ (n - 1) * q ^ j.1 * s * Function.update y k (w u) i ^ n))
        simp only [Matrix.of_apply] at hdet
        rw [hdet]
        have hprod : ∏ i : Fin n, (if i = k then M u else 1) = M u := by
          rw [Finset.prod_ite_eq']; simp
        rw [hprod]
      have hBτ (u : ℂ) : B (u + τ) = M u * B u := by
        have hprod_upd (v : ℂ) : (∏ i : Fin n, Function.update y k (w v) i) = Pk * w v := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self,
            mul_comm]
          congr 1
          exact Finset.prod_congr rfl fun m hm ↦
            Function.update_of_ne (Finset.ne_of_mem_erase hm) _ _
        simp only [B, RHS, hprod_upd, w, exp_two_pi_I_add_tau hqτ]
        have hth_c : thetaQ q (s * (Pk * (q * cexp (2 * π * I * u)))) =
            (-c⁻¹ * cexp (-2 * π * I * u)) * thetaQ q (s * (Pk * cexp (2 * π * I * u))) := by
          rw [show s * (Pk * (q * cexp (2 * π * I * u))) =
                q * (c * cexp (2 * π * I * u)) by simp only [c]; ring,
            thetaQ_def, TauCeti.qTheta_mul_left hq hq₀ (mul_ne_zero hc₀ (exp_ne_zero _)),
            ← thetaQ_def, mul_inv, ← Complex.exp_neg,
            show -(2 * π * I * u) = -2 * π * I * u by ring,
            show c * cexp (2 * π * I * u) = s * (Pk * cexp (2 * π * I * u)) by simp only [c]; ring]
          ring
        have hWτ : ellipticVandermondeA q (Function.update y k (q * cexp (2 * π * I * u))) =
            MP u * ellipticVandermondeA q (Function.update y k (cexp (2 * π * I * u))) := by
          have hrel : ellipticVandermondeA q (Function.update y k (q * cexp (2 * π * I * u))) =
              (∏ m ∈ Finset.univ.erase k, (-y m * (cexp (2 * π * I * u))⁻¹)) *
                ellipticVandermondeA q (Function.update y k (cexp (2 * π * I * u))) := by
            simp only [ellipticVandermondeA_def]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
              Function.update_self, Function.update_self]
            have hgt : (∏ j ∈ Finset.Ioi k,
                  Function.update y k (q * cexp (2 * π * I * u)) j *
                    thetaQ q (q * cexp (2 * π * I * u) /
                      Function.update y k (q * cexp (2 * π * I * u)) j)) =
                (∏ j ∈ Finset.Ioi k, (-y j * (cexp (2 * π * I * u))⁻¹)) *
                  ∏ j ∈ Finset.Ioi k, Function.update y k (cexp (2 * π * I * u)) j *
                    thetaQ q (cexp (2 * π * I * u) /
                      Function.update y k (cexp (2 * π * I * u)) j) := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun j hj ↦ ?_
              have hjk : j ≠ k := ne_of_gt (Finset.mem_Ioi.mp hj)
              simp only [Function.update_of_ne hjk]
              rw [show q * cexp (2 * π * I * u) / y j = q * (cexp (2 * π * I * u) / y j) by ring,
                thetaQ_def, TauCeti.qTheta_mul_left hq hq₀ (div_ne_zero (exp_ne_zero _) (hy.1 j)),
                ← thetaQ_def, inv_div]
              field_simp [hy.1 j, exp_ne_zero u]
            have hlt : (∏ i ∈ Finset.univ.erase k,
                  ∏ j ∈ Finset.Ioi i, Function.update y k (q * cexp (2 * π * I * u)) j *
                    thetaQ q (Function.update y k (q * cexp (2 * π * I * u)) i /
                      Function.update y k (q * cexp (2 * π * I * u)) j)) =
                (∏ i ∈ Finset.Iio k, (-y i * (cexp (2 * π * I * u))⁻¹)) *
                  ∏ i ∈ Finset.univ.erase k,
                    ∏ j ∈ Finset.Ioi i, Function.update y k (cexp (2 * π * I * u)) j *
                      thetaQ q (Function.update y k (cexp (2 * π * I * u)) i /
                        Function.update y k (cexp (2 * π * I * u)) j) := by
              have hsub : Finset.Iio k ⊆ Finset.univ.erase k := fun i hi ↦
                Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_Iio.mp hi), Finset.mem_univ _⟩
              have hIio_ite :
                  (∏ i ∈ Finset.Iio k, (-y i * (cexp (2 * π * I * u))⁻¹)) =
                    ∏ i ∈ Finset.univ.erase k,
                      (if i < k then -y i * (cexp (2 * π * I * u))⁻¹ else 1) := by
                rw [← Finset.prod_subset hsub (fun i _ hni ↦ by
                  have : ¬ i < k := Finset.mem_Iio.not.mp hni
                  simp [this])]
                exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_Iio.mp hi]
              rw [hIio_ite, ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun i hi ↦ ?_
              have hik : i ≠ k := Finset.ne_of_mem_erase hi
              by_cases hlt_ik : i < k
              · simp only [hlt_ik, ↓reduceIte]
                rw [← Finset.mul_prod_erase (Finset.Ioi i) _ (Finset.mem_Ioi.mpr hlt_ik),
                  ← Finset.mul_prod_erase (Finset.Ioi i) _ (Finset.mem_Ioi.mpr hlt_ik),
                  Function.update_self, Function.update_self,
                  Function.update_of_ne hik, Function.update_of_ne hik]
                have hrest : (∏ j ∈ (Finset.Ioi i).erase k,
                      Function.update y k (q * cexp (2 * π * I * u)) j *
                        thetaQ q (y i / Function.update y k (q * cexp (2 * π * I * u)) j)) =
                    ∏ j ∈ (Finset.Ioi i).erase k,
                      Function.update y k (cexp (2 * π * I * u)) j *
                        thetaQ q (y i / Function.update y k (cexp (2 * π * I * u)) j) :=
                  Finset.prod_congr rfl fun j hj ↦ by
                    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
                      Function.update_of_ne (Finset.ne_of_mem_erase hj)]
                rw [hrest]
                have hsh : (q * cexp (2 * π * I * u)) *
                      thetaQ q (y i / (q * cexp (2 * π * I * u))) =
                    (-y i * (cexp (2 * π * I * u))⁻¹) *
                      (cexp (2 * π * I * u) * thetaQ q (y i / cexp (2 * π * I * u))) := by
                  rw [show y i / (q * cexp (2 * π * I * u)) =
                        (y i / cexp (2 * π * I * u)) * q ^ (-1 : ℤ) by
                      rw [zpow_neg_one]; field_simp [hq₀, exp_ne_zero (2 * π * I * u)],
                    thetaQ_shift hq hq₀ (div_ne_zero (hy.1 i) (exp_ne_zero _)) (-1),
                    show (-((-1 : ℤ) * (-1 - 1) / 2)) = -1 by decide,
                    neg_neg, zpow_one, zpow_neg_one]
                  field_simp [hq₀, exp_ne_zero (2 * π * I * u)]
                rw [hsh]; ring
              · have hk_not : k ∉ Finset.Ioi i := fun h ↦ hlt_ik (Finset.mem_Ioi.mp h)
                simp only [hlt_ik, ↓reduceIte, one_mul]
                refine Finset.prod_congr rfl fun j hj ↦ ?_
                have hjk : j ≠ k := fun h ↦ hk_not (h ▸ hj)
                rw [Function.update_of_ne hjk, Function.update_of_ne hjk,
                  Function.update_of_ne hik, Function.update_of_ne hik]
            have hsplit_erase :
                (∏ m ∈ Finset.univ.erase k, (-y m * (cexp (2 * π * I * u))⁻¹)) =
                  (∏ i ∈ Finset.Iio k, (-y i * (cexp (2 * π * I * u))⁻¹)) *
                    ∏ j ∈ Finset.Ioi k, (-y j * (cexp (2 * π * I * u))⁻¹) := by
              have hunion : Finset.univ.erase k = Finset.Iio k ∪ Finset.Ioi k := by
                ext m; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
                  Finset.mem_Iio, Finset.mem_Ioi]; exact ne_iff_lt_or_gt
              rw [hunion]
              exact Finset.prod_union (Finset.disjoint_left.mpr fun m h1 h2 ↦
                lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2))
            rw [hgt, hlt, hsplit_erase]
            ring
          rw [hrel, Finset.prod_mul_distrib, hneg_prod]
          simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
            Finset.card_univ, Fintype.card_fin, MP, Pk, w, zpow_neg, zpow_natCast, inv_pow]
        rw [hth_c, hWτ]; simp only [M]; ring
      have hw_sub_tau : ∀ (z : ℂ) (r : ℤ), w (z - (r : ℂ) * τ) = w z * q ^ (-r) := by
        intro z r
        dsimp only [w]
        rw [show 2 * π * I * (z - (r : ℂ) * τ) =
              2 * π * I * z + (-r : ℤ) * (2 * π * I * τ) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul, hqτ]
      -- Helper: `P z = 0` implies `A z = 0` and simple zero of `P` at `z`
      have hP_zeros : ∀ z, P z = 0 → A z = 0 ∧ ∃ p' : ℂ, p' ≠ 0 ∧ HasDerivAt P p' z := by
        intro z hPz
        obtain ⟨m₀, hm₀, hthm₀⟩ := Finset.prod_eq_zero_iff.mp hPz
        obtain ⟨r, hr⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp hthm₀
        have hwz : w z = q ^ r * y m₀ := (div_eq_iff (hy.1 m₀)).mp hr
        have hAz : A z = 0 := by
          have hshift_A (m : ℕ) :
              (A (z + (m : ℂ) * τ) = 0 ↔ A z = 0) ∧ (A (z - (m : ℂ) * τ) = 0 ↔ A z = 0) := by
            induction m with
            | zero => simp
            | succ m ih =>
              refine ⟨?_, ?_⟩
              · rw [show z + ((m + 1 : ℕ) : ℂ) * τ = (z + (m : ℂ) * τ) + τ by push_cast; ring,
                  hAτ, mul_eq_zero, or_iff_right (hM_ne _), ih.1]
              · have hstep := hAτ (z - ((m + 1 : ℕ) : ℂ) * τ)
                rw [show z - ((m + 1 : ℕ) : ℂ) * τ + τ = z - (m : ℂ) * τ by push_cast; ring]
                  at hstep
                rw [hstep, mul_eq_zero, or_iff_right (hM_ne _)] at ih
                exact ih.2
          have hA_base : A (z - (r : ℂ) * τ) = 0 := by
            have hwz' : w (z - (r : ℂ) * τ) = y m₀ := by
              rw [hw_sub_tau z r, hwz, _root_.zpow_neg]
              field_simp [zpow_ne_zero r hq₀]
            simp only [A, LHS, hwz']
            refine Matrix.det_zero_of_row_eq (Finset.ne_of_mem_erase hm₀) (funext fun j ↦ ?_)
            simp only [Matrix.of_apply, Function.update_self,
              Function.update_of_ne (Finset.ne_of_mem_erase hm₀)]
          cases r with
          | ofNat m => exact (hshift_A m).2.mp (by simpa using hA_base)
          | negSucc m =>
            rw [← (hshift_A (m + 1)).1]
            convert hA_base using 2; push_cast; ring
        have hother_ne : ∀ m ∈ (Finset.univ.erase k).erase m₀, thetaQ q (w z / y m) ≠ 0 := by
          intro m hm h0
          obtain ⟨l, hl⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp h0
          rw [hwz, mul_div_right_comm] at hl
          have hdiv_eq : y m₀ / y m = q ^ (l - r) := by
            rw [zpow_sub₀ hq₀]; apply mul_left_cancel₀ (zpow_ne_zero r hq₀)
            field_simp [zpow_ne_zero r hq₀] at hl ⊢
            linear_combination hl
          exact hy.2.1 m₀ m (Finset.ne_of_mem_erase hm).symm (l - r) hdiv_eq
        let fP : Fin n → ℂ → ℂ := fun m u ↦ thetaQ q (w u / y m)
        have hfP_diff (m : Fin n) : Differentiable ℂ (fP m) := by
          have h1 : fP m = fun u ↦ thetaQ q ((y m)⁻¹ * cexp (2 * π * I * u)) := by
            ext u; simp only [fP, w, div_eq_mul_inv, mul_comm]
          rw [h1]; exact differentiable_thetaQ_mul_exp hq (inv_ne_zero (hy.1 m))
        let pre_m0 : ℂ → ℂ := fun u ↦
          (-(w u / (q ^ r * y m₀))) ^ (-r) * q ^ (-(r * (r - 1) / 2))
        have hpre_m0_ne : ∀ u : ℂ, pre_m0 u ≠ 0 := fun u ↦
          mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr
            (div_ne_zero (exp_ne_zero _) (mul_ne_zero (zpow_ne_zero r hq₀) (hy.1 m₀)))))
            (zpow_ne_zero _ hq₀)
        have hd_m0 : HasDerivAt (fP m₀)
            (pre_m0 z * (-(2 * π * I) * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2)) z := by
          have hth_d := thetaQ_exp_hasDerivAt_of_eq hq hwz
          have hshift_eq : fP m₀ = fun u ↦ pre_m0 u * thetaQ q (w u / (q ^ r * y m₀)) := by
            ext u
            have hu_arg : w u / y m₀ = (w u / (q ^ r * y m₀)) * q ^ r := by
              field_simp [hy.1 m₀, zpow_ne_zero r hq₀]
            have h0 : w u / (q ^ r * y m₀) ≠ 0 :=
              div_ne_zero (exp_ne_zero _) (mul_ne_zero (zpow_ne_zero r hq₀) (hy.1 m₀))
            dsimp only [fP, pre_m0]
            rw [hu_arg, thetaQ_shift hq hq₀ h0 r]
          have hd_pre : DifferentiableAt ℂ pre_m0 z := by
            dsimp only [pre_m0]
            exact ((by fun_prop : DifferentiableAt ℂ (fun u ↦ -(w u / (q ^ r * y m₀))) z).zpow
              (Or.inl (neg_ne_zero.mpr (div_ne_zero (exp_ne_zero _)
                (mul_ne_zero (zpow_ne_zero r hq₀) (hy.1 m₀)))))).mul_const _
          have hd_mul := hd_pre.hasDerivAt.mul hth_d
          have hth_z : thetaQ q (w z / (q ^ r * y m₀)) = 0 := by
            rw [hwz, div_self (mul_ne_zero (zpow_ne_zero r hq₀) (hy.1 m₀)), thetaQ_one]
          rw [hth_z, mul_zero, zero_add] at hd_mul
          exact hd_mul.congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun u ↦ by
              dsimp only [Pi.mul_apply]; rw [congrFun hshift_eq u])
        have hd_rest : HasDerivAt (fun u ↦ ∏ m ∈ (Finset.univ.erase k).erase m₀, fP m u)
            (deriv (fun u ↦ ∏ m ∈ (Finset.univ.erase k).erase m₀, fP m u) z) z :=
          (differentiable_finset_prod_complex _ _ (fun m _ ↦ hfP_diff m) z).hasDerivAt
        have hdP : HasDerivAt P
            ((pre_m0 z * (-(2 * π * I) * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2)) *
              ∏ m ∈ (Finset.univ.erase k).erase m₀, fP m z) z := by
          have hP_split : P = fun u ↦ fP m₀ u * ∏ m ∈ (Finset.univ.erase k).erase m₀, fP m u := by
            ext u; dsimp only [P, fP]; rw [← Finset.mul_prod_erase _ _ hm₀]
          rw [hP_split]
          have hm := hd_m0.mul hd_rest
          have hfm0_z : fP m₀ z = 0 := hthm₀
          rw [hfm0_z, zero_mul, add_zero] at hm
          exact hm
        refine ⟨hAz, _, mul_ne_zero (mul_ne_zero (hpre_m0_ne z)
          (mul_ne_zero (neg_ne_zero.mpr (by simp [Real.pi_ne_zero, I_ne_zero]))
            (pow_ne_zero 2 (TauCeti.tprod_one_sub_pow_ne_zero hq))))
          (Finset.prod_ne_zero_iff.mpr hother_ne), hdP⟩
      -- Zeros of `B`: either `thetaQ q (c * w z) = 0` or `P z = 0`
      have hB_zeros : ∀ z, B z = 0 → A z = 0 ∧ ∃ b' : ℂ, b' ≠ 0 ∧ HasDerivAt B b' z := by
        intro z hBz
        let Cconst : ℂ :=
          (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ n) (q ^ n)) ^ n *
          ∏ i ∈ Finset.univ.erase k, ∏ j ∈ (Finset.Ioi i).erase k,
            y j * thetaQ q (y i / y j)
        have hCconst : Cconst ≠ 0 := by
          refine mul_ne_zero (pow_ne_zero _ (div_ne_zero
            (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
            (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqn hqn))) ?_
          refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
          refine mul_ne_zero (hy.1 j) (TauCeti.qTheta_ne_zero hq fun r hr ↦ ?_)
          exact hy.2.1 i j (ne_of_lt (Finset.mem_Ioi.mp (Finset.mem_of_mem_erase hj))) r hr
        let Uconst : ℂ := (∏ i ∈ Finset.Iio k, -y i) * ∏ j ∈ Finset.Ioi k, y j
        have hUconst : Uconst ≠ 0 :=
          mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ neg_ne_zero.mpr (hy.1 i))
            (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hy.1 j)
        have hB_factor : B = fun u ↦ Cconst * Uconst * thetaQ q (c * w u) * P u := by
          ext u
          have hprod_upd : (∏ i : Fin n, Function.update y k (w u) i) = Pk * w u := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self,
              mul_comm]
            congr 1; exact Finset.prod_congr rfl fun m hm ↦
              Function.update_of_ne (Finset.ne_of_mem_erase hm) _ _
          have hIio : (∏ i ∈ Finset.Iio k, w u * thetaQ q (y i / w u)) =
              (∏ i ∈ Finset.Iio k, -y i) * ∏ i ∈ Finset.Iio k, thetaQ q (w u / y i) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            have hw_ne : w u ≠ 0 := exp_ne_zero _
            have hinv := thetaQ_inv q (div_ne_zero hw_ne (hy.1 i))
            rw [inv_div] at hinv
            rw [hinv]; field_simp [hy.1 i, hw_ne]
          have hP_split : P u =
              (∏ i ∈ Finset.Iio k, thetaQ q (w u / y i)) *
              ∏ j ∈ Finset.Ioi k, thetaQ q (w u / y j) := by
            have hunion : Finset.univ.erase k = Finset.Iio k ∪ Finset.Ioi k := by
              ext m; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
                Finset.mem_Iio, Finset.mem_Ioi]; exact ne_iff_lt_or_gt
            rw [show P u = ∏ m ∈ Finset.univ.erase k, thetaQ q (w u / y m) from rfl,
              hunion, Finset.prod_union (Finset.disjoint_left.mpr fun m h1 h2 ↦
                lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2))]
          have hW_upd : ellipticVandermondeA q (Function.update y k (w u)) =
              (∏ i ∈ Finset.univ.erase k, ∏ j ∈ (Finset.Ioi i).erase k,
                y j * thetaQ q (y i / y j)) *
              (∏ i ∈ Finset.Iio k, w u * thetaQ q (y i / w u)) *
              (∏ j ∈ Finset.Ioi k, y j * thetaQ q (w u / y j)) := by
            simp only [ellipticVandermondeA_def]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
            have h1 : (∏ j ∈ Finset.Ioi k,
                  Function.update y k (w u) j * thetaQ q (w u / Function.update y k (w u) j)) =
                ∏ j ∈ Finset.Ioi k, y j * thetaQ q (w u / y j) :=
              Finset.prod_congr rfl fun j hj ↦ by
                rw [Function.update_of_ne (ne_of_gt (Finset.mem_Ioi.mp hj))]
            have h2 : (∏ i ∈ Finset.univ.erase k,
                  ∏ j ∈ Finset.Ioi i, Function.update y k (w u) j *
                    thetaQ q (Function.update y k (w u) i / Function.update y k (w u) j)) =
                (∏ i ∈ Finset.univ.erase k, ∏ j ∈ (Finset.Ioi i).erase k,
                  y j * thetaQ q (y i / y j)) *
                ∏ i ∈ Finset.Iio k, w u * thetaQ q (y i / w u) := by
              have hsplit (i : Fin n) (hi : i ∈ Finset.univ.erase k) :
                  (∏ j ∈ Finset.Ioi i, Function.update y k (w u) j *
                    thetaQ q (Function.update y k (w u) i / Function.update y k (w u) j)) =
                  (∏ j ∈ (Finset.Ioi i).erase k, y j * thetaQ q (y i / y j)) *
                    (if i < k then w u * thetaQ q (y i / w u) else 1) := by
                have hik : i ≠ k := Finset.ne_of_mem_erase hi
                by_cases hlt : i < k
                · rw [← Finset.mul_prod_erase (Finset.Ioi i) _ (Finset.mem_Ioi.mpr hlt),
                    Function.update_self, Function.update_of_ne hik, mul_comm]
                  simp only [hlt, ↓reduceIte]
                  congr 1; exact Finset.prod_congr rfl fun j hj ↦ by
                    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
                · have hk_not : k ∉ Finset.Ioi i := fun h ↦ hlt (Finset.mem_Ioi.mp h)
                  rw [Finset.erase_eq_of_notMem hk_not]
                  simp only [hlt, ↓reduceIte, mul_one]
                  refine Finset.prod_congr rfl fun j hj ↦ ?_
                  have hjk : j ≠ k := fun h ↦ hk_not (h ▸ hj)
                  rw [Function.update_of_ne hjk, Function.update_of_ne hik]
              rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib]
              congr 1
              have hsub : Finset.Iio k ⊆ Finset.univ.erase k := fun i hi ↦
                Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_Iio.mp hi), Finset.mem_univ _⟩
              rw [← Finset.prod_subset hsub (fun i _ hni ↦ by
                have : ¬ i < k := Finset.mem_Iio.not.mp hni
                simp [this])]
              exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_Iio.mp hi]
            rw [h1, h2]; ring
          simp only [B, RHS, hprod_upd, hW_upd, hIio, hP_split, Cconst, c]
          rw [Finset.prod_mul_distrib, show s * (Pk * w u) = s * Pk * w u by ring]
          ring
        rw [hB_factor] at hBz
        rcases mul_eq_zero.mp hBz with h1 | hPz
        · have hthc : thetaQ q (c * w z) = 0 :=
            (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hCconst hUconst)
          obtain ⟨r, hr⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp hthc
          have hwz : w z = q ^ r * c⁻¹ := by
            rw [← hr]; field_simp [hc₀]
          have hP_at_z : P z ≠ 0 := by
            refine Finset.prod_ne_zero_iff.mpr fun m hm h0 ↦ ?_
            obtain ⟨l, hl⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp h0
            rw [hwz] at hl
            have heq : c * y m = q ^ (r - l) := by
              rw [zpow_sub₀ hq₀]; apply mul_left_cancel₀ (mul_ne_zero (zpow_ne_zero l hq₀)
                (mul_ne_zero hc₀ (hy.1 m)))
              have h1 := congrArg (· * (y m * c * q ^ l)) hl
              field_simp [hc₀, hy.1 m, zpow_ne_zero l hq₀] at h1 ⊢
              linear_combination -h1
            exact hc_ym_pow m (r - l) (by dsimp [c] at heq; linear_combination heq)
          have hAz : A z = 0 := by
            have hshift_A (m : ℕ) :
                (A (z + (m : ℂ) * τ) = 0 ↔ A z = 0) ∧ (A (z - (m : ℂ) * τ) = 0 ↔ A z = 0) := by
              induction m with
              | zero => simp
              | succ m ih =>
                refine ⟨?_, ?_⟩
                · rw [show z + ((m + 1 : ℕ) : ℂ) * τ = (z + (m : ℂ) * τ) + τ by push_cast; ring,
                    hAτ, mul_eq_zero, or_iff_right (hM_ne _), ih.1]
                · have hstep := hAτ (z - ((m + 1 : ℕ) : ℂ) * τ)
                  rw [show z - ((m + 1 : ℕ) : ℂ) * τ + τ = z - (m : ℂ) * τ by push_cast; ring]
                    at hstep
                  rw [hstep, mul_eq_zero, or_iff_right (hM_ne _)] at ih
                  exact ih.2
            have hA_base : A (z - (r : ℂ) * τ) = 0 := by
              have hwz' : w (z - (r : ℂ) * τ) = c⁻¹ := by
                rw [hw_sub_tau z r, hwz, _root_.zpow_neg]
                field_simp [zpow_ne_zero r hq₀]
              have hPz' : P (z - (r : ℂ) * τ) ≠ 0 := by
                refine Finset.prod_ne_zero_iff.mpr fun m hm h0 ↦ ?_
                obtain ⟨l, hl⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp h0
                rw [hwz'] at hl
                have heq : c * y m = q ^ (-l) := by
                  rw [zpow_neg]; apply mul_left_cancel₀ (mul_ne_zero (zpow_ne_zero l hq₀)
                    (mul_ne_zero hc₀ (hy.1 m)))
                  have h1 := congrArg (· * (y m * c * q ^ l)) hl
                  field_simp [hc₀, hy.1 m, zpow_ne_zero l hq₀] at h1 ⊢
                  linear_combination -h1
                exact hc_ym_pow m (-l) (by dsimp [c] at heq; linear_combination heq)
              exact theta_order_one_vanish_of_quotient hq hq₀ hc₀ hτ hqτ
                hA_diff hP_diff hMP_diff hMP_ne hA1 hP1 hAτ hPτ hP_zeros hwz' hPz'
            cases r with
            | ofNat m => exact (hshift_A m).2.mp (by simpa using hA_base)
            | negSucc m =>
              rw [← (hshift_A (m + 1)).1]
              convert hA_base using 2; push_cast; ring
          let pre_c : ℂ → ℂ := fun u ↦
            (-(w u / (q ^ r * c⁻¹))) ^ (-r) * q ^ (-(r * (r - 1) / 2))
          have hpre_c_ne : ∀ u : ℂ, pre_c u ≠ 0 := fun u ↦
            mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr
              (div_ne_zero (exp_ne_zero _) (mul_ne_zero (zpow_ne_zero r hq₀) (inv_ne_zero hc₀)))))
              (zpow_ne_zero _ hq₀)
          have hd_thc : HasDerivAt (fun u ↦ thetaQ q (c * w u))
              (pre_c z * (-(2 * π * I) * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2)) z := by
            have hcwz : w z = q ^ r * c⁻¹ := hwz
            have hth_d := thetaQ_exp_hasDerivAt_of_eq hq hcwz
            have hshift_eq : (fun u ↦ thetaQ q (c * w u)) =
                fun u ↦ pre_c u * thetaQ q (w u / (q ^ r * c⁻¹)) := by
              ext u
              have hu_arg : c * w u = (w u / (q ^ r * c⁻¹)) * q ^ r := by
                field_simp [hc₀, zpow_ne_zero r hq₀]
              have h0 : w u / (q ^ r * c⁻¹) ≠ 0 :=
                div_ne_zero (exp_ne_zero _) (mul_ne_zero (zpow_ne_zero r hq₀) (inv_ne_zero hc₀))
              dsimp only [pre_c]
              rw [hu_arg, thetaQ_shift hq hq₀ h0 r]
            have hd_pre : DifferentiableAt ℂ pre_c z := by
              dsimp only [pre_c]
              exact ((by fun_prop : DifferentiableAt ℂ (fun u ↦ -(w u / (q ^ r * c⁻¹))) z).zpow
                (Or.inl (neg_ne_zero.mpr (div_ne_zero (exp_ne_zero _)
                  (mul_ne_zero (zpow_ne_zero r hq₀) (inv_ne_zero hc₀)))))).mul_const _
            have hd_mul := hd_pre.hasDerivAt.mul hth_d
            have hth_z : thetaQ q (w z / (q ^ r * c⁻¹)) = 0 := by
              rw [hcwz, div_self (mul_ne_zero (zpow_ne_zero r hq₀) (inv_ne_zero hc₀)), thetaQ_one]
            rw [hth_z, mul_zero, zero_add] at hd_mul
            exact hd_mul.congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun u ↦ by
                dsimp only [Pi.mul_apply]; rw [congrFun hshift_eq u])
          have hdB : HasDerivAt B
              (((Cconst * Uconst) *
                (pre_c z * (-(2 * π * I) * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2))) * P z) z := by
            rw [hB_factor]
            have hm := (hd_thc.const_mul (Cconst * Uconst)).mul (hP_diff z).hasDerivAt
            rw [hthc, mul_zero, zero_mul, add_zero] at hm
            exact hm
          refine ⟨hAz, _, mul_ne_zero (mul_ne_zero (mul_ne_zero hCconst hUconst)
            (mul_ne_zero (hpre_c_ne z)
              (mul_ne_zero (neg_ne_zero.mpr (by simp [Real.pi_ne_zero, I_ne_zero]))
                (pow_ne_zero 2 (TauCeti.tprod_one_sub_pow_ne_zero hq))))) hP_at_z, hdB⟩
        · obtain ⟨hAz, p', hp', hdP⟩ := hP_zeros z hPz
          have hthc_ne : thetaQ q (c * w z) ≠ 0 := by
            intro h0
            obtain ⟨r, hr⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp h0
            obtain ⟨m₀, hm₀, hthm₀⟩ := Finset.prod_eq_zero_iff.mp hPz
            obtain ⟨l, hl⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp hthm₀
            have hwz : w z = q ^ l * y m₀ := (div_eq_iff (hy.1 m₀)).mp hl
            rw [hwz] at hr
            have heq : c * y m₀ = q ^ (r - l) := by
              rw [zpow_sub₀ hq₀]; apply mul_left_cancel₀ (zpow_ne_zero l hq₀)
              field_simp [zpow_ne_zero l hq₀] at hr ⊢
              linear_combination hr
            exact hc_ym_pow m₀ (r - l) (by dsimp [c] at heq; linear_combination heq)
          have hdB : HasDerivAt B (((Cconst * Uconst) * thetaQ q (c * w z)) * p') z := by
            rw [hB_factor]
            have hm := ((differentiable_thetaQ_mul_exp hq hc₀ z).hasDerivAt.const_mul
              (Cconst * Uconst)).mul hdP
            rw [hPz, mul_zero, zero_add] at hm
            exact hm
          refine ⟨hAz, _, mul_ne_zero (mul_ne_zero (mul_ne_zero hCconst hUconst) hthc_ne) hp',
            hdB⟩
      -- Specialize at `v` with `w v = x₀ k` and `u` with `w u = y k`
      obtain ⟨v, hv⟩ := exists_u_of_ne_zero (hx₀_ne k)
      obtain ⟨u, hu⟩ := exists_u_of_ne_zero (hy.1 k)
      have hBv : B v ≠ 0 := by
        intro h0
        have hv_upd : Function.update y k (w v) = Function.update y k (x₀ k) := by
          simp only [w, hv]
        have hB_eq : B v = RHS (Function.update y k (x₀ k)) s := by simp only [B, hv_upd]
        rw [hB_eq] at h0
        simp only [RHS] at h0
        rcases mul_eq_zero.mp h0 with h1 | hW0
        · rcases mul_eq_zero.mp h1 with hqp0 | hth0
          · exact pow_ne_zero _ (div_ne_zero
              (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
              (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqn hqn)) hqp0
          · obtain ⟨r, hr⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp hth0
            have hprod_upd : (∏ i : Fin n, Function.update y k (x₀ k) i) = Pk * x₀ k := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self,
                mul_comm]
              congr 1; exact Finset.prod_congr rfl fun m hm ↦
                Function.update_of_ne (Finset.ne_of_mem_erase hm) _ _
            rw [hprod_upd] at hr
            exact hcx0_pow r (by linear_combination hr)
        · simp only [ellipticVandermondeA_def] at hW0
          obtain ⟨i, _, hi0⟩ := Finset.prod_eq_zero_iff.mp hW0
          obtain ⟨j, hj, hfac0⟩ := Finset.prod_eq_zero_iff.mp hi0
          obtain ⟨r, hr⟩ := (thetaQ_exp_eq_zero_iff hq hq₀ _).mp
            ((mul_eq_zero.mp hfac0).resolve_left ((hupd y k hy).1 j))
          exact (hupd y k hy).2.1 i j (ne_of_lt (Finset.mem_Ioi.mp hj)) r hr
      by_cases hBu : B u = 0
      · obtain ⟨hAu, _, _, _⟩ := hB_zeros u hBu
        have hu_upd : Function.update y k (w u) = y := by simp [w, hu]
        have hA_eq : A u = LHS y s := by simp only [A, hu_upd]
        have hB_eq : B u = RHS y s := by simp only [B, hu_upd]
        rw [← hA_eq, ← hB_eq, hAu, hBu]
      · have hq_uv := elliptic_quotient_eq_const hτ hA_diff hB_diff hM_diff hM_ne
          hA1 hB1 hAτ hBτ hB_zeros hBu hBv
        have hv_upd : Function.update y k (w v) = Function.update y k (x₀ k) := by
          simp only [w, hv]
        have hu_upd : Function.update y k (w u) = y := by simp [w, hu]
        have hAv_eq : A v = B v := by
          simp only [A, B, hv_upd]; exact hbase_y ⟨s, hs₀⟩
        rw [hAv_eq, div_self hBv, div_eq_one_iff_eq hBu] at hq_uv
        simpa only [A, B, hu_upd] using hq_uv
    rintro ⟨t', ht0⟩
    dsimp only
    have hL_cont : ContinuousOn (fun s : ℂ ↦ LHS y s) {0}ᶜ := by
      simp only [LHS, Matrix.det_apply]
      refine continuousOn_finset_sum_complex _ _ fun σ _ ↦ continuousOn_const.smul
        (continuousOn_finset_prod_complex _ _ fun j _ ↦ continuousOn_const.mul ?_)
      have h1 : (fun s : ℂ ↦ thetaQ (q ^ n) ((-1 : ℂ) ^ (n - 1) * q ^ j.1 * s * y (σ j) ^ n)) =
          fun s ↦ TauCeti.qTheta (q ^ n) (((-1 : ℂ) ^ (n - 1) * q ^ j.1 * y (σ j) ^ n) * s) := by
        ext s; rw [thetaQ_def]; congr 1; ring
      rw [h1]
      refine (TauCeti.differentiableOn_qTheta hqn).continuousOn.comp (by fun_prop) fun s hs0 ↦ ?_
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0))
        (pow_ne_zero _ hq₀)) (pow_ne_zero _ (hy.1 _))) hs0
    have hR_cont : ContinuousOn (fun s : ℂ ↦ RHS y s) {0}ᶜ := by
      simp only [RHS]
      refine ((continuousOn_const.mul ?_).mul continuousOn_const)
      have h1 : (fun s : ℂ ↦ thetaQ q (s * ∏ i : Fin n, y i)) =
          fun s ↦ TauCeti.qTheta q ((∏ i : Fin n, y i) * s) := by
        ext s; rw [thetaQ_def]; congr 1; ring
      rw [h1]
      refine (TauCeti.differentiableOn_qTheta hq).continuousOn.comp (by fun_prop) fun s hs0 ↦ ?_
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hy.1 i) hs0
    obtain ⟨u_seq, hu_spec⟩ : ∃ u_seq : ℕ → ℂ,
        ∀ m : ℕ, (∃ r ∈ Set.Ioo (0 : ℝ) (1 / (m + 1 : ℝ)), t' + (r : ℂ) = u_seq m) ∧
          u_seq m ∉ BadS := by
      refine ⟨fun m ↦ t' + ((Classical.choose (exists_mem_Ioo_not_mem_countable
        (by positivity : (0 : ℝ) < 1 / (m + 1 : ℝ)) hBadS_cnt t') : ℝ) : ℂ), fun m ↦ ?_⟩
      have hs := Classical.choose_spec (exists_mem_Ioo_not_mem_countable
        (by positivity : (0 : ℝ) < 1 / (m + 1 : ℝ)) hBadS_cnt t')
      exact ⟨⟨_, hs.1, rfl⟩, hs.2⟩
    have hu_tendsto : Tendsto u_seq atTop (𝓝 t') := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      obtain ⟨⟨r, hr, hrm⟩, _⟩ := hu_spec m
      rw [← hrm, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      exact hr.2.le
    have hu_ne0 : ∀ m : ℕ, u_seq m ∈ ({0} : Set ℂ)ᶜ := fun m h0 ↦
      (hu_spec m).2 (Or.inl (Or.inl (Or.inl h0)))
    have hL_lim := (hL_cont t' ht0).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tendsto
        (Filter.Eventually.of_forall hu_ne0))
    have hR_lim := (hR_cont t' ht0).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tendsto
        (Filter.Eventually.of_forall hu_ne0))
    have heq_m (m : ℕ) : LHS y (u_seq m) = RHS y (u_seq m) := hgen_s (u_seq m) (hu_spec m).2
    exact tendsto_nhds_unique (hL_lim.congr heq_m) hR_lim
  have hgen_all : ∀ y : Fin n → ℂ, GenA y → LHS y t = RHS y t := fun y hy ↦
    congrFun (eq_of_eq_at_base_elliptic (F := fun z (s : {s : ℂ // s ≠ 0}) ↦ LHS z s.1)
      (G := fun z (s : {s : ℂ // s ≠ 0}) ↦ RHS z s.1) hx₀_gen
      (funext fun s ↦ hbase_all_s s.1) hupd
      (fun z k hz hbk ↦ funext (hstep z k hz (congrFun hbk))) y hy) ⟨t, ht⟩
  have hLHS_cont : ContinuousOn (fun y : Fin n → ℂ ↦ LHS y t) {y | ∀ i, y i ≠ 0} := by
    refine continuousOn_det_of_entries fun i j ↦
      ((continuous_apply i).continuousOn.pow _).mul ?_
    have h1 : (fun y : Fin n → ℂ ↦ thetaQ (q ^ n) ((-1 : ℂ) ^ (n - 1) * q ^ j.1 * t * y i ^ n)) =
        fun y ↦ TauCeti.qTheta (q ^ n) (((-1 : ℂ) ^ (n - 1) * q ^ j.1 * t) * y i ^ n) := by
      ext y; rw [thetaQ_def]
    rw [h1]
    refine (TauCeti.differentiableOn_qTheta hqn).continuousOn.comp
      (continuousOn_const.mul ((continuous_apply i).continuousOn.pow n)) fun y hy ↦ ?_
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0))
      (pow_ne_zero _ hq₀)) ht) (pow_ne_zero _ (hy i))
  have hRHS_cont : ContinuousOn (fun y : Fin n → ℂ ↦ RHS y t) {y | ∀ i, y i ≠ 0} := by
    refine (continuousOn_const.mul ?_).mul ?_
    · have h1 : (fun y : Fin n → ℂ ↦ thetaQ q (t * ∏ i : Fin n, y i)) =
          fun y ↦ TauCeti.qTheta q (t * ∏ i : Fin n, y i) := rfl
      rw [h1]
      refine (TauCeti.differentiableOn_qTheta hq).continuousOn.comp
        (continuousOn_const.mul (continuousOn_finset_prod_complex _ _ fun i _ ↦
          (continuous_apply i).continuousOn)) fun y hy ↦ ?_
      exact mul_ne_zero ht (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hy i)
    · refine continuousOn_finset_prod_complex _ _ fun i _ ↦
        continuousOn_finset_prod_complex _ _ fun j _ ↦ ?_
      refine ((continuous_apply j).continuousOn).mul ?_
      have h1 : (fun y : Fin n → ℂ ↦ thetaQ q (y i / y j)) =
          fun y ↦ TauCeti.qTheta q (y i / y j) := rfl
      rw [h1]
      refine (TauCeti.differentiableOn_qTheta hq).continuousOn.comp
        (((continuous_apply i).continuousOn).div ((continuous_apply j).continuousOn)
          fun y hy ↦ hy j) fun y hy ↦ ?_
      exact div_ne_zero (hy i) (hy j)
  refine eq_of_eqOn_generic_ne_zero (Set.countable_range x₀) hLHS_cont hRHS_cont
    (fun y hy0 hdiv _ _ _ hcmul _ ↦ hgen_all y ⟨hy0, hdiv,
      fun i m _ r hr ↦ hcmul i (x₀ m) (Set.mem_range_self m) r hr,
      fun i m _ h ↦ hcmul i (x₀ m) (Set.mem_range_self m) 0 (by simpa using h)⟩) hx


end Papers.arxiv_2603_12438
