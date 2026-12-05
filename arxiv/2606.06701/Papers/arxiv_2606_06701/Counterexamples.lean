module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taylor Daniels, Tim Huber, James
   McLaughlin, Dongxi Ye, "Vanishing Coefficients in Products of Quintuple Products",
   arXiv:2606.06701v1, https://arxiv.org/abs/2606.06701v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06701.MainTheorem

/-!
# Shared-Carrier Disproofs of Printed Source Discrepancies

Formal counterexamples (`*_counterexample`) on the shared formal/analytic carriers (`quintProd`,
`TauCeti.qPochhammerInf`, `quintProdCoeff`, `corProdCoeff`) witnessing the three printed
formula/domain discrepancies in `quintupleprodvanish642026matrixproof.tex`, paired with the
repaired theorems proved in `TripleAndQuintuple.lean`, `FormalDissection.lean`, and
`MainTheorem.lean`:

1. `anqn_quotient_counterexample`: disproves the printed single-base quotient in the Abstract
   (`:131`) and `\eqref{anqn}` (`:159`), where $(q^p; q^p)_\infty^2$ is placed in the denominator
   instead of the numerator and the $(-q^{\dots}; q^p)_\infty$ denominator is squared.
2. `mainthmeq1_taylor_pole_counterexample` and `maincoreq1_taylor_pole_counterexample`:
   disprove the unrestricted $\mathbb{N}$-indexed Taylor series claim $\sum_{t = 0}^\infty a_t q^t$
   in `\eqref{anqn}` (`:159`), `\eqref{mainthmeq1}` (`:215`, `:448`), and `\eqref{maincoreq1}`
   (`:660`) at $p = 5 = 2^2 + 1^2$, $b = 2$ (where $2 b m = 8 > 5$ creates a $q^{-3}$ pole with
   coefficient $-1$).
3. `excor1_part1_q26_typo_counterexample`: disproves the printed $q^{26}$ factor in
   **Example 2(1)** (`\ref{excor1}`, `:683`), where $(q, q^6, q^{31}, q^{26}; q^{37})_\infty$ was
   printed in place of $(q, q^6, q^{31}, q^{36}; q^{37})_\infty$.
-/

namespace Papers.arxiv_2606_06701

@[expose] public section

section RealQPochhammerBounds

private lemma one_sub_two_mul_le_qPochhammer_self {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - 2 * x + x ^ (m + 1) ≤ TauCeti.qPochhammer x x m := by
  induction m with
  | zero =>
    rw [TauCeti.qPochhammer_zero, pow_one]
    linarith
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ]
    have hfac_nn : 0 ≤ 1 - x * x ^ m := by
      rw [← pow_succ']
      exact sub_nonneg.mpr (pow_le_one₀ hx0 hx1)
    have hmul : (1 - 2 * x + x ^ (m + 1)) * (1 - x * x ^ m) ≤
        TauCeti.qPochhammer x x m * (1 - x * x ^ m) :=
      mul_le_mul_of_nonneg_right ih hfac_nn
    have hstep : 1 - 2 * x + x ^ (m + 2) ≤ (1 - 2 * x + x ^ (m + 1)) * (1 - x * x ^ m) := by
      have hxm : x ^ m ≤ 1 := pow_le_one₀ hx0 hx1
      have hprod : 0 ≤ x ^ (m + 2) * (1 - x ^ m) :=
        mul_nonneg (pow_nonneg hx0 (m + 2)) (sub_nonneg.mpr hxm)
      have hid : (1 - 2 * x + x ^ (m + 1)) * (1 - x * x ^ m) - (1 - 2 * x + x ^ (m + 2)) =
          x ^ (m + 2) * (1 - x ^ m) := by ring
      linarith
    exact hstep.trans hmul

private lemma one_sub_two_mul_le_qPochhammerInf_self {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    1 - 2 * x ≤ TauCeti.qPochhammerInf x x := by
  have hnorm : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg hx0]
  have htend := TauCeti.tendsto_qPochhammer hnorm x
  refine ge_of_tendsto htend (Filter.Eventually.of_forall fun m ↦ ?_)
  have hpow : 0 ≤ x ^ (m + 1) := pow_nonneg hx0 (m + 1)
  linarith [one_sub_two_mul_le_qPochhammer_self hx0 hx1.le m]

private lemma one_add_le_qPochhammerInf_neg {c x : ℝ} (hc : 0 ≤ c) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    1 + c ≤ TauCeti.qPochhammerInf (-c) x := by
  have hnorm : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg hx0]
  have htend := (TauCeti.tendsto_qPochhammer hnorm (-c)).comp (Filter.tendsto_add_atTop_nat 1)
  refine ge_of_tendsto htend (Filter.Eventually.of_forall fun m ↦ ?_)
  dsimp only [Function.comp_apply]
  induction m with
  | zero =>
    rw [zero_add, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero]
    linarith
  | succ m ih =>
    rw [Nat.succ_add, TauCeti.qPochhammer_succ]
    have h1 : 1 ≤ 1 - (-c) * x ^ (m + 1) := by
      have : 0 ≤ c * x ^ (m + 1) := mul_nonneg hc (pow_nonneg hx0 (m + 1))
      linarith
    have hnn : 0 ≤ 1 + c := by linarith
    calc 1 + c = (1 + c) * 1 := (mul_one _).symm
      _ ≤ TauCeti.qPochhammer (-c) x (m + 1) * (1 - (-c) * x ^ (m + 1)) :=
          mul_le_mul ih h1 zero_le_one (hnn.trans ih)

private lemma qPochhammerInf_strictAnti_first {a₁ a₂ x : ℝ}
    (ha₁ : 0 ≤ a₁) (hlt : a₁ < a₂) (ha₂ : a₂ < 1) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    TauCeti.qPochhammerInf a₂ x < TauCeti.qPochhammerInf a₁ x := by
  have hnorm : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg hx0]
  rw [TauCeti.qPochhammerInf_eq_mul_shift hnorm a₂,
    TauCeti.qPochhammerInf_eq_mul_shift hnorm a₁]
  have hle_fin : ∀ m : ℕ,
      TauCeti.qPochhammer (a₂ * x) x m ≤ TauCeti.qPochhammer (a₁ * x) x m := fun m ↦ by
    rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]
    refine Finset.prod_le_prod₀ (fun k _ ↦ ?_) (fun k _ ↦ ?_)
    · have hpow : x ^ k ≤ 1 := pow_le_one₀ hx0 hx1.le
      have hax : a₂ * x * x ^ k ≤ a₂ := by
        have hxk1 : x * x ^ k ≤ 1 :=
          (mul_le_mul_of_nonneg_left hpow hx0).trans (by linarith)
        calc a₂ * x * x ^ k = a₂ * (x * x ^ k) := mul_assoc _ _ _
          _ ≤ a₂ * 1 := mul_le_mul_of_nonneg_left hxk1 (ha₁.trans hlt.le)
          _ = a₂ := mul_one a₂
      linarith
    · have hpow : 0 ≤ x * x ^ k := mul_nonneg hx0 (pow_nonneg hx0 k)
      nlinarith
  have hnn_fin : ∀ m : ℕ, 0 ≤ TauCeti.qPochhammer (a₂ * x) x m := fun m ↦
    (TauCeti.qPochhammer_pos
      ((mul_le_of_le_one_right (ha₁.trans hlt.le) hx1.le).trans_lt ha₂) hx0 hx1.le m).le
  have ht1 := TauCeti.tendsto_qPochhammer hnorm (a₁ * x)
  have ht2 := TauCeti.tendsto_qPochhammer hnorm (a₂ * x)
  have hle_inf : TauCeti.qPochhammerInf (a₂ * x) x ≤ TauCeti.qPochhammerInf (a₁ * x) x :=
    le_of_tendsto_of_tendsto ht2 ht1 (Filter.Eventually.of_forall hle_fin)
  have hnn_inf : 0 ≤ TauCeti.qPochhammerInf (a₂ * x) x :=
    ge_of_tendsto ht2 (Filter.Eventually.of_forall hnn_fin)
  have hne1 : TauCeti.qPochhammerInf (a₁ * x) x ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnorm ?_
    rw [Real.norm_of_nonneg (mul_nonneg ha₁ hx0)]
    exact (mul_le_of_le_one_right ha₁ hx1.le).trans_lt (hlt.trans ha₂)
  have hpos1 : 0 < TauCeti.qPochhammerInf (a₁ * x) x :=
    lt_of_le_of_ne (hnn_inf.trans hle_inf) hne1.symm
  calc (1 - a₂) * TauCeti.qPochhammerInf (a₂ * x) x
      ≤ (1 - a₂) * TauCeti.qPochhammerInf (a₁ * x) x :=
        mul_le_mul_of_nonneg_left hle_inf (by linarith)
    _ < (1 - a₁) * TauCeti.qPochhammerInf (a₁ * x) x :=
        mul_lt_mul_of_pos_right (by linarith) hpos1

end RealQPochhammerBounds

section Discrepancy1AnqnQuotient

/-- **Counterexample 1 (`\eqref{anqn}` & Abstract quotient discrepancy)**:
at $p = 5 = 2^2 + 1^2$, $b = 1$, $m = 2$, $n = 1$, and $q = 1 / 2 \in (0, 1)$, the printed
single-base quotient in `quintupleprodvanish642026matrixproof.tex:131` and `:159` does NOT equal
$Q(q^{b m}, q^p) Q(q^{b n}, q^p)$ (contrast `quintProd_mul_eq_div_repaired_real`). -/
theorem anqn_quotient_counterexample :
    let q : ℝ := 1 / 2
    let p : ℤ := 5
    let b : ℤ := 1
    let m : ℤ := 2
    let n : ℤ := 1
    quintProd (q ^ (b * m)) (q ^ p) * quintProd (q ^ (b * n)) (q ^ p) ≠
      (TauCeti.qPochhammerInf (q ^ (2 * b * m)) (q ^ p) *
          TauCeti.qPochhammerInf (q ^ (p - 2 * b * m)) (q ^ p) *
          TauCeti.qPochhammerInf (q ^ (2 * b * n)) (q ^ p) *
          TauCeti.qPochhammerInf (q ^ (p - 2 * b * n)) (q ^ p)) /
        ((TauCeti.qPochhammerInf (q ^ p) (q ^ p) *
            TauCeti.qPochhammerInf (-q ^ (b * m)) (q ^ p) *
            TauCeti.qPochhammerInf (-q ^ (p - b * m)) (q ^ p) *
            TauCeti.qPochhammerInf (-q ^ (b * n)) (q ^ p) *
            TauCeti.qPochhammerInf (-q ^ (p - b * n)) (q ^ p)) ^ 2) := by
  intro q p b m n hbad
  have hrep := quintProd_mul_eq_div_repaired_real
    (by norm_num : (0 : ℝ) < q) (by norm_num : q < 1) (by norm_num : (0 : ℤ) < p) b m n
  rw [hrep] at hbad
  have hqp_norm : ‖q ^ p‖ < 1 := by
    dsimp only [q, p]
    norm_num
  have hpos_ne : ∀ k : ℤ, 0 < k → TauCeti.qPochhammerInf (q ^ k) (q ^ p) ≠ 0 := fun k hk ↦ by
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqp_norm ?_
    have hk_nat : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk.le).symm
    rw [hk_nat, zpow_natCast]
    exact norm_pow_lt_one (by norm_num [q]) (by omega)
  have hN_ne :
      TauCeti.qPochhammerInf (q ^ (2 * b * m)) (q ^ p) *
        TauCeti.qPochhammerInf (q ^ (p - 2 * b * m)) (q ^ p) *
        TauCeti.qPochhammerInf (q ^ (2 * b * n)) (q ^ p) *
        TauCeti.qPochhammerInf (q ^ (p - 2 * b * n)) (q ^ p) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero
      (hpos_ne _ (by norm_num [b, m]))
      (hpos_ne _ (by norm_num [p, b, m])))
      (hpos_ne _ (by norm_num [b, n])))
      (hpos_ne _ (by norm_num [p, b, n]))
  have hE_ge : (15 : ℝ) / 16 ≤ TauCeti.qPochhammerInf (q ^ p) (q ^ p) := by
    have h := one_sub_two_mul_le_qPochhammerInf_self
      (x := q ^ p) (by norm_num [q, p]) (by norm_num [q, p])
    exact le_trans (by norm_num [q, p]) h
  have hE_pos : 0 < TauCeti.qPochhammerInf (q ^ p) (q ^ p) :=
    lt_of_lt_of_le (by norm_num) hE_ge
  have hD1 : (5 : ℝ) / 4 ≤ TauCeti.qPochhammerInf (-q ^ (b * m)) (q ^ p) := by
    have h := one_add_le_qPochhammerInf_neg
      (c := q ^ (b * m)) (x := q ^ p) (by norm_num [q, b, m]) (by norm_num [q, p])
      (by norm_num [q, p])
    exact le_trans (by norm_num [q, b, m]) h
  have hD2 : (9 : ℝ) / 8 ≤ TauCeti.qPochhammerInf (-q ^ (p - b * m)) (q ^ p) := by
    have h := one_add_le_qPochhammerInf_neg
      (c := q ^ (p - b * m)) (x := q ^ p) (by norm_num [q, p, b, m]) (by norm_num [q, p])
      (by norm_num [q, p])
    exact le_trans (by norm_num [q, p, b, m]) h
  have hD3 : (3 : ℝ) / 2 ≤ TauCeti.qPochhammerInf (-q ^ (b * n)) (q ^ p) := by
    have h := one_add_le_qPochhammerInf_neg
      (c := q ^ (b * n)) (x := q ^ p) (by norm_num [q, b, n]) (by norm_num [q, p])
      (by norm_num [q, p])
    exact le_trans (by norm_num [q, b, n]) h
  have hD4 : (17 : ℝ) / 16 ≤ TauCeti.qPochhammerInf (-q ^ (p - b * n)) (q ^ p) := by
    have h := one_add_le_qPochhammerInf_neg
      (c := q ^ (p - b * n)) (x := q ^ p) (by norm_num [q, p, b, n]) (by norm_num [q, p])
      (by norm_num [q, p])
    exact le_trans (by norm_num [q, p, b, n]) h
  set N := TauCeti.qPochhammerInf (q ^ (2 * b * m)) (q ^ p) *
    TauCeti.qPochhammerInf (q ^ (p - 2 * b * m)) (q ^ p) *
    TauCeti.qPochhammerInf (q ^ (2 * b * n)) (q ^ p) *
    TauCeti.qPochhammerInf (q ^ (p - 2 * b * n)) (q ^ p)
  set E := TauCeti.qPochhammerInf (q ^ p) (q ^ p)
  set D := TauCeti.qPochhammerInf (-q ^ (b * m)) (q ^ p) *
    TauCeti.qPochhammerInf (-q ^ (p - b * m)) (q ^ p) *
    TauCeti.qPochhammerInf (-q ^ (b * n)) (q ^ p) *
    TauCeti.qPochhammerInf (-q ^ (p - b * n)) (q ^ p)
  have hD_ge : (3 : ℝ) / 2 ≤ D := by
    have h12 : (45 : ℝ) / 32 ≤
        TauCeti.qPochhammerInf (-q ^ (b * m)) (q ^ p) *
          TauCeti.qPochhammerInf (-q ^ (p - b * m)) (q ^ p) := by nlinarith
    have h34 : (51 : ℝ) / 32 ≤
        TauCeti.qPochhammerInf (-q ^ (b * n)) (q ^ p) *
          TauCeti.qPochhammerInf (-q ^ (p - b * n)) (q ^ p) := by nlinarith
    have hprod : D =
        (TauCeti.qPochhammerInf (-q ^ (b * m)) (q ^ p) *
          TauCeti.qPochhammerInf (-q ^ (p - b * m)) (q ^ p)) *
        (TauCeti.qPochhammerInf (-q ^ (b * n)) (q ^ p) *
          TauCeti.qPochhammerInf (-q ^ (p - b * n)) (q ^ p)) := by
      dsimp only [D]
      ring
    rw [hprod]
    nlinarith
  have hD_ne : D ≠ 0 := by linarith
  have hE_ne : E ≠ 0 := hE_pos.ne'
  have hED_eq : (TauCeti.qPochhammerInf (q ^ p) (q ^ p) *
      TauCeti.qPochhammerInf (-q ^ (b * m)) (q ^ p) *
      TauCeti.qPochhammerInf (-q ^ (p - b * m)) (q ^ p) *
      TauCeti.qPochhammerInf (-q ^ (b * n)) (q ^ p) *
      TauCeti.qPochhammerInf (-q ^ (p - b * n)) (q ^ p)) ^ 2 = E ^ 2 * D ^ 2 := by
    dsimp only [E, D]
    ring
  rw [hED_eq, div_eq_div_iff hD_ne (mul_ne_zero (pow_ne_zero 2 hE_ne) (pow_ne_zero 2 hD_ne))]
    at hbad
  have h1 : E ^ 4 * D = 1 :=
    mul_left_cancel₀ (mul_ne_zero hN_ne hD_ne) (by linear_combination hbad)
  have hE4_ge : (50625 : ℝ) / 65536 ≤ E ^ 4 := by
    have hE2 : (225 : ℝ) / 256 ≤ E ^ 2 := by nlinarith
    nlinarith
  nlinarith

end Discrepancy1AnqnQuotient

section Discrepancy2TaylorPoleForLargeB

private lemma quintLaurent_four_five_neg :
    (∀ t < (-3 : ℤ), (quintLaurent 4 5).coeff t = 0) ∧
      (quintLaurent 4 5).coeff (-3) = -1 := by
  have hp : (0 : ℤ) < 5 := by norm_num
  have he1 : ∀ k : ℤ, -2 ≤ quintExp1 4 5 k := fun k ↦ by
    rw [quintExp1_def]
    have h2 := two_mul_pentagonal_int k
    rcases lt_trichotomy k 0 with hlt | rfl | hgt
    · by_cases hk1 : k = -1
      · subst hk1
        norm_num at h2 ⊢
      · have hj2 : 2 ≤ -k := by omega
        have hge : 3 * (-k) ≤ (3 * k - 1) * k / 2 := by
          have : 6 * (-k) ≤ (3 * k - 1) * k := by nlinarith
          omega
        nlinarith
    · norm_num
    · have hge : 1 ≤ (3 * k - 1) * k / 2 := by
        have : 2 ≤ (3 * k - 1) * k := by nlinarith
        omega
      nlinarith
  have he2 : ∀ k : ℤ, k ≠ -1 → 4 ≤ quintExp2 4 5 k := fun k hne ↦ by
    rw [quintExp2_def]
    have h2 := two_mul_pentagonal_int k
    rcases lt_trichotomy k 0 with hlt | rfl | hgt
    · by_cases hk2 : k = -2
      · subst hk2
        norm_num at h2 ⊢
      · have hj3 : 3 ≤ -k := by omega
        have hge : 3 * (-k) ≤ (3 * k - 1) * k / 2 + k := by
          have : 6 * (-k) ≤ (3 * k - 1) * k + 2 * k := by nlinarith
          omega
        nlinarith
    · norm_num
    · have hge : 1 ≤ (3 * k - 1) * k / 2 := by
        have : 2 ≤ (3 * k - 1) * k := by nlinarith
        omega
      nlinarith
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rw [coeff_quintLaurent]
    simp only [quintRawCoeff_def, hp, ↓reduceDIte]
    have h1 : (quintExp1_fiber_finite hp 4 t).toFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred] at hk
      linarith [he1 k]
    have h2 : (quintExp2_fiber_finite hp 4 t).toFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred] at hk
      by_cases hk1 : k = -1
      · subst hk1
        rw [quintExp2_def] at hk
        have hm := two_mul_pentagonal_int (-1)
        norm_num at hm hk
        omega
      · linarith [he2 k hk1]
    rw [h1, h2]
    simp
  · rw [coeff_quintLaurent]
    simp only [quintRawCoeff_def, hp, ↓reduceDIte]
    have h1 : (quintExp1_fiber_finite hp 4 (-3)).toFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred] at hk
      linarith [he1 k]
    have h2 : (quintExp2_fiber_finite hp 4 (-3)).toFinset = {-1} := by
      ext k
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred, Finset.mem_singleton]
      constructor
      · intro hk
        by_contra hk1
        linarith [he2 k hk1]
      · rintro rfl
        rw [quintExp2_def]
        have hm := two_mul_pentagonal_int (-1)
        norm_num at hm ⊢
    rw [h1, h2]
    simp

private lemma quintProd_and_corProd_five_two_neg :
    (∀ t < (-3 : ℤ), quintProdCoeff 5 2 2 1 t = 0 ∧ corProdCoeff 5 2 2 1 t = 0) ∧
      quintProdCoeff 5 2 2 1 (-3) = -1 ∧
      corProdCoeff 5 2 2 1 (-3) = -1 := by
  obtain ⟨h4_lt, h4_eq⟩ := quintLaurent_four_five_neg
  have h2_lt : ∀ t < 0, (quintLaurent 2 5).coeff t = 0 := fun t ht ↦
    quintLaurent_coeff_eq_zero_of_neg (by norm_num) (by norm_num) (by norm_num) ht
  have h2_zero : (quintLaurent 2 5).coeff 0 = 1 := by
    rw [quintLaurent_coeff_low_deg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hQ_lt : ∀ t < (-3 : ℤ), quintProdCoeff 5 2 2 1 t = 0 := fun t ht ↦ by
    rw [quintProdCoeff_def, quintProdLaurent_def]
    norm_num
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    by_cases hv : uv.2 < 0
    · exfalso
      exact huv.2.1 (h2_lt uv.2 hv)
    · exfalso
      exact huv.1 (h4_lt uv.1 (by omega))
  have hQ_eq : quintProdCoeff 5 2 2 1 (-3) = -1 := by
    rw [quintProdCoeff_def, quintProdLaurent_def]
    norm_num
    rw [HahnSeries.coeff_mul]
    have hsub : Finset.antidiagonal (quintLaurent 4 5).isPWO_support
        (quintLaurent 2 5).isPWO_support (-3) ⊆ {(-3, 0)} := fun uv huv ↦ by
      rw [Finset.mem_antidiagonal] at huv
      have hu : -3 ≤ uv.1 := by
        by_contra hlt
        exact huv.1 (h4_lt uv.1 (not_le.mp hlt))
      have hv : 0 ≤ uv.2 := by
        by_contra hlt
        exact huv.2.1 (h2_lt uv.2 (not_le.mp hlt))
      have heq : uv = (-3, 0) := Prod.ext (by omega) (by omega)
      exact Finset.mem_singleton.mpr heq
    have hmem1 : ((-3 : ℤ), (0 : ℤ)) ∈ Finset.antidiagonal (quintLaurent 4 5).isPWO_support
        (quintLaurent 2 5).isPWO_support (-3) := by
      rw [Finset.mem_antidiagonal, HahnSeries.mem_support, HahnSeries.mem_support]
      dsimp only
      rw [h4_eq, h2_zero]
      exact ⟨by norm_num, by norm_num, by norm_num⟩
    have heq_set1 : Finset.antidiagonal (quintLaurent 4 5).isPWO_support
        (quintLaurent 2 5).isPWO_support (-3) = {(-3, 0)} :=
      Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem1)
    rw [heq_set1, Finset.sum_singleton, h4_eq, h2_zero]
    norm_num
  have hC_lt : ∀ t < (-3 : ℤ), corProdCoeff 5 2 2 1 t = 0 := fun t ht ↦ by
    rw [corProdCoeff_def, corProdLaurent_def, HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    by_cases hv : uv.2 < 0
    · exfalso
      exact huv.2.1 (coeff_ofPowerSeries_eq_zero_of_neg _ hv)
    · exfalso
      exact huv.1 (hQ_lt uv.1 (by omega))
  have hinv_zero :
      (HahnSeries.ofPowerSeries ℤ ℤ (invQPochSelfPowerSeries (5 : ℤ).toNat ^ 2)).coeff 0 = 1 := by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, HahnSeries.ofPowerSeries_apply_coeff,
      invQPochSelfPowerSeries_eq_stretch (5 : ℤ).toNat, ← map_pow,
      coeff_stretchPowerSeries_of_ne_zero (by decide : (5 : ℤ).toNat ≠ 0),
      ite_eq_left (Nat.dvd_zero _), Nat.zero_div]
    have hm := congrArg PowerSeries.constantCoeff
      (show qPochSelfPowerSeries 1 ^ 2 * invQPochSelfPowerSeries 1 ^ 2 = 1 by
        rw [← mul_pow, qPochSelfPowerSeries_mul_inv, one_pow])
    simpa using hm
  have hC_eq : corProdCoeff 5 2 2 1 (-3) = -1 := by
    rw [corProdCoeff_def, corProdLaurent_def, HahnSeries.coeff_mul]
    have hsub : Finset.antidiagonal (quintProdLaurent 5 2 2 1).isPWO_support
        (HahnSeries.ofPowerSeries ℤ ℤ (invQPochSelfPowerSeries (5 : ℤ).toNat ^ 2)).isPWO_support
        (-3) ⊆ {(-3, 0)} := fun uv huv ↦ by
      rw [Finset.mem_antidiagonal] at huv
      have hu : -3 ≤ uv.1 := by
        by_contra hlt
        exact huv.1 (hQ_lt uv.1 (not_le.mp hlt))
      have hv : 0 ≤ uv.2 := by
        by_contra hlt
        exact huv.2.1 (coeff_ofPowerSeries_eq_zero_of_neg _ (not_le.mp hlt))
      exact Finset.mem_singleton.mpr (Prod.ext (by omega) (by omega))
    have hmem2 : ((-3 : ℤ), (0 : ℤ)) ∈ Finset.antidiagonal (quintProdLaurent 5 2 2 1).isPWO_support
        (HahnSeries.ofPowerSeries ℤ ℤ
          (invQPochSelfPowerSeries (5 : ℤ).toNat ^ 2)).isPWO_support (-3) := by
      rw [Finset.mem_antidiagonal, HahnSeries.mem_support, HahnSeries.mem_support]
      dsimp only
      rw [← quintProdCoeff_def, hQ_eq, hinv_zero]
      exact ⟨by norm_num, by norm_num, by norm_num⟩
    have heq_set2 : Finset.antidiagonal (quintProdLaurent 5 2 2 1).isPWO_support
        (HahnSeries.ofPowerSeries ℤ ℤ
          (invQPochSelfPowerSeries (5 : ℤ).toNat ^ 2)).isPWO_support (-3) = {(-3, 0)} :=
      Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem2)
    rw [heq_set2, Finset.sum_singleton, ← quintProdCoeff_def, hQ_eq, hinv_zero]
    norm_num
  exact ⟨fun t ht ↦ ⟨hQ_lt t ht, hC_lt t ht⟩, hQ_eq, hC_eq⟩

/-- **Counterexample 2a (`\eqref{anqn}` & `\eqref{mainthmeq1}` Taylor-domain discrepancy)**:
at $p = 5 = 2^2 + 1^2$ ($p \equiv 1 \pmod 4$ prime, $m = 2 > 0$, $n = 1 > 0$) and $b = 2 > 0$,
`quintProdCoeff 5 2 2 1 (-3) = -1 ≠ 0`, and no $\mathbb{N}$-indexed Taylor series
$\sum_{t = 0}^\infty a_t q^t$ converges to $Q(q^{b m}, q^p) Q(q^{b n}, q^p)$ across $q \in (0, 1)$
(contrast `hasSum_quintProdCoeff` and `hasSum_nat_of_two_mul_le`). -/
theorem mainthmeq1_taylor_pole_counterexample :
    Prime (5 : ℤ) ∧ (5 : ℤ) ≡ 1 [ZMOD 4] ∧ (5 : ℤ) = 2 ^ 2 + 1 ^ 2 ∧
      quintProdCoeff 5 2 2 1 (-3) = -1 ∧
      ¬ ∃ a : ℕ → ℝ, ∀ q : ℝ, 0 < q → q < 1 →
        HasSum (fun t : ℕ ↦ a t * q ^ t)
          (quintProd (q ^ ((2 : ℤ) * 2)) (q ^ (5 : ℤ)) *
            quintProd (q ^ ((2 : ℤ) * 1)) (q ^ (5 : ℤ))) := by
  obtain ⟨h_lt, hQ_eq, _⟩ := quintProd_and_corProd_five_two_neg
  refine ⟨Int.prime_iff_natAbs_prime.mpr (by decide), by decide, by norm_num, hQ_eq, ?_⟩
  rintro ⟨a, ha⟩
  let aExt : ℤ → ℝ := fun t ↦ if 0 ≤ t then a t.toNat else 0
  have haExt_sum : ∀ q : ℝ, 0 < q → q < 1 →
      HasSum (fun t : ℤ ↦ aExt t * q ^ t)
        (quintProd (q ^ ((2 : ℤ) * 2)) (q ^ (5 : ℤ)) *
          quintProd (q ^ ((2 : ℤ) * 1)) (q ^ (5 : ℤ))) := fun q hq0 hq1 ↦ by
    have hinj : Function.Injective (Nat.cast : ℕ → ℤ) := Nat.cast_injective
    have h1 := ha q hq0 hq1
    rw [← hinj.hasSum_iff]
    · refine h1.congr_fun fun n ↦ ?_
      dsimp only [Function.comp_apply, aExt]
      rw [ite_eq_left (Nat.cast_nonneg n), Int.toNat_natCast, zpow_natCast]
    · intro t ht
      dsimp only [aExt]
      split_ifs with h0
      · exfalso
        exact ht ⟨t.toNat, Int.toNat_of_nonneg h0⟩
      · rw [zero_mul]
  have heq := eq_quintProdCoeff_of_hasSum_real (by norm_num : (0 : ℤ) < 5)
    ⟨0, fun t ht ↦ ite_eq_right (not_le.mpr ht)⟩ haExt_sum (-3)
  change aExt (-3) = (quintProdCoeff 5 2 2 1 (-3) : ℝ) at heq
  dsimp only [aExt] at heq
  rw [ite_eq_right (by norm_num), hQ_eq] at heq
  norm_num at heq

/-- **Counterexample 2b (`\eqref{maincoreq1}` Taylor-domain discrepancy)**:
at $p = 5 = 2^2 + 1^2$ and $b = 2 > 0$, `corProdCoeff 5 2 2 1 (-3) = -1 ≠ 0`, and no
$\mathbb{N}$-indexed Taylor series $\sum_{t = 0}^\infty c_t q^t$ converges to
$Q(q^{b m}, q^p) Q(q^{b n}, q^p) / (q^p; q^p)_\infty^2$ across $q \in (0, 1)$
(contrast `hasSum_corProdCoeff` and `hasSum_nat_of_two_mul_le`). -/
theorem maincoreq1_taylor_pole_counterexample :
    corProdCoeff 5 2 2 1 (-3) = -1 ∧
      ¬ ∃ c : ℕ → ℝ, ∀ q : ℝ, 0 < q → q < 1 →
        HasSum (fun t : ℕ ↦ c t * q ^ t)
          (quintProd (q ^ ((2 : ℤ) * 2)) (q ^ (5 : ℤ)) *
            quintProd (q ^ ((2 : ℤ) * 1)) (q ^ (5 : ℤ)) /
            TauCeti.qPochhammerInf (q ^ (5 : ℤ)) (q ^ (5 : ℤ)) ^ 2) := by
  obtain ⟨h_lt, _, hC_eq⟩ := quintProd_and_corProd_five_two_neg
  refine ⟨hC_eq, ?_⟩
  rintro ⟨c, hc⟩
  let f : ℤ → ℝ := fun t ↦
    (if 0 ≤ t then c t.toNat else 0) - (corProdCoeff 5 2 2 1 t : ℝ)
  have hbdd : ∃ M : ℤ, ∀ t < M, f t = 0 := by
    refine ⟨-3, fun t ht ↦ ?_⟩
    dsimp only [f]
    rw [ite_eq_right (by omega), (h_lt t ht).2, Int.cast_zero, sub_zero]
  have hzero := eq_zero_of_bddBelow_hasSum_zero_real hbdd fun q hq0 hq1 ↦ by
    have hinj : Function.Injective (Nat.cast : ℕ → ℤ) := Nat.cast_injective
    have hc_int : HasSum (fun t : ℤ ↦ (if 0 ≤ t then c t.toNat else 0) * q ^ t)
        (quintProd (q ^ ((2 : ℤ) * 2)) (q ^ (5 : ℤ)) *
          quintProd (q ^ ((2 : ℤ) * 1)) (q ^ (5 : ℤ)) /
          TauCeti.qPochhammerInf (q ^ (5 : ℤ)) (q ^ (5 : ℤ)) ^ 2) := by
      have h1 := hc q hq0 hq1
      rw [← hinj.hasSum_iff]
      · refine h1.congr_fun fun n ↦ ?_
        dsimp only [Function.comp_apply]
        rw [ite_eq_left (Nat.cast_nonneg n), Int.toNat_natCast, zpow_natCast]
      · intro t ht
        split_ifs with h0
        · exfalso
          exact ht ⟨t.toNat, Int.toNat_of_nonneg h0⟩
        · rw [zero_mul]
    have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
    obtain ⟨_, hC⟩ := hasSum_corProdCoeff (𝕜 := ℝ) hq0.ne' hq_norm (by norm_num : (0 : ℤ) < 5)
      2 2 1
    simpa only [f, sub_mul, sub_self] using hc_int.sub hC
  have h3 := hzero (-3)
  dsimp only [f] at h3
  rw [ite_eq_right (by norm_num), hC_eq] at h3
  norm_num at h3

end Discrepancy2TaylorPoleForLargeB

section Discrepancy3Example2Part1Typo

/-- **Counterexample 3 (**Example 2(1)** `\ref{excor1}` $q^{26}$ typo)**:
at $q = 1 / 2 \in (0, 1)$, the printed 8-factor product in
`quintupleprodvanish642026matrixproof.tex:683` with $q^{26}$ in place of $q^{36}$ does NOT equal
$\frac{Q(q, q^{37}) Q(q^6, q^{37})}{(q^{37}; q^{37})_\infty^2}$ (contrast `excor1_part1`). -/
theorem excor1_part1_q26_typo_counterexample :
    let q : ℝ := 1 / 2
    quintProd q (q ^ (37 : ℤ)) * quintProd (q ^ (6 : ℤ)) (q ^ (37 : ℤ)) /
        TauCeti.qPochhammerInf (q ^ (37 : ℤ)) (q ^ (37 : ℤ)) ^ 2 ≠
      (TauCeti.qPochhammerInf q (q ^ (37 : ℤ)) *
          TauCeti.qPochhammerInf (q ^ (6 : ℤ)) (q ^ (37 : ℤ)) *
          TauCeti.qPochhammerInf (q ^ (31 : ℤ)) (q ^ (37 : ℤ)) *
          TauCeti.qPochhammerInf (q ^ (26 : ℤ)) (q ^ (37 : ℤ))) *
        (TauCeti.qPochhammerInf (q ^ (25 : ℤ)) (q ^ (74 : ℤ)) *
          TauCeti.qPochhammerInf (q ^ (35 : ℤ)) (q ^ (74 : ℤ)) *
          TauCeti.qPochhammerInf (q ^ (39 : ℤ)) (q ^ (74 : ℤ)) *
          TauCeti.qPochhammerInf (q ^ (49 : ℤ)) (q ^ (74 : ℤ))) := by
  intro q hbad
  have hrep := excor1_part1.1 (q := q) (by norm_num [q]) (by norm_num [q])
  rw [hrep] at hbad
  have hpos_ne : ∀ (a b : ℕ), 0 < a → 0 < b →
      TauCeti.qPochhammerInf (q ^ (a : ℤ)) (q ^ (b : ℤ)) ≠ 0 := fun a b ha hb ↦ by
    rw [zpow_natCast, zpow_natCast]
    have hq1 : ‖q‖ < 1 := by norm_num [q]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one
      (norm_pow_lt_one hq1 hb.ne') (norm_pow_lt_one hq1 ha.ne')
  have h1 : TauCeti.qPochhammerInf q (q ^ (37 : ℤ)) ≠ 0 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, zpow_one] using
      hpos_ne 1 37 (by norm_num) (by norm_num)
  have h6 : TauCeti.qPochhammerInf (q ^ (6 : ℤ)) (q ^ (37 : ℤ)) ≠ 0 :=
    hpos_ne 6 37 (by norm_num) (by norm_num)
  have h31 : TauCeti.qPochhammerInf (q ^ (31 : ℤ)) (q ^ (37 : ℤ)) ≠ 0 :=
    hpos_ne 31 37 (by norm_num) (by norm_num)
  have h25 : TauCeti.qPochhammerInf (q ^ (25 : ℤ)) (q ^ (74 : ℤ)) ≠ 0 :=
    hpos_ne 25 74 (by norm_num) (by norm_num)
  have h35 : TauCeti.qPochhammerInf (q ^ (35 : ℤ)) (q ^ (74 : ℤ)) ≠ 0 :=
    hpos_ne 35 74 (by norm_num) (by norm_num)
  have h39 : TauCeti.qPochhammerInf (q ^ (39 : ℤ)) (q ^ (74 : ℤ)) ≠ 0 :=
    hpos_ne 39 74 (by norm_num) (by norm_num)
  have h49 : TauCeti.qPochhammerInf (q ^ (49 : ℤ)) (q ^ (74 : ℤ)) ≠ 0 :=
    hpos_ne 49 74 (by norm_num) (by norm_num)
  have hP_ne :
      (TauCeti.qPochhammerInf q (q ^ (37 : ℤ)) *
          TauCeti.qPochhammerInf (q ^ (6 : ℤ)) (q ^ (37 : ℤ)) *
          TauCeti.qPochhammerInf (q ^ (31 : ℤ)) (q ^ (37 : ℤ))) *
        (TauCeti.qPochhammerInf (q ^ (25 : ℤ)) (q ^ (74 : ℤ)) *
          TauCeti.qPochhammerInf (q ^ (35 : ℤ)) (q ^ (74 : ℤ)) *
          TauCeti.qPochhammerInf (q ^ (39 : ℤ)) (q ^ (74 : ℤ)) *
          TauCeti.qPochhammerInf (q ^ (49 : ℤ)) (q ^ (74 : ℤ))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h6) h31)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero h25 h35) h39) h49)
  have heq_fac :
      TauCeti.qPochhammerInf (q ^ (36 : ℤ)) (q ^ (37 : ℤ)) =
        TauCeti.qPochhammerInf (q ^ (26 : ℤ)) (q ^ (37 : ℤ)) :=
    mul_left_cancel₀ hP_ne (by linear_combination hbad)
  have hlt_fac :
      TauCeti.qPochhammerInf (q ^ (26 : ℤ)) (q ^ (37 : ℤ)) <
        TauCeti.qPochhammerInf (q ^ (36 : ℤ)) (q ^ (37 : ℤ)) :=
    qPochhammerInf_strictAnti_first
      (by norm_num [q])
      (by norm_num [q])
      (by norm_num [q])
      (by norm_num [q])
      (by norm_num [q])
  linarith

end Discrepancy3Example2Part1Typo

end

end Papers.arxiv_2606_06701
