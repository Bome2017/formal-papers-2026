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

public import Papers.arxiv_2606_06701.TripleAndQuintuple

/-!
# Formal Power/Laurent Series Inverse, Uniqueness, and $p$-Dissection Equivalence

This module establishes the second half of the series infrastructure for Taylor Daniels,
Tim Huber, James McLaughlin, and Dongxi Ye, *Vanishing coefficients in products of quintuple
products* (`arXiv:2606.06701`):

* Analytic `HasSum` bridges for $(q^d; q^d)_\infty$, $(q^d; q^d)_\infty^{-1}$, and
  `corProdCoeff` (**Corollary 1**, `\eqref{maincoreq1}`).
* Uniqueness of bounded-below Laurent series on $(0, 1) \subset \mathbb{R}$
  (`eq_zero_of_bddBelow_hasSum_zero_real`) and the exact formal identity
  `quintProdLaurent_mul_qPochSq_eq_fourfoldLaurent`.
* Algebraic $p$-dissection preservation (`quintProdCoeff_ap_eq_zero_iff_fourfold`,
  `corProdCoeff_ap_eq_zero_iff_quintProdCoeff`) and sharp non-negative Taylor reduction when
  $2 b m \le p$ and $2 b n \le p$.
-/

@[expose] public section

namespace Papers.arxiv_2606_06701

section FormalLaurentAndAnalyticBridges

/-- Ring endomorphism `P(X) ↦ P(X^d)` on `PowerSeries ℤ` (evaluating at $0$ when $d = 0$). -/
noncomputable def stretchPowerSeries (d : ℕ) : PowerSeries ℤ →+* PowerSeries ℤ where
  toFun P :=
    if d = 0 then PowerSeries.C (PowerSeries.constantCoeff P)
    else PowerSeries.mk fun n ↦ if d ∣ n then P.coeff (n / d) else 0
  map_one' := by
    split_ifs with hd
    · simp
    · ext n
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_one, PowerSeries.coeff_one]
      by_cases hn : n = 0
      · subst hn
        simp
      · rw [ite_eq_right hn]
        by_cases h1 : d ∣ n
        · have hn0 : n / d ≠ 0 := fun h0 ↦ hn (Nat.eq_zero_of_dvd_of_div_eq_zero h1 h0)
          rw [ite_eq_left h1, ite_eq_right hn0]
        · rw [ite_eq_right h1]
  map_mul' P Q := by
    split_ifs with hd
    · simp [map_mul]
    · ext n
      rw [PowerSeries.coeff_mk]
      symm
      rw [PowerSeries.coeff_mul]
      by_cases hdn : d ∣ n
      · obtain ⟨k, rfl⟩ := hdn
        have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
        rw [ite_eq_left ⟨k, rfl⟩, Nat.mul_div_cancel_left k hd_pos, PowerSeries.coeff_mul]
        let emb : ℕ × ℕ ↪ ℕ × ℕ :=
          ⟨fun ab ↦ (d * ab.1, d * ab.2), fun ab1 ab2 h12 ↦
            Prod.ext (Nat.eq_of_mul_eq_mul_left hd_pos (Prod.mk.inj h12).1)
              (Nat.eq_of_mul_eq_mul_left hd_pos (Prod.mk.inj h12).2)⟩
        have hsub : (Finset.HasAntidiagonal.antidiagonal k).map emb ⊆
            Finset.HasAntidiagonal.antidiagonal (d * k) := by
          intro uv huv
          rcases Finset.mem_map.mp huv with ⟨ab, hab, rfl⟩
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab ⊢
          change d * ab.1 + d * ab.2 = d * k
          rw [← mul_add, hab]
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun ab _ ↦ ?_
          change (PowerSeries.mk fun m ↦ if d ∣ m then P.coeff (m / d) else 0).coeff (d * ab.1) *
              (PowerSeries.mk fun m ↦ if d ∣ m then Q.coeff (m / d) else 0).coeff (d * ab.2) =
            P.coeff ab.1 * Q.coeff ab.2
          rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, ite_eq_left ⟨ab.1, rfl⟩,
            ite_eq_left ⟨ab.2, rfl⟩, Nat.mul_div_cancel_left _ hd_pos,
            Nat.mul_div_cancel_left _ hd_pos]
        · intro uv huv hnot
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
          rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
          by_cases hdu : d ∣ uv.1
          · by_cases hdv : d ∣ uv.2
            · obtain ⟨a, ha⟩ := hdu
              obtain ⟨b, hb⟩ := hdv
              exfalso
              apply hnot
              rw [Finset.mem_map]
              refine ⟨(a, b), ?_, Prod.ext ha.symm hb.symm⟩
              rw [Finset.HasAntidiagonal.mem_antidiagonal]
              exact Nat.eq_of_mul_eq_mul_left hd_pos (by linarith)
            · rw [ite_eq_right hdv, mul_zero]
          · rw [ite_eq_right hdu, zero_mul]
      · rw [ite_eq_right hdn]
        refine Finset.sum_eq_zero fun uv huv ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
        rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        by_cases hdu : d ∣ uv.1
        · have hdv : ¬ d ∣ uv.2 := fun h2 ↦ hdn (huv ▸ dvd_add hdu h2)
          rw [ite_eq_right hdv, mul_zero]
        · rw [ite_eq_right hdu, zero_mul]
  map_zero' := by
    split_ifs <;> ext n <;> simp
  map_add' P Q := by
    split_ifs with hd
    · simp [map_add]
    · ext n
      simp only [PowerSeries.coeff_mk, map_add]
      split_ifs <;> simp

theorem coeff_stretchPowerSeries_of_ne_zero {d : ℕ} (hd : d ≠ 0) (P : PowerSeries ℤ) (n : ℕ) :
    (stretchPowerSeries d P).coeff n = if d ∣ n then P.coeff (n / d) else 0 := by
  dsimp only [stretchPowerSeries, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [ite_eq_right hd, PowerSeries.coeff_mk]

lemma qPochSelfPowerSeries_eq_stretch (d : ℕ) :
    qPochSelfPowerSeries d = stretchPowerSeries d (PowerSeries.pentagonalSeries ℤ) := by
  rw [qPochSelfPowerSeries_def]
  unfold stretchPowerSeries
  dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs with hd
  · have h0 : PowerSeries.constantCoeff (PowerSeries.pentagonalSeries ℤ) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      simpa [pentagonal_def] using PowerSeries.coeff_pentagonalSeries_pentagonal (R := ℤ) 0
    rw [h0, map_one]
  · rfl

lemma invQPochSelfPowerSeries_eq_stretch (d : ℕ) :
    invQPochSelfPowerSeries d = stretchPowerSeries d (invQPochSelfPowerSeries 1) := by
  have hmul : qPochSelfPowerSeries d * stretchPowerSeries d (invQPochSelfPowerSeries 1) = 1 := by
    rw [qPochSelfPowerSeries_eq_stretch, ← map_mul]
    have h1 : PowerSeries.pentagonalSeries ℤ = qPochSelfPowerSeries 1 := by
      ext n
      simp [qPochSelfPowerSeries_def]
    rw [h1, qPochSelfPowerSeries_mul_inv 1, map_one]
  calc invQPochSelfPowerSeries d
      = invQPochSelfPowerSeries d *
          (qPochSelfPowerSeries d * stretchPowerSeries d (invQPochSelfPowerSeries 1)) := by
        rw [hmul, mul_one]
    _ = (invQPochSelfPowerSeries d * qPochSelfPowerSeries d) *
          stretchPowerSeries d (invQPochSelfPowerSeries 1) := by ring
    _ = stretchPowerSeries d (invQPochSelfPowerSeries 1) := by
        rw [inv_mul_qPochSelfPowerSeries, one_mul]

private noncomputable def geomStepSeries (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ if k + 1 ∣ n then 1 else 0

private lemma one_sub_X_pow_mul_geomStepSeries (k : ℕ) :
    (1 - PowerSeries.X ^ (k + 1) : PowerSeries ℤ) * geomStepSeries k = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one,
    geomStepSeries, PowerSeries.coeff_mk]
  by_cases hkn : k + 1 ≤ n
  · rw [ite_eq_left hkn, PowerSeries.coeff_mk]
    have hn0 : n ≠ 0 := by omega
    rw [ite_eq_right hn0]
    have hdvd_iff : (k + 1 ∣ n) ↔ (k + 1 ∣ n - (k + 1)) :=
      ⟨fun h ↦ Nat.dvd_sub h (dvd_refl _),
       fun h ↦ by simpa [Nat.sub_add_cancel hkn] using dvd_add h (dvd_refl (k + 1))⟩
    by_cases hd : k + 1 ∣ n
    · rw [ite_eq_left hd, ite_eq_left (hdvd_iff.mp hd), sub_self]
    · rw [ite_eq_right hd, ite_eq_right (mt hdvd_iff.mpr hd), sub_self]
  · rw [ite_eq_right hkn, sub_zero]
    by_cases hn0 : n = 0
    · subst hn0
      simp
    · have hnd : ¬ (k + 1 ∣ n) := fun hd ↦ hkn (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd)
      rw [ite_eq_right hnd, ite_eq_right hn0]

private lemma hasSum_powerSeries_mul_nat {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (P Q : PowerSeries ℤ) {q valP valQ : 𝕜}
    (hPn : Summable fun n : ℕ ↦ ‖(P.coeff n : 𝕜) * q ^ n‖)
    (hPh : HasSum (fun n : ℕ ↦ (P.coeff n : 𝕜) * q ^ n) valP)
    (hQn : Summable fun n : ℕ ↦ ‖(Q.coeff n : 𝕜) * q ^ n‖)
    (hQh : HasSum (fun n : ℕ ↦ (Q.coeff n : 𝕜) * q ^ n) valQ) :
    (Summable fun n : ℕ ↦ ‖((P * Q).coeff n : 𝕜) * q ^ n‖) ∧
      HasSum (fun n : ℕ ↦ ((P * Q).coeff n : 𝕜) * q ^ n) (valP * valQ) := by
  have hterm : ∀ n : ℕ, ((P * Q).coeff n : 𝕜) * q ^ n =
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
        ((P.coeff kl.1 : 𝕜) * q ^ kl.1) * ((Q.coeff kl.2 : 𝕜) * q ^ kl.2) := fun n ↦ by
    rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    rw [Int.cast_mul, ← hkl, pow_add]
    ring
  have hnorm : Summable fun n : ℕ ↦ ‖((P * Q).coeff n : 𝕜) * q ^ n‖ :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hPn hQn).congr fun n ↦
      congrArg norm (hterm n).symm
  have htsum : (∑' n : ℕ, ((P * Q).coeff n : 𝕜) * q ^ n) = valP * valQ := by
    rw [← hPh.tsum_eq, ← hQh.tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hPn hQn]
    exact tsum_congr hterm
  exact ⟨hnorm, htsum ▸ hnorm.of_norm.hasSum⟩

private lemma hasSum_geomStepSeries {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    HasSum (fun n : ℕ ↦ ((geomStepSeries k).coeff n : ℝ) * r ^ n) ((1 - r ^ (k + 1))⁻¹) := by
  have hrk : r ^ (k + 1) < 1 := pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero k)
  have hgeom := hasSum_geometric_of_lt_one (pow_nonneg hr0 (k + 1)) hrk
  let emb : ℕ → ℕ := fun j ↦ (k + 1) * j
  have hemb_inj : Function.Injective emb := fun a b hab ↦
    Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hab
  rw [← hemb_inj.hasSum_iff]
  · refine hgeom.congr_fun fun j ↦ ?_
    dsimp only [Function.comp_apply, emb, geomStepSeries]
    rw [PowerSeries.coeff_mk, ite_eq_left ⟨j, rfl⟩, Int.cast_one, one_mul, pow_mul]
  · intro n hn
    have hnd : ¬ (k + 1 ∣ n) := fun ⟨j, hj⟩ ↦ hn ⟨j, hj.symm⟩
    rw [geomStepSeries, PowerSeries.coeff_mk, ite_eq_right hnd, Int.cast_zero, zero_mul]

private lemma finset_prod_geomStep_props (s : Finset ℕ) :
    ((∏ k ∈ s, (1 - PowerSeries.X ^ (k + 1) : PowerSeries ℤ)) *
        (∏ k ∈ s, geomStepSeries k) = 1) ∧
      (∀ n : ℕ, 0 ≤ (∏ k ∈ s, geomStepSeries k).coeff n) ∧
      (∀ {r : ℝ}, 0 ≤ r → r < 1 →
        HasSum (fun n : ℕ ↦ ((∏ k ∈ s, geomStepSeries k).coeff n : ℝ) * r ^ n)
          (∏ k ∈ s, (1 - r ^ (k + 1))⁻¹)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨by simp, fun n ↦ ?_, fun {r} _ _ ↦ ?_⟩
    · rw [Finset.prod_empty, PowerSeries.coeff_one]
      split_ifs <;> positivity
    · rw [Finset.prod_empty]
      have h0 := hasSum_single (f := fun n : ℕ ↦ ((1 : PowerSeries ℤ).coeff n : ℝ) * r ^ n) 0
        fun n hn ↦ by rw [PowerSeries.coeff_one, ite_eq_right hn, Int.cast_zero, zero_mul]
      rwa [PowerSeries.coeff_zero_eq_constantCoeff, map_one, Int.cast_one, pow_zero, mul_one]
        at h0
  | @insert a s ha ih =>
    obtain ⟨hinv, hnn, hsum⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.prod_insert ha, Finset.prod_insert ha]
      calc ((1 - PowerSeries.X ^ (a + 1)) * ∏ k ∈ s, (1 - PowerSeries.X ^ (k + 1))) *
              (geomStepSeries a * ∏ k ∈ s, geomStepSeries k)
          = ((1 - PowerSeries.X ^ (a + 1)) * geomStepSeries a) *
              ((∏ k ∈ s, (1 - PowerSeries.X ^ (k + 1))) * ∏ k ∈ s, geomStepSeries k) := by ring
        _ = 1 := by rw [one_sub_X_pow_mul_geomStepSeries, hinv, one_mul]
    · intro n
      rw [Finset.prod_insert ha, PowerSeries.coeff_mul]
      refine Finset.sum_nonneg fun uv _ ↦ mul_nonneg ?_ (hnn uv.2)
      rw [geomStepSeries, PowerSeries.coeff_mk]
      split_ifs <;> positivity
    · intro r hr0 hr1
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_sum := hasSum_geomStepSeries hr0 hr1 a
      have hs_sum := hsum hr0 hr1
      have ha_nn : ∀ n : ℕ, 0 ≤ ((geomStepSeries a).coeff n : ℝ) * r ^ n := fun n ↦ by
        refine mul_nonneg ?_ (pow_nonneg hr0 n)
        rw [geomStepSeries, PowerSeries.coeff_mk]
        split_ifs <;> positivity
      have hs_nn : ∀ n : ℕ, 0 ≤ ((∏ k ∈ s, geomStepSeries k).coeff n : ℝ) * r ^ n := fun n ↦
        mul_nonneg (by exact_mod_cast hnn n) (pow_nonneg hr0 n)
      exact (hasSum_powerSeries_mul_nat (geomStepSeries a) (∏ k ∈ s, geomStepSeries k)
        (ha_sum.summable.congr fun n ↦ (Real.norm_of_nonneg (ha_nn n)).symm) ha_sum
        (hs_sum.summable.congr fun n ↦ (Real.norm_of_nonneg (hs_nn n)).symm) hs_sum).2

private lemma eq_coeff_of_mul_eq_one_trunc {A B U V : PowerSeries ℤ}
    (hAU : A * U = 1) (hBV : B * V = 1) {N : ℕ}
    (hag : ∀ m ≤ N, A.coeff m = B.coeff m) {m : ℕ} (hm : m ≤ N) :
    U.coeff m = V.coeff m := by
  have hdiff : U - V = U * (B - A) * V := by
    calc U - V = U * (B * V) - (A * U) * V := by rw [hBV, hAU, mul_one, one_mul]
      _ = U * (B - A) * V := by ring
  have hzero : (U * (B - A) * V).coeff m = 0 := by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
    have hp_le : pq.1 ≤ N := by omega
    have hinner : (U * (B - A)).coeff pq.1 = 0 := by
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ij hij ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      have hj_le : ij.2 ≤ N := by omega
      rw [map_sub, hag ij.2 hj_le, sub_self, mul_zero]
    rw [hinner, zero_mul]
  have hsub := congrArg (PowerSeries.coeff m) hdiff
  rw [map_sub, hzero] at hsub
  exact sub_eq_zero.mp hsub

/-- Nonnegativity of all coefficients of `invQPochSelfPowerSeries d`
(partition-count positivity). -/
theorem coeff_invQPochSelfPowerSeries_nonneg (d n : ℕ) :
    0 ≤ (invQPochSelfPowerSeries d).coeff n := by
  by_cases hd : d = 0
  · subst hd
    rw [invQPochSelfPowerSeries_eq_stretch 0, stretchPowerSeries]
    dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [ite_eq_left rfl, PowerSeries.coeff_C]
    split_ifs with h0
    · have hc : PowerSeries.constantCoeff (invQPochSelfPowerSeries 1) = 1 := by
        have hm := congrArg PowerSeries.constantCoeff (qPochSelfPowerSeries_mul_inv 1)
        simpa using hm
      rw [hc]
      norm_num
    · norm_num
  · rw [invQPochSelfPowerSeries_eq_stretch d, coeff_stretchPowerSeries_of_ne_zero hd]
    by_cases hdn : d ∣ n
    · rw [ite_eq_left hdn]
      suffices h1 : ∀ k : ℕ, 0 ≤ (invQPochSelfPowerSeries 1).coeff k from h1 (n / d)
      intro k
      have hev : ∀ᶠ s : Finset ℕ in Filter.atTop,
          ∀ m ∈ Finset.range (k + 1),
            (∏ i ∈ s, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ)).coeff m =
              (PowerSeries.pentagonalSeries ℤ).coeff m :=
        (Filter.eventually_all_finset (Finset.range (k + 1))).mpr fun m _ ↦
          PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ m
      obtain ⟨s, hs⟩ := hev.exists
      obtain ⟨hs_inv, hs_nn, _⟩ := finset_prod_geomStep_props s
      have hpent_inv : PowerSeries.pentagonalSeries ℤ * invQPochSelfPowerSeries 1 = 1 := by
        have hp1 : PowerSeries.pentagonalSeries ℤ = qPochSelfPowerSeries 1 := by
          ext j
          simp [qPochSelfPowerSeries_def]
        rw [hp1]
        exact qPochSelfPowerSeries_mul_inv 1
      have heq := eq_coeff_of_mul_eq_one_trunc hpent_inv hs_inv
        (fun m hm ↦ (hs m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).symm) le_rfl
      rw [heq]
      exact hs_nn k
    · rw [ite_eq_right hdn]

/-- Real summability of `(invQPochSelfPowerSeries 1).coeff n * r ^ n` on $[0, 1)$. -/
theorem summable_invQPochSelfPowerSeries_one_real {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ((invQPochSelfPowerSeries 1).coeff n : ℝ) * r ^ n := by
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have heul_pos : 0 < eulerFunction r := by
    have hne : eulerFunction r ≠ 0 := by
      rw [eulerFunction_eq_qPochhammerInf hr_norm]
      exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hr_norm hr_norm
    have hge0 : 0 ≤ eulerFunction r :=
      ge_of_tendsto' (hasProd_eulerFunction hr_norm) fun s ↦
        Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le)
    exact lt_of_le_of_ne hge0 hne.symm
  refine summable_of_sum_range_le (c := (eulerFunction r)⁻¹)
    (fun n ↦ mul_nonneg (by exact_mod_cast coeff_invQPochSelfPowerSeries_nonneg 1 n)
      (pow_nonneg hr0 n))
    fun N ↦ ?_
  have hev : ∀ᶠ s : Finset ℕ in Filter.atTop,
      ∀ m ∈ Finset.range (N + 1),
        (∏ i ∈ s, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ)).coeff m =
          (PowerSeries.pentagonalSeries ℤ).coeff m :=
    (Filter.eventually_all_finset (Finset.range (N + 1))).mpr fun m _ ↦
      PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ m
  obtain ⟨s, hs⟩ := hev.exists
  have hprod_ge : eulerFunction r ≤ ∏ k ∈ s, (1 - r ^ (k + 1)) := by
    refine le_of_tendsto (hasProd_eulerFunction hr_norm)
      (Filter.eventually_atTop.mpr ⟨s, fun t hst ↦ ?_⟩)
    rw [← Finset.prod_sdiff hst]
    refine mul_le_of_le_one_left
      (Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le)) ?_
    exact Finset.prod_le_one₀ (fun k _ ↦ sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le))
      fun k _ ↦ sub_le_self 1 (pow_nonneg hr0 (k + 1))
  obtain ⟨hs_inv, hs_nn, hs_sum⟩ := finset_prod_geomStep_props s
  have hpent_inv : PowerSeries.pentagonalSeries ℤ * invQPochSelfPowerSeries 1 = 1 := by
    have hp1 : PowerSeries.pentagonalSeries ℤ = qPochSelfPowerSeries 1 := by
      ext j
      simp [qPochSelfPowerSeries_def]
    rw [hp1]
    exact qPochSelfPowerSeries_mul_inv 1
  have hsum_eq :
      (∑ m ∈ Finset.range N, ((invQPochSelfPowerSeries 1).coeff m : ℝ) * r ^ m) =
        ∑ m ∈ Finset.range N, ((∏ k ∈ s, geomStepSeries k).coeff m : ℝ) * r ^ m := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ N := Nat.le_of_lt (Finset.mem_range.mp hm)
    have heq := eq_coeff_of_mul_eq_one_trunc hpent_inv hs_inv
      (fun j hj ↦ (hs j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).symm) hm_le
    rw [heq]
  rw [hsum_eq]
  have hhas := hs_sum hr0 hr1
  have hle_tsum :
      (∑ m ∈ Finset.range N, ((∏ k ∈ s, geomStepSeries k).coeff m : ℝ) * r ^ m) ≤
        ∏ k ∈ s, (1 - r ^ (k + 1))⁻¹ := by
    rw [← hhas.tsum_eq]
    exact hhas.summable.sum_le_tsum (Finset.range N) fun m _ ↦
      mul_nonneg (by exact_mod_cast hs_nn m) (pow_nonneg hr0 m)
  refine hle_tsum.trans ?_
  rw [Finset.prod_inv_distrib]
  exact inv_anti₀ heul_pos hprod_ge

/-- Analytic evaluation and norm summability of `qPochSelfPowerSeries d` (`(q^d; q^d)_\infty`). -/
theorem hasSum_qPochSelfPowerSeries {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {d : ℕ} (hd : 0 < d) {q : 𝕜} (hq : ‖q‖ < 1) :
    (Summable fun n : ℕ ↦ ‖((qPochSelfPowerSeries d).coeff n : 𝕜) * q ^ n‖) ∧
      HasSum (fun n : ℕ ↦ ((qPochSelfPowerSeries d).coeff n : 𝕜) * q ^ n)
        (TauCeti.qPochhammerInf (q ^ d) (q ^ d)) := by
  have hd_ne : d ≠ 0 := hd.ne'
  have hqd : ‖q ^ d‖ < 1 := norm_pow_lt_one hq hd_ne
  have hp_cast : ∀ k : ℕ,
      ((PowerSeries.pentagonalSeries ℤ).coeff k : 𝕜) =
        (PowerSeries.pentagonalSeries 𝕜).coeff k := fun k ↦ by
    by_cases hk : k ∈ Set.range pentagonal
    · obtain ⟨m, rfl⟩ := hk
      simp [PowerSeries.coeff_pentagonalSeries_pentagonal]
    · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hk,
        PowerSeries.coeff_pentagonalSeries_eq_zero 𝕜 hk, Int.cast_zero]
  have hnorm : Summable fun n : ℕ ↦ ‖((qPochSelfPowerSeries d).coeff n : 𝕜) * q ^ n‖ := by
    refine (summable_geometric_of_lt_one (norm_nonneg q) hq).of_norm_bounded fun n ↦ ?_
    rw [norm_norm, norm_mul, norm_pow]
    refine mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) n) ?_
    rw [qPochSelfPowerSeries_def, ite_eq_right hd_ne, PowerSeries.coeff_mk]
    split_ifs with hdn
    · by_cases hk : n / d ∈ Set.range pentagonal
      · obtain ⟨m, hm⟩ := hk
        rw [← hm, PowerSeries.coeff_pentagonalSeries_pentagonal]
        simp
      · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hk, Int.cast_zero, norm_zero]
        norm_num
    · rw [Int.cast_zero, norm_zero]
      norm_num
  refine ⟨hnorm, ?_⟩
  have heul := hasSum_eulerFunction_pentagonalSeries hqd
  rw [eulerFunction_eq_qPochhammerInf hqd] at heul
  let emb : ℕ → ℕ := fun k ↦ d * k
  have hemb : Function.Injective emb := fun a b hab ↦ Nat.eq_of_mul_eq_mul_left hd hab
  rw [← hemb.hasSum_iff]
  · refine heul.congr_fun fun k ↦ ?_
    dsimp only [Function.comp_apply, emb]
    rw [qPochSelfPowerSeries_def, ite_eq_right hd_ne, PowerSeries.coeff_mk,
      ite_eq_left ⟨k, rfl⟩, Nat.mul_div_cancel_left k hd, hp_cast k, pow_mul]
  · intro n hn
    have hnd : ¬ (d ∣ n) := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩
    rw [qPochSelfPowerSeries_def, ite_eq_right hd_ne, PowerSeries.coeff_mk,
      ite_eq_right hnd, Int.cast_zero, zero_mul]

/-- Analytic evaluation and norm summability of `invQPochSelfPowerSeries d`
(`1 / (q^d; q^d)_\infty`) over any complete normed field `𝕜`. -/
theorem hasSum_invQPochSelfPowerSeries {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {d : ℕ} (hd : 0 < d) {q : 𝕜} (hq : ‖q‖ < 1) :
    (Summable fun n : ℕ ↦ ‖((invQPochSelfPowerSeries d).coeff n : 𝕜) * q ^ n‖) ∧
      HasSum (fun n : ℕ ↦ ((invQPochSelfPowerSeries d).coeff n : 𝕜) * q ^ n)
        (1 / TauCeti.qPochhammerInf (q ^ d) (q ^ d)) := by
  have hd_ne : d ≠ 0 := hd.ne'
  have hqd : ‖q ^ d‖ < 1 := norm_pow_lt_one hq hd_ne
  have hrd : ‖q‖ ^ d < 1 := pow_lt_one₀ (norm_nonneg q) hq hd_ne
  have hreal1 := summable_invQPochSelfPowerSeries_one_real (pow_nonneg (norm_nonneg q) d) hrd
  let emb : ℕ → ℕ := fun k ↦ d * k
  have hemb : Function.Injective emb := fun a b hab ↦ Nat.eq_of_mul_eq_mul_left hd hab
  have hreal_d : Summable fun n : ℕ ↦ ((invQPochSelfPowerSeries d).coeff n : ℝ) * ‖q‖ ^ n := by
    rw [← hemb.summable_iff]
    · refine hreal1.congr fun k ↦ ?_
      dsimp only [Function.comp_apply, emb]
      rw [invQPochSelfPowerSeries_eq_stretch d, coeff_stretchPowerSeries_of_ne_zero hd_ne,
        ite_eq_left ⟨k, rfl⟩, Nat.mul_div_cancel_left k hd, pow_mul]
    · intro n hn
      have hnd : ¬ (d ∣ n) := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩
      rw [invQPochSelfPowerSeries_eq_stretch d, coeff_stretchPowerSeries_of_ne_zero hd_ne,
        ite_eq_right hnd, Int.cast_zero, zero_mul]
  have hnat_norm : ∀ m : ℕ, ‖(m : 𝕜)‖ ≤ (m : ℝ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast
      exact (norm_add_le _ _).trans (by simpa using add_le_add_right ih 1)
  have hnorm : Summable fun n : ℕ ↦ ‖((invQPochSelfPowerSeries d).coeff n : 𝕜) * q ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hreal_d
    rw [norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) n)
    have hnn := coeff_invQPochSelfPowerSeries_nonneg d n
    let m : ℕ := ((invQPochSelfPowerSeries d).coeff n).toNat
    have hm : (invQPochSelfPowerSeries d).coeff n = (m : ℤ) :=
      (Int.toNat_of_nonneg hnn).symm
    rw [hm, Int.cast_natCast, Int.cast_natCast]
    exact hnat_norm m
  refine ⟨hnorm, ?_⟩
  obtain ⟨hPn, hPh⟩ := hasSum_qPochSelfPowerSeries hd hq
  obtain ⟨_, hmul⟩ := hasSum_powerSeries_mul_nat (qPochSelfPowerSeries d)
    (invQPochSelfPowerSeries d) hPn hPh hnorm hnorm.of_norm.hasSum
  rw [qPochSelfPowerSeries_mul_inv] at hmul
  have hone : HasSum (fun n : ℕ ↦ ((1 : PowerSeries ℤ).coeff n : 𝕜) * q ^ n) (1 : 𝕜) := by
    have h0 := hasSum_single (f := fun n : ℕ ↦ ((1 : PowerSeries ℤ).coeff n : 𝕜) * q ^ n) 0
      fun n hn ↦ by rw [PowerSeries.coeff_one, ite_eq_right hn, Int.cast_zero, zero_mul]
    rwa [PowerSeries.coeff_zero_eq_constantCoeff, map_one, Int.cast_one, pow_zero, mul_one] at h0
  have hprod_eq : TauCeti.qPochhammerInf (q ^ d) (q ^ d) *
      (∑' n : ℕ, ((invQPochSelfPowerSeries d).coeff n : 𝕜) * q ^ n) = 1 :=
    hmul.unique hone
  have hqp_ne : TauCeti.qPochhammerInf (q ^ d) (q ^ d) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqd hqd
  have hval : (∑' n : ℕ, ((invQPochSelfPowerSeries d).coeff n : 𝕜) * q ^ n) =
      1 / TauCeti.qPochhammerInf (q ^ d) (q ^ d) := by
    rw [eq_div_iff hqp_ne, mul_comm]
    exact hprod_eq
  exact hval ▸ hnorm.of_norm.hasSum

lemma coeff_ofPowerSeries_eq_zero_of_neg (P : PowerSeries ℤ) {t : ℤ} (ht : t < 0) :
    (HahnSeries.ofPowerSeries ℤ ℤ P).coeff t = 0 := by
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
  rintro ⟨n, _, hn⟩
  have hcast : (n : ℤ) = t := hn
  omega

/-- Lifting an analytic `PowerSeries ℤ` evaluation to `HahnSeries.ofPowerSeries ℤ ℤ`. -/
lemma hasSum_ofPowerSeries_laurent {𝕜 : Type*} [NormedField 𝕜]
    (P : PowerSeries ℤ) {q val : 𝕜}
    (hPn : Summable fun n : ℕ ↦ ‖(P.coeff n : 𝕜) * q ^ n‖)
    (hPh : HasSum (fun n : ℕ ↦ (P.coeff n : 𝕜) * q ^ n) val) :
    (Summable fun t : ℤ ↦ ‖((HahnSeries.ofPowerSeries ℤ ℤ P).coeff t : 𝕜) * q ^ t‖) ∧
      HasSum (fun t : ℤ ↦ ((HahnSeries.ofPowerSeries ℤ ℤ P).coeff t : 𝕜) * q ^ t) val := by
  have hinj : Function.Injective (Nat.cast : ℕ → ℤ) := Nat.cast_injective
  have hcast_term : ∀ n : ℕ,
      ((HahnSeries.ofPowerSeries ℤ ℤ P).coeff (n : ℤ) : 𝕜) * q ^ (n : ℤ) =
        (P.coeff n : 𝕜) * q ^ n := fun n ↦ by
    rw [HahnSeries.ofPowerSeries_apply_coeff, zpow_natCast]
  have hneg_zero : ∀ t : ℤ, t ∉ Set.range (Nat.cast : ℕ → ℤ) →
      ((HahnSeries.ofPowerSeries ℤ ℤ P).coeff t : 𝕜) * q ^ t = 0 := fun t ht ↦ by
    have hlt : t < 0 := by
      by_contra hge
      exact ht ⟨t.toNat, Int.toNat_of_nonneg (not_lt.mp hge)⟩
    rw [coeff_ofPowerSeries_eq_zero_of_neg P hlt, Int.cast_zero, zero_mul]
  refine ⟨?_, ?_⟩
  · rw [← hinj.summable_iff]
    · exact hPn.congr fun n ↦ congrArg norm (hcast_term n).symm
    · intro t ht
      rw [hneg_zero t ht, norm_zero]
  · rw [← hinj.hasSum_iff hneg_zero]
    exact hPh.congr_fun fun n ↦ hcast_term n

/-- Analytic `HasSum` bridge for `corProdCoeff p b m n` (**Corollary 1**, `\eqref{maincoreq1}`):
for $q \ne 0$, $\lVert q \rVert < 1$, and $p > 0$,
$\sum_{t \in \mathbb{Z}} \text{corProdCoeff}(p, b, m, n, t)\, q^t =
\frac{Q(q^{bm}, q^p) Q(q^{bn}, q^p)}{(q^p; q^p)_\infty^2}$. -/
theorem hasSum_corProdCoeff {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {p : ℤ} (hp : 0 < p) (b m n : ℤ) :
    (Summable fun t : ℤ ↦ ‖(corProdCoeff p b m n t : 𝕜) * q ^ t‖) ∧
      HasSum (fun t : ℤ ↦ (corProdCoeff p b m n t : 𝕜) * q ^ t)
        (quintProd (q ^ (b * m)) (q ^ p) * quintProd (q ^ (b * n)) (q ^ p) /
          TauCeti.qPochhammerInf (q ^ p) (q ^ p) ^ 2) := by
  have hd_pos : 0 < p.toNat := Int.pos_iff_toNat_pos.mp hp
  have hp_eq : (p.toNat : ℤ) = p := Int.toNat_of_nonneg hp.le
  obtain ⟨hQn, hQh⟩ := hasSum_quintProdCoeff hq0 hq hp b m n
  obtain ⟨hIn, hIh⟩ := hasSum_invQPochSelfPowerSeries hd_pos hq
  obtain ⟨hIn2, hIh2⟩ := hasSum_powerSeries_mul_nat (invQPochSelfPowerSeries p.toNat)
    (invQPochSelfPowerSeries p.toNat) hIn hIh hIn hIh
  rw [← sq (invQPochSelfPowerSeries p.toNat)] at hIn2 hIh2
  obtain ⟨hLn, hLh⟩ := hasSum_ofPowerSeries_laurent (invQPochSelfPowerSeries p.toNat ^ 2)
    hIn2 hIh2
  obtain ⟨hCn, hCh⟩ := hasSum_laurentSeries_mul (quintProdLaurent p b m n)
    (HahnSeries.ofPowerSeries ℤ ℤ (invQPochSelfPowerSeries p.toNat ^ 2)) hq0 hQn hQh hLn hLh
  have hval :
      (quintProd (q ^ (b * m)) (q ^ p) * quintProd (q ^ (b * n)) (q ^ p)) *
          (1 / TauCeti.qPochhammerInf (q ^ p.toNat) (q ^ p.toNat) *
            (1 / TauCeti.qPochhammerInf (q ^ p.toNat) (q ^ p.toNat))) =
        quintProd (q ^ (b * m)) (q ^ p) * quintProd (q ^ (b * n)) (q ^ p) /
          TauCeti.qPochhammerInf (q ^ p) (q ^ p) ^ 2 := by
    rw [← zpow_natCast q p.toNat, hp_eq, sq]
    ring
  rw [hval] at hCh
  exact ⟨hCn, hCh⟩

/-- Uniqueness of bounded-below real Laurent series on $(0, 1) \subset \mathbb{R}$:
if $f : \mathbb{Z} \to \mathbb{R}$ vanishes below some lower bound $M$ and
$\sum_{t \in \mathbb{Z}} f(t) q^t = 0$ for every $q \in (0, 1)$, then $f = 0$. -/
theorem eq_zero_of_bddBelow_hasSum_zero_real {f : ℤ → ℝ}
    (hbdd : ∃ M : ℤ, ∀ t < M, f t = 0)
    (hsum : ∀ q : ℝ, 0 < q → q < 1 → HasSum (fun t : ℤ ↦ f t * q ^ t) 0) :
    ∀ t : ℤ, f t = 0 := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨t₀, ht₀⟩ := hnot
  obtain ⟨M, hM⟩ := hbdd
  have hex : ∃ n : ℕ, f (M + n) ≠ 0 := by
    have hle : M ≤ t₀ := not_lt.mp fun hlt ↦ ht₀ (hM t₀ hlt)
    refine ⟨(t₀ - M).toNat, ?_⟩
    rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel]
  let n₀ : ℕ := Nat.find hex
  let m : ℤ := M + n₀
  have hm_mem : f m ≠ 0 := Nat.find_spec hex
  have hm_min : ∀ t : ℤ, t < m → f t = 0 := fun t hlt ↦ by
    by_cases htM : t < M
    · exact hM t htM
    · have hge : M ≤ t := not_lt.mp htM
      have hlt_nat : (t - M).toNat < n₀ := by
        have hcast : ((t - M).toNat : ℤ) = t - M := Int.toNat_of_nonneg (by omega)
        dsimp only [m] at hlt
        omega
      have hzero : ¬ f (M + (t - M).toNat) ≠ 0 := Nat.find_min hex hlt_nat
      push Not at hzero
      rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel] at hzero
  have htail_eq : ∀ q : ℝ, 0 < q → q < 1 →
      f m + (∑' k : ℕ, f (m + 1 + k) * q ^ (k + 1)) = 0 := fun q hq0 hq1 ↦ by
    have hq_ne : q ≠ 0 := hq0.ne'
    have hshift : HasSum (fun u : ℤ ↦ f (u + m) * q ^ u) 0 := by
      have hmul := (hsum q hq0 hq1).mul_right (q ^ (-m))
      rw [zero_mul] at hmul
      rw [← (Equiv.addRight m).hasSum_iff] at hmul
      refine hmul.congr_fun fun u ↦ ?_
      change f (u + m) * q ^ u = f (u + m) * q ^ (u + m) * q ^ (-m)
      rw [mul_assoc, ← zpow_add₀ hq_ne, add_neg_cancel_right]
    have hnat : HasSum (fun n : ℕ ↦ f ((n : ℤ) + m) * q ^ n) 0 := by
      have hinj : Function.Injective (Nat.cast : ℕ → ℤ) := Nat.cast_injective
      rw [← hinj.hasSum_iff] at hshift
      · refine hshift.congr_fun fun n ↦ ?_
        dsimp only [Function.comp_apply]
        rw [zpow_natCast]
      · intro u hu
        have hlt : u + m < m := by
          have hun : u < 0 := by
            by_contra hge
            exact hu ⟨u.toNat, Int.toNat_of_nonneg (not_lt.mp hge)⟩
          omega
        rw [hm_min (u + m) hlt, zero_mul]
    have hts := hnat.tsum_eq
    rw [hnat.summable.tsum_eq_zero_add] at hts
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one] at hts
    rw [← hts]
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [show ((k + 1 : ℕ) : ℤ) + m = m + 1 + k by omega]
  have hhalf_sum : Summable fun t : ℤ ↦ ‖f t * (1 / 2 : ℝ) ^ t‖ :=
    summable_norm_iff.mpr (hsum (1 / 2) (by norm_num) (by norm_num)).summable
  let bound : ℕ → ℝ := fun k ↦ ‖f (m + 1 + k)‖ * (1 / 2 : ℝ) ^ (k + 1)
  have hbound_sum : Summable bound := by
    have hinj : Function.Injective (fun k : ℕ ↦ m + 1 + (k : ℤ)) :=
      fun a b hab ↦ Nat.cast_injective (by linarith : (a : ℤ) = (b : ℤ))
    refine ((hhalf_sum.comp_injective hinj).mul_right ((1 / 2 : ℝ) ^ (-m))).congr fun k ↦ ?_
    dsimp only [Function.comp_apply, bound]
    rw [norm_mul, Real.norm_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _),
      mul_assoc, ← zpow_add₀ (by norm_num : (1 / 2 : ℝ) ≠ 0),
      show m + 1 + (k : ℤ) + -m = ((k + 1 : ℕ) : ℤ) by omega, zpow_natCast]
  let C : ℝ := ∑' k : ℕ, bound k
  have hC_nonneg : 0 ≤ C := tsum_nonneg fun k ↦ by
    dsimp only [bound]
    positivity
  have hfm_pos : 0 < ‖f m‖ := norm_pos_iff.mpr hm_mem
  let q₀ : ℝ := min (1 / 4) (‖f m‖ / (4 * (C + 1)))
  have hq₀_pos : 0 < q₀ := lt_min (by norm_num) (by positivity)
  have hq₀_le4 : q₀ ≤ 1 / 4 := min_le_left _ _
  have hq₀_leC : q₀ ≤ ‖f m‖ / (4 * (C + 1)) := min_le_right _ _
  have hscale : HasSum (fun k : ℕ ↦ 2 * q₀ * bound k) (2 * q₀ * C) :=
    hbound_sum.hasSum.mul_left (2 * q₀)
  have hle : ‖∑' k : ℕ, f (m + 1 + k) * q₀ ^ (k + 1)‖ ≤ 2 * q₀ * C :=
    tsum_of_norm_bounded hscale fun k ↦ by
      dsimp only [bound]
      rw [norm_mul, norm_pow, Real.norm_of_nonneg hq₀_pos.le]
      have hpow : q₀ ^ (k + 1) ≤ 2 * q₀ * (1 / 2 : ℝ) ^ (k + 1) := by
        rw [pow_succ' q₀ k, pow_succ' (1 / 2 : ℝ) k,
          show 2 * q₀ * (1 / 2 * (1 / 2 : ℝ) ^ k) = q₀ * (1 / 2 : ℝ) ^ k by ring]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hq₀_pos.le (by linarith) k) hq₀_pos.le
      calc ‖f (m + 1 + k)‖ * q₀ ^ (k + 1)
          ≤ ‖f (m + 1 + k)‖ * (2 * q₀ * (1 / 2 : ℝ) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ = 2 * q₀ * (‖f (m + 1 + k)‖ * (1 / 2 : ℝ) ^ (k + 1)) := by ring
  have heq : ∑' k : ℕ, f (m + 1 + k) * q₀ ^ (k + 1) = -f m := by
    linarith [htail_eq q₀ hq₀_pos (by linarith)]
  rw [heq, norm_neg] at hle
  have hC1 : 2 * q₀ * C ≤ 2 * q₀ * (C + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hmul_le : 2 * q₀ * (C + 1) ≤ ‖f m‖ / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hq₀_leC (by positivity : (0 : ℝ) ≤ 4 * (C + 1))
    have hne : (4 * (C + 1) : ℝ) ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hne] at h1
    linarith
  linarith

/-- Exact formal `LaurentSeries ℤ` identity corresponding to lines 239–242 of the paper:
for $p > 0$,
`quintProdLaurent p b m n * ofPowerSeries (qPochSelfPowerSeries (2 * p.toNat) ^ 2) =
fourfoldLaurent p b m n`. -/
theorem quintProdLaurent_mul_qPochSq_eq_fourfoldLaurent {p : ℤ} (hp : 0 < p) (b m n : ℤ) :
    quintProdLaurent p b m n *
        HahnSeries.ofPowerSeries ℤ ℤ (qPochSelfPowerSeries (2 * p.toNat) ^ 2) =
      fourfoldLaurent p b m n := by
  let LHS := quintProdLaurent p b m n *
    HahnSeries.ofPowerSeries ℤ ℤ (qPochSelfPowerSeries (2 * p.toNat) ^ 2)
  let RHS := fourfoldLaurent p b m n
  let D : LaurentSeries ℤ := LHS - RHS
  suffices hD : D = 0 by exact sub_eq_zero.mp hD
  have hbdd : ∃ M : ℤ, ∀ t < M, ((D.coeff t : ℤ) : ℝ) = 0 :=
    ⟨D.order, fun t hlt ↦ by simp [HahnSeries.coeff_eq_zero_of_lt_order hlt]⟩
  have hzero := eq_zero_of_bddBelow_hasSum_zero_real hbdd fun q hq0 hq1 ↦ ?_
  · ext t
    exact_mod_cast hzero t
  · have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
    have hd2 : 0 < 2 * p.toNat := by
      have hp_nat : 0 < p.toNat := Int.pos_iff_toNat_pos.mp hp
      omega
    obtain ⟨hQn, hQh⟩ := hasSum_quintProdCoeff (𝕜 := ℝ) hq0.ne' hq_norm hp b m n
    obtain ⟨hEn, hEh⟩ := hasSum_qPochSelfPowerSeries (𝕜 := ℝ) hd2 hq_norm
    obtain ⟨hEn2, hEh2⟩ := hasSum_powerSeries_mul_nat (qPochSelfPowerSeries (2 * p.toNat))
      (qPochSelfPowerSeries (2 * p.toNat)) hEn hEh hEn hEh
    rw [← sq (qPochSelfPowerSeries (2 * p.toNat))] at hEn2 hEh2
    rw [← sq (TauCeti.qPochhammerInf (q ^ (2 * p.toNat)) (q ^ (2 * p.toNat)))] at hEh2
    have hp2_eq : q ^ (2 * p.toNat) = q ^ (2 * p) := by
      rw [← zpow_natCast q (2 * p.toNat), Nat.cast_mul, Nat.cast_ofNat,
        Int.toNat_of_nonneg hp.le]
    rw [hp2_eq] at hEh2
    obtain ⟨hLn, hLh⟩ := hasSum_ofPowerSeries_laurent
      (qPochSelfPowerSeries (2 * p.toNat) ^ 2) hEn2 hEh2
    obtain ⟨_, hLHSh⟩ := hasSum_laurentSeries_mul (quintProdLaurent p b m n)
      (HahnSeries.ofPowerSeries ℤ ℤ (qPochSelfPowerSeries (2 * p.toNat) ^ 2))
      hq0.ne' hQn hQh hLn hLh
    obtain ⟨_, hRHSh⟩ := hasSum_fourfoldLaurent (𝕜 := ℝ) hq0.ne' hq_norm hp b m n
    simpa [D, LHS, RHS, Int.cast_sub, sub_mul, sub_self] using hLHSh.sub hRHSh

/-- Algebraic $p$-dissection preservation when multiplying by a formal Laurent series `E`
supported purely on multiples of $p$. -/
lemma coeff_mul_ap_eq_zero_of_supp_dvd {p r : ℤ} (F E : LaurentSeries ℤ)
    (hE : ∀ k : ℤ, ¬ (p ∣ k) → E.coeff k = 0)
    (hF : ∀ t : ℤ, F.coeff (p * t + r) = 0) (t : ℤ) :
    (F * E).coeff (p * t + r) = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun uv huv ↦ ?_
  rw [Finset.mem_antidiagonal] at huv
  have hdv : p ∣ uv.2 := by
    by_contra hnd
    exact huv.2.1 (hE uv.2 hnd)
  obtain ⟨s, hs⟩ := hdv
  have hu : uv.1 = p * (t - s) + r := by linarith [huv.2.2]
  rw [hu, hF (t - s), zero_mul]

private lemma coeff_ofPowerSeries_stretch_sq_not_dvd {p : ℤ} (hp : 0 < p) (m : ℕ) (hm : 0 < m)
    (P : PowerSeries ℤ) {k : ℤ} (hk : ¬ (p ∣ k)) :
    (HahnSeries.ofPowerSeries ℤ ℤ (stretchPowerSeries (m * p.toNat) P ^ 2)).coeff k = 0 := by
  by_cases hneg : k < 0
  · exact coeff_ofPowerSeries_eq_zero_of_neg _ hneg
  · have hk_eq : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg (not_lt.mp hneg)).symm
    have hmp_ne : m * p.toNat ≠ 0 :=
      mul_ne_zero hm.ne' (Int.pos_iff_toNat_pos.mp hp).ne'
    have hnd : ¬ (m * p.toNat ∣ k.toNat) := by
      rintro ⟨q, hq⟩
      apply hk
      rw [hk_eq, hq]
      push_cast
      rw [Int.toNat_of_nonneg hp.le]
      exact ⟨m * q, by ring⟩
    rw [hk_eq, HahnSeries.ofPowerSeries_apply_coeff, sq, ← map_mul,
      coeff_stretchPowerSeries_of_ne_zero hmp_ne, ite_eq_right hnd]

/-- $p$-dissection equivalence between `quintProdCoeff` and `fourfoldLaurent`:
multiplying by $(q^{2p}; q^{2p})_\infty^2$ preserves identical vanishing on every arithmetic
progression modulo $p$. -/
theorem quintProdCoeff_ap_eq_zero_iff_fourfold {p : ℤ} (hp : 0 < p) (b m n r : ℤ) :
    (∀ t : ℤ, quintProdCoeff p b m n (p * t + r) = 0) ↔
      (∀ t : ℤ, (fourfoldLaurent p b m n).coeff (p * t + r) = 0) := by
  let E : LaurentSeries ℤ :=
    HahnSeries.ofPowerSeries ℤ ℤ (qPochSelfPowerSeries (2 * p.toNat) ^ 2)
  let Einv : LaurentSeries ℤ :=
    HahnSeries.ofPowerSeries ℤ ℤ (invQPochSelfPowerSeries (2 * p.toNat) ^ 2)
  have hunit : E * Einv = 1 := by
    dsimp only [E, Einv]
    rw [← map_mul, ← mul_pow, qPochSelfPowerSeries_mul_inv, one_pow, map_one]
  have hE_supp : ∀ k : ℤ, ¬ (p ∣ k) → E.coeff k = 0 := fun k hk ↦ by
    dsimp only [E]
    rw [qPochSelfPowerSeries_eq_stretch]
    exact coeff_ofPowerSeries_stretch_sq_not_dvd hp 2 two_pos _ hk
  have hEinv_supp : ∀ k : ℤ, ¬ (p ∣ k) → Einv.coeff k = 0 := fun k hk ↦ by
    dsimp only [Einv]
    rw [invQPochSelfPowerSeries_eq_stretch]
    exact coeff_ofPowerSeries_stretch_sq_not_dvd hp 2 two_pos _ hk
  constructor
  · intro hQ t
    rw [← quintProdLaurent_mul_qPochSq_eq_fourfoldLaurent hp b m n]
    exact coeff_mul_ap_eq_zero_of_supp_dvd (quintProdLaurent p b m n) E hE_supp hQ t
  · intro hF t
    have hmul : quintProdLaurent p b m n = fourfoldLaurent p b m n * Einv := by
      rw [← quintProdLaurent_mul_qPochSq_eq_fourfoldLaurent hp b m n, mul_assoc]
      change quintProdLaurent p b m n = quintProdLaurent p b m n * (E * Einv)
      rw [hunit, mul_one]
    rw [quintProdCoeff_def, hmul]
    exact coeff_mul_ap_eq_zero_of_supp_dvd (fourfoldLaurent p b m n) Einv hEinv_supp hF t

/-- $p$-dissection equivalence between `corProdCoeff` and `quintProdCoeff` (**Corollary 1**):
dividing by $(q^p; q^p)_\infty^2$ preserves identical vanishing on every arithmetic progression
modulo $p$. -/
theorem corProdCoeff_ap_eq_zero_iff_quintProdCoeff {p : ℤ} (hp : 0 < p) (b m n r : ℤ) :
    (∀ t : ℤ, corProdCoeff p b m n (p * t + r) = 0) ↔
      (∀ t : ℤ, quintProdCoeff p b m n (p * t + r) = 0) := by
  let E : LaurentSeries ℤ :=
    HahnSeries.ofPowerSeries ℤ ℤ (qPochSelfPowerSeries p.toNat ^ 2)
  let Einv : LaurentSeries ℤ :=
    HahnSeries.ofPowerSeries ℤ ℤ (invQPochSelfPowerSeries p.toNat ^ 2)
  have hunit : Einv * E = 1 := by
    dsimp only [E, Einv]
    rw [← map_mul, ← mul_pow, inv_mul_qPochSelfPowerSeries, one_pow, map_one]
  have hE_supp : ∀ k : ℤ, ¬ (p ∣ k) → E.coeff k = 0 := fun k hk ↦ by
    dsimp only [E]
    rw [qPochSelfPowerSeries_eq_stretch, ← one_mul p.toNat]
    exact coeff_ofPowerSeries_stretch_sq_not_dvd hp 1 one_pos _ hk
  have hEinv_supp : ∀ k : ℤ, ¬ (p ∣ k) → Einv.coeff k = 0 := fun k hk ↦ by
    dsimp only [Einv]
    rw [invQPochSelfPowerSeries_eq_stretch, ← one_mul p.toNat]
    exact coeff_ofPowerSeries_stretch_sq_not_dvd hp 1 one_pos _ hk
  constructor
  · intro hC t
    have hmul : quintProdLaurent p b m n = corProdLaurent p b m n * E := by
      rw [corProdLaurent_def, mul_assoc]
      change quintProdLaurent p b m n = quintProdLaurent p b m n * (Einv * E)
      rw [hunit, mul_one]
    rw [quintProdCoeff_def, hmul]
    exact coeff_mul_ap_eq_zero_of_supp_dvd (corProdLaurent p b m n) E hE_supp hC t
  · intro hQ t
    exact coeff_mul_ap_eq_zero_of_supp_dvd (quintProdLaurent p b m n) Einv hEinv_supp hQ t

/-- Sharp Taylor-series condition: when $0 < p$, $0 \le a$, and $2 a \le p$, `quintLaurent a p`
has no negative exponents (`coeff t = 0` for all $t < 0$). -/
theorem quintLaurent_coeff_eq_zero_of_neg {p a t : ℤ} (hp : 0 < p) (ha0 : 0 ≤ a)
    (ha2 : 2 * a ≤ p) (ht : t < 0) :
    (quintLaurent a p).coeff t = 0 := by
  rw [coeff_quintLaurent]
  simp only [quintRawCoeff_def, hp, ↓reduceDIte]
  have he1 : ∀ k : ℤ, 0 ≤ quintExp1 a p k := fun k ↦ by
    rw [quintExp1_def]
    have h2 := two_mul_pentagonal_int k
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have hp_ge : 2 * a * ((3 * k - 1) * k / 2) ≤ p * ((3 * k - 1) * k / 2) := by
        have hnn : 0 ≤ (3 * k - 1) * k / 2 := by
          have : 0 ≤ (3 * k - 1) * k := by nlinarith
          omega
        exact mul_le_mul_of_nonneg_right ha2 hnn
      have hquad : 0 ≤ a * ((3 * k + 2) * k) := mul_nonneg ha0 (by nlinarith)
      have hid : 2 * a * ((3 * k - 1) * k / 2) + 3 * a * k = a * ((3 * k + 2) * k) := by
        linear_combination a * h2
      linarith
    · simp
    · have hnn : 0 ≤ (3 * k - 1) * k / 2 := by
        have : 0 ≤ (3 * k - 1) * k := by nlinarith
        omega
      nlinarith
  have he2 : ∀ k : ℤ, 0 ≤ quintExp2 a p k := fun k ↦ by
    rw [quintExp2_def]
    have h2 := two_mul_pentagonal_int k
    by_cases hk0 : 0 ≤ k
    · have hnn : 0 ≤ (3 * k - 1) * k / 2 := by
        rcases eq_or_lt_of_le hk0 with rfl | hpos
        · simp
        · have : 0 ≤ (3 * k - 1) * k := by nlinarith
          omega
      nlinarith
    · by_cases hk1 : k = -1
      · subst hk1
        norm_num
        linarith
      · have hle2 : k ≤ -2 := by omega
        have hnn : 1 ≤ (3 * k - 1) * k / 2 + k := by nlinarith
        have hp_ge : 2 * a * ((3 * k - 1) * k / 2 + k) ≤ p * ((3 * k - 1) * k / 2 + k) :=
          mul_le_mul_of_nonneg_right ha2 (by omega)
        have hquad : 0 ≤ a * ((3 * k + 1) * (k + 1)) := mul_nonneg ha0 (by nlinarith)
        have hid : 2 * a * ((3 * k - 1) * k / 2 + k) + a * (3 * k + 1) =
            a * ((3 * k + 1) * (k + 1)) := by
          linear_combination a * h2
        linarith
  have h1 : (quintExp1_fiber_finite hp a t).toFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro k hk
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred] at hk
    linarith [he1 k]
  have h2 : (quintExp2_fiber_finite hp a t).toFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro k hk
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred] at hk
    linarith [he2 k]
  rw [h1, h2]
  simp

/-- Sharp Taylor-series condition for `quintProdCoeff` and `corProdCoeff`:
when $0 < p$, $0 \le b$, $0 \le m$, $0 \le n$, $2 b m \le p$, and $2 b n \le p$, both formal
Laurent series have strictly non-negative support (`coeff t = 0` for all $t < 0$). -/
theorem coeff_eq_zero_of_neg_of_two_mul_le {p b m n t : ℤ} (hp : 0 < p)
    (hb : 0 ≤ b) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hbm : 2 * b * m ≤ p) (hbn : 2 * b * n ≤ p) (ht : t < 0) :
    quintProdCoeff p b m n t = 0 ∧ corProdCoeff p b m n t = 0 := by
  have hQ : ∀ s : ℤ, s < 0 → quintProdCoeff p b m n s = 0 := fun s hs ↦ by
    rw [quintProdCoeff_def, quintProdLaurent_def, HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    by_cases hu : uv.1 < 0
    · exfalso
      exact huv.1 (quintLaurent_coeff_eq_zero_of_neg hp (mul_nonneg hb hm)
        (by linarith) hu)
    · have hv : uv.2 < 0 := by omega
      exfalso
      exact huv.2.1 (quintLaurent_coeff_eq_zero_of_neg hp (mul_nonneg hb hn)
        (by linarith) hv)
  refine ⟨hQ t ht, ?_⟩
  rw [corProdCoeff_def, corProdLaurent_def, HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun uv huv ↦ ?_
  rw [Finset.mem_antidiagonal] at huv
  by_cases hu : uv.1 < 0
  · exfalso
    exact huv.1 (hQ uv.1 hu)
  · have hv : uv.2 < 0 := by omega
    exfalso
    exact huv.2.1 (coeff_ofPowerSeries_eq_zero_of_neg _ hv)

/-- Non-negative $\mathbb{N}$-indexed Taylor `HasSum` expansion when $2 b m \le p$ and
$2 b n \le p$ (`q \ne 0`, $\lVert q \rVert < 1$): both `\eqref{mainthmeq1}` and
`\eqref{maincoreq1}` hold as standard Taylor power series $\sum_{t = 0}^\infty a_t q^t$ and
$\sum_{t = 0}^\infty c_t q^t$. -/
theorem hasSum_nat_of_two_mul_le {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {p b m n : ℤ}
    (hp : 0 < p) (hb : 0 ≤ b) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hbm : 2 * b * m ≤ p) (hbn : 2 * b * n ≤ p) :
    HasSum (fun t : ℕ ↦ (quintProdCoeff p b m n t : 𝕜) * q ^ t)
        (quintProd (q ^ (b * m)) (q ^ p) * quintProd (q ^ (b * n)) (q ^ p)) ∧
      HasSum (fun t : ℕ ↦ (corProdCoeff p b m n t : 𝕜) * q ^ t)
        (quintProd (q ^ (b * m)) (q ^ p) * quintProd (q ^ (b * n)) (q ^ p) /
          TauCeti.qPochhammerInf (q ^ p) (q ^ p) ^ 2) := by
  have hinj : Function.Injective (Nat.cast : ℕ → ℤ) := Nat.cast_injective
  obtain ⟨_, hQh⟩ := hasSum_quintProdCoeff hq0 hq hp b m n
  obtain ⟨_, hCh⟩ := hasSum_corProdCoeff hq0 hq hp b m n
  refine ⟨?_, ?_⟩
  · rw [← hinj.hasSum_iff] at hQh
    · exact hQh.congr_fun fun t ↦ by simp [zpow_natCast]
    · intro t ht
      have hlt : t < 0 := by
        by_contra hge
        exact ht ⟨t.toNat, Int.toNat_of_nonneg (not_lt.mp hge)⟩
      rw [(coeff_eq_zero_of_neg_of_two_mul_le hp hb hm hn hbm hbn hlt).1,
        Int.cast_zero, zero_mul]
  · rw [← hinj.hasSum_iff] at hCh
    · exact hCh.congr_fun fun t ↦ by simp [zpow_natCast]
    · intro t ht
      have hlt : t < 0 := by
        by_contra hge
        exact ht ⟨t.toNat, Int.toNat_of_nonneg (not_lt.mp hge)⟩
      rw [(coeff_eq_zero_of_neg_of_two_mul_le hp hb hm hn hbm hbn hlt).2,
        Int.cast_zero, zero_mul]

end FormalLaurentAndAnalyticBridges

end Papers.arxiv_2606_06701
